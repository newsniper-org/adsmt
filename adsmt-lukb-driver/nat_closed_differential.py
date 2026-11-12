#!/usr/bin/env python3
"""
Randomized differential for `Nat`/`WNat` arithmetic in the lu-kb surface
(docs/design/LUKB_SUCCESSOR_SURFACE.md section 13, the 2026-11-12 owner
correction: `Nat` and `WNat` are closed under `+` and `*`).

Each case is ONE lu-kb program (some axioms and one goal) over `Nat`, `WNat`,
`Int` and `Real` constants, and the SAME statement written out for the
reference solvers in the explicit encoding the refinement collapse must agree
with (NAT_WNAT_REFINEMENT_COLLAPSE.md section 6):

    c : Nat    ->  (declare-const c Int) (assert (>= c 1))
    c : WNat   ->  (declare-const c Int) (assert (>= c 0))
    forall x: Nat. P   ->  (forall ((x Int)) (=> (>= x 1) P))
    exists x: Nat. P   ->  (exists ((x Int)) (and (>= x 1) P))
    a narrower operand meeting a Real  ->  (to_real a)

The subject is `adsmtc` (native engine only, ADSMT_NO_DELEGATION=1), fed on
stdin. The references are z3 AND cvc5, fed on stdin. Nothing is written to
disk.

`adsmtc` proves a goal: it prints `unsat` when the goal follows from the
axioms, `sat` when it found a countermodel, `unknown` otherwise. The reference
script asserts the axioms and the NEGATED goal, so the two must give the same
word.

What is counted (all tallies are printed by this script, never by hand):

  WRONG       adsmtc says `unsat` or `sat` and a reference solver says the
              other one. The only "must". Exit status 1.
  LOST        adsmtc says `unknown` where both references decide. Listed, with
              the baseline's answer when --baseline is given.
  REJECTED    adsmtc could not elaborate a program this generator typed as
              well-sorted under the section 13 rules. The generator is an
              independent statement of those rules, so each one is a
              disagreement about the typing rule.
  DOWNWARD    a program that needs a downward injection (`Int` where `Nat` is
              expected, ...) was elaborated instead of refused. A "must":
              there is no downward injection anywhere. Exit status 1.
  REF-SPLIT   z3 and cvc5 decide differently (a reference problem; the case is
              not used).

Generator's typing rules (the lattice is Nat < WNat < Int < Real):

  a + b, a * b          least upper sort of the two
  a - b, -a             max(least upper sort, Int)
  a / b                 Real only (generated with a nonzero Real literal divisor)
  comparisons, = , !=   any two numeric operands
  if c then a else b    least upper sort of the branches
  f(a)                  a's sort at most the parameter's sort (upward only)
  abs/div/mod           Int parameters, Int result
  integer literal       Int;  decimal literal  Real

`pow`/`odd`/`prime` are left out: the elaborator folds some of them on
literals, which an uninterpreted reference cannot follow.

Build first:  cargo build -p adsmtc
Run:          python3 nat_closed_differential.py                    (subject vs z3+cvc5)
              python3 nat_closed_differential.py --baseline BIN     (also verdict diff vs BIN)
              python3 nat_closed_differential.py --ref-only         (no adsmtc: generator + references)
              python3 nat_closed_differential.py --show 17          (print case 17 and stop)
"""
import argparse
import os
import random
import subprocess
import sys

ADSMTC = "/home/ybi/AD1/target/debug/adsmtc"
Z3 = "/usr/bin/z3"
CVC5 = "/usr/bin/cvc5"

NAT, WNAT, INT, REAL = 0, 1, 2, 3
SORT_NAME = ["Nat", "WNat", "Int", "Real"]
LOWER = {NAT: 1, WNAT: 0}

# constants: name -> rank
CONSTS = {"n": NAT, "m": NAT, "w": WNAT, "v": WNAT, "i": INT, "j": INT, "r": REAL}
# uninterpreted functions: name -> (parameter rank, result rank)
UFUNS = {"f": (NAT, INT), "g": (WNAT, INT), "h": (INT, INT), "nn": (INT, NAT)}
# defined functions: name -> (parameter rank, result rank, lu-kb body, smt body over `x`)
DFUNS = {
    "d": (NAT, NAT, "x + x", "(+ {x} {x})"),
    "e": (NAT, INT, "x * x", "(* {x} {x})"),  # body injected up to Int (section 13 rule 8)
}


class Gen:
    def __init__(self, rng, result_injection=True):
        self.rng = rng
        self.used = set()
        self.result_injection = result_injection

    # ---- numeric expressions: (lukb text, smt text, rank) --------------
    @staticmethod
    def lift(e, to):
        """SMT text of `e` read at rank `to` (Int-kinded ranks share the Int sort)."""
        return f"(to_real {e[1]})" if e[2] < REAL and to == REAL else e[1]

    def atom(self, scope, cap):
        rng = self.rng
        pool = [(k, r) for k, r in CONSTS.items() if r <= cap]
        pool += [(k, r) for k, r in scope if r <= cap]
        k = rng.random()
        if cap >= INT and k < 0.22:
            lit = str(rng.randint(0, 4))
            return (lit, lit, INT)
        if cap >= REAL and k < 0.30:
            lit = rng.choice(["0.5", "1.0", "2.0", "2.5"])
            return (lit, lit, REAL)
        name, rank = rng.choice(pool)
        if name in CONSTS:
            self.used.add(name)
        return (name, name, rank)

    def num(self, d, scope, cap=REAL):
        """A numeric expression whose sort is at most `cap`."""
        rng = self.rng
        if d <= 0 or rng.random() < 0.3:
            return self.atom(scope, cap)
        prods = ["add", "add", "mul", "call", "ite"]
        if cap >= INT:
            prods += ["sub", "neg", "builtin"]
        if cap >= REAL:
            prods += ["div"]
        p = rng.choice(prods)
        if p in ("add", "mul"):
            a, b = self.num(d - 1, scope, cap), self.num(d - 1, scope, cap)
            to = max(a[2], b[2])
            op = "+" if p == "add" else "*"
            return (f"({a[0]} {op} {b[0]})", f"({op} {self.lift(a, to)} {self.lift(b, to)})", to)
        if p == "sub":
            a, b = self.num(d - 1, scope, cap), self.num(d - 1, scope, cap)
            to = max(a[2], b[2], INT)
            return (f"({a[0]} - {b[0]})", f"(- {self.lift(a, to)} {self.lift(b, to)})", to)
        if p == "neg":
            a = self.num(d - 1, scope, cap)
            return (f"(-{a[0]})", f"(- {a[1]})", max(a[2], INT))
        if p == "div":
            a = self.num(d - 1, scope, cap)
            lit = rng.choice(["2.0", "4.0", "0.5"])
            return (f"({a[0]} / {lit})", f"(/ {self.lift(a, REAL)} {lit})", REAL)
        if p == "builtin":
            a = self.num(d - 1, scope, INT)
            which = rng.choice(["abs", "div", "mod"])
            if which == "abs":
                return (f"abs({a[0]})", f"(abs {a[1]})", INT)
            k = rng.choice(["2", "3", "5"])
            return (f"{which}({a[0]}, {k})", f"({which} {a[1]} {k})", INT)
        if p == "ite":
            c = self.form(0, scope, quant=False, nd=d - 1)
            a, b = self.num(d - 1, scope, cap), self.num(d - 1, scope, cap)
            to = max(a[2], b[2])
            return (
                f"(if {c[0]} then {a[0]} else {b[0]})",
                f"(ite {c[1]} {self.lift(a, to)} {self.lift(b, to)})",
                to,
            )
        # call: a function whose result fits under `cap`
        names = [k for k, (_, res) in UFUNS.items() if res <= cap]
        names += [
            k
            for k, (_, res, _, _) in DFUNS.items()
            if res <= cap and (self.result_injection or k != "e")
        ]
        name = rng.choice(names)
        self.used.add(name)
        if name in UFUNS:
            par, res = UFUNS[name]
            a = self.num(d - 1, scope, par)
            return (f"{name}({a[0]})", f"({name} {a[1]})", res)
        par, res, _, smt_body = DFUNS[name]
        a = self.num(d - 1, scope, par)
        return (f"{name}({a[0]})", smt_body.format(x=a[1]), res)

    def bound_goal(self):
        """A goal about the lower bound of a CLOSED `Nat`/`WNat` expression
        `t` (sums, products, calls, `if`): `t >= lo` and its neighbours. Three
        of the six shapes say no more than the carrier's bound, and hold
        exactly because the carrier is closed under `+` and `*`; the other
        three ask for more than the bound gives."""
        rng = self.rng
        t = self.num(2, [], rng.choice([NAT, WNAT]))
        lo = LOWER[t[2]]
        op, k = rng.choice(
            [(">=", lo), (">", lo - 1), ("!=", lo - 1), (">=", lo + 1), ("=", lo), ("<", lo)]
        )
        lit_lukb = str(k) if k >= 0 else f"(-{-k})"
        lit_smt = str(k) if k >= 0 else f"(- {-k})"
        smt = f"(not (= {t[1]} {lit_smt}))" if op == "!=" else f"({op} {t[1]} {lit_smt})"
        return (f"({t[0]} {op} {lit_lukb})", smt)

    # ---- formulas: (lukb text, smt text) -------------------------------
    def form(self, d, scope, quant=True, nd=2):
        """A formula of connective depth `d` whose atoms compare numeric
        expressions of depth `nd` (an `if` condition passes a smaller `nd`,
        so the mutual recursion with `num` ends)."""
        rng = self.rng
        k = rng.random()
        if d <= 0 or k < 0.45:
            a, b = self.num(nd, scope), self.num(nd, scope)
            op = rng.choice(["<", "<=", ">", ">=", "=", "!="])
            if op in ("=", "!="):
                to = max(a[2], b[2])
                eq = f"(= {self.lift(a, to)} {self.lift(b, to)})"
                smt = eq if op == "=" else f"(not {eq})"
            else:
                to = max(a[2], b[2], INT)
                smt = f"({op} {self.lift(a, to)} {self.lift(b, to)})"
            return (f"({a[0]} {op} {b[0]})", smt)
        if k < 0.55:
            a = self.form(d - 1, scope, quant, nd)
            return (f"(not {a[0]})", f"(not {a[1]})")
        if k < 0.80 or not quant or len(scope) >= 2:
            a, b = self.form(d - 1, scope, quant, nd), self.form(d - 1, scope, quant, nd)
            op, smt = rng.choice([("and", "and"), ("or", "or"), ("==>", "=>"), ("<==>", "=")])
            return (f"({a[0]} {op} {b[0]})", f"({smt} {a[1]} {b[1]})")
        # a quantifier over Nat / WNat / Int
        name = "xy"[len(scope)]
        rank = rng.choice([NAT, NAT, WNAT, INT])
        body = self.form(d - 1, scope + [(name, rank)], quant, nd)
        kw = rng.choice(["forall", "forall", "exists"])
        guard = f"(>= {name} {LOWER[rank]})" if rank in LOWER else None
        if kw == "forall":
            inner = f"(=> {guard} {body[1]})" if guard else body[1]
        else:
            inner = f"(and {guard} {body[1]})" if guard else body[1]
        return (
            f"({kw} {name}: {SORT_NAME[rank]}. {body[0]})",
            f"({kw} (({name} Int)) {inner})",
        )


def case(seed, index, result_injection=True):
    """The `index`-th case of `seed`: (lukb program, smt script)."""
    rng = random.Random(f"{seed}:{index}")
    g = Gen(rng, result_injection)
    axioms = [g.form(1, []) for _ in range(rng.choice([0, 0, 1, 1, 2]))]
    if rng.random() < 0.3:
        goal = g.bound_goal()
    else:
        goal = g.form(2, [])
    lukb, smt = [], ["(set-logic ALL)"]
    for name, rank in CONSTS.items():
        if name not in g.used:
            continue
        lukb.append(f"const {name}: {SORT_NAME[rank]}")
        smt.append(f"(declare-const {name} {'Real' if rank == REAL else 'Int'})")
        if rank in LOWER:
            smt.append(f"(assert (>= {name} {LOWER[rank]}))")
    for name, (par, res) in UFUNS.items():
        if name not in g.used:
            continue
        lukb.append(f"fn {name}(x: {SORT_NAME[par]}): {SORT_NAME[res]}")
        smt.append(f"(declare-fun {name} (Int) Int)")
        if res in LOWER:
            smt.append(f"(assert (forall ((x Int)) (>= ({name} x) {LOWER[res]})))")
    for name, (par, res, body, _) in DFUNS.items():
        if name in g.used:
            lukb.append(f"fn {name}(x: {SORT_NAME[par]}): {SORT_NAME[res]} = {body}")
    for a in axioms:
        lukb.append(f"axiom: {a[0]}")
        smt.append(f"(assert {a[1]})")
    lukb.append(f"goal: {goal[0]}")
    smt.append(f"(assert (not {goal[1]}))")
    smt.append("(check-sat)")
    return "\n".join(lukb) + "\n", "\n".join(smt) + "\n"


# Programs that elaborate only with a DOWNWARD injection (or with `/` below
# Real). Every one must be refused.
MUST_REJECT = [
    ("Int difference where Nat is expected",
     "fn f(x: Nat): Int\nconst n: Nat\nconst m: Nat\ngoal: f(n - m) = f(n - m)\n"),
    ("negated Nat where Nat is expected",
     "fn f(x: Nat): Int\nconst n: Nat\ngoal: f(-n) = f(-n)\n"),
    ("WNat sum where Nat is expected",
     "fn f(x: Nat): Int\nconst w: WNat\ngoal: f(w + w) = f(w + w)\n"),
    ("Nat * WNat (a WNat) where Nat is expected",
     "fn f(x: Nat): Int\nconst n: Nat\nconst w: WNat\ngoal: f(n * w) = f(n * w)\n"),
    ("Nat + literal (an Int) where Nat is expected",
     "fn f(x: Nat): Int\nconst n: Nat\ngoal: f(n + 1) = f(n + 1)\n"),
    ("Int constant where Nat is expected",
     "fn f(x: Nat): Int\nconst i: Int\ngoal: f(i) = f(i)\n"),
    ("Int constant where WNat is expected",
     "fn g(x: WNat): Int\nconst i: Int\ngoal: g(i) = g(i)\n"),
    ("WNat difference where WNat is expected",
     "fn g(x: WNat): Int\nconst w: WNat\nconst v: WNat\ngoal: g(w - v) = g(w - v)\n"),
    ("Real where Int is expected",
     "fn h(x: Int): Int\nconst r: Real\ngoal: h(r) = h(r)\n"),
    ("Int body (Nat + literal) declared Nat",
     "fn s(x: Nat): Nat = x + 1\nconst n: Nat\ngoal: s(n) >= 1\n"),
    ("Int body (Nat difference) declared Nat",
     "fn s(x: Nat): Nat = x - x\nconst n: Nat\ngoal: s(n) >= 1\n"),
    ("WNat body declared Nat",
     "fn s(x: WNat): Nat = x\nconst w: WNat\ngoal: s(w) >= 1\n"),
    ("WNat product body declared Nat",
     "fn s(x: WNat): Nat = x * x\nconst w: WNat\ngoal: s(w) >= 1\n"),
    ("Real body declared Int",
     "fn s(x: Real): Int = x\nconst r: Real\ngoal: s(r) = s(r)\n"),
    ("`/` on two Nats (no Real operand)",
     "const n: Nat\nconst m: Nat\ngoal: n / m >= 0\n"),
    ("hand-written Nat.add on a WNat operand",
     "const n: Nat\nconst w: WNat\ngoal: `Nat.add`(n, w) >= 1\n"),
    ("hand-written Nat.mul on an Int operand",
     "const n: Nat\nconst i: Int\ngoal: `Nat.mul`(n, i) >= 1\n"),
]


def run(cmd, text, timeout, env=None):
    try:
        p = subprocess.run(cmd, input=text, capture_output=True, text=True, timeout=timeout, env=env)
    except subprocess.TimeoutExpired:
        return "timeout", ""
    out = p.stdout.strip().splitlines()
    return (out[-1].strip() if out else ""), p.stderr


def reference(smt, secs):
    """('sat'|'unsat'|None|'SPLIT', z3 word, cvc5 word)."""
    z, _ = run([Z3, "-in", f"-T:{secs}"], smt, secs + 5)
    # No `--tlimit`: this cvc5 build ends a timed-out run with SIGABRT, which
    # systemd-coredump records as a crash (and stores a core).  The outer
    # timeout kills it instead, which leaves no record.
    c, _ = run([CVC5, "--lang=smt2"], smt, secs)
    decided = {x for x in (z, c) if x in ("sat", "unsat")}
    if len(decided) == 2:
        return "SPLIT", z, c
    if z in decided and c in decided:
        return decided.pop(), z, c
    return None, z, c  # at most one decided: not used as a reference


def subject(binary, lukb, secs):
    """('sat'|'unsat'|'unknown'|'REJECT'|'timeout'|'?', detail)."""
    env = dict(os.environ, ADSMT_NO_DELEGATION="1")
    env.pop("ADSMT_DELEGATE", None)
    word, err = run([binary], lukb, secs, env)
    if "cannot elaborate" in err:
        line = next((l for l in err.splitlines() if "cannot elaborate" in l), "")
        return "REJECT", line
    if word in ("sat", "unsat", "unknown", "timeout"):
        return word, ""
    return "?", (word + " | " + err.strip().splitlines()[-1] if err.strip() else word)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--seed", default="20261112")
    ap.add_argument("--count", type=int, default=400)
    ap.add_argument("--adsmtc", default=ADSMTC)
    ap.add_argument("--baseline", help="another adsmtc binary; verdicts are diffed against it")
    ap.add_argument("--ref-only", action="store_true", help="do not run adsmtc")
    ap.add_argument("--no-result-injection", action="store_true",
                    help="leave out `fn e(x: Nat): Int = x * x` (section 13 rule 8)")
    ap.add_argument("--ref-secs", type=int, default=10)
    ap.add_argument("--subject-secs", type=int, default=60)
    ap.add_argument("--show", type=int, help="print one case (lu-kb, then SMT-LIB) and stop")
    a = ap.parse_args()
    inj = not a.no_result_injection

    if a.show is not None:
        lukb, smt = case(a.seed, a.show, inj)
        print(lukb)
        print(smt)
        return 0

    tally = {}
    listed = {"WRONG": [], "LOST": [], "REJECTED": [], "DOWNWARD": [], "REF-SPLIT": [], "DIFF": []}

    def bump(key):
        tally[key] = tally.get(key, 0) + 1

    for k in range(a.count):
        lukb, smt = case(a.seed, k, inj)
        ref, z, c = reference(smt, a.ref_secs)
        bump(f"reference {ref if ref else 'undecided'}")
        if ref == "SPLIT":
            listed["REF-SPLIT"].append((k, f"z3={z} cvc5={c}"))
        if a.ref_only:
            continue
        got, detail = subject(a.adsmtc, lukb, a.subject_secs)
        bump(f"adsmtc {got}")
        base = None
        if a.baseline:
            base, bdetail = subject(a.baseline, lukb, a.subject_secs)
            bump(f"baseline {base}")
            if base != got:
                listed["DIFF"].append((k, f"baseline={base} head={got} reference={ref} {bdetail}"))
        if got == "REJECT":
            listed["REJECTED"].append((k, detail))
        elif got in ("sat", "unsat") and ref in ("sat", "unsat") and got != ref:
            listed["WRONG"].append((k, f"adsmtc={got} z3={z} cvc5={c}"))
        elif got in ("sat", "unsat") and ref is None and {z, c} & {"sat", "unsat"} - {got}:
            # only one reference decided, and it contradicts adsmtc
            listed["WRONG"].append((k, f"adsmtc={got} z3={z} cvc5={c} (one reference)"))
        elif got not in ("sat", "unsat") and ref in ("sat", "unsat"):
            listed["LOST"].append((k, f"adsmtc={got} reference={ref}" + (f" baseline={base}" if base else "")))

    if not a.ref_only:
        for why, src in MUST_REJECT:
            got, detail = subject(a.adsmtc, src, a.subject_secs)
            if got == "REJECT":
                bump("must-reject refused")
            elif got in ("sat", "unsat", "unknown"):
                # a verdict with no elaboration error: the program was accepted
                bump("must-reject ELABORATED")
                listed["DOWNWARD"].append((why, f"adsmtc={got} :: {src!r}"))
            else:
                bump("must-reject inconclusive (crash/timeout)")
                listed["REJECTED"].append((why, f"adsmtc={got} {detail} :: {src!r}"))

    print(f"seed={a.seed} count={a.count} result_injection={inj}")
    for key in sorted(tally):
        print(f"  {key:32} {tally[key]}")
    for name in ("WRONG", "DOWNWARD", "REF-SPLIT", "REJECTED", "LOST", "DIFF"):
        rows = listed[name]
        if (name == "DIFF" and not a.baseline) or (a.ref_only and name != "REF-SPLIT"):
            continue
        print(f"{name}: {len(rows)}")
        for k, detail in rows:
            print(f"  case {k}: {detail}")
    print("reproduce one case with:  --seed", a.seed, "--show <case>")
    return 1 if listed["WRONG"] or listed["DOWNWARD"] else 0


if __name__ == "__main__":
    sys.exit(main())
