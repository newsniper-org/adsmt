#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 윤병익 (BYUNG-IK YEUN) and Y4 contributors
"""Generated-name collision differential (lu-kb + SMT-LIB).

adsmt invents names — lowering binders, Skolem constants, interface atoms,
bit-blast atoms, canonical selectors, monomorphized datatypes, face-internal
tokens — and every one of them used to pick a spelling a user "could not
type". Quoted identifiers (lu-kb backticks, SMT-LIB `|…|`) and permissive
simple symbols made each of those claims false, and a user symbol spelled like
a generated name WAS the generated object: a satisfiable query came back
`unsat`. The fix (adsmt-names) reserves `!…` (never `!!…`) for generated names
and escapes user names that start with `!` or are numeral-shaped.

This script declares user identifiers spelled EXACTLY like every generated-name
pattern — the old spellings, the new ones, `!!`-escaped ones, numeral-shaped
ones — in positions where a collision flips the verdict, and decides each by
z3 and cvc5 (the reference) and by the adsmt tools under test.

Usage:
  generated_name_collision_gen.py gen <outdir>
  generated_name_collision_gen.py run <outdir> [--adsmtc BIN] [--lower-solve BIN]
                                      [--lu-smt BIN] [--limit N] [--jobs J]
                                      [--timeout S] [--json OUT]

`gen` writes `<case>.lukb` (+ its SMT-LIB twin `<case>.lukb.smt2`, the
obligation `H ∧ ¬G`) and `<case>.smt2` (SMT-LIB-only cases, quoted and — where
the spelling is a legal simple symbol — unquoted). `run` decides each case with
the given tools: `.lukb` by adsmtc (its `sat`/`unsat` is the twin's), `.smt2`
by lower_solve (the adsmt-ir-smtlib face → lowering) and lu-smt (the native
parser), each against z3+cvc5 on the same text. A tool answer counts as WRONG
only when z3 and cvc5 agree and the tool says the opposite; `unknown` is a
lost answer, never wrong. Multi-check-sat scripts compare line-wise.
"""
import json, os, random, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

# --- the spellings -----------------------------------------------------------
OLD = [
    "x!0", "x!1", "x!2", "@sk_x_0", "@sk_y_0", "@sk_x!0_0", "@sk_x!0_1", "@sk_x!0_2",
    "@sk_x!1_0", "%if#0%", "%if#1%", "__bva_0", "__bvb_x_0", "@lam:Int", "@app",
    "C!sel0", "succ!sel0", "List#Tree", "cons#List#Tree", "#false", "#not", "#int.lt",
    "#eq.S",
]
NEW = [
    "!x.0", "!x.1", "!x.2", "!sk.x.0", "!sk.!x.0.0", "!sk.!x.0.1", "!sk.!x.0.2", "!sk.!x.0.3",
    "!sk.!x.1.0", "!if.0", "!if.1", "!bva.0", "!bvb.x.0", "!lam:Int", "!app", "!sel0.C",
    "!sel0.succ", "!dt.List#Tree", "!ctor.cons#List#Tree", "!mbqi-fresh!Int",
    "!classlaw.sk.x.0", "!peano_img!x", "!tseitin!x", "!match.0", "!arg.0", "!solve.0",
    "!self", "!false", "!not", "!int.lt", "!eq.S",
]
ESCAPED = ["!!x.0", "!!5", "!!!x.0", "!!", "!!!sk.x.0", "!", "!!!"]
NUMERAL = ["5", "0", "-3", "007", "3.0", "2.5", "-1", "1e3", "0x1F"]
SPELLINGS = OLD + NEW + ESCAPED + NUMERAL

SIMPLE = set("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789~!@$%^&*_-+=<>.?/")


def smt_simple(s):
    """Legal as an unquoted SMT-LIB simple symbol (and not the bare `!`)."""
    return bool(s) and s != "!" and not s[0].isdigit() and all(c in SIMPLE for c in s) and not (
        s[0] == "-" and len(s) > 1 and s[1].isdigit()
    )


def q(s):
    return f"|{s}|"


def bq(s):
    return f"`{s}`"


# --- lu-kb cases (each with its SMT-LIB twin: H ∧ ¬G) ---------------------------
def lukb_cases(S):
    """(tag, lukb_source, smt2_twin). Every expected verdict is `sat`: each
    program has a countermodel unless the name collides. The twin spells the
    user symbol with a NEUTRAL name (`u0`): its meaning does not depend on the
    spelling, and SMT-LIB reserves `@`-leading symbols, which z3/cvc5 refuse."""
    u, s = bq(S), "u0"
    out = []
    # (a) the lowering's first binder, at a free Int / Nat constant
    out.append(("binder_int", f"const {u}: Int\ngoal: forall y: Int. y >= {u}\n",
                f"(declare-const {s} Int)\n(assert (not (forall ((y Int)) (>= y {s}))))\n"))
    out.append(("binder_nat", f"const {u}: Nat\ngoal: forall y: Int. y >= {u}\n",
                f"(declare-const {s} Int)\n(assert (>= {s} 1))\n(assert (not (forall ((y Int)) (>= y {s}))))\n"))
    # (b) the engine Skolem of the negated goal / of an existential hypothesis
    out.append(("skolem_goal", f"const {u}: Int\ngoal: forall x: Int. x <= {u}\n",
                f"(declare-const {s} Int)\n(assert (not (forall ((x Int)) (<= x {s}))))\n"))
    out.append(("skolem_hyp", f"const {u}: Int\nassume: exists x: Int. x > {u}\ngoal: false\n",
                f"(declare-const {s} Int)\n(assert (exists ((x Int)) (> x {s})))\n(assert (not false))\n"))
    # numeral twin
    out.append(("numeral", f"const {u}: Int\ngoal: {u} = 5\n",
                f"(declare-const {s} Int)\n(assert (not (= {s} 5)))\n"))
    out.append(("numeral0", f"const {u}: Int\ngoal: {u} = 0\n",
                f"(declare-const {s} Int)\n(assert (not (= {s} 0)))\n"))
    # an uninterpreted function (a selector / interface-atom / tester look-alike)
    out.append(("uf", f"fn {u}(x: Int): Int\ngoal: {u}(1) = 1\n",
                f"(declare-fun {s} (Int) Int)\n(assert (not (= ({s} 1) 1)))\n"))
    out.append(("uf_sel", f"data D = C(fld: Int)\nfn {u}(d: D): Int\ngoal: {u}(C(5)) = 5\n",
                f"(declare-datatype D ((C (fld Int))))\n(declare-fun {s} (D) Int)\n(assert (not (= ({s} (C 5)) 5)))\n"))
    # a sort
    out.append(("sort", f"sort {u}\nconst a: {u}\nconst b: {u}\ngoal: a = b\n",
                f"(declare-sort {s} 0)\n(declare-const a {s})\n(declare-const b {s})\n(assert (not (= a b)))\n"))
    # a constructor
    out.append(("ctor", f"data D = {u} | other\nconst d: D\ngoal: d = other\n",
                f"(declare-datatype D (({s}) (other)))\n(declare-const d D)\n(assert (not (= d other)))\n"))
    return out


# --- SMT-LIB-only cases ---------------------------------------------------------
def smt_cases(S):
    """(tag, script, reference script). The reference is the same script with
    the user symbol renamed to a neutral `u0` (same meaning, always legal)."""
    forms = [("q", q(S))] + ([("u", S)] if smt_simple(S) else [])
    out = []
    for tag, s in forms:
        out += [(t, src, src_ref) for (t, src), (_, src_ref) in zip(templates(tag, s), templates(tag, "u0"))]
    return out


def templates(tag, s):
    out = []
    if True:
        out += [
            (f"{tag}_binder", f"(declare-const {s} Int)\n(assert (not (forall ((y Int)) (>= y {s}))))\n(check-sat)\n"),
            (f"{tag}_skolem", f"(declare-const {s} Int)\n(assert (exists ((x Int)) (> x {s})))\n(check-sat)\n"),
            (f"{tag}_numeral", f"(declare-const {s} Int)\n(assert (not (= {s} 5)))\n(check-sat)\n"),
            (f"{tag}_uf", f"(declare-fun {s} (Int) Int)\n(assert (not (= ({s} 1) 1)))\n(check-sat)\n"),
            (f"{tag}_sel", "(declare-datatype D ((C (fld Int))))\n"
                           f"(declare-fun {s} (D) Int)\n(assert (not (= ({s} (C 5)) 5)))\n(check-sat)\n"),
            (f"{tag}_ite", "(declare-fun f (Int) Int)\n"
                           f"(declare-const {s} Int)\n(assert (= {s} 3))\n(assert (> (f {s}) (f 3)))\n(check-sat)\n"),
            (f"{tag}_scope", f"(declare-const {s} Int)\n(push 1)\n(assert (= {s} 1))\n(check-sat)\n"
                             f"(pop 1)\n(assert (= {s} 2))\n(check-sat)\n"),
        ]
    return out


def gen(outdir):
    os.makedirs(outdir, exist_ok=True)
    n = 0
    for i, S in enumerate(SPELLINGS):
        for tag, src, twin in lukb_cases(S):
            base = os.path.join(outdir, f"L{i:03d}_{tag}")
            open(base + ".lukb", "w").write(f"# spelling: {S!r}\n" + src)
            open(base + ".lukb.smt2", "w").write("(set-logic ALL)\n" + twin + "(check-sat)\n")
            n += 1
        for tag, src, ref in smt_cases(S):
            base = os.path.join(outdir, f"S{i:03d}_{tag}")
            open(base + ".smt2", "w").write(f"; spelling: {S!r}\n(set-logic ALL)\n" + src)
            open(base + ".ref", "w").write("(set-logic ALL)\n" + ref)
            n += 1
    # a randomized mixture: several colliding names in one script
    r = random.Random(0)
    for k in range(60):
        names = r.sample(SPELLINGS, 3)

        def mix(ns):
            decls = "".join(f"(declare-const {x} Int)\n" for x in ns)
            body = f"(assert (exists ((x Int)) (and (> x {ns[0]}) (< x {ns[1]}))))\n" \
                   f"(assert (< (+ {ns[0]} 1) {ns[1]}))\n(assert (not (= {ns[2]} 5)))\n"
            return "(set-logic ALL)\n" + decls + body + "(check-sat)\n"
        base = os.path.join(outdir, f"M{k:03d}_mix")
        open(base + ".smt2", "w").write(mix([q(x) for x in names]))
        open(base + ".ref", "w").write(mix(["u0", "u1", "u2"]))
        n += 1
    print(f"wrote {n} cases to {outdir}")


# --- running ---------------------------------------------------------------------
VERDICTS = ("sat", "unsat", "unknown")


def run_tool(cmd, path=None, stdin=None, t=20):
    try:
        p = subprocess.run(["timeout", str(t)] + cmd + ([path] if path else []), input=stdin,
                           capture_output=True, text=True)
    except Exception:
        return ["error"]
    lines = [l.split()[0] for l in (p.stdout or "").splitlines() if l.split()]
    lines = [l for l in lines if l in VERDICTS]
    return lines or (["timeout"] if p.returncode == 124 else ["error"])


def ref_of(src, t):
    z = run_tool(["z3", "-in"], stdin=src, t=t)
    c = run_tool(["cvc5", "--lang=smt2", "--incremental", "-"], stdin=src, t=t)
    return [a if a == b and a in ("sat", "unsat") else None for a, b in zip(z, c)] if len(z) == len(c) else [None] * len(z)


def classify(got, ref):
    rows = []
    for i, rv in enumerate(ref):
        g = got[i] if i < len(got) else "missing"
        if rv and g in ("sat", "unsat"):
            rows.append("agree" if g == rv else "WRONG")
        elif rv:
            rows.append("lost")
        else:
            rows.append("ref_undecided")
    return rows


def main():
    if len(sys.argv) < 3 or sys.argv[1] not in ("gen", "run"):
        print(__doc__)
        sys.exit(2)
    if sys.argv[1] == "gen":
        return gen(sys.argv[2])
    d = sys.argv[2]
    opts = dict(zip(sys.argv[3::2], sys.argv[4::2]))
    t = int(opts.get("--timeout", "20"))
    tools = {k: opts[k] for k in ("--adsmtc", "--lower-solve", "--lu-smt") if k in opts}
    files = sorted(f for f in os.listdir(d) if f.endswith(".lukb") or (f.endswith(".smt2") and not f.endswith(".lukb.smt2")))
    if "--limit" in opts:
        r = random.Random(1)
        files = sorted(r.sample(files, min(int(opts["--limit"]), len(files))))

    def one(f):
        path = os.path.join(d, f)
        res = {"case": f}
        if f.endswith(".lukb"):
            ref = ref_of(open(path + ".smt2").read(), t)
            if "--adsmtc" in tools:
                got = run_tool([tools["--adsmtc"]], path, t=t)
                res["adsmtc"] = (got, classify(got, ref))
        else:
            src = open(path).read()
            ref = ref_of(open(path[: -len(".smt2")] + ".ref").read(), t)
            if "--lower-solve" in tools:
                got = run_tool([tools["--lower-solve"]], stdin=src, t=t)
                res["lower_solve"] = (got, classify(got, ref))
            if "--lu-smt" in tools:
                got = run_tool([tools["--lu-smt"]], stdin=src, t=t)
                res["lu_smt"] = (got, classify(got, ref))
        res["ref"] = ref
        return res

    with ThreadPoolExecutor(int(opts.get("--jobs", "8"))) as ex:
        rows = list(ex.map(one, files))
    tally = {}
    for r in rows:
        for tool in ("adsmtc", "lower_solve", "lu_smt"):
            if tool in r:
                for k in r[tool][1]:
                    tally.setdefault(tool, {}).setdefault(k, 0)
                    tally[tool][k] += 1
    print(json.dumps({"cases": len(rows), "tally": tally}, indent=1, sort_keys=True))
    for r in rows:
        for tool in ("adsmtc", "lower_solve", "lu_smt"):
            if tool in r and "WRONG" in r[tool][1]:
                print("WRONG", tool, r["case"], r[tool][0], "ref", r["ref"])
    if "--json" in opts:
        json.dump(rows, open(opts["--json"], "w"), indent=1)


if __name__ == "__main__":
    main()
