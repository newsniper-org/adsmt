#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 윤병익 (BYUNG-IK YEUN) and Y4 contributors
"""Randomized differential: quantifiers over small enums and linear Int under
uninterpreted functions, adsmtc (native engine only) vs z3.

Each case is ONE lu-kb goal `F`, emitted twice from the same AST:

  <id>.lukb   `data D = ...` / `fn ...` / `const ...` / `goal: F`
  <id>.smt2   the same declarations, `(assert (not F))`, `(check-sat)`

so `sat` means "F is invalid" and `unsat` means "F is valid" for both.
A case where adsmtc and z3 give opposite DEFINITE answers is WRONG.

Buckets (the mechanism each one exercises):

  fin      quantifiers over the enum only (no Int)
  mixed    quantifiers over the enum and Int, with h: D -> Int, g: Int -> Int
  intuf    Int quantifiers, linear terms under uninterpreted g/q, with
           arithmetically-equal-but-syntactically-different arguments
  ground   no quantifiers, enum constants only

Usage:
  finite_quant_gen.py gen OUTDIR N SEED
  finite_quant_gen.py run OUTDIR BIN [BIN ...]   (z3 is the reference)

`run` prints, per binary (with its md5), the WRONG count per bucket and the
answer distribution, plus the per-case table as OUTDIR/results.tsv. adsmtc is
run with ADSMT_NO_DELEGATION=1 so only the native engine answers.
"""
import hashlib
import os
import random
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

BUCKETS = ["fin", "mixed", "intuf", "ground"]


class Gen:
    def __init__(self, seed, bucket):
        self.r = random.Random(seed)
        self.bucket = bucket
        self.nctors = self.r.choice([1, 2, 2, 3, 3, 3])
        self.ctors = ["A", "B", "C"][: self.nctors]
        self.fresh = 0
        self.use_d = bucket != "intuf"
        self.use_int = bucket in ("mixed", "intuf")
        self.quant_sorts = {"fin": ["D"], "mixed": ["D", "Int"], "intuf": ["Int"], "ground": []}[bucket]

    def var(self):
        self.fresh += 1
        return f"v{self.fresh}"

    # ---- terms -------------------------------------------------------
    def term_d(self, env, d):
        r = self.r
        vs = [v for v, s in env if s == "D"]
        k = r.random()
        if d > 2 or k < 0.35:
            pool = vs + ["c"] + [("ctor", c) for c in self.ctors]
            pick = r.choice(pool)
            return pick if isinstance(pick, tuple) else ("var", pick)
        if k < 0.55:
            return ("ctor", r.choice(self.ctors))
        if vs and k < 0.75:
            return ("var", r.choice(vs))
        return ("app", "f", [self.term_d(env, d + 1)])

    def lin(self, env, d):
        """A linear Int term."""
        r = self.r
        vs = [v for v, s in env if s == "Int"]
        leaves = [("var", v) for v in vs] + [("var", "n"), ("var", "m")]
        k = r.random()
        if d > 2 or k < 0.3:
            if r.random() < 0.3:
                return ("int", r.randint(-3, 3))
            return r.choice(leaves)
        if k < 0.5:
            return ("add", self.lin(env, d + 1), self.lin(env, d + 1))
        if k < 0.65:
            return ("sub", self.lin(env, d + 1), self.lin(env, d + 1))
        if k < 0.75:
            return ("mul", r.randint(-2, 3), self.lin(env, d + 1))
        if k < 0.88 or not self.use_d:
            return ("app", "g", [self.lin(env, d + 1)])
        return ("app", "h", [self.term_d(env, d + 1)])

    def rearrange(self, t):
        """An arithmetically equal, syntactically different Int term."""
        r = self.r
        k = r.random()
        if k < 0.25:
            return ("add", t, ("int", 0))
        if k < 0.45:
            return ("add", ("int", 0), t)
        if k < 0.6:
            return ("mul", 1, t)
        if k < 0.8:
            j = r.randint(1, 3)
            return ("sub", ("add", t, ("int", j)), ("int", j))
        u = r.choice([("var", "n"), ("var", "m")])
        return ("add", ("sub", t, u), u)

    # ---- formulas ----------------------------------------------------
    def atom(self, env):
        r = self.r
        opts = []
        if self.use_d:
            opts += ["eqd", "ned", "p"]
        if self.use_int:
            opts += ["eqi", "lei", "q", "cong", "cong"]
        k = r.choice(opts)
        if k == "eqd":
            return ("eq", self.term_d(env, 0), self.term_d(env, 0))
        if k == "ned":
            return ("not", ("eq", self.term_d(env, 0), self.term_d(env, 0)))
        if k == "p":
            return ("app", "p", [self.term_d(env, 0)])
        if k == "eqi":
            return ("eq", self.lin(env, 0), self.lin(env, 0))
        if k == "lei":
            return ("le", self.lin(env, 0), self.lin(env, 0))
        if k == "q":
            return ("app", "q", [self.lin(env, 0)])
        # congruence over a rearranged argument — the P3 shape
        a = self.lin(env, 1)
        b = self.rearrange(a) if r.random() < 0.7 else self.lin(env, 1)
        return ("eq", ("app", "g", [a]), ("app", "g", [b]))

    def formula(self, env, d):
        r = self.r
        k = r.random()
        if self.quant_sorts and d < 3 and k < 0.35:
            s = r.choice(self.quant_sorts)
            v = self.var()
            q = "forall" if r.random() < 0.5 else "exists"
            return (q, v, s, self.formula(env + [(v, s)], d + 1))
        if d > 3 or k < 0.55:
            return self.atom(env)
        op = r.choice(["and", "or", "imp", "not"])
        if op == "not":
            return ("not", self.formula(env, d + 1))
        return (op, self.formula(env, d + 1), self.formula(env, d + 1))

    def goal(self):
        r = self.r
        k = r.random()
        if self.quant_sorts and k < 0.3:
            # instance templates — valid by construction, the loop must find it
            s = r.choice(self.quant_sorts)
            v = self.var()
            body = self.formula([(v, s)], 1)
            t = self.term_d([], 0) if s == "D" else self.lin([], 0)
            inst = subst(body, v, t)
            if r.random() < 0.5:
                return ("imp", ("forall", v, s, body), inst)
            return ("imp", inst, ("exists", v, s, body))
        return self.formula([], 0)


def subst(t, v, s):
    tag = t[0]
    if tag == "var":
        return s if t[1] == v else t
    if tag in ("forall", "exists"):
        return t if t[1] == v else (tag, t[1], t[2], subst(t[3], v, s))
    if tag == "app":
        return ("app", t[1], [subst(a, v, s) for a in t[2]])
    if tag == "mul":
        return ("mul", t[1], subst(t[2], v, s))
    if tag in ("int", "ctor"):
        return t
    return (tag,) + tuple(subst(a, v, s) for a in t[1:])


# ---- rendering ------------------------------------------------------------
def lukb(t):
    tag = t[0]
    if tag == "var":
        return t[1]
    if tag == "ctor":
        return t[1]
    if tag == "int":
        return str(t[1]) if t[1] >= 0 else f"(0 - {-t[1]})"
    if tag == "app":
        return f"{t[1]}(" + ", ".join(lukb(a) for a in t[2]) + ")"
    if tag == "add":
        return f"({lukb(t[1])} + {lukb(t[2])})"
    if tag == "sub":
        return f"({lukb(t[1])} - {lukb(t[2])})"
    if tag == "mul":
        k = str(t[1]) if t[1] >= 0 else f"(0 - {-t[1]})"
        return f"({k} * {lukb(t[2])})"
    if tag == "eq":
        return f"({lukb(t[1])} = {lukb(t[2])})"
    if tag == "le":
        return f"({lukb(t[1])} <= {lukb(t[2])})"
    if tag == "not":
        return f"(not {lukb(t[1])})"
    if tag in ("and", "or"):
        return f"({lukb(t[1])} {tag} {lukb(t[2])})"
    if tag == "imp":
        return f"({lukb(t[1])} ==> {lukb(t[2])})"
    if tag in ("forall", "exists"):
        return f"({tag} {t[1]}: {t[2]}. {lukb(t[3])})"
    raise ValueError(tag)


def smt(t):
    tag = t[0]
    if tag == "var":
        return t[1]
    if tag == "ctor":
        return t[1]
    if tag == "int":
        return str(t[1]) if t[1] >= 0 else f"(- {-t[1]})"
    if tag == "app":
        return f"({t[1]} " + " ".join(smt(a) for a in t[2]) + ")"
    if tag == "add":
        return f"(+ {smt(t[1])} {smt(t[2])})"
    if tag == "sub":
        return f"(- {smt(t[1])} {smt(t[2])})"
    if tag == "mul":
        k = str(t[1]) if t[1] >= 0 else f"(- {-t[1]})"
        return f"(* {k} {smt(t[2])})"
    if tag == "eq":
        return f"(= {smt(t[1])} {smt(t[2])})"
    if tag == "le":
        return f"(<= {smt(t[1])} {smt(t[2])})"
    if tag == "not":
        return f"(not {smt(t[1])})"
    if tag in ("and", "or"):
        return f"({tag} {smt(t[1])} {smt(t[2])})"
    if tag == "imp":
        return f"(=> {smt(t[1])} {smt(t[2])})"
    if tag in ("forall", "exists"):
        return f"({tag} (({t[1]} {t[2]})) {smt(t[3])})"
    raise ValueError(tag)


def case(seed, bucket):
    g = Gen(seed, bucket)
    goal = g.goal()
    lk, sm = [], ["(set-logic ALL)"]
    if g.use_d:
        lk.append("data D = " + " | ".join(g.ctors))
        sm.append("(declare-datatypes ((D 0)) ((" + " ".join(f"({c})" for c in g.ctors) + ")))")
        for name, dom, cod in [("p", "D", "Bool"), ("f", "D", "D")]:
            lk.append(f"fn {name}(x: {dom}): {cod}")
            sm.append(f"(declare-fun {name} ({dom}) {cod})")
        lk.append("const c: D")
        sm.append("(declare-const c D)")
    if g.use_int:
        decls = [("g", "Int", "Int"), ("q", "Int", "Bool")]
        if g.use_d:
            decls.append(("h", "D", "Int"))
        for name, dom, cod in decls:
            lk.append(f"fn {name}(x: {dom}): {cod}")
            sm.append(f"(declare-fun {name} ({dom}) {cod})")
        for c in ("n", "m"):
            lk.append(f"const {c}: Int")
            sm.append(f"(declare-const {c} Int)")
    lk.append("goal: " + lukb(goal))
    sm.append(f"(assert (not {smt(goal)}))")
    sm.append("(check-sat)")
    return "\n".join(lk) + "\n", "\n".join(sm) + "\n"


def cmd_gen(outdir, n, seed):
    os.makedirs(outdir, exist_ok=True)
    for i in range(n):
        bucket = BUCKETS[i % len(BUCKETS)]
        lk, sm = case(seed * 100003 + i, bucket)
        stem = os.path.join(outdir, f"{bucket}-{i:04d}")
        with open(stem + ".lukb", "w") as fh:
            fh.write(lk)
        with open(stem + ".smt2", "w") as fh:
            fh.write(sm)


def answer(text):
    for line in reversed(text.strip().splitlines()):
        w = line.strip().split()
        if w and w[-1] in ("sat", "unsat", "unknown", "timeout"):
            return w[-1]
    return "error"


def run_one(argv, env=None, timeout=5):
    try:
        p = subprocess.run(argv, capture_output=True, text=True, timeout=timeout, env=env)
        return answer(p.stdout)
    except subprocess.TimeoutExpired:
        return "timeout"


def cmd_run(outdir, bins):
    stems = sorted(f[:-5] for f in os.listdir(outdir) if f.endswith(".lukb"))
    env = dict(os.environ, ADSMT_NO_DELEGATION="1")
    env.pop("ADSMT_DELEGATE", None)
    md5 = {b: hashlib.md5(open(b, "rb").read()).hexdigest() for b in bins}

    def work(stem):
        p = os.path.join(outdir, stem)
        z = run_one(["z3", "-T:5", p + ".smt2"], timeout=7)
        return stem, z, [run_one([b, p + ".lukb"], env=env) for b in bins]

    with ThreadPoolExecutor(max_workers=os.cpu_count() or 4) as ex:
        rows = list(ex.map(work, stems))
    with open(os.path.join(outdir, "results.tsv"), "w") as fh:
        fh.write("case\tz3\t" + "\t".join(os.path.basename(b) for b in bins) + "\n")
        for stem, z, ans in rows:
            fh.write(f"{stem}\t{z}\t" + "\t".join(ans) + "\n")
    print(f"cases: {len(rows)}")
    zc = {}
    for _, z, _ in rows:
        zc[z] = zc.get(z, 0) + 1
    print(f"z3 answers: {dict(sorted(zc.items()))}")
    definite = ("sat", "unsat")
    for bi, b in enumerate(bins):
        print(f"\n== {b}\n   md5 {md5[b]}")
        for bucket in BUCKETS + ["ALL"]:
            sel = [r for r in rows if bucket == "ALL" or r[0].startswith(bucket + "-")]
            wrong = [r[0] for r in sel if r[1] in definite and r[2][bi] in definite and r[1] != r[2][bi]]
            agree = sum(1 for r in sel if r[1] in definite and r[2][bi] == r[1])
            dist = {}
            for r in sel:
                dist[r[2][bi]] = dist.get(r[2][bi], 0) + 1
            print(f"   {bucket:6s} n={len(sel):4d} WRONG={len(wrong):3d} agree={agree:4d} {dict(sorted(dist.items()))}")
            if bucket == "ALL" and wrong:
                print("   WRONG cases: " + " ".join(wrong[:40]))
    if len(bins) == 2:
        gained = lost = 0
        changes = {}
        for stem, z, (a, b) in rows:
            if a != b:
                changes[(a, b)] = changes.get((a, b), 0) + 1
                if z in definite and b == z and a != z:
                    gained += 1
                if z in definite and a == z and b != z:
                    lost += 1
        print(f"\nverdict changes {os.path.basename(bins[0])} -> {os.path.basename(bins[1])}: "
              f"{dict(sorted(changes.items()))}")
        print(f"agreement with z3: gained {gained}, lost {lost}")
        # Definite flips between the two binaries, whatever z3 said (a z3
        # timeout/unknown row must not hide a regression).
        flips = [stem for stem, _, (a, b) in rows if {a, b} == {"sat", "unsat"}]
        print(f"definite flips (sat<->unsat) {len(flips)}: " + " ".join(flips[:40]))
        regress = [stem for stem, z, (a, b) in rows if z in definite and a == z and b in definite and b != z]
        print(f"base-correct -> new-WRONG: {len(regress)} " + " ".join(regress))


if __name__ == "__main__":
    if len(sys.argv) >= 5 and sys.argv[1] == "gen":
        cmd_gen(sys.argv[2], int(sys.argv[3]), int(sys.argv[4]))
    elif len(sys.argv) >= 4 and sys.argv[1] == "run":
        cmd_run(sys.argv[2], sys.argv[3:])
    else:
        sys.exit(__doc__)
