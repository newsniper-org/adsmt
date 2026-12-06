# Nat / WNat refinement-collapse: `Nat = {x:Int | x ≥ 1}`, `WNat = {x:Int | x ≥ 0}`

Status: 3a–3c **LANDED** (`f38d1b3`, see §7); 3d, the provenance-based
recognition of §4 and the definitional `nat2real`/`wnat2real` of 3b are
implemented in the working tree and **not committed** (2026-11-12). Realises task #338 (wire lukb type-relation positivity
into the solving path) as the integer-carrier case of the `*Like` family's
`Reduces` spine (see `docs/design` siblings and the `numberlike-family-design`
memory).

## 1. Motivation

The lukb type relation `Nat ⊂ WNat ⊂ Int ⊂ Real` (with **`0 ∉ Nat`**) is
currently TYPECHECK-ONLY: `adsmt-ir-lower` maps the `Nat`/`WNat` sorts to opaque
`CType::const_("Nat"/"WNat")` (uninterpreted), and the injections
`nat2int`/`wnat2int`/`nat2wnat` to EUF functions. So a `Nat` variable reaches the
engine as an opaque EUF element whose defining positivity (`≥ 1`) **never exists
as a constraint**, and `nat2int(x)` is a function application — not a bare `Var`
— so `LinArith` cannot reason about it arithmetically. Two visible consequences:

- the broad Nat/WNat-positivity proof class (Fermat-style `x : Nat ⟹ x ≥ 1`) is
  undecidable on this path;
- order laws over the refinement carriers (`EngineLawProver`) stay
  native-`Unknown` because their `le` routes through `nat2int(x)`.

**The fix (user proposal):** treat `Nat` and `WNat` not as separate domains but
as `Int` carved out by a predicate — the standard refinement-type view
(Liquid Haskell / F\*). `Nat = {x : Int | x ≥ 1}`, `WNat = {x : Int | x ≥ 0}`.
Then a `Nat` variable IS an `Int` variable plus a bound, the injections are the
identity inclusion, and `LinArith` reasons about it directly.

## 2. Scope: types stay distinct, the SOLVER sort collapses

`Nat`/`WNat` remain **distinct types** for type inference and refinement
checking (you still may not pass an `Int` where a `Nat` is required without
discharging `≥ 1`). The collapse happens **only at the lowering boundary** into
the engine — i.e. it is part of `adsmt-ir-lower`, the same place the type
relation is currently dropped. Nothing above the engine boundary changes.

This is exactly the `*Like` family's `Reduces` spine instantiated for the
integer carriers, with **`encode = identity`** (the inclusion `ℕ ↪ ℤ` is not an
abstract function but the literal subset map):

```
Reduces(Nat,  base = LIA, rep = Scalar(Int), encode = id, decode = id, domain = (≥ 1))
Reduces(WNat, base = LIA, rep = Scalar(Int), encode = id, decode = id, domain = (≥ 0))
```

## 3. The encoding `⟦·⟧`

Three coupled rewrites, applied during lowering:

### 3a. Sort collapse
`lower_sort(Nat) = Int`, `lower_sort(WNat) = Int` (was an opaque sort const).

### 3b. Injections → identity
- `nat2int`, `wnat2int`, `nat2wnat` → **erase** (lower `inj(t)` to `lower(t)`):
  under the collapse both source and target are the `Int` sort.
- `nat2real`, `wnat2real` need no rule: they are kernel **definitions**
  (`nat2real := λx:Nat. int2real (nat2int x)`, `wnat2real` through `wnat2int`;
  `theory::install_arith`), which `whnf` unfolds before the lowering sees them.
  What reaches the lowering is `int2real` over an erased injection. (Working
  tree; in the committed tree they are postulates read by a `try_arith` row.)
- `int2real` → `to_real` (a real coercion, NOT identity).

### 3c. Positivity as a quantifier guard (the soundness crux)
For the carrier predicate `dom_S(x)` (`dom_Nat(x) ≡ x ≥ 1`, `dom_WNat(x) ≡ x ≥ 0`):

```
⟦∀(x : S). P⟧  =  ∀(x : Int). dom_S(x) ⟹ ⟦P⟧
⟦∃(x : S). P⟧  =  ∃(x : Int). dom_S(x) ∧ ⟦P⟧
```

A **free** `S`-typed variable `c` (e.g. a Skolem or a top-level declared
constant) contributes `dom_S(c)` as a top-level **hypothesis** (conjoined into
the asserted formula / asserted as its own fact).

The `⟹` (for `∀`) vs `∧` (for `∃`) polarity is standard quantifier
relativization and is the single most soundness-critical detail.

### 3d. The carriers' closed operators (2026-11-12, implemented, not committed)
**Status.** Implemented in the working tree on top of `8cc91a20`, not
committed: it builds, the scoped suites pass, and the §6 differential has run
against it with no wrong verdict. The committed lowering has no
`S.add`/`S.mul` rows. See `LUKB_SUCCESSOR_SURFACE.md` §13.

`Nat` and `WNat` are closed under addition and multiplication, and the kernel
prelude gives each its own operators `S.add`, `S.mul : S → S → S`
(`Nat.add`/`Nat.mul`/`WNat.add`/`WNat.mul`). Under the collapse their operands
are already `Int`-sorted, so

```
⟦S.add a b⟧ = ⟦a⟧ + ⟦b⟧        ⟦S.mul a b⟧ = ⟦a⟧ · ⟦b⟧
```

with the same `+`/`*` that `Int.add`/`Int.mul` lower to:
`⟦Nat.add x y⟧` and `⟦Int.add (nat2int x) (nat2int y)⟧` are one term.

The result is a term of sort `S`. Closure makes `dom_S` of it true:
`dom_S(a) ∧ dom_S(b) ⟹ dom_S(a ∘ b)` for `∘ ∈ {+, ·}` and both carriers. A
closed `S.mul a b` or `S.add a b` contributes `dom_S(⟦a ∘ b⟧)` as a top-level
hypothesis. For `·` the bound is a nonlinear consequence of the operands'
bounds the solver would otherwise have to find. For `+` it is linear, but the
native engine does not derive it through nested sums, so it is asserted too
(owner decision 2026-12-03, provisional; it reverses the 2026-11-12 decision
to assert nothing for a sum). `LUKB_SUCCESSOR_SURFACE.md` §13 gives the
measured numbers for both choices and for a conditional form.

Under a binder a product that mentions a bound variable is not hoisted (it is
not closed) and needs nothing: the binder guards of 3c are in scope and entail
its bound. An opaque `S`-valued application (function result, selector,
`match` field) that mentions a bound variable is different: nothing else
states its bound. It is stated once per SYMBOL as a range axiom
(`Lowered::range_axioms`, kept apart from the hoisted `extra_hyps`):
`∀d. sel(d) ≥ lo` for a selector, `∀x̄. (⋀ dom_Sᵢ(xᵢ)) ⇒ f(x̄) ≥ lo` for a
function, the guards being the refinement-sorted parameters' own. That is
the kernel's typing of the head, restated, so it is true; consumers assert it
with the hypotheses. Only when no axiom can be built (no declared
first-order head, a function-sorted parameter, a sort that does not lower)
is the goal flagged (`Lowered::bound_skipped`) and its `sat` reported as
`unknown`; `unsat` stands. A term under a binder that mentions none of the
binder's variables is closed and is hoisted like one at top level.

**Trust.** The product's hypothesis is true, but the lowering *asserts* it; nothing
derives it. It reaches the solver, and the certificate, as one more assumption,
not marked apart from a hypothesis the program wrote. A goal that is the bound
itself (`n * m ≥ 1` for two `Nat` constants) is discharged by that assumption
alone, so a successful recheck of its certificate says the refutation follows
from the assumptions and says nothing about closure. This is the trust class
the positivity of constants and of closed applications (3c) is already in. It
is an instance of the definition-versus-axiom question: a refinement is a
hidden axiom unless the certificate names it as lowering-asserted. It is now
named: `Certificate::conventions` lists the `Assume` steps whose proposition
the lowering added (and the instances of a range axiom), the re-check tallies
them as `TrustSource::Convention`, the trust header prints them apart from
user assumptions, and the emitters label them. An absent field is the old
behaviour (nothing marked).

The dedup of hoisted bounds is keyed on the pair (lowered term, bound). The
collapse erases the carrier, so `WNat.mul (nat2wnat a) (nat2wnat b)` and
`Nat.mul a b` are one lowered term `a · b` with two bounds, `≥ 0` and `≥ 1`,
and both are stated.

There is no `S.sub` and no `S.neg`: neither carrier is closed under them, and
the face takes a difference at `Int`.

## 4. Soundness

### Invariant A⟺B — collapse and positivity are atomic
Sort-collapse (3a/3b) **without** the positivity guard (3c) is **unsound**: a
formula that is unsat only because of Nat-positivity (e.g. `∃(x:Nat). x = 0`,
unsat since `0 ∉ Nat`) would become satisfiable over the unconstrained `Int`
domain — a **false-sat**. The lowering MUST therefore emit 3c for every
`Nat`/`WNat` binder and free variable it erases under 3a/3b. (Forgetting a true
fact is the dangerous direction — the dual of `feedback_soundness_opaque_fallback`.)

### The relativization lemma (what pre-verification proves)
Let `M` be an `Int`-interpretation, and let `⊨ᵣ` interpret an `S`-quantifier as
ranging over `{x : Int | dom_S(x)}` (the **refined** semantics — the intended
meaning of `Nat`/`WNat`). Then for every formula `φ`:

```
   M ⊨ᵣ φ   ⟺   M ⊨ ⟦φ⟧
```

i.e. the encoding is **satisfiability-preserving in both directions** (sound AND
complete, not merely soundness-monotone). Consequences:

- `φ` is satisfiable under the refined semantics ⟺ `⟦φ⟧` is satisfiable over `Int`
  — so `lu` and `z3` (fed the explicit `Int + dom` encoding) must agree.
- No false-sat (`⟸` direction: a refined-unsat `φ` lowers to an `Int`-unsat `⟦φ⟧`).
- No false-unsat (`⟹` direction: a refined-sat `φ` lowers to an `Int`-sat `⟦φ⟧`).

Proof shape: structural induction on `φ`. The quantifier cases are the standard
relativization steps; the `⟹`/`∧` choice is forced by the `∀`/`∃` duality
(swapping them breaks the `∃` case: `∃x. dom ⟹ P` is satisfied by any
out-of-domain witness, losing the constraint). **This lemma is the
pre-verification target** (`~/nat-wnat-refinement-verification`, a cargo-verus
project, per the project's pre-verify-the-soundness-core convention).

### EUF-congruence caveat
Collapsing `nat2int` from an opaque EUF function to the identity changes
congruence behaviour (previously `nat2int(a) = nat2int(b)` only via `a = b`
through congruence; now they are literally equal as `Int` terms). This is the
*correct* semantics (the injection IS the inclusion, not an arbitrary function),
but it is **not trivially monotone**, so it requires the z3-differential before
any new `unsat` is trusted (per `lukb-type-relation-utilization`).

### Recognition by provenance (was: the recognition-by-name caveat)
Until 2026-11-12 the lowering told the prelude's symbols from a user's by
spelling (name, `open` modality and, for 3d, the exact prelude type). Only
`theory::install_arith` (the lu-kb face) reserves `Nat`, `WNat`, the
injections and the closed operators; the SMT-LIB face (`install_int_real`)
leaves them free, and a script could declare each at the prelude's own type
and have it read as the prelude's:

```
(declare-sort Nat 0) (declare-const a Nat)
(assert (forall ((x Nat)) (= x a)))                      ; sat: a one-element sort
(declare-fun nat2int (Int) Int)
(assert (not (= (nat2int 5) 5)))                         ; sat: nat2int is free
(declare-sort Nat 0) (declare-fun Nat.add (Nat Nat) Nat)
(declare-const a Nat) (declare-const b Nat)
(assert (not (= (Nat.add a b) (Nat.add b a))))           ; sat: Nat.add is free
```

Each was a **false unsat** by the code, and executing it confirmed that: of 44
generated SMT-LIB scripts that declare prelude spellings (one per prelude
symbol, the whole family together, and the `(Int Int) Int` shapes;
`adsmt-ir-lower/tests/prelude_provenance.rs`), 29 came back `unsat` where z3
says `sat`.

Recognition is now keyed on **provenance** (working tree, not committed):

- the kernel's theory admitter marks every symbol a theory installer admits
  (`Env::is_theory_symbol`), refusing any (name, type) pair outside
  `theory::signature`; a raw redeclaration of the name clears the mark;
- the AOT bank journal carries the mark (`AdmissionStep::TheoryPostulate`,
  bank `FORMAT_VERSION` 3; an older bank is rejected and the program is
  elaborated in full);
- every lowering rule that gives a symbol meaning checks the mark: all of
  `try_arith` (the injections, `int2real`, `Int.*`, `Real.*`, the closed
  operators), `refinement_lo` and `lower_sort` (a `Nat`/`WNat` without the
  mark is an ordinary sort, not collapsed; an `Int`/`Real` without it makes
  the query abstain);
- the kernel's ground integer folds in `whnf` (`Int.lt`/`Int.le`/`Int.gt`/
  `Int.ge`/`Int.add`/`Int.sub`/`Int.neg` on two literals, and `=` at `Int`)
  are gated the same way (`adsmt-ir/tests/fold_provenance.rs`).

After the change the 44 scripts give 35 `sat`, 9 `unknown`, 0 `unsat`.
Not covered by the mark: the connectives `not`/`and`/`or`/`=`/`exists`/
`forall`/`ite`, which the faces install and refuse to redeclare, and numerals,
which are read from their spelling at the sort `check_numeral_sort` admits.

## 5. Implementation touch-points (`adsmt-ir-lower`)

1. `lower_sort` — map `theory::NAT` / `theory::WNAT` to the `Int` `CType`.
2. The injection arm — recognise `NAT2INT`/`WNAT2INT`/`NAT2WNAT` as identity
   (lower the argument, drop the head) and `INT2REAL` as the engine's
   `to_real`. `NAT2REAL`/`WNAT2REAL` have no arm: in the working tree they are
   kernel definitions that `whnf` unfolds to `int2real` over an injection
   before lowering (3b). Every arm requires the theory mark (§4).
3. Quantifier lowering — when a bound variable's sort is `Nat`/`WNat`, wrap the
   body with `dom_S ⟹ ·` (∀) or `dom_S ∧ ·` (∃) over the now-`Int` binder.
4. Free-variable hypotheses — collect erased `Nat`/`WNat` free variables and emit
   their `dom_S` as top-level facts (alongside the lowered assertion).
5. The `adsmt-class` `IntegerLike(Nat)`/`IntegerLike(WNat)` instances gain the
   `Reduces` instance data (`encode = id`, `domain = dom_S`) so the type-relation
   layer and the lowering agree (one source of truth).

The kernel `adsmt-ir/src/theory.rs` keeps `Nat`/`WNat`/the injections as kernel
constants; mostly only their *lowering* changes. The working tree (not
committed) changes the prelude in three ways: four new postulates, the closed
operators `Nat.add`/`Nat.mul`/`WNat.add`/`WNat.mul`, with their `try_arith`
rows; `nat2real`/`wnat2real` turned from postulates into definitions; and the
theory mark on every postulate (§4).

## 6. Validation plan

A randomized z3-differential dedicated to the refinement fragment: generate
formulas over `Nat`/`WNat`/`Int` variables (with `≤`/`<`/`=`/`≠`/`+`/`-`, and
`∀`/`∃` binders), then
- run `lu` through the new lowering, and
- run `z3` on the **explicit** `Int + dom` encoding (declare each Nat/WNat var as
  `Int`, assert its `dom`, guard each quantifier),

and compare. The dangerous direction is `lu sat / z3 unsat` (false-sat from a
dropped or mis-polarised guard). Mirror the two-variable LIA differential that
caught #340/#341.

**The 3d differential** is `adsmt-lukb-driver/nat_closed_differential.py`. It
generates lu-kb programs over `Nat`/`WNat`/`Int`/`Real` (the four operators,
unary minus, `/` by a Real literal, comparisons, `=`/`!=`, `if`, `abs`/`div`/
`mod`, declared and defined functions with `Nat`/`WNat`/`Int` parameters,
`forall`/`exists`, and goals about the lower bound of a closed sum or product),
writes each one out in the explicit `Int + dom` encoding, and compares
`adsmtc` (native engine, fed on stdin) with z3 **and** cvc5. It also holds a
table of programs that need a downward injection and must be refused, and
with `--baseline BIN` it diffs verdicts against another `adsmtc`. It writes
nothing to disk. The generator types its programs by the rules of
`LUKB_SUCCESSOR_SURFACE.md` §13 on its own, so a program `adsmtc` cannot
elaborate is reported as a disagreement about the typing rule.

Status 2026-11-12, `adsmtc` built from the working tree over `8cc91a20` (not
committed), 400 cases per seed, with an earlier build of the same working tree
as `--baseline`:

| seed | z3/cvc5 unsat | z3/cvc5 sat | undecided | adsmtc unsat | adsmtc sat | adsmtc unknown | WRONG | DOWNWARD | REF-SPLIT | must-reject refused | DIFF vs baseline |
|---|---|---|---|---|---|---|---|---|---|---|---|
| `7731` | 118 | 243 | 39 | 48 | 18 | 334 | 0 | 0 | 0 | 17/17 | 0 |
| `20261112` | 115 | 241 | 44 | 49 | 26 | 325 | 0 | 0 | 0 | 17/17 | 0 |

No wrong verdict and no accepted downward injection. Most cases stay
`unknown`: `adsmtc` decides 66 and 75 of the 400.

## 7. Phasing

1. **This doc** + the pre-verified relativization lemma
   (`~/nat-wnat-refinement-verification`, 7/0). **DONE.**
2. + 3. **LANDED** (`adsmt-ir-lower`, commit `f38d1b3`): 3a sort-collapse
   (`lower_sort`, guarded on `Open` modality so a user `(declare-datatype Nat …)`
   is never coerced), 3b injection-identity (`try_arith` erases
   `nat2int`/`wnat2int`/`nat2wnat`), 3c quantifier guards (`lower_pi` `⟹`,
   `exists` arm `∧`) + free-Nat/WNat-constant positivity hypotheses
   (`extra_hyps`, deduped). 5 direct-kernel tests assert the produced shape
   matches the pre-verified `relativize`; `adsmt-ir-lower` green, clippy-clean.

   **Correction (2026-09-06).** `extra_hyps` was *appended to
   `Lowered::goals`*, and a caller that runs each goal as a separate
   obligation — which the lu-kb driver does, by the verus convention — then
   ran the positivity as a thing to PROVE. `n ≥ 1` is refuted by the
   countermodel `n = 0`, so `const n: Nat / goal: 0 <= n` came back
   `definite-sat`. It surfaced only when the constant appeared in a goal and
   nowhere else, because that is the only case where the goal-side lowering is
   the first to meet it; hypothesis-side occurrences were always fine.
   Invariant A⟺B below says the positivity must be ASSERTED — the defect is
   that "asserted" and "made a goal" are not the same thing for a per-goal
   caller. `Lowered::extra_hyps` is now its own field and the driver merges it
   into the assumption set. (verus-fork P0, `A-nat-nonneg.lukb`.)
4. Wire the `Reduces` instance data into `adsmt-class` (one source of truth) —
   **pending.**
5. The end-to-end differential (§6) — the lower→solve wiring exists (the
   `adsmtc` driver), and `nat_closed_differential.py` runs lu-kb programs
   through it against z3 and cvc5; §6 has the measured run (working tree,
   not committed).

On the lower→solve path the Nat/WNat-positivity proof class is decided
(`const n: Nat / goal: n + m >= 2` with `m: Nat` is `unsat`). The
`EngineLawProver` order laws over `Nat`/`WNat` are still not provable: that
prover builds `adsmt-core` terms directly, not through this lowering, and
keeps `nat2int` uninterpreted there (`adsmt-engine/src/class_laws.rs`).
