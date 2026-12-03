// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 윤병익 (BYUNG-IK YEUN) and Y4 contributors

//! Guards, through the engine, for `Nat`/`WNat` arithmetic.
//!
//! `Nat = {1, 2, …}` and `WNat = {0, 1, …}` are closed under `+` and `*`, so
//! `n + m` and `n * m` are terms of the carrier and carry its lower bound. They
//! are not closed under `-`. Each guard below states the verdict mathematics
//! requires and what the test refuses:
//!
//! * `goal G` asks to PROVE `G`. `Unsat` means proved, `Sat` means a
//!   countermodel was found, `Unknown` is always sound.
//! * a goal that is TRUE in every model must not come back `Sat`;
//! * a goal that is FALSE in some model must not come back `Unsat`.

use adsmt_ir_lukb::{LuKbOutputMode, TriState};
use adsmt_lukb_driver::{solve, solve_with_certificates};

fn verdict(src: &str) -> TriState {
    solve(src).collapse()
}

/// `src`'s goal holds in every model: `Sat` would be a wrong answer.
fn valid(src: &str) -> TriState {
    let v = verdict(src);
    assert_ne!(v, TriState::Sat, "a countermodel to a valid goal:\n{src}");
    v
}

/// `src`'s goal fails in some model: `Unsat` would be a wrong answer.
fn refutable(src: &str) -> TriState {
    let v = verdict(src);
    assert_ne!(v, TriState::Unsat, "a proof of a goal that has a countermodel:\n{src}");
    v
}

#[test]
fn nat_sum_is_at_least_two_and_the_certificate_rechecks() {
    // `n ≥ 1`, so `n + n ≥ 2`: valid, and proved.
    let src = "const n: Nat\ngoal: n + n >= 2\n";
    let out = solve_with_certificates(src, LuKbOutputMode::Z3Compatible);
    assert_eq!(out.verdict.collapse(), TriState::Unsat);
    assert_eq!(out.certificates.len(), 1);
    out.certificates[0].certificate.recheck().expect("re-check");
}

#[test]
fn wnat_sum_is_not_at_least_one() {
    // `w = 0` refutes it: `WNat`'s sum must not borrow `Nat`'s lower bound.
    refutable("const w: WNat\ngoal: w + w >= 1\n");
}

#[test]
fn nat_sum_is_never_one() {
    // `n + n ≥ 2` for every `Nat`, so `n + n = 1` is false in EVERY model: the
    // goal is refuted, never proved.
    refutable("const n: Nat\ngoal: n + n = 1\n");
    // The same fact as a hypothesis is a contradiction, from which `false`
    // follows: valid (vacuously).
    valid("const n: Nat\naxiom: n + n = 1\ngoal: false\n");
}

#[test]
fn nat_product_is_at_least_one_and_the_certificate_rechecks() {
    // `n ≥ 1 ∧ m ≥ 1 ⟹ n·m ≥ 1`: valid. It is closure itself, and the lowering
    // states it for the closed product, so no nonlinear reasoning is needed.
    //
    // What the recheck below does NOT show: the lowering hands the solver
    // `n * m ≥ 1` as a hypothesis, so the certificate refutes `¬(n·m ≥ 1)`
    // against that very assumption. The recheck confirms the certificate is
    // well-formed and that the refutation follows from its assumptions; it
    // derives nothing about closure. The bound is trusted from the lowering,
    // in the same class as the positivity of `n` and `m` themselves, and the
    // certificate does not mark it apart from a program hypothesis.
    let src = "const n: Nat\nconst m: Nat\ngoal: n * m >= 1\n";
    let out = solve_with_certificates(src, LuKbOutputMode::Z3Compatible);
    assert_eq!(out.verdict.collapse(), TriState::Unsat);
    assert_eq!(out.certificates.len(), 1);
    out.certificates[0].certificate.recheck().expect("re-check");
    // the same for `WNat`, whose bound is `≥ 0`.
    let src = "const w: WNat\nconst v: WNat\ngoal: w * v >= 0\n";
    assert_eq!(solve(src).collapse(), TriState::Unsat);
}

#[test]
fn nat_product_is_not_at_least_two() {
    // `n = m = 1` refutes it: the bound a product carries is the carrier's
    // (`≥ 1`), nothing stronger.
    refutable("const n: Nat\nconst m: Nat\ngoal: n * m >= 2\n");
}

#[test]
fn a_zero_nat_product_is_a_contradiction() {
    // No two `Nat`s multiply to 0, so the hypothesis is false in every model
    // and `false` follows: valid. A `Sat` here would be a model with
    // `n, m ≥ 1` and `n·m = 0`.
    valid("const n: Nat\nconst m: Nat\naxiom: n * m = 0\ngoal: false\n");
}

#[test]
fn wnat_product_is_nonnegative_but_not_positive() {
    // `w, v ≥ 0 ⟹ w·v ≥ 0`: valid.
    valid("const w: WNat\nconst v: WNat\ngoal: w * v >= 0\n");
    // `w = 0` refutes `w·v ≥ 1`.
    refutable("const w: WNat\nconst v: WNat\ngoal: w * v >= 1\n");
    // …and a zero `WNat` product is no contradiction (`w = 0`).
    refutable("const w: WNat\nconst v: WNat\naxiom: w * v = 0\ngoal: false\n");
}

#[test]
fn a_mixed_sum_or_product_gets_the_wider_carriers_bound() {
    // `n ≥ 1`, `w ≥ 0`: `n + w ≥ 1` is valid…
    valid("const n: Nat\nconst w: WNat\ngoal: n + w >= 1\n");
    // …but `n * w` is a `WNat` product, and `w = 0` refutes `n·w ≥ 1`.
    refutable("const n: Nat\nconst w: WNat\ngoal: n * w >= 1\n");
}

#[test]
fn nat_difference_may_be_negative() {
    // `n = 1, m = 2` refutes it: `Nat` is not closed under `-`, and a
    // difference must not be given a `Nat`'s lower bound.
    refutable("const n: Nat\nconst m: Nat\ngoal: n - m >= 0\n");
    refutable("const n: Nat\nconst m: Nat\ngoal: n - m >= 1\n");
    refutable("const w: WNat\nconst v: WNat\ngoal: w - v >= 0\n");
    // unary minus likewise: `-n ≤ -1`, so `-n ≥ 0` is false in every model.
    refutable("const n: Nat\ngoal: -n >= 0\n");
}

#[test]
fn a_nat_sum_is_a_nat_argument() {
    // `f` takes a `Nat`; `n + m` and `m + n` are the same `Nat`, so the two
    // applications are equal: valid.
    valid("fn f(x: Nat): Int\nconst n: Nat\nconst m: Nat\ngoal: f(n + m) = f(m + n)\n");
    // nothing equates `f(n + m)` with `f(n)` (`m ≥ 1`, so the arguments
    // differ, and `f` is arbitrary): refutable.
    refutable("fn f(x: Nat): Int\nconst n: Nat\nconst m: Nat\ngoal: f(n + m) = f(n)\n");
}

#[test]
fn a_definition_over_nat_unfolds_to_its_sum() {
    // `d(n) = n + n ≥ 2`: valid, by unfolding — the goal lowers to the very
    // formula of `nat_sum_is_at_least_two_…`, which is proved.
    let direct = verdict("const n: Nat\ngoal: n + n >= 2\n");
    assert_eq!(valid("fn d(x: Nat): Nat = x + x\nconst n: Nat\ngoal: d(n) >= 2\n"), direct);
    // the same body declared at `Int` (injected upward) says the same thing.
    assert_eq!(valid("fn d(x: Nat): Int = x + x\nconst n: Nat\ngoal: d(n) >= 2\n"), direct);
    // `d(1) = 2`, so `d(n) ≥ 3` is refuted by `n = 1`.
    refutable("fn d(x: Nat): Nat = x + x\nconst n: Nat\ngoal: d(n) >= 3\n");
}

#[test]
fn a_nat_meets_a_real_through_the_real_coercion() {
    // `n ≥ 1` as a real number: valid. `nat2real` is the inclusion, not an
    // arbitrary function, so no model sends `n` below 1.
    valid("const n: Nat\ngoal: n >= 1.0\n");
    valid("const n: Nat\ngoal: n + n >= 2.0\n");
    // `w = 0` refutes these.
    refutable("const w: WNat\ngoal: w >= 1.0\n");
    refutable("const w: WNat\ngoal: w + w >= 1.0\n");
    // `n = 1` refutes this one.
    refutable("const n: Nat\ngoal: n >= 2.0\n");
}

#[test]
fn a_fermat_axiom_does_not_prove_false() {
    // The axiom is a true statement about `Nat`; it must not make the
    // hypotheses contradictory.
    let src = "axiom p: forall n: Nat. n >= 3 ==> \
               not exists x y z: Nat. pow(x,n) + pow(y,n) = pow(z,n)\n\
               goal: false\n";
    refutable(src);
}

#[test]
fn quantified_closure_is_not_over_constrained() {
    // `∀ x y : WNat. x * y ≥ 1` is false (`x = 0`): it must not be proved.
    refutable("goal: forall x y: WNat. x * y >= 1\n");
    // `∀ x y : Nat. x + y ≥ 3` is false (`x = y = 1`).
    refutable("goal: forall x y: Nat. x + y >= 3\n");
    // `∀ x y : Nat. x + y ≥ 2` is true; linear arithmetic under the binders'
    // own guards.
    valid("goal: forall x y: Nat. x + y >= 2\n");
}

#[test]
fn the_implicit_spelling_is_the_explicit_one() {
    // `f(n)` is `f(nat2int(n))`: the two sides are the same term.
    let src = "fn f(x: Int): Int\nconst n: Nat\ngoal: f(n) = f(nat2int(n))\n";
    assert_eq!(solve(src).collapse(), TriState::Unsat);
    // `n + m` in `Nat` and `nat2int(n) + nat2int(m)` in `Int` are the same
    // number: the two spellings lower to one term.
    let src = "const n: Nat\nconst m: Nat\ngoal: n + m = nat2int(n) + nat2int(m)\n";
    assert_eq!(solve(src).collapse(), TriState::Unsat);
    let src = "const n: Nat\nconst m: Nat\ngoal: n * m = nat2int(n) * nat2int(m)\n";
    assert_eq!(solve(src).collapse(), TriState::Unsat);
}

/// Owner decision (2026-12-03, provisional): a closed SUM asserts its carrier's
/// lower bound, like a closed PRODUCT. For a sum the bound is linear in the
/// operands' bounds, but the native engine does not derive it through nested
/// sums: without the asserted bound `(n + m) + n >= 1` is `unknown`, and 15 of
/// 800 closure-differential cases (seeds 7731/20261112) lost their `unsat`.
///
/// The price is one known `sat`: the program below has a countermodel (`w = 1`)
/// that the engine no longer finds once the compound sums carry atoms. It must
/// still never come back `unsat`. (A conditional bound `a ≥ lo ∧ b ≥ lo ⟹ a + b
/// ≥ lo` was measured and is strictly worse: 12 of the 15, the same loss.)
#[test]
fn a_closed_sum_and_a_closed_product_both_keep_their_bound() {
    // nested sums: decided only with the asserted sum bound
    assert_eq!(verdict("const n: Nat\nconst m: Nat\ngoal: (n + m) + n >= 1\n"), TriState::Unsat);
    assert_eq!(verdict("const w: WNat\nconst v: WNat\ngoal: (w + v) + w >= 0\n"), TriState::Unsat);
    assert_eq!(verdict("const n: Nat\nconst m: Nat\ngoal: n + m >= 2\n"), TriState::Unsat);
    assert_eq!(verdict("const n: Nat\nconst m: Nat\ngoal: n * m >= 1\n"), TriState::Unsat);
    // the known lost `sat` (seed 7731 case 98): refutable, never proved
    refutable("const n: Nat\nconst w: WNat\nconst v: WNat\n\
               goal: (((w + w) + (if (v > w) then n else w)) = 0)\n");
}

/// A `Nat`/`WNat`-sorted APPLICATION under a binder (`f(y)` for `fn f(x: Int):
/// Nat` inside a `forall`, a selector `v(p)` of a `Nat` field) has a lower
/// bound the lowering cannot hoist: a top-level `f(y) ≥ 1` would be about a
/// different, free `y`. Lowered without it, the engine sees an unconstrained
/// `Int` and built the countermodel `f(y) = 0` to a VALID goal. A lowering that
/// dropped that constraint may still answer `unsat` (a weaker assumption set
/// that is already contradictory), but never `sat`.
///
/// Every program here is valid (z3 and cvc5: the negation is `unsat`); each came
/// back `sat` at `f311df75` and before this guard.
#[test]
fn a_nat_application_under_a_binder_never_yields_a_countermodel() {
    for src in [
        "fn f(x: Int): Nat\ngoal: forall y: Int. f(y) != 0\n",
        "data P = mk(v: Nat)\ngoal: forall p: P. v(p) != 0\n",
        "fn f(x: Int): Nat\ngoal: not exists y: Int. f(y) = 0\n",
        "fn f(x: Int): Nat\naxiom: exists y: Int. f(y) = 0\ngoal: false\n",
        "fn f(x: Int): Nat\ngoal: forall y: Int. f(y) != 0 - 7\n",
        "fn f(x: Int): WNat\ngoal: forall y: Int. f(y) != 0 - 1\n",
    ] {
        valid(src);
    }
    // The guard is about BOUNDS skipped under a binder, not binders: an
    // `Int`-sorted application there still yields its countermodel …
    refutable("fn f(x: Int): Int\ngoal: forall y: Int. f(y) != 0\n");
    assert_eq!(verdict("fn f(x: Int): Int\ngoal: forall y: Int. f(y) != 0\n"), TriState::Sat);
    // … and a closed Nat sum or product under a binder skips nothing (its
    // bound follows from its operands'), so it keeps its countermodel too.
    assert_eq!(verdict("goal: forall x: Nat. x + x = 2\n"), TriState::Sat);
    // An application that sits under a binder but mentions none of its
    // variables is a CLOSED term: its bound is hoisted like at the top level
    // and proves the goal (flagged instead, it would only be `unknown`).
    assert_eq!(
        verdict("fn nn(x: Int): Nat\nconst m: Nat\ngoal: forall x: Nat. nn(m) >= 1\n"),
        TriState::Unsat
    );
}

/// The same skipped bound through a `match`: a field binder of a `Nat` field is
/// the selector application `sel(p)`, a `Nat`-sorted term like any other. At the
/// top level its bound is asserted (`p` is closed); under a binder the goal is
/// flagged and cannot yield `sat`. Each program is valid; each came back `sat`.
#[test]
fn a_nat_match_field_carries_its_bound() {
    for src in [
        "data P = mk(v: Nat)\nconst p: P\ngoal: match p { mk(n) => n != 0 }\n",
        "data P = mk(v: Nat) | z\nconst p: P\ngoal: match p { mk(n) => n != 0, z => true }\n",
        "data P = mk(v: Nat)\ngoal: forall p: P. match p { mk(n) => n != 0 }\n",
    ] {
        valid(src);
    }
    // The top-level case is not merely abstained on: the asserted bound proves
    // `n >= 1`. (`n != 0` stays `unknown`: the engine does not combine a bound
    // on a non-variable term with a disequality — the same as `v(p) != 0`.)
    assert_eq!(
        verdict("data P = mk(v: Nat)\nconst p: P\ngoal: match p { mk(n) => n >= 1 }\n"),
        TriState::Unsat
    );
    // An `Int` field gets no bound and keeps its countermodel.
    assert_eq!(
        verdict("data P = mk(v: Int)\nconst p: P\ngoal: match p { mk(n) => n != 0 }\n"),
        TriState::Sat
    );
}
