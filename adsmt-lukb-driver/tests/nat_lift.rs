// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 윤병익 (BYUNG-IK YEUN) and Y4 contributors

//! Guards for the elaborator's upward `Nat`/`WNat` injections: lifting an
//! operand to `Int` must not add or drop a positivity fact.

use adsmt_ir_lukb::{LuKbOutputMode, TriState};
use adsmt_lukb_driver::{solve, solve_with_certificates};

#[test]
fn nat_sum_is_at_least_two_and_the_certificate_rechecks() {
    // `Nat = {x: Int | x >= 1}`, so `n + n >= 2`.
    let src = "const n: Nat\ngoal: n + n >= 2\n";
    let out = solve_with_certificates(src, LuKbOutputMode::Z3Compatible);
    assert_eq!(out.verdict.collapse(), TriState::Unsat);
    assert_eq!(out.certificates.len(), 1);
    out.certificates[0].certificate.recheck().expect("re-check");
}

#[test]
fn wnat_sum_is_not_at_least_one() {
    // `WNat` includes 0: the lift must not borrow `Nat`'s positivity.
    let v = solve("const w: WNat\ngoal: w + w >= 1\n").collapse();
    assert_ne!(v, TriState::Unsat);
}

#[test]
fn a_fermat_axiom_does_not_prove_false() {
    let src = "axiom p: forall n: Nat. n >= 3 ==> \
               not exists x y z: Nat. pow(x,n) + pow(y,n) = pow(z,n)\n\
               goal: false\n";
    assert_ne!(solve(src).collapse(), TriState::Unsat);
}

#[test]
fn the_implicit_spelling_is_the_explicit_one() {
    // `f(n)` is `f(nat2int(n))`: the two sides are the same term.
    let src = "fn f(x: Int): Int\nconst n: Nat\ngoal: f(n) = f(nat2int(n))\n";
    assert_eq!(solve(src).collapse(), TriState::Unsat);
}
