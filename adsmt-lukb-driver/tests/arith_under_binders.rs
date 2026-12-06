// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 윤병익 (BYUNG-IK YEUN) and Y4 contributors

// Linear-arithmetic canonicalisation under quantifiers, end to end.
//
// 5fe25c3 made `goal: g(n + 0) = g(n)` provable by canonicalising linear
// sub-terms on the assert path, but `goal: forall x: Int. g(x + 0) = g(x)`
// still came back `sat`: the rewrite did not descend under binders, ran
// before Skolemization, and never saw quantifier instances. It now does all
// three, and treats any non-arithmetic integer sub-term as an atom.

use adsmt_ir_lukb::{LuKbOutputMode, TriState};
use adsmt_lukb_driver::{solve, solve_with_certificates};

fn verdict(src: &str) -> TriState {
    solve(src).collapse()
}

fn valid_and_rechecks(src: &str) {
    let out = solve_with_certificates(src, LuKbOutputMode::Z3Compatible);
    assert_eq!(out.verdict.collapse(), TriState::Unsat, "{src}");
    assert_eq!(out.certificates.len(), 1, "{src}");
    out.certificates[0].certificate.recheck().expect("re-check");
}

#[test]
fn add_zero_under_a_forall() {
    valid_and_rechecks("fn g(x: Int): Int\ngoal: forall x: Int. g(x + 0) = g(x)\n");
}

#[test]
fn add_zero_to_an_application_under_a_forall() {
    valid_and_rechecks(
        "fn g(x: Int): Int\nfn f(x: Int): Int\ngoal: forall x: Int. g(f(x) + 0) = g(f(x))\n",
    );
}

#[test]
fn sub_self_and_mul_one_under_a_forall() {
    valid_and_rechecks("fn g(x: Int): Int\ngoal: forall x: Int. g(x - x) = g(0)\n");
    valid_and_rechecks("fn g(x: Int): Int\ngoal: forall x: Int. g(1 * x) = g(x + 0)\n");
}

#[test]
fn shadowed_binder() {
    valid_and_rechecks("fn g(x: Int): Int\ngoal: forall x: Int. forall x: Int. g(x + 0) = g(x)\n");
}

#[test]
fn free_and_bound_variable_with_the_same_name() {
    valid_and_rechecks(
        "fn g(x: Int): Int\nconst x: Int\ngoal: (forall x: Int. g(x + 0) = g(x)) and g(x - x) = g(0)\n",
    );
}

/// A hypothesis instantiated at a compound term: the instance is
/// `g(h(3) + 1) = h(h(3))`, which has to meet the goal's `g(h(3) + 1)`.
#[test]
fn instance_at_an_application() {
    assert_eq!(
        verdict(
            "fn g(x: Int): Int\nfn h(x: Int): Int\n\
             goal: (forall y: Int. g(y + 1) = h(y)) ==> g(h(3) + 1) = h(h(3))\n"
        ),
        TriState::Unsat
    );
}

/// An instance that RE-CREATES a reducible sum: `∀y. g(y + 1) = 0` at the
/// universe term `n - 1` is `g((n - 1) + 1) = 0`, which must meet `g(n)`.
/// (Was `unknown` before instances were canonicalised.)
#[test]
fn instance_that_recreates_a_sum() {
    assert_eq!(
        verdict(
            "fn g(x: Int): Int\nfn f(x: Int): Int\nconst n: Int\n\
             goal: (forall y: Int. g(y + 1) = 0) ==> (g(n) = 0 or f(n - 1) = 5)\n"
        ),
        TriState::Unsat
    );
}

// Satisfiable controls: the canonicalisation must not collapse distinct sums.

#[test]
fn add_one_is_not_identity() {
    assert_ne!(verdict("fn g(x: Int): Int\ngoal: forall x: Int. g(x + 1) = g(x)\n"), TriState::Unsat);
}

#[test]
fn distinct_applications_are_not_merged() {
    assert_ne!(
        verdict("fn f(x: Int): Int\nfn g(x: Int): Int\ngoal: forall x: Int. f(x) + 0 = g(x)\n"),
        TriState::Unsat
    );
    assert_ne!(
        verdict("fn f(x: Int): Int\ngoal: forall x: Int. f(x) + f(x) = f(x)\n"),
        TriState::Unsat
    );
}

// Matching modulo linear arithmetic (tier 1b). Canonicalisation reorders
// sums, so `g(v1 + g(m))` no longer matches the ground `g(n + g(g(m)) + g(m))`
// syntactically; without a witness the loop's "no new instances ⇒ sat" made
// the first of these a wrong `sat` (found by finite_quant_gen.py, fq3
// intuf-0282, which main answered correctly).

#[test]
fn witness_recovered_modulo_arithmetic_in_a_disjunction() {
    assert_eq!(
        verdict(
            "fn g(x: Int): Int\nconst n: Int\nconst m: Int\n\
             goal: ((g(m) = g(g(n + g(g(m)) + m))) or (g(n + g(g(m)) + g(m)) = g(m + n))) \
             ==> (exists v1: Int. ((g(m) = g(g(v1 + m))) or (g(v1 + g(m)) = g(m + n))))\n"
        ),
        TriState::Unsat
    );
}

#[test]
fn witness_recovered_modulo_arithmetic() {
    let src = |goal: &str| {
        format!("fn g(x: Int): Int\nfn q(x: Int): Bool\nconst n: Int\nconst m: Int\ngoal: {goal}\n")
    };
    for goal in [
        "q(n + g(m) + m) ==> (exists v1: Int. q(v1 + m))",
        "q(g(n + g(g(m)) + m)) ==> (exists v1: Int. q(g(v1 + m)))",
        "q(m - n) ==> (exists v1: Int. q(m - v1))",
    ] {
        assert_eq!(verdict(&src(goal)), TriState::Unsat, "{goal}");
    }
}
