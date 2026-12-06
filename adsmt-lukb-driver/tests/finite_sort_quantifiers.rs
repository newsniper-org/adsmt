// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 윤병익 (BYUNG-IK YEUN) and Y4 contributors

// Quantifiers over a finite (enumeration) datatype, end to end through the
// lu-kb surface. `goal: exists x: D. exists y: D. x != y` over `data D = A | B`
// came back `sat` (the goal is valid): the instantiation universe never held
// `A` or `B`, tier 3 instantiated at one fresh constant, and "no new instances
// ⇒ sat" did the rest. The engine now enumerates the whole finite domain.

use adsmt_ir_lukb::TriState;
use adsmt_lukb_driver::solve;

fn verdict(src: &str) -> TriState {
    solve(src).collapse()
}

#[test]
fn two_distinct_elements_exist() {
    assert_eq!(
        verdict("data D = A | B\ngoal: exists x: D. exists y: D. x != y\n"),
        TriState::Unsat
    );
}

#[test]
fn three_pairwise_distinct_elements_exist() {
    assert_eq!(
        verdict(
            "data D = A | B | C\n\
             goal: exists x: D. exists y: D. exists z: D. x != y and y != z and x != z\n"
        ),
        TriState::Unsat
    );
}

#[test]
fn four_pairwise_distinct_elements_do_not_exist() {
    let v = verdict(
        "data D = A | B | C\n\
         goal: exists w: D. exists x: D. exists y: D. exists z: D. \
         w != x and w != y and w != z and x != y and x != z and y != z\n",
    );
    assert_ne!(v, TriState::Unsat, "pigeonhole: the goal is invalid");
}

#[test]
fn some_element_is_a() {
    assert_eq!(verdict("data D = A | B | C\ngoal: exists x: D. x = A\n"), TriState::Unsat);
}

#[test]
fn not_every_element_is_a() {
    assert_eq!(verdict("data D = A | B | C\ngoal: forall x: D. x = A\n"), TriState::Sat);
}

#[test]
fn forall_then_ground_instance() {
    assert_eq!(
        verdict("data D = A | B | C\nfn p(x: D): Bool\ngoal: (forall x: D. p(x)) ==> p(A)\n"),
        TriState::Unsat
    );
}

#[test]
fn mixed_finite_and_int() {
    assert_eq!(
        verdict("data D = A | B\nfn g(x: Int): Int\ngoal: exists x: D. forall n: Int. g(n) = g(n)\n"),
        TriState::Unsat
    );
}
