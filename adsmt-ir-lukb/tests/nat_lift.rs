// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 윤병익 (BYUNG-IK YEUN) and Y4 contributors

//! `Nat`/`WNat` operands in arithmetic, comparisons and applications are
//! injected upward (`nat2int` …) by the elaborator. Nothing is injected
//! downward, and `Nat` arithmetic has sort `Int`.

use adsmt_ir_lukb::elaborate;

fn ok(src: &str) -> adsmt_ir_lukb::Elaborated {
    match elaborate(src) {
        Ok(e) => e,
        Err(e) => panic!("should elaborate, got {e}\n--- source ---\n{src}"),
    }
}

fn rejected(src: &str) -> String {
    match elaborate(src) {
        Ok(_) => panic!("should be rejected\n--- source ---\n{src}"),
        Err(e) => e.to_string(),
    }
}

/// The implicit spelling and the hand-written `nat2int` spelling are the same
/// hash-consed kernel term.
fn same(implicit: &str, explicit: &str) {
    let (a, b) = (ok(implicit), ok(explicit));
    assert_eq!(a.hypotheses.len(), b.hypotheses.len());
    for (x, y) in a.hypotheses.iter().zip(&b.hypotheses) {
        assert!(x == y, "kernel terms differ:\n  {x}\n  {y}");
    }
    for (x, y) in a.goals.iter().zip(&b.goals) {
        assert!(x == y, "kernel terms differ:\n  {x}\n  {y}");
    }
}

#[test]
fn nat_arithmetic_elaborates_as_int() {
    same(
        "axiom a: forall x y z: Nat. x + y = z ==> z > 1",
        "axiom a: forall x y z: Nat. nat2int(x) + nat2int(y) = nat2int(z) ==> nat2int(z) > 1",
    );
    same(
        "axiom a: forall x y: Nat. x * y - x >= 0",
        "axiom a: forall x y: Nat. nat2int(x) * nat2int(y) - nat2int(x) >= 0",
    );
}

#[test]
fn nat_comparison_elaborates_as_int() {
    same(
        "axiom a: forall x: Nat. exists y: Nat. y > x",
        "axiom a: forall x: Nat. exists y: Nat. nat2int(y) > nat2int(x)",
    );
}

#[test]
fn nat_equality_keeps_the_least_upper_sort() {
    // `=` on two `Nat`s stays at `Nat`: no injection is inserted.
    let e = ok("axiom a: forall x y: Nat. x = y ==> y = x");
    assert!(!e.hypotheses[0].to_string().contains("nat2int"), "{}", e.hypotheses[0]);
}

#[test]
fn builtin_heads_inject_their_arguments() {
    same(
        "axiom a: forall x n: Nat. pow(x, n) > 0",
        "axiom a: forall x n: Nat. pow(nat2int(x), nat2int(n)) > 0",
    );
    same(
        "axiom a: forall n: Nat. odd(n) ==> prime(n) ==> abs(n) = mod(n, 2) + div(n, 2)",
        "axiom a: forall n: Nat. odd(nat2int(n)) ==> prime(nat2int(n)) ==> \
         abs(nat2int(n)) = mod(nat2int(n), 2) + div(nat2int(n), 2)",
    );
}

#[test]
fn design_doc_fermat_statement_elaborates() {
    // docs/design/LUKB_SUCCESSOR_SURFACE.md §7.2, as written.
    same(
        "axiom a: forall (n: Nat). n >= 3 <==> not exists (x y z: Nat). pow(x,n) + pow(y,n) = pow(z,n)",
        "axiom a: forall (n: Nat). n >= 3 <==> not exists (x y z: Nat). \
         pow(nat2int(x),nat2int(n)) + pow(nat2int(y),nat2int(n)) = pow(nat2int(z),nat2int(n))",
    );
}

#[test]
fn declared_functions_inject_their_arguments() {
    same(
        "fn f(x: Int): Int\nconst n: Nat\ngoal g: f(n) = 0",
        "fn f(x: Int): Int\nconst n: Nat\ngoal g: f(nat2int(n)) = 0",
    );
    same(
        "fn f(x: Real, y: Int): Int\nconst n: Nat\nconst w: WNat\ngoal g: f(n, w) = 0",
        "fn f(x: Real, y: Int): Int\nconst n: Nat\nconst w: WNat\ngoal g: f(nat2real(n), wnat2int(w)) = 0",
    );
}

#[test]
fn unary_minus_on_nat_is_an_int() {
    same("const n: Nat\ngoal g: -n <= 0", "const n: Nat\ngoal g: -nat2int(n) <= 0");
}

#[test]
fn nothing_is_injected_downward() {
    // Int where a Nat is expected.
    let e = rejected("fn f(x: Nat): Int\nconst y: Int\ngoal g: f(y) = 0");
    assert!(e.contains("expected `Nat`, found `Int`"), "{e}");
    // Real where an Int is expected (declared fn and builtin head).
    let e = rejected("fn f(x: Int): Int\nconst r: Real\ngoal g: f(r) = 0");
    assert!(e.contains("expected `Int`, found `Real`"), "{e}");
    let e = rejected("const r: Real\ngoal g: pow(r, 2) = 0");
    assert!(e.contains("expected `Int`, found `Real`"), "{e}");
    // `/` is Real-only; two Nats lift to Int, where it does not exist.
    let e = rejected("const a: Nat\nconst b: Nat\nconst c: Real\ngoal g: a / b = c");
    assert!(e.contains("`Div` not available on sort `Int`"), "{e}");
}
