// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 윤병익 (BYUNG-IK YEUN) and Y4 contributors

//! The numeric sort rule of the elaborator.
//!
//! `Nat` and `WNat` are closed under `+` and `*`, so those two stay at the
//! least upper sort of their operands (`Nat + Nat : Nat`). They are not closed
//! under `-` or unary `-`, which go to `Int` first. Order comparisons are read
//! at `Int`/`Real`. Arguments and definition bodies are injected upward to the
//! sort the function declares. Nothing is ever injected downward.

use adsmt_ir::{Modality, Term, as_const_app};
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

/// The implicit spelling and the hand-written spelling are the same
/// hash-consed kernel term.
fn same(implicit: &str, explicit: &str) {
    let (a, b) = (ok(implicit), ok(explicit));
    assert_eq!(a.hypotheses.len(), b.hypotheses.len());
    assert_eq!(a.goals.len(), b.goals.len());
    for (x, y) in a.hypotheses.iter().zip(&b.hypotheses) {
        assert!(x == y, "kernel terms differ:\n  {x}\n  {y}");
    }
    for (x, y) in a.goals.iter().zip(&b.goals) {
        assert!(x == y, "kernel terms differ:\n  {x}\n  {y}");
    }
}

/// The kernel value a `fn` with a body was defined as.
fn definition(e: &adsmt_ir_lukb::Elaborated, name: &str) -> Term {
    match &e.env.lookup(name).unwrap_or_else(|| panic!("`{name}` is declared")).modality {
        Modality::Def(body) => body.clone(),
        other => panic!("`{name}` is not a definition: {other:?}"),
    }
}

/// Two constants of each numeric sort, shared by the sort probes below.
const DECLS: &str = "const n: Nat\nconst m: Nat\nconst w: WNat\nconst v: WNat\n\
                     const i: Int\nconst j: Int\nconst r: Real\nconst s: Real\n";

/// The kernel sort of `expr` and the head constant of its term.
///
/// `e = e` is elaborated at the least upper sort of its two sides, which for
/// one expression written twice is that expression's own sort; the kernel
/// term is `(= S e e)`, so `S` and `e` are read straight off it.
fn sort_and_head(expr: &str) -> (String, String) {
    let e = ok(&format!("{DECLS}goal g: ({expr}) = ({expr})\n"));
    let (eq, args) = as_const_app(&e.goals[0]).expect("an applied constant");
    assert_eq!(eq, "=", "{}", e.goals[0]);
    assert_eq!(args.len(), 3, "{}", e.goals[0]);
    assert!(args[1] == args[2], "{}", e.goals[0]);
    let head = as_const_app(&args[1]).map(|(h, _)| h).unwrap_or_default();
    (args[0].to_string(), head)
}

fn assert_sort(expr: &str, sort: &str, head: &str) {
    let (s, h) = sort_and_head(expr);
    assert_eq!((s.as_str(), h.as_str()), (sort, head), "`{expr}`");
}

#[test]
fn nat_and_wnat_are_closed_under_addition_and_multiplication() {
    assert_sort("n + m", "Nat", "Nat.add");
    assert_sort("n * m", "Nat", "Nat.mul");
    assert_sort("w + v", "WNat", "WNat.add");
    assert_sort("w * v", "WNat", "WNat.mul");
    // closure composes: every subterm stays in the sort.
    assert_sort("n * m + n", "Nat", "Nat.add");
    assert_sort("(n + m) * (m + n)", "Nat", "Nat.mul");
    assert_sort("w * (v + w)", "WNat", "WNat.mul");
    // `Int` and `Real` are as they were.
    assert_sort("i + j", "Int", "Int.add");
    assert_sort("i * j", "Int", "Int.mul");
    assert_sort("r + s", "Real", "Real.add");
    assert_sort("r * s", "Real", "Real.mul");
}

#[test]
fn closed_arithmetic_carries_no_injection() {
    // `x + y = z` over three `Nat`s is a `Nat` equation: nothing is lifted.
    let e = ok("axiom a: forall x y z: Nat. x + y = z ==> x * y = z");
    let t = e.hypotheses[0].to_string();
    assert!(t.contains("Nat.add") && t.contains("Nat.mul"), "{t}");
    for inj in ["nat2int", "nat2wnat", "nat2real", "Int.add", "Int.mul"] {
        assert!(!t.contains(inj), "`{inj}` in {t}");
    }
}

#[test]
fn mixed_operands_meet_at_the_least_upper_sort() {
    assert_sort("n + w", "WNat", "WNat.add");
    assert_sort("w * n", "WNat", "WNat.mul");
    assert_sort("n + i", "Int", "Int.add");
    assert_sort("i * w", "Int", "Int.mul");
    assert_sort("n + r", "Real", "Real.add");
    assert_sort("w * r", "Real", "Real.mul");
    assert_sort("i + r", "Real", "Real.add");
    // the narrower operand is the one that is injected, by the injection for
    // exactly that pair of sorts.
    same(
        &format!("{DECLS}goal g: n + w = w"),
        &format!("{DECLS}goal g: `WNat.add`(nat2wnat(n), w) = w"),
    );
    same(&format!("{DECLS}goal g: n + i = i"), &format!("{DECLS}goal g: nat2int(n) + i = i"));
    same(&format!("{DECLS}goal g: i * w = i"), &format!("{DECLS}goal g: i * wnat2int(w) = i"));
    same(&format!("{DECLS}goal g: n + r = r"), &format!("{DECLS}goal g: nat2real(n) + r = r"));
    same(&format!("{DECLS}goal g: w * r = r"), &format!("{DECLS}goal g: wnat2real(w) * r = r"));
    // a `Nat` sum meeting an `Int` is injected as a whole.
    same(
        &format!("{DECLS}goal g: n + m + i = i"),
        &format!("{DECLS}goal g: nat2int(n + m) + i = i"),
    );
}

#[test]
fn an_integer_literal_is_an_int() {
    // A literal has sort `Int`, so `n + 1` is an `Int` sum (the literal is
    // never injected DOWN to `Nat`).
    assert_sort("n + 1", "Int", "Int.add");
    assert_sort("2 * w", "Int", "Int.mul");
    same(&format!("{DECLS}goal g: n + 1 = i"), &format!("{DECLS}goal g: nat2int(n) + 1 = i"));
}

#[test]
fn subtraction_leaves_nat_and_wnat() {
    // `1 - 2` is not a `Nat`: a difference is taken at `Int` (or `Real`).
    assert_sort("n - m", "Int", "Int.sub");
    assert_sort("w - v", "Int", "Int.sub");
    assert_sort("n - w", "Int", "Int.sub");
    assert_sort("n - r", "Real", "Real.sub");
    assert_sort("i - j", "Int", "Int.sub");
    same(
        &format!("{DECLS}goal g: n - m = i"),
        &format!("{DECLS}goal g: nat2int(n) - nat2int(m) = i"),
    );
    same(
        &format!("{DECLS}goal g: w - n = i"),
        &format!("{DECLS}goal g: wnat2int(w) - nat2int(n) = i"),
    );
    // a closed product under a subtraction is injected as a whole.
    same(
        "axiom a: forall x y: Nat. x * y - x >= 0",
        "axiom a: forall x y: Nat. nat2int(x * y) - nat2int(x) >= 0",
    );
}

#[test]
fn unary_minus_on_nat_is_an_int() {
    assert_sort("-n", "Int", "Int.neg");
    assert_sort("-w", "Int", "Int.neg");
    assert_sort("-(n + m)", "Int", "Int.neg");
    same("const n: Nat\ngoal g: -n <= 0", "const n: Nat\ngoal g: -nat2int(n) <= 0");
}

#[test]
fn order_comparisons_are_read_at_int() {
    same(
        "axiom a: forall x: Nat. exists y: Nat. y > x",
        "axiom a: forall x: Nat. exists y: Nat. nat2int(y) > nat2int(x)",
    );
    // the sum is formed in `Nat` and then compared as an `Int`.
    same(
        "axiom a: forall x y: Nat. x + y > 1",
        "axiom a: forall x y: Nat. nat2int(x + y) > 1",
    );
    same(
        "axiom a: forall x y: WNat. x * y >= x",
        "axiom a: forall x y: WNat. wnat2int(x * y) >= wnat2int(x)",
    );
}

#[test]
fn nat_equality_keeps_the_least_upper_sort() {
    // `=` on two `Nat`s stays at `Nat`: no injection is inserted.
    let e = ok("axiom a: forall x y: Nat. x = y ==> y = x");
    assert!(!e.hypotheses[0].to_string().contains("nat2int"), "{}", e.hypotheses[0]);
}

#[test]
fn if_branches_meet_at_the_least_upper_sort() {
    assert_sort("if i > 0 then n + m else n", "Nat", "ite");
    assert_sort("if i > 0 then n + m else w", "WNat", "ite");
    assert_sort("if i > 0 then n * m else n - m", "Int", "ite");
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
    // the builtins keep their `Int` signatures: a `Nat` sum is injected whole.
    same(
        "axiom a: forall x y n: Nat. pow(x + y, n * n) > 0",
        "axiom a: forall x y n: Nat. pow(nat2int(x + y), nat2int(n * n)) > 0",
    );
    assert_sort("pow(n, m)", "Int", "pow");
    assert_sort("abs(n)", "Int", "Int.abs");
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
fn design_doc_goldbach_sum_is_a_nat_equation() {
    // docs/design/LUKB_SUCCESSOR_SURFACE.md §7.2 (the guard list spelled with
    // `and`): `n = a + b + c` is an equation between `Nat`s.
    same(
        "axiom a: forall (n: Nat) > 5. odd(n) ==> exists (a b c: Nat) >= 2. \
         prime(a) and prime(b) and prime(c) and n = a + b + c",
        "axiom a: forall (n: Nat) > 5. odd(nat2int(n)) ==> exists (a b c: Nat) >= 2. \
         prime(nat2int(a)) and prime(nat2int(b)) and prime(nat2int(c)) and \
         n = `Nat.add`(`Nat.add`(a, b), c)",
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
    // a `Nat` sum where an `Int` or a `WNat` is expected is injected whole.
    same(
        "fn f(x: Int): Int\nconst n: Nat\nconst m: Nat\ngoal g: f(n + m) = 0",
        "fn f(x: Int): Int\nconst n: Nat\nconst m: Nat\ngoal g: f(nat2int(n + m)) = 0",
    );
    same(
        "fn f(x: WNat): Int\nconst n: Nat\nconst m: Nat\ngoal g: f(n * m) = 0",
        "fn f(x: WNat): Int\nconst n: Nat\nconst m: Nat\ngoal g: f(nat2wnat(n * m)) = 0",
    );
}

#[test]
fn a_nat_parameter_takes_a_nat_sum_or_product() {
    // Closure is what makes this well-typed: `n + m` and `n * m` ARE `Nat`s.
    let e = ok("fn f(x: Nat): Int\nconst n: Nat\nconst m: Nat\ngoal g: f(n + m) = f(n * m)");
    let t = e.goals[0].to_string();
    assert!(t.contains("(f ((Nat.add n) m))") && t.contains("(f ((Nat.mul n) m))"), "{t}");
    ok("fn f(x: WNat): Int\nconst w: WNat\ngoal g: f(w + w) = f(w * w)");
    ok("fn f(x: Nat, y: Nat): Nat\nconst n: Nat\ngoal g: f(n + n, n * n) = n");
}

#[test]
fn a_nat_parameter_refuses_what_is_not_a_nat() {
    // a difference is an `Int`.
    let e = rejected("fn f(x: Nat): Int\nconst n: Nat\nconst m: Nat\ngoal g: f(n - m) = 0");
    assert!(e.contains("expected `Nat`, found `Int`"), "{e}");
    // so is a negation.
    let e = rejected("fn f(x: Nat): Int\nconst n: Nat\ngoal g: f(-n) = 0");
    assert!(e.contains("expected `Nat`, found `Int`"), "{e}");
    // a literal is an `Int`, hence so is `n + 1`.
    let e = rejected("fn f(x: Nat): Int\nconst n: Nat\ngoal g: f(n + 1) = 0");
    assert!(e.contains("expected `Nat`, found `Int`"), "{e}");
    // a `WNat` sum is not a `Nat` (it may be 0).
    let e = rejected("fn f(x: Nat): Int\nconst w: WNat\ngoal g: f(w + w) = 0");
    assert!(e.contains("expected `Nat`, found `WNat`"), "{e}");
    // nor is a mixed sum.
    let e = rejected("fn f(x: Nat): Int\nconst n: Nat\nconst w: WNat\ngoal g: f(n + w) = 0");
    assert!(e.contains("expected `Nat`, found `WNat`"), "{e}");
    // `WNat` refuses a difference of two `WNat`s just the same.
    let e = rejected("fn f(x: WNat): Int\nconst w: WNat\ngoal g: f(w - w) = 0");
    assert!(e.contains("expected `WNat`, found `Int`"), "{e}");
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
    let e = rejected("const a: WNat\nconst b: Nat\nconst c: Real\ngoal g: a / b = c");
    assert!(e.contains("`Div` not available on sort `Int`"), "{e}");
}

#[test]
fn a_definition_body_is_injected_up_to_its_return_sort() {
    // the body `x + x` is a `Nat`; the declared result is an `Int`.
    let (a, b) = (ok("fn d(x: Nat): Int = x + x"), ok("fn d(x: Nat): Int = nat2int(x + x)"));
    assert!(definition(&a, "d") == definition(&b, "d"), "{}", definition(&a, "d"));
    assert!(definition(&a, "d").to_string().contains("nat2int"), "{}", definition(&a, "d"));
    let (a, b) = (ok("fn d(x: Nat): Real = x * x"), ok("fn d(x: Nat): Real = nat2real(x * x)"));
    assert!(definition(&a, "d") == definition(&b, "d"), "{}", definition(&a, "d"));
    let (a, b) = (ok("fn d(x: WNat): Int = x * x"), ok("fn d(x: WNat): Int = wnat2int(x * x)"));
    assert!(definition(&a, "d") == definition(&b, "d"), "{}", definition(&a, "d"));
    // a body already at the declared sort is left alone.
    let d = definition(&ok("fn d(x: Nat): Nat = x + x"), "d").to_string();
    assert!(d.contains("Nat.add") && !d.contains("nat2int"), "{d}");
    // an anonymous function too: its value has the declared type `Nat -> Int`.
    ok("fn ap(h: Nat -> Int, x: Nat): Int = h(x)\nconst n: Nat\n\
        goal g: ap(fn (x: Nat): Int = x + x, n) = 2");
}

#[test]
fn a_definition_body_is_never_injected_down() {
    let e = rejected("fn d(x: Nat): Nat = x - 1");
    assert!(e.contains("Nat") && e.contains("Int"), "{e}");
    let e = rejected("fn d(x: Int): Nat = x");
    assert!(e.contains("Nat") && e.contains("Int"), "{e}");
    let e = rejected("fn d(x: WNat): Nat = x + x");
    assert!(e.contains("Nat") && e.contains("WNat"), "{e}");
    let e = rejected("fn d(x: Real): Int = x");
    assert!(e.contains("Int") && e.contains("Real"), "{e}");
}

#[test]
fn the_closed_operators_cannot_be_declared_by_a_user() {
    // The four names are prelude constants; a backtick-quoted identifier can
    // spell them, and every declaration form must refuse it.
    for name in ["Nat.add", "Nat.mul", "WNat.add", "WNat.mul"] {
        for src in [
            format!("const `{name}`: Int\n"),
            format!("fn `{name}`(x: Nat, y: Nat): Nat\n"),
            format!("fn `{name}`(x: Int): Int = x\n"),
            format!("sort `{name}`\n"),
            format!("data `{name}` = c0\n"),
            format!("data D = `{name}`(k: Int)\n"),
        ] {
            let e = rejected(&src);
            assert!(e.contains("already declared"), "{src}: {e}");
        }
    }
}

#[test]
fn a_binder_named_like_a_closed_operator_does_not_capture_it() {
    // `+` is elaborated to the prelude constant, never looked up by name, so
    // a binder that happens to be spelled `Nat.add` is just another variable.
    same(
        "axiom a: forall `Nat.add` x y: Nat. x + y = `Nat.add`",
        "axiom a: forall q x y: Nat. x + y = q",
    );
    let a = ok("fn d(`Nat.mul`: Nat, x: Nat): Nat = x * `Nat.mul`");
    let b = ok("fn d(q: Nat, x: Nat): Nat = x * q");
    assert!(definition(&a, "d") == definition(&b, "d"), "{}", definition(&a, "d"));
}

#[test]
fn the_closed_operators_can_be_written_explicitly() {
    // like `nat2int`, the prelude spelling is callable through backticks and
    // is the very term the infix form elaborates to.
    same(
        "const n: Nat\nconst m: Nat\ngoal g: n + m = n * m",
        "const n: Nat\nconst m: Nat\ngoal g: `Nat.add`(n, m) = `Nat.mul`(n, m)",
    );
    // …and it is typed like any other function: no `Int` argument.
    let e = rejected("const n: Nat\nconst i: Int\ngoal g: `Nat.add`(n, i) = n");
    assert!(e.contains("expected `Nat`, found `Int`"), "{e}");
}
