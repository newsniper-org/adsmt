//! M3-8a lowering conformance, driven through the **real producer**: real
//! SMT-LIB elaborates (the `adsmt-ir-smtlib` face) → a checked kernel `Env` +
//! `Prop` goals → `lower` → adsmt-core `Bool` terms. Fidelity is checked by
//! `alpha_eq` against hand-built adsmt-core terms (so the globally-fresh binder
//! names are abstracted but every free symbol must match), and the abstain
//! paths (datatypes / ite / dependent / higher-order) are confirmed to refuse
//! the **whole query** — never a partial assertion set.

use adsmt_core::{Kind, Term as CTerm, Type as CType, Var as CVar};
use adsmt_ir_lower::{LowerError, lower};
use adsmt_ir_smtlib::elaborate;

/// Lower a script's goals, expecting success.
fn lower_ok(src: &str) -> Vec<CTerm> {
    let e = elaborate(src).expect("elaborates");
    lower(&e.env, &e.goals).expect("lowers").goals
}

/// Lower a script's goals, expecting a whole-query abstain.
fn lower_abstains(src: &str) -> LowerError {
    let e = elaborate(src).expect("elaborates");
    match lower(&e.env, &e.goals) {
        Err(err) => err,
        Ok(l) => panic!("expected an abstain, lowered to {} goals", l.goals.len()),
    }
}

fn sort(name: &str) -> CType {
    CType::const_(name, Kind::Type)
}

/// A representative EUF + propositional + quantifier script lowers; every goal
/// is a `Bool` term.
#[test]
fn euf_quantifier_script_lowers() {
    let src = r#"
        (declare-sort S 0)
        (declare-const a S) (declare-const b S)
        (declare-fun f (S) S)
        (declare-fun p (S) Bool)
        (declare-const q Bool)
        (assert (=> (= a b) (= (f a) (f b))))
        (assert (and (p a) (or q (not (p b)))))
        (assert (forall ((x S)) (=> (p x) (= (f x) x))))
        (assert (exists ((x S)) (= (f x) a)))
    "#;
    let goals = lower_ok(src);
    assert_eq!(goals.len(), 4);
    for g in &goals {
        assert_eq!(g.type_of(), CType::bool_(), "each goal is Bool: {g}");
    }
}

/// Propositional fidelity: `(=> (and p q) (or p q))` lowers structurally to
/// `mk_imp(mk_and p q, mk_or p q)` (no binders → exact `alpha_eq`).
#[test]
fn propositional_fidelity() {
    let src = "(declare-const p Bool) (declare-const q Bool) \
               (assert (=> (and p q) (or p q)))";
    let g = &lower_ok(src)[0];
    // Declared SMT symbols lower to free `Var`s — the native `convert_symbol`
    // representation (only literals / datatype constructors are `Const`).
    let p = CTerm::var("p", CType::bool_());
    let q = CTerm::var("q", CType::bool_());
    let lhs = CTerm::mk_and(p.clone(), q.clone()).unwrap();
    let rhs = CTerm::mk_or(p, q).unwrap();
    let expect = CTerm::mk_imp(lhs, rhs).unwrap();
    assert!(g.alpha_eq(&expect), "got {g}, want {expect}");
}

/// `forall` fidelity: `(forall ((x S)) (= x a))` lowers to `∀v:S. v = a` — the
/// bound var is abstracted by `alpha_eq`, the free `a` must match.
#[test]
fn forall_fidelity() {
    let src = "(declare-sort S 0) (declare-const a S) \
               (assert (forall ((x S)) (= x a)))";
    let g = &lower_ok(src)[0];
    let s = sort("S");
    let v = CVar { name: "v".into(), ty: s.clone() };
    let body = CTerm::mk_eq(CTerm::var("v", s.clone()), CTerm::var("a", s)).unwrap();
    let expect = CTerm::mk_forall(v, body).unwrap();
    assert!(g.alpha_eq(&expect), "got {g}, want {expect}");
}

/// `exists` fidelity: `(exists ((x S)) (p x))` lowers to `∃v:S. p v`.
#[test]
fn exists_fidelity() {
    let src = "(declare-sort S 0) (declare-fun p (S) Bool) \
               (assert (exists ((x S)) (p x)))";
    let g = &lower_ok(src)[0];
    let s = sort("S");
    let p_ty = CType::fun(s.clone(), CType::bool_()).unwrap();
    let v = CVar { name: "v".into(), ty: s.clone() };
    let body = CTerm::app(CTerm::var("p", p_ty), CTerm::var("v", s)).unwrap();
    let expect = CTerm::mk_exists(v, body).unwrap();
    assert!(g.alpha_eq(&expect), "got {g}, want {expect}");
}

/// EUF structural application fidelity: `(= (f a) b)` lowers to `f(a) = b` with
/// `f : S -> S` an uninterpreted target function.
#[test]
fn euf_application_fidelity() {
    let src = "(declare-sort S 0) (declare-const a S) (declare-const b S) \
               (declare-fun f (S) S) (assert (= (f a) b))";
    let g = &lower_ok(src)[0];
    let s = sort("S");
    let f_ty = CType::fun(s.clone(), s.clone()).unwrap();
    let fa = CTerm::app(CTerm::var("f", f_ty), CTerm::var("a", s.clone())).unwrap();
    let expect = CTerm::mk_eq(fa, CTerm::var("b", s)).unwrap();
    assert!(g.alpha_eq(&expect), "got {g}, want {expect}");
}

/// **Capture-safety (P0-3)**: nested same-named binders lower to *distinct*
/// target vars — the inner `x` shadows the outer, and the body's `(= x x)` must
/// reference the INNER one. `alpha_eq` against a hand-built nested `∀∀` with
/// the equality on the inner binder confirms no capture occurred.
#[test]
fn nested_shadowing_no_capture() {
    let src = "(declare-sort S 0) \
               (assert (forall ((x S)) (forall ((x S)) (= x x))))";
    let g = &lower_ok(src)[0];
    let s = sort("S");
    let outer = CVar { name: "u".into(), ty: s.clone() };
    let inner = CVar { name: "w".into(), ty: s.clone() };
    // body is `w = w` (the INNER binder), under `∀u. ∀w. ·`.
    let body = CTerm::mk_eq(CTerm::var("w", s.clone()), CTerm::var("w", s)).unwrap();
    let expect = CTerm::mk_forall(outer, CTerm::mk_forall(inner, body).unwrap()).unwrap();
    assert!(g.alpha_eq(&expect), "got {g}, want {expect}");
}

/// **Datatypes (M3-8b)**: an enum + a recursive datatype lower to engine
/// `DatatypeDecl`s (constructors / arities / finiteness), and a goal over their
/// constructors lowers as a structural term.
#[test]
fn datatypes_lower_to_decls() {
    let src = "(declare-datatype Color ((red) (green) (blue))) \
               (declare-datatype Nat ((zero) (succ (pred Nat)))) \
               (assert (= (succ zero) (succ zero)))";
    let e = elaborate(src).expect("elaborates");
    let l = lower(&e.env, &e.goals).expect("lowers");
    let color = l.datatypes.iter().find(|d| d.sort_name == "Color").expect("Color decl");
    assert_eq!(color.constructors, ["red", "green", "blue"]);
    assert!(color.is_finite, "an all-nullary enum is finite");
    let nat = l.datatypes.iter().find(|d| d.sort_name == "Nat").expect("Nat decl");
    assert_eq!(nat.constructors, ["zero", "succ"]);
    assert_eq!(nat.arities, [0, 1]);
    assert!(!nat.is_finite, "a recursive datatype is not finite");
    assert_eq!(l.goals.len(), 1);
}

/// **Bool-branch ite** lowers to the classical encoding `(p → q) ∧ (¬p → r)`.
#[test]
fn bool_ite_fidelity() {
    let src = "(declare-const p Bool) (declare-const q Bool) (declare-const r Bool) \
               (assert (ite p q r))";
    let g = &lower_ok(src)[0];
    let (p, q, r) = (
        CTerm::var("p", CType::bool_()),
        CTerm::var("q", CType::bool_()),
        CTerm::var("r", CType::bool_()),
    );
    let then_b = CTerm::mk_imp(p.clone(), q).unwrap();
    let else_b = CTerm::mk_imp(CTerm::mk_not(p).unwrap(), r).unwrap();
    let expect = CTerm::mk_and(then_b, else_b).unwrap();
    assert!(g.alpha_eq(&expect), "got {g}, want {expect}");
}

/// **Term-`ite` over a NON-Bool sort** is removed by atom duplication:
/// `(= (ite p a b) a)` ⟿ `(¬p ∨ (a=a)) ∧ (p ∨ (b=a))` (the verified
/// `(p→a=a) ∧ (¬p→b=a)`, in ∨/¬ form). See docs/design/TERM_ITE_LIFTING.md.
#[test]
fn non_bool_ite_lifts() {
    let src = "(declare-sort S 0) (declare-const a S) (declare-const b S) \
               (declare-const p Bool) (assert (= (ite p a b) a))";
    let g = &lower_ok(src)[0];
    let (p, a, b) = (
        CTerm::var("p", CType::bool_()),
        CTerm::var("a", sort("S")),
        CTerm::var("b", sort("S")),
    );
    let br_a = CTerm::mk_or(
        CTerm::mk_not(p.clone()).unwrap(),
        CTerm::mk_eq(a.clone(), a.clone()).unwrap(),
    )
    .unwrap();
    let br_b = CTerm::mk_or(p, CTerm::mk_eq(b, a).unwrap()).unwrap();
    let expect = CTerm::mk_and(br_a, br_b).unwrap();
    assert!(g.alpha_eq(&expect), "got {g}, want {expect}");
}

/// A **nested / arithmetic-context** term-ite lifts too: `(< (+ (ite p a b) 1) 5)`
/// over `Int` reaches the smallest enclosing atom, so the obligation lowers to a
/// pure-LIA formula instead of abstaining.
#[test]
fn nested_term_ite_in_arith_lifts() {
    let src = "(declare-const a Int) (declare-const b Int) (declare-const p Bool) \
               (assert (< (+ (ite p a b) 1) 5))";
    let g = &lower_ok(src)[0];
    assert_eq!(g.type_of(), CType::bool_(), "lifts to a Bool LIA formula: {g}");
}

/// **Under a binder (capture safety)**: `∀x. (ite (x>0) x (0−x)) ≥ 0` — the ite's
/// condition references the bound `x`, so lifting must keep it inside the `∀`
/// scope. The whole quantified obligation lowers to a `Bool` formula (no capture,
/// no abstain).
#[test]
fn quantified_term_ite_lifts_under_binder() {
    let src = "(assert (forall ((x Int)) (>= (ite (> x 0) x (- 0 x)) 0)))";
    let g = &lower_ok(src)[0];
    assert_eq!(g.type_of(), CType::bool_(), "lifts under the ∀ binder: {g}");
}

/// **All-or-nothing**: one lowerable goal + one genuinely-unlowerable goal (a
/// second-order `∀(T:Type₀)` — the faces cannot spell it since the `∀Bool`
/// case split landed, so it is built directly on the kernel) in the same
/// query → the WHOLE query abstains (the lowerable goal is not asserted in
/// isolation — dropping the other could flip the verdict).
#[test]
fn one_unlowerable_goal_abstains_the_whole_query() {
    use adsmt_ir::{Env, Term as K, postulate};
    let mut env = Env::new();
    postulate(&mut env, "true", K::prop()).expect("prelude true");
    let fine = K::cnst("true");
    let second_order = K::pi(K::type_(0), K::cnst("true")); // ∀(T:Type₀). ⊤
    match lower(&env, &[fine, second_order]) {
        Err(LowerError::Unlowerable(_)) => {}
        other => panic!("expected the whole-query abstain, got {other:?}"),
    }
}

/// The differential-caught false-`sat` (#395): `∀h:Bool. h = r` case-splits
/// into `(= ⊤ r) ∧ (= ⊥ r)`, whose Bool-literal `=`-atoms the bare engine's
/// UF treats opaquely (it has no built-in `true ≠ false` — the SAME shape as
/// the integer-literal fold) — the lowering now FOLDS them (`(= ⊤ φ) ⟿ φ`,
/// `(= ⊥ φ) ⟿ ¬φ`), so the query grounds to the propositional `r ∧ ¬r`.
#[test]
fn bool_case_split_folds_literal_equalities() {
    let src = "(declare-const r Bool) (assert (forall ((h Bool)) (= h r)))";
    let g = &lower_ok(src)[0];
    let r = CTerm::var("r", CType::bool_());
    let expect = CTerm::mk_and(r.clone(), CTerm::mk_not(r).unwrap()).unwrap();
    assert!(g.alpha_eq(&expect), "got {g}, want {expect}");
}

/// **The former P1 gap, now CLOSED (#395)**: a quantifier over `Bool` (kernel
/// `Pi(Sort(Prop), ·)` — the face's `Bool`↦`Prop` collapse) lowers as the
/// classical finite case split `φ[⊤] ∧ φ[⊥]` — a logical equivalence in the
/// two-valued target, polarity-safe in hypothesis and goal position alike —
/// instead of the old conservative whole-query abstain. The split ELIMINATES
/// the quantifier AND constant-folds the injected literals through the
/// halves (the engine's CNF reads a literal in a connective position as a
/// FREE atom), so the excluded-middle tautology grounds all the way to `⊤`.
#[test]
fn bool_quantifier_case_splits_classically() {
    let src = "(assert (forall ((h Bool)) (or h (not h))))";
    let g = &lower_ok(src)[0];
    assert!(g.is_true_const(), "⊤∨¬⊤ ∧ ⊥∨¬⊥ folds to ⊤, got {g}");
}

/// The second differential-caught false-`sat` shape (#395): `∀h:Bool. h ⇒ p`
/// — the face spells `=>` as a nested proof-binder `Π`, so the implication is
/// built OUTSIDE the connective arms; only the recursive post-fold sees it.
/// `(⊤⇒p) ∧ (⊥⇒p)` must ground to `p` (a literal surviving inside `=>` is
/// read by the engine as a free atom — assigning it false satisfies the
/// implication vacuously).
#[test]
fn bool_case_split_folds_implications() {
    let src = "(declare-const p Bool) (assert (forall ((h Bool)) (=> h p)))";
    let g = &lower_ok(src)[0];
    let expect = CTerm::var("p", CType::bool_());
    assert!(g.alpha_eq(&expect), "got {g}, want {expect}");
}

/// **Arithmetic fidelity (Int)**: `(< (+ x y) 10)` lowers to the engine's
/// arith-theory term — the SMT-LIB operator const names (`+`, `<`) over **`Var`**
/// operands and a **`Const`** numeral — *identical* to the native parser's
/// output, so the engine's LIA theory claims it and the verdict-differential
/// agrees. (The `Var` operand is load-bearing: `LinArith::parse_comparison`
/// requires it.)
#[test]
fn arith_fidelity() {
    let src = "(declare-const x Int) (declare-const y Int) \
               (assert (< (+ x y) 10))";
    let g = &lower_ok(src)[0];
    let int = sort("Int");
    let add_ty =
        CType::fun(int.clone(), CType::fun(int.clone(), int.clone()).unwrap()).unwrap();
    let lt_ty =
        CType::fun(int.clone(), CType::fun(int.clone(), CType::bool_()).unwrap()).unwrap();
    let sum = CTerm::app(
        CTerm::app(CTerm::const_("+", add_ty), CTerm::var("x", int.clone())).unwrap(),
        CTerm::var("y", int.clone()),
    )
    .unwrap();
    let expect = CTerm::app(
        CTerm::app(CTerm::const_("<", lt_ty), sum).unwrap(),
        CTerm::const_("10", int),
    )
    .unwrap();
    assert!(g.alpha_eq(&expect), "got {g}, want {expect}");
}

/// **Arithmetic fidelity (Real)**: `(< r 1.5)` lowers with the same operator
/// name over the `Real` sort and a `Real` numeral `Const` — proving the Real
/// path is faithful independent of the bare engine's LRA literal-parsing
/// completeness (which the unit `solve.rs` gate therefore does not exercise).
#[test]
fn real_arith_fidelity() {
    let src = "(declare-const r Real) (assert (< r 1.5))";
    let g = &lower_ok(src)[0];
    let real = sort("Real");
    let lt_ty =
        CType::fun(real.clone(), CType::fun(real.clone(), CType::bool_()).unwrap()).unwrap();
    let expect = CTerm::app(
        CTerm::app(CTerm::const_("<", lt_ty), CTerm::var("r", real.clone())).unwrap(),
        CTerm::const_("1.5", real),
    )
    .unwrap();
    assert!(g.alpha_eq(&expect), "got {g}, want {expect}");
}

/// A `def` (non-recursive) is δ-unfolded (inlined) at lowering: `(define-fun id
/// ((x S)) S x)` then `(= (id a) a)` lowers as `a = a` (the def disappears).
#[test]
fn nonrecursive_def_inlines() {
    let src = "(declare-sort S 0) (declare-const a S) \
               (define-fun id ((x S)) S x) (assert (= (id a) a))";
    let g = &lower_ok(src)[0];
    let s = sort("S");
    let a = CTerm::var("a", s);
    let expect = CTerm::mk_eq(a.clone(), a).unwrap();
    assert!(g.alpha_eq(&expect), "got {g}, want {expect}");
}

/// `Nat.add`/`Nat.mul`/`WNat.add`/`WNat.mul` and `nat2real`/`wnat2real` are
/// names of the lu-kb prelude only. SMT-LIB does not reserve them, so a script
/// may declare them at any type — and they are then that script's
/// uninterpreted functions, never read as `+`, `*` or `to_real` on the
/// strength of the spelling.
#[test]
fn a_user_symbol_spelled_like_a_lukb_prelude_operator_stays_uninterpreted() {
    for name in ["Nat.add", "Nat.mul", "WNat.add", "WNat.mul"] {
        let src = format!(
            "(declare-fun {name} (Int Int) Int) (declare-const a Int) (declare-const b Int) \
             (assert (= ({name} a b) ({name} b a)))"
        );
        let s = format!("{:?}", lower_ok(&src)[0]);
        assert!(s.contains(&format!("\"{name}\"")), "`{name}` kept as the user's function: {s}");
        assert!(!s.contains("\"+\"") && !s.contains("\"*\""), "`{name}` not read as arithmetic: {s}");
    }
    for name in ["nat2real", "wnat2real"] {
        let src = format!(
            "(declare-fun {name} (Int) Real) (declare-const a Int) (assert (< ({name} a) 1.5))"
        );
        let s = format!("{:?}", lower_ok(&src)[0]);
        assert!(s.contains(&format!("\"{name}\"")), "`{name}` kept as the user's function: {s}");
        assert!(!s.contains("\"to_real\""), "`{name}` not read as the coercion: {s}");
    }
}
