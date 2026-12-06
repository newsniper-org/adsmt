//! End-to-end **verdict** check through the real pipeline (the per-slice
//! landing gate, DESIGN.md §5.1 P2): real SMT-LIB → the `adsmt-ir-smtlib` face
//! → a checked kernel `Env` → `lower` → adsmt-core `Bool` terms → the real
//! `adsmt-engine::Solver` → a `SatResult`. This proves the lowered terms are
//! actually solver-consumable AND verdict-correct on known cases — not merely
//! structurally well-formed (the "round-trip through the real producer" rule).

use adsmt_engine::{SatResult, Solver};
use adsmt_ir::{Env, Term};
use adsmt_ir_lower::lower;
use adsmt_ir_smtlib::elaborate;

/// Drive the whole pipeline and return the solver's verdict.
fn verdict(src: &str) -> SatResult {
    let e = elaborate(src).expect("elaborates");
    let lowered = lower(&e.env, &e.goals).expect("lowers");
    let sat_unreliable = lowered.bound_skipped_any();
    let mut s = Solver::new();
    for d in lowered.datatypes {
        assert!(s.declare_datatype(d), "engine accepts the datatype declaration");
    }
    for g in lowered.goals.into_iter().chain(lowered.extra_hyps).chain(lowered.range_axioms) {
        s.assert(g);
    }
    match s.check_sat() {
        // A skipped lower bound makes the lowered query WEAKER than the
        // kernel's: its `sat` is not a model (see `Lowered::bound_skipped`).
        SatResult::Sat { .. } if sat_unreliable => {
            SatResult::Unknown { reason: "a lower bound under a binder was skipped".into() }
        }
        r => r,
    }
}

/// EUF congruence: `a = b` but `f(a) ≠ f(b)` is **unsat** — the lowered
/// uninterpreted-function terms drive the engine's congruence closure.
#[test]
fn euf_congruence_unsat() {
    let src = "(declare-sort S 0) (declare-const a S) (declare-const b S) \
               (declare-fun f (S) S) \
               (assert (= a b)) (assert (not (= (f a) (f b))))";
    assert!(matches!(verdict(src), SatResult::Unsat { .. }), "expected unsat");
}

/// Propositional contradiction `p ∧ ¬p` is **unsat**.
#[test]
fn propositional_unsat() {
    let src = "(declare-const p Bool) (assert p) (assert (not p))";
    assert!(matches!(verdict(src), SatResult::Unsat { .. }), "expected unsat");
}

/// A satisfiable propositional query `p ∨ q` is **sat**.
#[test]
fn propositional_sat() {
    let src = "(declare-const p Bool) (declare-const q Bool) (assert (or p q))";
    assert!(matches!(verdict(src), SatResult::Sat { .. }), "expected sat");
}

/// **Term-`ite` lowering (verdict)**: `(ite p 1 2) = 1 ∧ ¬p` is **unsat** — with
/// `¬p` the ite is `2`, so `2 = 1` contradicts. Exercises the atom-duplication
/// term-ite lift end-to-end (z3-confirmed unsat). See TERM_ITE_LIFTING.md.
#[test]
fn term_ite_unsat() {
    let src = "(declare-const p Bool) \
               (assert (= (ite p 1 2) 1)) (assert (not p))";
    assert!(matches!(verdict(src), SatResult::Unsat { .. }), "expected unsat");
}

/// **Soundness guard**: `(ite p 1 2) = 1` alone is **sat** (`p` true) — the lift
/// must not over-constrain into a spurious unsat (z3-confirmed sat).
#[test]
fn term_ite_sat() {
    let src = "(declare-const p Bool) (assert (= (ite p 1 2) 1))";
    assert!(matches!(verdict(src), SatResult::Sat { .. }), "expected sat");
}

/// **Nested term-ites** lift innermost-first: `(ite p (ite q 1 2) 3) = 3 ∧ p` is
/// **unsat** — `p` forces the value into `{1,2}`, never `3` (z3-confirmed unsat).
#[test]
fn nested_term_ite_unsat() {
    let src = "(declare-const p Bool) (declare-const q Bool) \
               (assert (= (ite p (ite q 1 2) 3) 3)) (assert p)";
    assert!(matches!(verdict(src), SatResult::Unsat { .. }), "expected unsat");
}

/// **`let`-blocked nested term-ite** (the #403 corpus residual): a `let`
/// binding inside an ite branch hides the nested ite from the hoist descent —
/// the skeleton ζ/β-inline surfaces it. With `p`, the value is
/// `(ite (< x 5) x 5)`, which is `< 5` in the first branch and `5` in the
/// second — never `7` (z3-confirmed unsat). (The `let` value is a bare var so
/// the post-lift atoms stay in the fragment the bare LinArith claims — the
/// verdict pins the LIFT, not compound-term normalization.)
#[test]
fn let_blocked_nested_term_ite_unsat() {
    let src = "(declare-const p Bool) (declare-const x Int) \
               (assert (= (ite p (let ((y x)) (ite (< y 5) y 5)) 0) 7)) (assert p)";
    assert!(matches!(verdict(src), SatResult::Unsat { .. }), "expected unsat");
}

/// The **sat** control for the `let`-blocked lift: asking for `4` instead is
/// satisfiable (`x = 4 < 5`) — the inline + lift does not over-constrain into
/// a spurious unsat (z3-confirmed sat).
#[test]
fn let_blocked_nested_term_ite_sat() {
    let src = "(declare-const p Bool) (declare-const x Int) \
               (assert (= (ite p (let ((y x)) (ite (< y 5) y 5)) 0) 4)) (assert p)";
    assert!(matches!(verdict(src), SatResult::Sat { .. }), "expected sat");
}

/// A satisfiable EUF query (`a = b` alone) is **sat** — a sanity check that the
/// lowering does not over-constrain into a spurious unsat.
#[test]
fn euf_sat() {
    let src = "(declare-sort S 0) (declare-const a S) (declare-const b S) \
               (assert (= a b))";
    assert!(matches!(verdict(src), SatResult::Sat { .. }), "expected sat");
}

/// **Datatype constructor disjointness**: distinct enum constructors are
/// unequal, so `(= red green)` is **unsat** (the engine's `Datatypes` theory).
#[test]
fn enum_disjointness_unsat() {
    let src = "(declare-datatype Color ((red) (green) (blue))) (assert (= red green))";
    assert!(matches!(verdict(src), SatResult::Unsat { .. }), "expected unsat");
}

/// Distinct enum constructors are mutually distinct values, so
/// `(distinct red green blue)` is **sat**.
#[test]
fn enum_distinct_sat() {
    let src = "(declare-datatype Color ((red) (green) (blue))) \
               (assert (distinct red green blue))";
    assert!(matches!(verdict(src), SatResult::Sat { .. }), "expected sat");
}

/// **Recursive datatype disjointness**: `succ`-applications and `zero` are
/// different constructors, so `(= (succ zero) zero)` is **unsat**.
#[test]
fn recursive_datatype_disjointness_unsat() {
    let src = "(declare-datatype Nat ((zero) (succ (pred Nat)))) \
               (assert (= (succ zero) zero))";
    assert!(matches!(verdict(src), SatResult::Unsat { .. }), "expected unsat");
}

/// **Bool-ite end-to-end**: `(ite p q r)` encodes to `(p→q) ∧ (¬p→r)`; with
/// `p`, `¬q`, `r` it is **sat** (the else branch is irrelevant when `p`), but
/// adding `¬q` while asserting the ite and `p` forces `q` → **unsat**.
#[test]
fn bool_ite_unsat() {
    let src = "(declare-const p Bool) (declare-const q Bool) (declare-const r Bool) \
               (assert (ite p q r)) (assert p) (assert (not q))";
    assert!(matches!(verdict(src), SatResult::Unsat { .. }), "expected unsat");
}

// ── arithmetic: the linear Int core → the engine's LIA theory ────────────
// The lowered operator terms are byte-identical to what the native SMT-LIB
// parser emits (`+`/`<`/… const names over `Var` operands), so the engine
// treats them identically (the term-level fidelity, incl. Real, is checked in
// `tests/lower.rs::arith_fidelity` / `real_arith_fidelity`).
//
// NB the BARE `Solver::new()` path here decides exactly the fragment `LinArith`
// claims directly — `(op var literal)` comparisons and their sums — PLUS any
// **ground** arithmetic / (dis)equality / comparison, which the lowering itself
// constant-folds (`(+ 2 1)`→`3`, `(= 4 3)`→`false`, `(< 4 3)`→`false`) so the
// bare engine never sees a lit-vs-lit atom its UF would merge unsoundly (the
// `4 ≠ 3` false-`sat` the #317 differential found; see `lower::as_int_lit`).
// Re-orientation of a NON-ground comparison (`5 < x`, literal-on-the-left with a
// free var), Real-decimal literals, and unsat-via-OxiZ-delegation remain the
// native lu-smt CLI's preprocessing / fallback, exercised at the full-pipeline
// differential, not at this unit gate.

/// Linear Int entailment `x>0 ∧ y>0 ⊢ x+y>0`: asserting the hypotheses with the
/// **negated** goal is unsat (the lowered `+` / `>` drive the simplex).
#[test]
fn int_linear_entailment_unsat() {
    let src = "(declare-const x Int) (declare-const y Int) \
               (assert (> x 0)) (assert (> y 0)) (assert (not (> (+ x y) 0)))";
    assert!(matches!(verdict(src), SatResult::Unsat { .. }), "expected unsat");
}

/// The same hypotheses **without** the negated goal stay sat (no over-constraint
/// into a spurious unsat — the arith path does not falsely contradict).
#[test]
fn int_arith_sat() {
    let src = "(declare-const x Int) (declare-const y Int) \
               (assert (> x 0)) (assert (> y 0))";
    assert!(matches!(verdict(src), SatResult::Sat { .. }), "expected sat");
}

/// A contradictory bound box `x>5 ∧ x<3` is unsat (canonical `(op var literal)`
/// comparisons the bare LinArith claims directly).
#[test]
fn int_bound_box_unsat() {
    let src = "(declare-const x Int) (assert (> x 5)) (assert (< x 3))";
    assert!(matches!(verdict(src), SatResult::Unsat { .. }), "expected unsat");
}

// ── ground constant-fold (the #317 differential gate: the bare engine merges
// two distinct integer-literal `Const`s in UF — it has no built-in `4 ≠ 3`,
// `LinArith::assert` `Ignored`s a lit-vs-lit `=` — so the lowering DECIDES a
// ground literal (dis)equality / arithmetic / comparison itself).

/// A false ground literal equality `(= 4 3)` is **unsat** — WITHOUT the fold
/// the bare engine's UF merges the two numerals into a spurious `sat`.
#[test]
fn ground_literal_eq_unsat() {
    let src = "(assert (= 4 3))";
    assert!(matches!(verdict(src), SatResult::Unsat { .. }), "expected unsat");
}

/// A false ground equality over nested arithmetic `(= (+ 2 1) 4)` folds bottom-up
/// (`(+ 2 1)`→`3`, then `(= 3 4)`→`false`) → **unsat**.
#[test]
fn ground_arith_eq_unsat() {
    let src = "(assert (= (+ 2 1) 4))";
    assert!(matches!(verdict(src), SatResult::Unsat { .. }), "expected unsat");
}

/// A true ground equality `(= (* 2 3) 6)` folds to `true` → **sat** (no
/// over-fold into a spurious unsat).
#[test]
fn ground_arith_eq_sat() {
    let src = "(assert (= (* 2 3) 6))";
    assert!(matches!(verdict(src), SatResult::Sat { .. }), "expected sat");
}

/// A false ground comparison `(< 4 3)` folds to `false` → **unsat** (the bare
/// LinArith does not claim a literal-on-the-left comparison, so without the fold
/// this was a sound-but-incomplete `unknown`).
#[test]
fn ground_comparison_unsat() {
    let src = "(assert (< 4 3))";
    assert!(matches!(verdict(src), SatResult::Unsat { .. }), "expected unsat");
}

/// A ground unary-minus comparison `(>= (- 0 2) 0)` folds (`(- 0 2)`→`-2`, then
/// `(>= -2 0)`→`false`) → **unsat**; exercises the negative-literal fold path.
#[test]
fn ground_neg_comparison_unsat() {
    let src = "(assert (>= (- 0 2) 0))";
    assert!(matches!(verdict(src), SatResult::Unsat { .. }), "expected unsat");
}

/// A folded literal still composes with a free variable: `(< i (+ 1 1)) ∧ (> i 5)`
/// is **unsat** — `(+ 1 1)` folds to `2`, leaving the canonical `(< i 2)` the
/// bare LinArith claims against `(> i 5)`.
#[test]
fn folded_literal_composes_with_var_unsat() {
    let src = "(declare-const i Int) (assert (< i (+ 1 1))) (assert (> i 5))";
    assert!(matches!(verdict(src), SatResult::Unsat { .. }), "expected unsat");
}

// ── datatype `match` lowering (the tester+selector+∧⇒ encoding) ──────────
// The SMT-LIB face does not yet emit `match`, so these hand-build the kernel
// `Match` term against a face-elaborated `Env` (Nat + a free `x`), then lower
// + solve end-to-end — the encoding `⋀_j (x = c_j(sel(x)) ⇒ minor_j[sel])`
// drives the engine's selector-reduction + constructor-disjointness.

fn nat_env() -> Env {
    elaborate("(declare-datatype Nat ((zero) (succ (pred Nat)))) (declare-const x Nat)")
        .expect("elaborates")
        .env
}
fn nat() -> Term {
    Term::cnst("Nat")
}
fn zero() -> Term {
    Term::cnst("zero")
}
fn eq_nat(a: Term, b: Term) -> Term {
    Term::apps(Term::cnst("="), [nat(), a, b])
}

/// `match x with zero => true | succ n => (n = zero)` — a Bool-valued (Prop)
/// case analysis on `x : Nat`.
fn bool_match() -> Term {
    let motive = Term::lam(nat(), Term::prop()); // λ_:Nat. Prop
    let minor_zero = Term::cnst("true"); // : Prop
    let minor_succ = Term::lam(nat(), eq_nat(Term::bound(0), zero())); // λn. n = zero
    Term::mtch("Nat", motive, vec![minor_zero, minor_succ], Term::cnst("x"))
}

/// **Fidelity**: a Bool-valued match lowers to the equality-tester + selector +
/// conjunction-of-implications encoding `⋀_j (x = c_j(sel(x)) ⇒ minor_j[sel])`.
/// (This is the *sound* first-order form — z3 agrees the resulting formulas are
/// decidable, and the engine now DECIDES them: its datatype theory reduces a
/// selector both on a *literal* `sel(C(..))` AND on `sel(x)` with `x` congruent
/// to a constructor (`congruent_selector_reductions`), so the once-gating
/// spurious-sat case `x = succ zero ∧ pred x ≠ zero` is correctly `unsat`. The
/// end-to-end `match` verdict is exercised by
/// `match_reaches_a_sound_unsat_through_selector_congruence` below.)
#[test]
fn match_lowers_to_tester_selector_encoding() {
    let env = nat_env();
    let lowered = lower(&env, &[bool_match()]).expect("lowers");
    assert_eq!(lowered.goals.len(), 1);
    let s = format!("{}", lowered.goals[0]);
    // The zero clause `(=> (= x zero) true)` is a tautology, so the
    // whole-formula literal fold (#395) erases it — the lowered goal is
    // exactly the surviving succ clause (semantically identical, and the
    // engine no longer sees the literal `true` as a free atom).
    assert!(!s.contains("true"), "the tautological zero clause folds away: {s}");
    assert!(s.contains("x = succ (!sel0.succ x)"), "succ tester via equality + selector: {s}");
    assert!(s.contains("!sel0.succ x = zero"), "succ branch reads the field via the selector: {s}");
}

/// A **data-valued** match (`match x with zero => zero | succ n => n : Nat`)
/// embedded in an atom skeleton now lowers via tester/selector ite chain.
#[test]
fn data_valued_match_lowers_and_solves() {
    let env = nat_env();
    let dm = Term::mtch(
        "Nat",
        Term::lam(nat(), nat()), // λ_:Nat. Nat — data-valued motive
        vec![zero(), Term::lam(nat(), Term::bound(0))],
        Term::cnst("x"),
    );
    let goals = [eq_nat(dm, zero())]; // embed in a Bool goal to exercise the whole-query path
    assert!(lower(&env, &goals).is_ok(), "a data-valued match in an atom skeleton lowers successfully");
}

// ── datatype `match` VERDICT (the #325 chokepoint, now decided) ──────────
// The lowering tests above check the encoding SHAPE; these drive the real
// engine to a verdict. The match-lowered selectors reduce **through congruence**
// (`x ~ succ zero ⟹ sel(x)=zero`), so a `match` query combined with a
// constructor equality reaches a SOUND verdict — the engine spurious-sat gap the
// `match` completeness was once gated on (`x=succ zero ∧ pred x≠zero` wrongly
// `sat`) is closed.

fn succ(a: Term) -> Term {
    Term::app(Term::cnst("succ"), a)
}
fn kernel_verdict(env: &Env, goals: &[Term]) -> SatResult {
    let lowered = lower(env, goals).expect("lowers");
    let mut s = Solver::new();
    for d in lowered.datatypes {
        assert!(s.declare_datatype(d), "engine accepts the datatype declaration");
    }
    for g in lowered.goals {
        s.assert(g);
    }
    s.check_sat()
}

/// `x = succ zero ∧ (match x with zero => true | succ n => n ≠ zero)` is
/// **unsat**: the selector reduces through the congruence `x ~ succ zero` to
/// `sel(x) = zero`, so the `succ` branch is `zero ≠ zero` (false) under the
/// (true) tester — the match cannot hold. This is the verdict the `match`
/// completeness was gated on.
#[test]
fn match_reaches_a_sound_unsat_through_selector_congruence() {
    let env = nat_env();
    let match_ne = Term::mtch(
        "Nat",
        Term::lam(nat(), Term::prop()),
        vec![
            Term::cnst("true"),
            Term::lam(nat(), Term::app(Term::cnst("not"), eq_nat(Term::bound(0), zero()))),
        ],
        Term::cnst("x"),
    );
    let goals = [eq_nat(Term::cnst("x"), succ(zero())), match_ne];
    assert!(matches!(kernel_verdict(&env, &goals), SatResult::Unsat { .. }), "expected unsat");
}

/// The companion **sat** control: `x = succ zero ∧ (match … | succ n => n = zero)`
/// is satisfiable (the `succ` branch `zero = zero` holds) — the selector
/// reduction does not over-constrain into a spurious unsat.
#[test]
fn match_stays_sat_when_consistent() {
    let env = nat_env();
    let match_eq = Term::mtch(
        "Nat",
        Term::lam(nat(), Term::prop()),
        vec![Term::cnst("true"), Term::lam(nat(), eq_nat(Term::bound(0), zero()))],
        Term::cnst("x"),
    );
    let goals = [eq_nat(Term::cnst("x"), succ(zero())), match_eq];
    assert!(matches!(kernel_verdict(&env, &goals), SatResult::Sat { .. }), "expected sat");
}

// ── #403: field-selector APPLICATIONS (the canonical `!sel{i}.{ctor}` head) ──
// The lukb face rewrites a surface field application `pred(x)` onto the
// canonical positional selector `!sel0.succ(x)`; `try_selector` lowers that
// head as a `Const` leaf (the `lower_match` idiom). These drive the same
// congruence verdict as the `match` tests — through the DIRECT selector
// application rather than the match encoding.

fn sel0_of_succ(a: Term) -> Term {
    Term::app(Term::cnst("!sel0.succ"), a)
}

/// `x = succ zero ∧ !sel0.succ(x) ≠ zero` is **unsat** — the selector reduces
/// through the congruence `x ~ succ zero` (the #330 gate), exactly as in the
/// match encoding. A `Var`-leaf mis-lowering would leave the selector an
/// uninterpreted function and read `sat` here, so this verdict also pins the
/// `Const`-leaf choice.
#[test]
fn selector_application_reaches_a_sound_unsat_through_congruence() {
    let env = nat_env();
    let goals = [
        eq_nat(Term::cnst("x"), succ(zero())),
        Term::app(Term::cnst("not"), eq_nat(sel0_of_succ(Term::cnst("x")), zero())),
    ];
    assert!(matches!(kernel_verdict(&env, &goals), SatResult::Unsat { .. }), "expected unsat");
}

/// The **sat** control: `!sel0.succ(x) = zero` alone is satisfiable (`x = zero`
/// leaves the selector unconstrained; `x = succ zero` satisfies it directly) —
/// the selector dispatch does not over-constrain into a spurious unsat.
#[test]
fn selector_application_stays_sat_when_consistent() {
    let env = nat_env();
    let goals = [eq_nat(sel0_of_succ(Term::cnst("x")), zero())];
    assert!(matches!(kernel_verdict(&env, &goals), SatResult::Sat { .. }), "expected sat");
}

/// Fidelity: the canonical selector head lowers as an APPLICATION to the
/// lowered argument (the engine-recognized `!sel{i}.{ctor}` spelling).
#[test]
fn selector_application_lowers_to_the_canonical_application() {
    let env = nat_env();
    let lowered =
        lower(&env, &[eq_nat(sel0_of_succ(Term::cnst("x")), zero())]).expect("lowers");
    assert_eq!(lowered.goals.len(), 1);
    let s = format!("{}", lowered.goals[0]);
    assert!(s.contains("!sel0.succ x"), "the canonical selector applies to x: {s}");
}

/// A NEAR-MISS spelling (`!sel01.succ` is NOT the canonical `!sel1.succ`) must
/// not silently alias onto a selector the engine declares — it falls through
/// to the generic dispatch (here: unknown function → a sound abstain).
#[test]
fn selector_near_miss_spelling_falls_through() {
    let env = nat_env();
    let goals =
        [eq_nat(Term::app(Term::cnst("!sel01.succ"), Term::cnst("x")), zero())];
    assert!(lower(&env, &goals).is_err(), "a near-miss selector name must not lower as a selector");
}

// ─────────────────────────────────────────────────────────────────────────────
// Randomized z3-differential for the term-`ite` lifting (soundness gate).
//
// Generates ground QF_LIA + Bool + `ite` obligations, runs each through the real
// `elaborate → lower → engine` pipeline AND through z3, and asserts the native
// verdict never CONTRADICTS z3 — in particular no spurious `unsat` (a lowering
// over-constraint) and no spurious `sat`. Ground so the native engine is
// decidable; `#[ignore]`d so the normal suite needs no z3 (run with
// `cargo test -p adsmt-ir-lower --test solve -- --ignored`). See
// [[feedback_z3_differential_for_unsat_trust]] + docs/design/TERM_ITE_LIFTING.md.

struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0 >> 16
    }
    fn upto(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

const INTS: [&str; 3] = ["a", "b", "c"];
const BOOLS: [&str; 2] = ["p", "q"];

fn gen_int(r: &mut Lcg, depth: u32) -> String {
    match r.upto(if depth == 0 { 2 } else { 5 }) {
        0 => INTS[r.upto(3) as usize].to_string(),
        1 => format!("{}", r.upto(7) as i64 - 3),
        2 => format!("(+ {} {})", gen_int(r, depth - 1), gen_int(r, depth - 1)),
        3 => format!("(- {} {})", gen_int(r, depth - 1), gen_int(r, depth - 1)),
        // the term-`ite` under test
        _ => format!(
            "(ite {} {} {})",
            gen_bool(r, depth - 1),
            gen_int(r, depth - 1),
            gen_int(r, depth - 1)
        ),
    }
}

fn gen_bool(r: &mut Lcg, depth: u32) -> String {
    match r.upto(if depth == 0 { 4 } else { 8 }) {
        0 => BOOLS[r.upto(2) as usize].to_string(),
        1 => format!("(< {} {})", gen_int(r, depth), gen_int(r, depth)),
        2 => format!("(= {} {})", gen_int(r, depth), gen_int(r, depth)),
        3 => format!("(> {} {})", gen_int(r, depth), gen_int(r, depth)),
        4 => format!("(and {} {})", gen_bool(r, depth - 1), gen_bool(r, depth - 1)),
        5 => format!("(or {} {})", gen_bool(r, depth - 1), gen_bool(r, depth - 1)),
        6 => format!("(not {})", gen_bool(r, depth - 1)),
        _ => format!(
            "(ite {} {} {})",
            gen_bool(r, depth - 1),
            gen_bool(r, depth - 1),
            gen_bool(r, depth - 1)
        ),
    }
}

fn z3_verdict(script: &str) -> Option<&'static str> {
    use std::io::Write;
    let mut child = std::process::Command::new("z3")
        .args(["-in"])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::null())
        .spawn()
        .ok()?;
    child.stdin.as_mut()?.write_all(script.as_bytes()).ok()?;
    let out = child.wait_with_output().ok()?;
    let s = String::from_utf8_lossy(&out.stdout);
    for line in s.lines() {
        match line.trim() {
            "unsat" => return Some("unsat"),
            "sat" => return Some("sat"),
            "unknown" => return Some("unknown"),
            _ => {}
        }
    }
    None
}

#[test]
#[ignore = "requires z3; run with --ignored"]
fn term_ite_z3_differential() {
    let decls = "(declare-const a Int)(declare-const b Int)(declare-const c Int)\
                 (declare-const p Bool)(declare-const q Bool)\n";
    let mut r = Lcg(0x1234_5678_9abc_def0);
    let (mut agree, mut native_unknown, mut z3_unknown, mut false_unsat, mut false_sat) =
        (0u32, 0u32, 0u32, 0u32, 0u32);
    for _ in 0..600 {
        let body = gen_bool(&mut r, 3);
        let script = format!("{decls}(assert {body})\n(check-sat)\n");
        // native pipeline (skip scripts the face rejects — not a soundness signal)
        let Ok(e) = elaborate(&script) else { continue };
        let Ok(lowered) = lower(&e.env, &e.goals) else {
            native_unknown += 1; // an abstain is a sound Unknown
            continue;
        };
        let mut s = Solver::new();
        for g in lowered.goals {
            s.assert(g);
        }
        let nat = match s.check_sat() {
            SatResult::Sat { .. } => "sat",
            SatResult::Unsat { .. } => "unsat",
            _ => {
                native_unknown += 1;
                continue;
            }
        };
        let Some(z) = z3_verdict(&script) else { continue };
        match (nat, z) {
            (_, "unknown") => z3_unknown += 1,
            ("unsat", "sat") => {
                false_unsat += 1;
                eprintln!("FALSE UNSAT:\n{script}");
            }
            ("sat", "unsat") => {
                false_sat += 1;
                eprintln!("FALSE SAT:\n{script}");
            }
            _ => agree += 1,
        }
    }
    eprintln!(
        "[ite differential] agree={agree} native-unknown={native_unknown} \
         z3-unknown={z3_unknown} FALSE_UNSAT={false_unsat} FALSE_SAT={false_sat}"
    );
    assert_eq!(false_unsat, 0, "term-ite lifting produced a spurious unsat");
    assert_eq!(false_sat, 0, "term-ite lifting produced a spurious sat");
    assert!(agree > 50, "differential exercised too few decided cases: {agree}");
}

// ── lowering must terminate even when a definition unfolds without bound ──
//
// Lowering `whnf`s every term, which δ-unfolds definitions. A single recursive
// `fn` is safe: it lowers to a kernel `Fix`, whose μ-rule refuses to unfold on
// a non-constructor argument. A MUTUALLY recursive group is a pair of plain
// `Def`s that reference each other, and nothing stopped them — `ev` unfolded to
// a `match` whose minor called `od`, which unfolded to a `match` whose minor
// called `ev`, forever. Measured: `ev(q) = ev(q)` — reflexivity — never
// returned; the `Int` twin, where the term-`ite` lifting duplicates the atom
// each round, blew up in width instead of depth and also never returned.

const MUTUAL_PEANO: &str = "data P = z | s(k: P)\n\
    rec fn ev(n: P): Bool = match n { z => true, s(k) => od(k) } \
    and fn od(n: P): Bool = match n { z => false, s(k) => ev(k) }\n";

const MUTUAL_INT: &str = "rec fn ev(n: Int): Bool = if n = 0 then true else od(n - 1) \
    and fn od(n: Int): Bool = if n = 0 then false else ev(n - 1)\n";

/// An opaque argument to a mutually recursive group must ABSTAIN, not hang.
#[test]
fn a_mutual_group_on_an_opaque_argument_terminates() {
    for src in [
        format!("{MUTUAL_PEANO}const q: P\ngoal: ev(q) = ev(q)\n"),
        format!("{MUTUAL_PEANO}const q: P\ngoal: ev(q) or not ev(q)\n"),
    ] {
        let e = adsmt_ir_lukb::elaborate(&src).expect("elaborates");
        // The verdict is not the point — TERMINATING is. Lowering is
        // all-or-nothing, so exceeding the budget is a sound abstain.
        let _ = adsmt_ir_lower::lower(&e.env, &e.goals);
    }
}

/// The `Int` twin no longer reaches lowering at all: `if n = 0` is not a
/// structural measure, so `define_mutual` refuses the group. That is the
/// earlier and better place to stop — the budget below is what caught it while
/// the group was still being admitted through the kernel's raw `declare`.
#[test]
fn a_non_structural_mutual_group_is_refused_before_lowering() {
    let src = format!("const k: Int\n{MUTUAL_INT}goal: ev(k) or not ev(k)\n");
    let msg = match adsmt_ir_lukb::elaborate(&src) {
        Err(e) => e.to_string(),
        Ok(_) => panic!("a group with no structural measure must be refused"),
    };
    assert!(msg.contains("structurally decreasing"), "{msg}");
}

/// Ground arguments still reduce and still decide — the budget must not cost
/// the cases that worked.
#[test]
fn a_mutual_group_on_ground_arguments_still_reduces() {
    for (src, want_closed) in [
        (format!("{MUTUAL_PEANO}goal: ev(z)\n"), true),
        (format!("{MUTUAL_PEANO}goal: ev(s(s(z)))\n"), true),
    ] {
        let e = adsmt_ir_lukb::elaborate(&src).expect("elaborates");
        let l = adsmt_ir_lower::lower(&e.env, &e.goals);
        assert_eq!(l.is_ok(), want_closed, "ground mutual recursion must lower: {src}");
    }
}

// ── inhabitation is a property of the whole declaration set ──────────────
//
// An empty CIC type must not become a non-empty SMT sort. The per-spec test
// that shipped asked only whether a constructor avoids the datatype's OWN
// name, so `data A = a(B) and B = b(A)` passed — `a`'s field is `B`, `b`'s is
// `A` — while the group has no value at all. Measured, that was wrong in both
// directions: `exists x: A. true` came back `unsat` (claimed VALID) and
// `forall x: A. false` came back `sat` (claimed refutable).

fn lowers(src: &str) -> bool {
    let e = adsmt_ir_lukb::elaborate(src).expect("elaborates");
    adsmt_ir_lower::lower(&e.env, &e.goals).is_ok()
}

#[test]
fn an_uninhabited_declaration_set_is_refused() {
    for src in [
        "data A = a(B) and B = b(A)\ngoal: exists x: A. true\n",
        "data A = a(B) and B = b(C) and C = c(A)\ngoal: exists x: A. true\n",
        "data Box = mk(next: Box)\nconst b: Box\ngoal: b = b\n",
        "data Void =\ngoal: forall x: Void. false\n",
    ] {
        assert!(!lowers(src), "an uninhabited type must not lower: {src}");
    }
}

#[test]
fn an_inhabited_declaration_set_still_lowers() {
    for src in [
        // The cycle is broken by a base case in ONE member — the whole group is
        // then inhabited, which a per-member test could not see either.
        "data A = leaf | a(B) and B = b(A)\nconst x: A\ngoal: x = x\n",
        "data Tree = node(kids: Forest) and Forest = nil | cons(hd: Tree, tl: Forest)\n\
         const t: Tree\ngoal: t = t\n",
        "data P = z | s(k: P)\nconst q: P\ngoal: q = q\n",
        "data L = nil | cons(hd: Int, tl: L)\nconst l: L\ngoal: l = l\n",
    ] {
        assert!(lowers(src), "an inhabited type must lower: {src}");
    }
}

// ── a refinement carrier is a property of TERMS, not only of names ───────
//
// The Nat/WNat collapse lowers the sort to `Int` and re-asserts `≥ 1`
// separately. It did so where a NAME is bound — a free constant, a quantifier
// binder — but a term of sort `Nat` is also MINTED wherever such a function or
// selector is applied, and those results carried no constraint at all.
// Measured, both contexts below are contradictory in CIC and each came back a
// fabricated countermodel (`sat`).

#[test]
fn a_nat_sorted_application_carries_its_positivity() {
    // The positivity is now available to the solver…
    for src in [
        "fn f(x: Int): Nat\nconst y: Int\ngoal: f(y) >= 1\n",
        "data P = mk(v: Nat)\nconst p: P\ngoal: v(p) >= 1\n",
    ] {
        let e = adsmt_ir_lukb::elaborate(src).expect("elaborates");
        let l = adsmt_ir_lower::lower(&e.env, &e.goals).expect("lowers");
        assert!(!l.extra_hyps.is_empty(), "positivity must be emitted: {src}");
    }
    // …and an `Int` result gets none, so this is not a blanket constraint.
    for src in [
        "fn h(x: Int): Int\nconst y: Int\ngoal: h(y) >= 1\n",
        "data Q = mk(w: Int)\nconst q: Q\ngoal: w(q) >= 1\n",
    ] {
        let e = adsmt_ir_lukb::elaborate(src).expect("elaborates");
        let l = adsmt_ir_lower::lower(&e.env, &e.goals).expect("lowers");
        assert!(l.extra_hyps.is_empty(), "no refinement, no hypothesis: {src}");
    }
}

/// **Soundness guard**: a script's own `Nat.add` is uninterpreted, so
/// `Nat.add(1, 2) ≠ 3` is **satisfiable** (z3 and cvc5 agree). Reading the
/// symbol as `+` because of its spelling would fold the atom to `3 ≠ 3` and
/// answer `unsat`.
#[test]
fn a_user_declared_nat_add_is_not_addition() {
    let src = "(declare-fun Nat.add (Int Int) Int) \
               (assert (not (= (Nat.add 1 2) 3)))";
    assert!(!matches!(verdict(src), SatResult::Unsat { .. }), "must not be unsat");
    let src = "(declare-fun Nat.mul (Int Int) Int) (declare-const a Int) \
               (assert (not (= (Nat.mul a 1) (Nat.mul 1 a))))";
    assert!(!matches!(verdict(src), SatResult::Unsat { .. }), "must not be unsat");
}
