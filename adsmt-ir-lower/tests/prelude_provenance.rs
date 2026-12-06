//! **Prelude provenance** — the lowering interprets a theory symbol only when
//! the kernel's own prelude installer admitted it, never on the strength of a
//! name (or a name plus a type).
//!
//! The lu-kb arithmetic prelude ([`adsmt_ir::theory::install_arith`]) reserves
//! `Nat`, `WNat`, the injections `nat2int`/`wnat2int`/`nat2wnat`/`nat2real`/
//! `wnat2real` and the closed operators `Nat.add`/`Nat.mul`/`WNat.add`/
//! `WNat.mul`, and the lowering gives them arithmetic meaning: the carriers
//! collapse to `Int` with a lower bound, the `Int`-internal injections are the
//! identity, the closed operators are `+`/`*`. The SMT-LIB face installs only
//! [`adsmt_ir::theory::install_int_real`], so ALL of those spellings are free
//! for an SMT-LIB script to declare — at exactly the prelude's types, too.
//! Recognising them by spelling (plus `Open` modality, plus type) read a
//! script's uninterpreted `Nat.add` as `+`, and its `nat2int` as the identity,
//! and answered `unsat` where z3 and cvc5 answer `sat`.
//!
//! Every script here is GENERATED: one per prelude symbol, declared at the
//! prelude's exact type over a user sort of the same spelling, asserting a
//! formula that is satisfiable in EUF but contradictory under the prelude's
//! reading; plus scripts that declare the whole family at once. Each goes
//! through the real pipeline (`adsmt_ir_smtlib::elaborate` → `lower` →
//! `Solver`, asserting `extra_hyps` as the production consumers do) and must
//! come back `sat` or `unknown` — never `unsat`.
//!
//! `ADSMT_DUMP_COLLISIONS=<dir>` writes each generated script (with
//! `(check-sat)`) to `<dir>/<name>.smt2`, so the SAME scripts can be decided by
//! z3/cvc5 out of band.

use adsmt_engine::{SatResult, Solver};
use adsmt_ir_lower::lower;
use adsmt_ir_smtlib::elaborate;

/// The real pipeline, as `examples/lower_solve.rs` runs it: goals AND the
/// lowering's `extra_hyps` and `range_axioms` are asserted, and a lowered query that skipped a
/// lower bound cannot report `sat`.
fn verdict(src: &str) -> &'static str {
    let Ok(e) = elaborate(src) else { return "face-error" };
    let Ok(lowered) = lower(&e.env, &e.goals) else { return "unlowerable" };
    let sat_unreliable = lowered.bound_skipped_any();
    let mut s = Solver::new();
    for d in lowered.datatypes {
        if !s.declare_datatype(d) {
            return "unknown";
        }
    }
    for g in lowered.goals.iter().chain(lowered.extra_hyps.iter()).chain(lowered.range_axioms.iter()) {
        s.assert(g.clone());
    }
    match s.check_sat() {
        SatResult::Sat { .. } if sat_unreliable => "unknown",
        SatResult::Sat { .. } => "sat",
        SatResult::Unsat { .. } => "unsat",
        _ => "unknown",
    }
}

/// The prelude symbols a user can declare on the SMT-LIB face, each with the
/// SMT-LIB declaration at the lu-kb prelude's exact type.
const FAMILY: &[(&str, &str)] = &[
    ("Nat", "(declare-sort Nat 0)"),
    ("WNat", "(declare-sort WNat 0)"),
    ("nat2int", "(declare-fun nat2int (Nat) Int)"),
    ("wnat2int", "(declare-fun wnat2int (WNat) Int)"),
    ("nat2wnat", "(declare-fun nat2wnat (Nat) WNat)"),
    ("nat2real", "(declare-fun nat2real (Nat) Real)"),
    ("wnat2real", "(declare-fun wnat2real (WNat) Real)"),
    ("Nat.add", "(declare-fun Nat.add (Nat Nat) Nat)"),
    ("Nat.mul", "(declare-fun Nat.mul (Nat Nat) Nat)"),
    ("WNat.add", "(declare-fun WNat.add (WNat WNat) WNat)"),
    ("WNat.mul", "(declare-fun WNat.mul (WNat WNat) WNat)"),
];

const CONSTS: &str = "(declare-const a Nat) (declare-const b Nat) (declare-const c Nat) \
                      (declare-const u WNat) (declare-const v WNat)";

/// For each symbol, assertions that are satisfiable when the symbol is an
/// uninterpreted function (z3: `sat`) and contradictory under the prelude's
/// reading. Each entry becomes its own script.
fn traps(sym: &str) -> Vec<&'static str> {
    match sym {
        // a finite domain: unsatisfiable once `Nat` is read as `Int ≥ 1`.
        "Nat" => vec!["(assert (forall ((x Nat)) (or (= x a) (= x b))))"],
        "WNat" => vec!["(assert (forall ((x WNat)) (or (= x u) (= x v))))"],
        "nat2int" => vec![
            "(assert (= (nat2int a) (nat2int b))) (assert (not (= a b)))",
            "(assert (= (nat2int a) 0))",
        ],
        "wnat2int" => vec!["(assert (< (wnat2int u) 0))"],
        "nat2wnat" => vec!["(assert (= (nat2wnat a) (nat2wnat b))) (assert (not (= a b)))"],
        "nat2real" => vec![
            "(assert (= (nat2real a) (nat2real b))) (assert (not (= a b)))",
            "(assert (= (nat2real a) 0.0))",
            "(assert (< (nat2real a) 0.5))",
        ],
        "wnat2real" => vec!["(assert (< (wnat2real u) 0.0))"],
        "Nat.add" => vec![
            "(assert (not (= (Nat.add a b) (Nat.add b a))))",
            "(assert (not (= (Nat.add (Nat.add a b) c) (Nat.add a (Nat.add b c)))))",
            "(assert (= (Nat.add a a) a))",
            "(assert (= (Nat.add a b) a))",
        ],
        "Nat.mul" => vec![
            "(assert (not (= (Nat.mul a b) (Nat.mul b a))))",
            "(assert (= (Nat.mul a b) a)) (assert (not (= b a))) (assert (not (= (Nat.mul b a) a)))",
        ],
        "WNat.add" => vec![
            "(assert (not (= (WNat.add u v) (WNat.add v u))))",
            "(assert (= (WNat.add u u) u)) (assert (not (= u v)))",
        ],
        "WNat.mul" => vec!["(assert (not (= (WNat.mul u v) (WNat.mul v u))))"],
        _ => unreachable!("{sym}"),
    }
}

/// The declarations a symbol's script needs: its own, plus the user sorts its
/// type mentions (always both, so the shared constants are in scope).
fn decls_for(sym: &str) -> String {
    let mut out = String::from("(declare-sort Nat 0) (declare-sort WNat 0) ");
    if sym != "Nat" && sym != "WNat" {
        let (_, d) = FAMILY.iter().find(|(n, _)| *n == sym).unwrap();
        out.push_str(d);
    }
    out
}

fn whole_family_decls() -> String {
    FAMILY.iter().map(|(_, d)| *d).collect::<Vec<_>>().join(" ")
}

/// Every generated script, `(name, source)`.
fn generated() -> Vec<(String, String)> {
    let mut out = Vec::new();
    for (sym, _) in FAMILY {
        for (i, trap) in traps(sym).into_iter().enumerate() {
            out.push((format!("one_{}_{i}", sym.replace('.', "_")), format!("{} {CONSTS} {trap}", decls_for(sym))));
        }
    }
    // The whole family declared at once: every trap of every symbol, one
    // script per trap, and one script with all of them.
    let fam = whole_family_decls();
    let mut all = String::new();
    for (sym, _) in FAMILY {
        for (i, trap) in traps(sym).into_iter().enumerate() {
            out.push((format!("family_{}_{i}", sym.replace('.', "_")), format!("{fam} {CONSTS} {trap}")));
        }
    }
    // A conjunction of traps that is itself satisfiable in EUF (no two
    // contradict each other): one per symbol, the first.
    for (sym, _) in FAMILY {
        all.push(' ');
        all.push_str(traps(sym)[0]);
    }
    out.push(("family_all".to_string(), format!("{fam} {CONSTS}{all}")));
    // The `(Int Int) Int` shapes the verifier also hit (no user sort at all).
    for (n, src) in [
        ("int_nat2int", "(declare-fun nat2int (Int) Int) (assert (not (= (nat2int 5) 5)))"),
        ("int_nat2int_eq7", "(declare-fun nat2int (Int) Int) (assert (= (nat2int 5) 7))"),
        ("int_wnat2int", "(declare-fun wnat2int (Int) Int) (assert (= (wnat2int 0) 1))"),
        (
            "int_nat2wnat",
            "(declare-fun nat2wnat (Int) Int) (declare-const x Int) (assert (not (= (nat2wnat x) x)))",
        ),
        ("int_natadd", "(declare-fun Nat.add (Int Int) Int) (assert (not (= (Nat.add 1 2) 3)))"),
    ] {
        out.push((n.to_string(), src.to_string()));
    }
    out
}

#[test]
fn no_user_symbol_spelled_like_the_lukb_prelude_is_interpreted() {
    let cases = generated();
    if let Some(dir) = std::env::var_os("ADSMT_DUMP_COLLISIONS") {
        let dir = std::path::PathBuf::from(dir);
        std::fs::create_dir_all(&dir).unwrap();
        for (name, src) in &cases {
            std::fs::write(dir.join(format!("{name}.smt2")), format!("{src}\n(check-sat)\n")).unwrap();
        }
    }
    let mut wrong = Vec::new();
    let mut tally = std::collections::BTreeMap::<&str, usize>::new();
    for (name, src) in &cases {
        let v = verdict(src);
        *tally.entry(v).or_default() += 1;
        println!("{name}\t{v}");
        if v == "unsat" {
            wrong.push(name.clone());
        }
        // A face error would hide the case rather than test it.
        assert!(v != "face-error", "{name}: the SMT-LIB face must accept the script: {src}");
    }
    println!("tally over {} generated scripts: {tally:?}", cases.len());
    assert!(wrong.is_empty(), "WRONG unsat (a user symbol read as the prelude's): {wrong:?}");
}

/// Controls: the same scripts with the spellings changed come back the same
/// way, and the lu-kb face's OWN prelude symbols are still interpreted (the
/// provenance check must not turn the real prelude into EUF).
#[test]
fn renamed_controls_agree() {
    // `S`/`g` instead of `Nat`/`Nat.add` — plain EUF, sat.
    let src = "(declare-sort S 0) (declare-fun g (S S) S) (declare-const a S) (declare-const b S) \
               (assert (not (= (g a b) (g b a))))";
    assert_ne!(verdict(src), "unsat");
}

/// The lu-kb prelude's OWN symbols are still interpreted — also after the env
/// went through the AOT bank (the theory mark is re-derived on replay).
#[test]
fn the_real_prelude_is_still_interpreted_also_after_a_bank_round_trip() {
    use adsmt_ir::{Env, Term, bank_decode, bank_encode, postulate, theory};
    let mut env = Env::new();
    theory::install_arith(&mut env).unwrap();
    postulate(&mut env, "a", Term::cnst(theory::NAT)).unwrap();
    postulate(&mut env, "b", Term::cnst(theory::NAT)).unwrap();
    let (a, b) = (Term::cnst("a"), Term::cnst("b"));
    let sum = |x: &Term, y: &Term| Term::apps(Term::cnst(theory::NAT_ADD), [x.clone(), y.clone()]);
    // `Nat.add a b ≠ Nat.add b a` — unsat under `+`.
    let goal = Term::app(
        Term::cnst("not"),
        Term::apps(Term::cnst("="), [Term::cnst(theory::NAT), sum(&a, &b), sum(&b, &a)]),
    );
    // `not`/`=` are face-installed connectives; postulate them as the faces do.
    let mut env = env;
    postulate(&mut env, "not", Term::arrow(Term::prop(), Term::prop())).unwrap();
    let eq_ty = Term::pi(
        Term::type_(0),
        Term::arrow(Term::bound(0), Term::arrow(Term::bound(0), Term::prop())),
    );
    postulate(&mut env, "=", eq_ty).unwrap();
    for (label, e) in [("direct", env.clone()), ("banked", bank_decode(&bank_encode(&env).unwrap()).unwrap())] {
        let l = lower(&e, std::slice::from_ref(&goal)).expect("lowers");
        let shown = format!("{:?}", l.goals[0]);
        assert!(shown.contains("\"+\""), "{label}: `Nat.add` is `+`: {shown}");
        assert!(!l.extra_hyps.is_empty(), "{label}: the carrier bound is asserted");
        let mut s = Solver::new();
        for g in l.goals.iter().chain(l.extra_hyps.iter()).chain(l.range_axioms.iter()) {
            s.assert(g.clone());
        }
        assert!(matches!(s.check_sat(), SatResult::Unsat { .. }), "{label}: commutativity of `+`");
    }
}
