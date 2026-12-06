//! Phase 1a′ measurement driver: decide a `.lukb` obligation on the NATIVE
//! path, with no delegation anywhere in the pipeline.
//!
//! ```text
//!   .lukb  →  adsmt-ir-lukb::elaborate  →  checked kernel Env
//!          →  adsmt-ir-lower::lower     →  adsmt-core terms
//!          →  adsmt-engine::Solver      →  sat / unsat / unknown
//! ```
//!
//! The sibling `adsmt-ir-lower/examples/lower_solve.rs` does exactly this for
//! the SMT-LIB face; this is the lu-kb face's version, and it exists to answer
//! one question with a number: **of the corpus rows that the OxiZ delegation
//! verifies, how many can the native path verify?** Nobody currently knows, and
//! every argument about reducing dependence on delegation needs that denominator.
//!
//! An obligation `H ⊨ G` is discharged by refuting `H ∧ ¬G`, so the assertions
//! are the hypotheses plus the negated goal, and `unsat` is the verified answer
//! — the same convention the delegation uses. A module with several goals is
//! several obligations, decided ONE AT A TIME (push / `H ∧ ¬Gᵢ` / pop), like
//! `adsmt-lukb-driver`: asserting every negation together decided
//! `H ∧ ¬G₁ ∧ ¬G₂` instead, and printed "verified" for `x > 0` and `x <= 0`
//! because no `x` falsifies both. The module is verified (`unsat`) only when
//! every goal is; a countermodel of any goal is `sat`. Any rejection or abstain prints
//! `unknown`, never a guess: a face error, an `Unlowerable` subterm, a datatype
//! the engine declines, or a solver `Unknown` all degrade the whole query.
//!
//! Usage: `lukb_solve <file.lukb>` — prints one of `sat` / `unsat` / `unknown`,
//! plus a `#` comment naming WHERE it stopped, so a sweep can attribute the
//! unknowns to a stage instead of lumping them together.

use std::process::ExitCode;

use adsmt_engine::{SatResult, Solver};
use adsmt_ir_lower::{lower_with_triggers, lower_with_triggers_from};

fn main() -> ExitCode {
    let Some(path) = std::env::args().nth(1) else {
        eprintln!("usage: lukb_solve <file.lukb>");
        return ExitCode::FAILURE;
    };
    let Ok(src) = std::fs::read_to_string(&path) else {
        eprintln!("cannot read {path}");
        return ExitCode::FAILURE;
    };
    let (verdict, stage) = solve(&src);
    println!("{verdict}\t# {stage}");
    ExitCode::SUCCESS
}

fn solve(src: &str) -> (&'static str, String) {
    // `ADSMT_PROMOTE_TAGGED_UNIONS=1` runs the tagged-union recogniser first,
    // rewriting `sort S` + injections + projections + round-trip axioms into a
    // real `data S = …`. Off by default so the A/B is a one-variable change.
    let owned;
    let src = if std::env::var_os("ADSMT_PROMOTE_TAGGED_UNIONS").is_some() {
        match adsmt_ir_lukb::parse(src) {
            Ok(m) => {
                let (m2, unions) = adsmt_ir_lukb::promote::promote_tagged_unions(&m);
                if unions.is_empty() {
                    src
                } else {
                    owned = adsmt_ir_lukb::printer::print_module(&m2);
                    &owned
                }
            }
            Err(_) => src,
        }
    } else {
        src
    };
    let e = match adsmt_ir_lukb::elaborate(src) {
        Ok(e) => e,
        Err(err) => return ("unknown", format!("elaborate: {err}")),
    };
    if e.goals.is_empty() {
        return ("unknown", "no goal item".to_owned());
    }
    // Hypotheses and goals lowered separately (the goal side continues the
    // fresh-name counter), each goal negated in the target and decided alone.
    let hyps = match lower_with_triggers(&e.env, &e.hypotheses, &e.triggers) {
        Ok(l) => l,
        Err(err) => return ("unknown", format!("lower: {err:?}")),
    };
    let goals = match lower_with_triggers_from(&e.env, &e.goals, &e.triggers, hyps.next_fresh) {
        Ok(l) => l,
        Err(err) => return ("unknown", format!("lower: {err:?}")),
    };
    let hyps_skipped = hyps.bound_skipped_any();
    let mut s = Solver::new();
    for d in hyps.datatypes.iter().chain(goals.datatypes.iter()) {
        if !s.declare_datatype(d.clone()) {
            return ("unknown", "engine rejected a datatype decl".to_owned());
        }
    }
    // `extra_hyps` and `range_axioms` of BOTH calls are assumptions (the
    // `Nat`/`WNat` positivity the lowering adds). The range axioms of the two
    // calls are alpha-equivalent copies; asserting both is harmless here.
    let assumptions: Vec<_> = hyps
        .goals
        .iter()
        .chain(hyps.extra_hyps.iter())
        .chain(goals.extra_hyps.iter())
        .chain(hyps.range_axioms.iter())
        .chain(goals.range_axioms.iter())
        .cloned()
        .collect();
    let mut all_unsat = true;
    let mut why = String::new();
    for (i, g) in goals.goals.iter().enumerate() {
        // A goal lowered with a skipped lower bound (a `Nat`/`WNat` application
        // under a binder) is over a WEAKER theory: its `unsat` stands, its
        // `sat` does not (see `adsmt_ir_lower::Lowered::bound_skipped`).
        let sat_unreliable = hyps_skipped || goals.bound_skipped.get(i).copied().unwrap_or(true);
        let Ok(neg) = adsmt_core::Term::mk_not(g.clone()) else {
            return ("unknown", format!("goal {i}: cannot negate"));
        };
        s.push();
        for h in &assumptions {
            s.assert(h.clone());
        }
        s.assert(neg);
        let r = s.check_sat();
        s.pop(1);
        match r {
            SatResult::Unsat { .. } => {}
            SatResult::Sat { .. } if !sat_unreliable => {
                return ("sat", format!("goal {i}: engine found a countermodel"));
            }
            SatResult::Sat { .. } => {
                all_unsat = false;
                why = format!(
                    "goal {i}: lower: a Nat/WNat bound under a binder was skipped; the model may violate it"
                );
            }
            // The engine's `Unknown` carries a REASON. Surfacing it is the whole
            // point of this driver's second column.
            SatResult::Unknown { reason } => {
                all_unsat = false;
                why = format!("goal {i}: engine: {reason}");
            }
            other => {
                all_unsat = false;
                why = format!("goal {i}: engine: {other:?}");
            }
        }
    }
    if all_unsat { ("unsat", "verified natively".to_owned()) } else { ("unknown", why) }
}
