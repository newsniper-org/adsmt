//! Full-pipeline driver for the #317 lowering three-way differential (DESIGN.md §5.1 P2
//! closing 후검증 gate): read an SMT-LIB script from stdin, run it through the
//! REAL pipeline — `adsmt-ir-smtlib` face → checked kernel `Env` → `lower` →
//! adsmt-core terms → `adsmt-engine::Solver` — and print the verdict
//! (`sat` / `unsat` / `unknown`) — one line per `(check-sat)`, each decided on
//! the assertions IN SCOPE at that command (`push`/`pop` are real), or one line
//! for the final assertion set when the script has no `(check-sat)`. A
//! face/elaborate rejection prints a single `unknown`; a lowering abstain
//! (`Unlowerable`) prints `unknown` for that check (the sound degrade).
//!
//! Paired with `z3_differential.py` — the **three-way** gate that generates
//! random face-fragment scripts and decides each by THIS pipeline, the native
//! `lu-smt` CLI (same engine, no lowering — the reference that cancels shared
//! engine bugs), and z3 (oracle). The gate fails only on a LOWERING-attributable
//! wrong verdict (native + z3 agree, this pipeline dissents); a verdict the
//! native path gets wrong too is a tracked engine bug (#347/#348), not a lowering
//! defect.

use std::io::Read;

use adsmt_engine::{SatResult, Solver};
use adsmt_ir::{Env, Term};
use adsmt_ir_lower::lower;
use adsmt_ir_smtlib::elaborate;

fn main() {
    let mut src = String::new();
    if std::io::stdin().read_to_string(&mut src).is_err() {
        println!("unknown");
        return;
    }
    for line in solve(&src) {
        println!("{line}");
    }
}

fn solve(src: &str) -> Vec<&'static str> {
    let Ok(e) = elaborate(src) else {
        return vec!["unknown"]; // face rejected the script — sound (no verdict claimed)
    };
    if e.checks.is_empty() {
        return vec![decide(&e.env, &e.goals)];
    }
    e.checks.iter().map(|c| decide(&c.env, &c.goals)).collect()
}

fn decide(env: &Env, goals: &[Term]) -> &'static str {
    let Ok(lowered) = lower(env, goals) else {
        return "unknown"; // Unlowerable subterm ⇒ whole-query abstain
    };
    // A goal lowered with a skipped lower bound (a `Nat`/`WNat` application
    // under a binder for whose head no range axiom could be built) is over a
    // WEAKER theory: its `unsat` stands, its `sat`
    // does not (see `Lowered::bound_skipped`).
    let sat_unreliable = lowered.bound_skipped_any();
    let mut s = Solver::new();
    for d in lowered.datatypes {
        if !s.declare_datatype(d) {
            return "unknown";
        }
    }
    // `extra_hyps` and `range_axioms` are assumptions the lowering had to add
    // (`Nat`/`WNat` positivity of constants and closed terms; the per-symbol
    // bound of a selector or function applied under a binder). Everything here
    // is asserted anyway, so chaining them is exactly what this did before
    // they had their own fields.
    for g in lowered.goals.into_iter().chain(lowered.extra_hyps).chain(lowered.range_axioms) {
        s.assert(g);
    }
    match s.check_sat() {
        SatResult::Sat { .. } if sat_unreliable => "unknown",
        SatResult::Sat { .. } => "sat",
        SatResult::Unsat { .. } => "unsat",
        _ => "unknown",
    }
}
