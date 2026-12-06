//! Offline re-check of a certificate: does every step actually follow
//! from the rule it claims?
//!
//! # Why
//!
//! A certificate is produced by one process and consumed by another —
//! an emitter, a downstream prover, a reviewer reading a `.json` off
//! disk. Between those two points nothing checked that the artifact was
//! still internally consistent: a step could claim `Trans` while
//! carrying a conclusion that does not follow from its parents, and
//! every consumer would emit it as fact.
//!
//! The precedent is the CAS integration, whose rule is that "a tampered
//! or stale proof re-checks to `Unknown`, never to a wrong verdict".
//! The same shape applies here: [`Certificate::recheck`] either confirms
//! the derivation or names the step that fails. It never repairs.
//!
//! # What is and is not re-checkable
//!
//! The nine structural HOL rules are re-derived from their parents'
//! sequents and compared against the recorded result. The three
//! non-structural bodies — `Theory`, `Instance`, `Assumed` — cannot be
//! replayed by the kernel: they ARE the trust surface. Those are
//! counted and reported rather than checked, which is what makes the
//! report usable as the trust tally constraint (3)(C) rule 3 asks for.
//!
//! # Why sequents, not theorems
//!
//! [`adsmt_core::Theorem`]'s constructor is `pub(crate)`: outside the
//! kernel a theorem cannot be fabricated, only derived. Re-checking at
//! the SEQUENT level keeps that property — this module reads and
//! compares, it never mints a theorem, so a passing re-check grants no
//! new proving power to anything downstream.

use std::collections::HashMap;

use adsmt_core::{Term, Type, Var};
use indexmap::IndexMap;

use crate::canonical::{Certificate, Sequent, StepBody, StepId};

/// Which trust source a non-structural step draws on.
///
/// The distinction that matters is [`TrustSource::TheoryVerified`] vs
/// [`TrustSource::Theory`]: a witness this checker could REPLAY is a
/// much smaller trust cost than one it can only take on faith, and a
/// tally that does not separate them overstates how much is verified.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TrustSource {
    /// A theory step whose witness was re-checked HERE and passed — a
    /// DRAT proof replayed by RUP, an EUF congruence chain re-derived,
    /// a Farkas combination re-summed. The theory solver still chose
    /// the step, but its evidence held up.
    TheoryVerified(String),
    /// A theory solver's decision (`StepBody::Theory`), named by theory,
    /// whose witness this checker cannot replay (`Opaque`, `Cas` — the
    /// latter re-checkable but only by `adsmt-cas`).
    Theory(String),
    /// A user-supplied / abducted assumption — constraint (3)(C).
    Assumed,
    /// A hypothesis the LOWERING asserted, not the program: an `Assume`
    /// step listed in [`Certificate::conventions`] (the `Nat`/`WNat`
    /// refinement positivity, closed sum/product bounds, per-symbol range
    /// axioms and their instances). Re-derived like any `Assume` — it is a
    /// premise of the final sequent — and tallied here so a reader sees
    /// that the result rests on the lowering's convention as well as on the
    /// program's own hypotheses.
    Convention,
}

/// What a successful re-check found.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecheckReport {
    /// Steps re-derived by the kernel rules and confirmed.
    pub structural_steps: usize,
    /// Steps that could not be replayed, with the trust they rest on.
    /// This is the certificate-level trust tally.
    pub trusted: Vec<(StepId, TrustSource)>,
    /// The conclusion the certificate establishes, under its hypotheses.
    pub conclusion: Sequent,
}

impl RecheckReport {
    /// Theory steps whose witness this checker actually replayed.
    pub fn verified_witnesses(&self) -> usize {
        self.trusted
            .iter()
            .filter(|(_, t)| matches!(t, TrustSource::TheoryVerified(_)))
            .count()
    }

    /// Theory steps taken on faith — the witness could not be replayed.
    pub fn unverified_witnesses(&self) -> usize {
        self.trusted
            .iter()
            .filter(|(_, t)| matches!(t, TrustSource::Theory(_)))
            .count()
    }

    /// Premises marked as lowering conventions
    /// ([`TrustSource::Convention`]). Not part of [`Self::trust_counts`],
    /// whose printed shape is fixed.
    pub fn conventions(&self) -> usize {
        self.trusted.iter().filter(|(_, t)| matches!(t, TrustSource::Convention)).count()
    }

    /// Trust sources counted by kind, for the acceptance criterion's
    /// oracle tally: `(theory, instance, assumed)`.
    ///
    /// The instance count is always 0: [`Certificate::recheck`] refuses
    /// instance steps ([`RecheckError::UncheckedInstance`]). The slot stays
    /// so the tally's printed shape does not change.
    pub fn trust_counts(&self) -> (usize, usize, usize) {
        let mut theory = 0;
        let mut assumed = 0;
        for (_, t) in &self.trusted {
            match t {
                TrustSource::TheoryVerified(_) | TrustSource::Theory(_) => theory += 1,
                TrustSource::Assumed => assumed += 1,
                // Counted apart: see [`Self::conventions`].
                TrustSource::Convention => {}
            }
        }
        (theory, 0, assumed)
    }
}

/// Why a re-check failed. Every variant names the offending step.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum RecheckError {
    #[error("step s{0} references parent s{1}, which does not exist or comes later")]
    BadParent(u32, u32),
    #[error("step s{step}: {rule} does not yield the recorded conclusion\n  recorded: {recorded}\n  derived:  {derived}")]
    ConclusionMismatch { step: u32, rule: &'static str, recorded: String, derived: String },
    #[error("step s{step}: {rule} does not yield the recorded hypotheses\n  recorded: [{recorded}]\n  derived:  [{derived}]")]
    HypothesisMismatch { step: u32, rule: &'static str, recorded: String, derived: String },
    #[error("step s{step}: {rule} expects an equation, found `{found}`")]
    NotAnEquation { step: u32, rule: &'static str, found: String },
    #[error("step s{step}: {rule} is ill-formed: {why}")]
    IllFormed { step: u32, rule: &'static str, why: String },
    #[error("the certificate's conclusion step s{0} does not exist")]
    NoConclusion(u32),
    #[error("step ids are not the step's own index: s{0} sits at position {1}")]
    MisnumberedStep(u32, usize),
    #[error("step s{step}: the {kind} witness does not check out: {why}")]
    WitnessRejected { step: u32, kind: &'static str, why: String },
    #[error("step s{0} is marked as a lowering convention but is not an Assume step")]
    BadConvention(u32),
    #[error("step s{step}: an instance step for `{relation}` cannot be checked (its sub-proofs and conclusion are not bound to anything), so the certificate is refused")]
    UncheckedInstance { step: u32, relation: String },
}

impl Certificate {
    /// Re-derive every structural step and confirm it matches what the
    /// certificate recorded.
    ///
    /// Returns the trust tally on success. On failure the error names
    /// the first step that does not follow — a certificate that has
    /// been edited, truncated, or produced by a buggy recorder fails
    /// here rather than reaching an emitter.
    pub fn recheck(&self) -> Result<RecheckReport, RecheckError> {
        let mut trusted = Vec::new();
        let mut structural = 0usize;

        // A convention mark names an `Assume` — anything else would let the
        // mark relabel a derived step (or a theory oracle) as a premise.
        for c in &self.conventions {
            match self.steps.get(c.0 as usize) {
                Some(s) if matches!(s.body, StepBody::Assume(_)) => {}
                _ => return Err(RecheckError::BadConvention(c.0)),
            }
        }

        for (idx, step) in self.steps.iter().enumerate() {
            if step.id.0 as usize != idx {
                return Err(RecheckError::MisnumberedStep(step.id.0, idx));
            }
            let id = step.id.0;
            // A parent must be an EARLIER step: a cycle or a forward
            // reference would let a step justify itself.
            for p in crate::prover_emit::common::parent_step_ids(&step.body) {
                if p.0 >= id {
                    return Err(RecheckError::BadParent(id, p.0));
                }
            }
            let parent = |p: StepId| -> &Sequent { &self.steps[p.0 as usize].result };

            match &step.body {
                StepBody::Theory { name, witness, parents } => {
                    // A witness that CAN be replayed is replayed. This
                    // is the difference between a certificate that
                    // carries evidence and one that merely mentions it.
                    let premises: Vec<&Term> = parents
                        .iter()
                        .filter_map(|p| self.steps.get(p.0 as usize))
                        .map(|s| &s.result.concl)
                        .chain(step.result.hyps.iter())
                        .collect();
                    let replayed = if let crate::witness::TheoryWitness::Drat {
                        clauses,
                        proof,
                        atoms,
                        ..
                    } = witness
                    {
                        // A refutation proves ITS clause set unsat; what ties
                        // it to this step is the binding checked here.
                        let parent_seqs: Vec<&Sequent> = parents
                            .iter()
                            .filter_map(|p| self.steps.get(p.0 as usize))
                            .map(|s| &s.result)
                            .collect();
                        check_drat(id, clauses, proof, atoms, &step.result, &parent_seqs)?
                    } else if let crate::witness::TheoryWitness::LinRes(w) = witness {
                        let parent_seqs: Vec<&Sequent> = parents
                            .iter()
                            .filter_map(|p| self.steps.get(p.0 as usize))
                            .map(|s| &s.result)
                            .collect();
                        check_linres(id, w, &step.result, &parent_seqs)?
                    } else {
                        check_witness(id, witness, &step.result, &premises)?
                    };
                    trusted.push((
                        step.id,
                        match replayed {
                            true => TrustSource::TheoryVerified(name.clone()),
                            false => TrustSource::Theory(name.clone()),
                        },
                    ));
                }
                // An instance step records a relation, a witness name and
                // sub-proof ids, and nothing ties its conclusion to any of
                // them: counting it as "trusted" let a step with an arbitrary
                // conclusion and nonexistent sub-proofs pass. Nothing produces
                // these steps today; until a checkable form exists they are
                // refused outright.
                StepBody::Instance { relation, .. } => {
                    return Err(RecheckError::UncheckedInstance {
                        step: id,
                        relation: relation.clone(),
                    });
                }
                StepBody::Assumed { .. } => {
                    trusted.push((step.id, TrustSource::Assumed));
                }
                body => {
                    let derived = derive(id, body, &parent)?;
                    check_matches(id, rule_name(body), &derived, &step.result)?;
                    structural += 1;
                    if self.is_convention(step.id) {
                        trusted.push((step.id, TrustSource::Convention));
                    }
                }
            }
        }

        let conclusion = self
            .steps
            .get(self.conclusion.0 as usize)
            .map(|s| s.result.clone())
            .ok_or(RecheckError::NoConclusion(self.conclusion.0))?;

        Ok(RecheckReport { structural_steps: structural, trusted, conclusion })
    }
}


/// Reserved prefix of the CNF translator's auxiliary atoms.
const TSEITIN_PREFIX: &str = adsmt_names::TSEITIN_PREFIX;

/// Does `t` mention a variable in the CNF translator's reserved namespace?
fn mentions_reserved_atom(t: &Term) -> bool {
    let mut seen: std::collections::HashSet<Term> = std::collections::HashSet::new();
    let mut stack = vec![t.clone()];
    while let Some(u) = stack.pop() {
        if !seen.insert(u.clone()) { continue; }
        match u.kind() {
            adsmt_core::TermInner::Var(v) => {
                if v.name.starts_with(TSEITIN_PREFIX) { return true; }
            }
            adsmt_core::TermInner::Const(_) => {}
            adsmt_core::TermInner::App(f, a) => {
                stack.push(f.clone());
                stack.push(a.clone());
            }
            adsmt_core::TermInner::Lam(v, b) => {
                if v.name.starts_with(TSEITIN_PREFIX) { return true; }
                stack.push(b.clone());
            }
        }
    }
    false
}

/// What ties a SAT-level refutation (DRAT or Res(⊕)) to the step it sits in.
/// On success returns the clauses of the CNF of the step's premises, as
/// sorted sets of signed variable numbers (variable `v` is `atoms[v - 1]`).
/// See [`check_drat`] for the argument.
fn bind_sat_step(
    id: u32,
    kind: &'static str,
    atoms: &[Term],
    result: &Sequent,
    parents: &[&Sequent],
) -> Result<std::collections::HashSet<Vec<i32>>, RecheckError> {
    let reject = |why: String| RecheckError::WitnessRejected { step: id, kind, why };
    if !is_false(&result.concl) {
        return Err(reject(format!(
            "a refutation proves `false`, but the step concludes `{}`",
            result.concl
        )));
    }
    for p in parents {
        for h in &p.hyps {
            if !result.hyps.iter().any(|x| x == h) {
                return Err(reject(format!(
                    "the step does not carry hypothesis `{h}` of one of its parents, \
so its conclusion would hold under fewer assumptions than it was derived from"
                )));
            }
        }
    }
    // The premises the CNF is derived from: the parents' conclusions and
    // the step's own hypotheses.
    let mut premises: Vec<&Term> = parents.iter().map(|p| &p.concl).collect();
    premises.extend(result.hyps.iter());
    for p in &premises {
        if mentions_reserved_atom(p) {
            return Err(reject(format!(
                "a premise mentions the translator's reserved namespace `{TSEITIN_PREFIX}…`, \
which would let the premises capture an auxiliary definition: `{p}`"
            )));
        }
    }
    // DIMACS variable v is atoms[v - 1]; two entries naming one atom would
    // let a proof treat one atom as two.
    let mut var_of: std::collections::HashMap<&Term, i32> = std::collections::HashMap::new();
    for (i, a) in atoms.iter().enumerate() {
        if var_of.insert(a, i as i32 + 1).is_some() {
            return Err(reject(format!("the atom map lists `{a}` twice")));
        }
    }
    // Expected clauses, as sorted sets of signed variable numbers. A literal
    // over an atom the witness does not mention can match no witness clause.
    let mut expected: std::collections::HashSet<Vec<i32>> = std::collections::HashSet::new();
    for p in &premises {
        let Some(cs) = crate::cnf::flatten_to_clauses(p) else { continue };
        'clause: for c in cs {
            let mut key: Vec<i32> = Vec::with_capacity(c.len());
            for l in &c {
                let Some(&v) = var_of.get(&l.atom) else { continue 'clause };
                key.push(if l.polarity { v } else { -v });
            }
            key.sort_unstable();
            key.dedup();
            expected.insert(key);
        }
    }
    Ok(expected)
}

/// Replay a SAT-level DRAT refutation and bind it to the step it sits in.
///
/// `Ok(true)`  — the proof is RUP-valid AND bound: the step concludes
///               `false`, its hypotheses include every parent's, and every
///               clause of the refuted set is a clause of the CNF of the
///               step's premises, which this checker derives itself
///               (`crate::cnf`).  The premises then entail the clause set,
///               so a refutation of it is a refutation of them.
/// `Ok(false)` — the proof is valid but UNBOUND (no `atoms`: written
///               before the map existed, or the engine declined to bind
///               it): it proves something about numbers, not about this
///               step, so it counts as taken on faith.
/// `Err`       — the proof fails, or `atoms` is present and the binding
///               does not hold.
fn check_drat(
    id: u32,
    clauses: &[Vec<i32>],
    proof: &crate::drat::DratProof,
    atoms: &[Term],
    result: &Sequent,
    parents: &[&Sequent],
) -> Result<bool, RecheckError> {
    let reject = |why: String| RecheckError::WitnessRejected { step: id, kind: "DRAT", why };
    if !proof.verify(clauses) {
        return Err(reject(
            "the proof is not RUP-derivable from its clauses, or never reaches the \
empty clause"
                .into(),
        ));
    }
    // No atom map and a clause that mentions a variable: nothing says what
    // the variables are. (A clause set made only of empty clauses mentions
    // none, so it is bound by the checks below like any other.)
    if atoms.is_empty() && clauses.iter().any(|c| !c.is_empty()) {
        return Ok(false);
    }
    let expected = bind_sat_step(id, "DRAT", atoms, result, parents)?;
    for (i, c) in clauses.iter().enumerate() {
        let mut key: Vec<i32> = c.clone();
        key.sort_unstable();
        key.dedup();
        if key.iter().any(|&l| l == 0 || (l.unsigned_abs() as usize) > atoms.len()) {
            return Err(reject(format!("clause #{i} uses a variable outside the atom map")));
        }
        if !expected.contains(&key) {
            return Err(reject(format!(
                "clause #{i} {c:?} is not a clause of the CNF of the step's premises"
            )));
        }
    }
    Ok(true)
}

/// Replay a Res(⊕) refutation (see [`crate::witness::LinResWitness`]) and
/// bind it to the step it sits in.  The rules are the ones proved sound in
/// `docs/design/CDCL_XOR_LINEAR_STEP.md` (Verus, `lin_derivation.rs`): every
/// derived clause holds under any assignment that satisfies the input
/// clauses, so reaching the empty clause refutes them. The inputs are
/// clauses of the CNF of the step's premises, which this checker derives
/// itself ([`bind_sat_step`]), so the premises entail them.
///
/// `Ok(true)` when the last derived clause is empty; `Err` otherwise — there
/// is no "valid but unbound" reading: an equation over atoms nobody named
/// says nothing about the step.
fn check_linres(
    id: u32,
    w: &crate::witness::LinResWitness,
    result: &Sequent,
    parents: &[&Sequent],
) -> Result<bool, RecheckError> {
    let reject = |why: String| RecheckError::WitnessRejected { step: id, kind: "LinRes", why };
    let expected = bind_sat_step(id, "LinRes", &w.atoms, result, parents)?;
    let derived = linres_lines(id, w, &expected)?;
    match derived.last() {
        Some(last) if last.is_empty() => Ok(true),
        Some(_) => Err(reject("the last derived clause is not empty".into())),
        None => Err(reject("the refutation has no lines".into())),
    }
}

/// Replay the lines of a Res(⊕) refutation against the clauses of the
/// premises' CNF (`expected`), returning the clause each line derives.
fn linres_lines(
    id: u32,
    w: &crate::witness::LinResWitness,
    expected: &std::collections::HashSet<Vec<i32>>,
) -> Result<Vec<Vec<crate::witness::LinEq>>, RecheckError> {
    use crate::witness::{LinEq, LinStep};
    let reject = |why: String| RecheckError::WitnessRejected { step: id, kind: "LinRes", why };
    let n = w.atoms.len() as u32;
    let key_of = |lits: &[i32]| -> Vec<i32> {
        let mut k = lits.to_vec();
        k.sort_unstable();
        k.dedup();
        k
    };
    let mut derived: Vec<Vec<LinEq>> = Vec::with_capacity(w.steps.len());
    for (ln, st) in w.steps.iter().enumerate() {
        let clause: Vec<LinEq> = match st {
            LinStep::Cnf(c) => {
                if c.iter().any(|&l| l == 0 || l.unsigned_abs() > n) {
                    return Err(reject(format!("line {ln}: a literal outside the atom map")));
                }
                if !expected.contains(&key_of(c)) {
                    return Err(reject(format!(
                        "line {ln}: clause {c:?} is not a clause of the CNF of the step's premises"
                    )));
                }
                c.iter()
                    .map(|&l| LinEq { vars: vec![l.unsigned_abs()], rhs: l > 0 })
                    .collect()
            }
            LinStep::Xor { vars, rhs } => {
                let k = vars.len();
                if k == 0 || k > 12 {
                    return Err(reject(format!("line {ln}: an xor over {k} variables is not accepted")));
                }
                if vars.windows(2).any(|p| p[0] >= p[1]) || vars[0] == 0 || vars[k - 1] > n {
                    return Err(reject(format!(
                        "line {ln}: xor variables must be strictly increasing and inside the atom map"
                    )));
                }
                // every assignment of the wrong parity must be forbidden by a
                // clause of the premises' CNF
                for mask in 0u32..(1u32 << k) {
                    if ((mask.count_ones() & 1) == 1) == *rhs { continue; }
                    let forbid: Vec<i32> = (0..k)
                        .map(|b| {
                            let v = vars[b] as i32;
                            if (mask >> b) & 1 == 1 { -v } else { v }
                        })
                        .collect();
                    if !expected.contains(&key_of(&forbid)) {
                        return Err(reject(format!(
                            "line {ln}: the xor is not backed by the premises: the clause \
{forbid:?} that rules out one wrong-parity assignment is not in their CNF"
                        )));
                    }
                }
                vec![LinEq { vars: vars.clone(), rhs: *rhs }]
            }
            LinStep::Res { i, pi, j, pj } => {
                let (i, pi, j, pj) = (*i as usize, *pi as usize, *j as usize, *pj as usize);
                if i >= ln || j >= ln {
                    return Err(reject(format!("line {ln}: resolves on a line that is not earlier")));
                }
                let (ci, cj) = (&derived[i], &derived[j]);
                if pi >= ci.len() || pj >= cj.len() {
                    return Err(reject(format!("line {ln}: pivot equation out of range")));
                }
                let (ei, ej) = (&ci[pi], &cj[pj]);
                // sum of the pivots: symmetric difference of the variable sets
                let mut sum: Vec<u32> = Vec::with_capacity(ei.vars.len() + ej.vars.len());
                let (mut a, mut b) = (0usize, 0usize);
                while a < ei.vars.len() || b < ej.vars.len() {
                    match (ei.vars.get(a), ej.vars.get(b)) {
                        (Some(x), Some(y)) if x == y => { a += 1; b += 1; }
                        (Some(x), Some(y)) if x < y => { sum.push(*x); a += 1; }
                        (Some(_), Some(y)) => { sum.push(*y); b += 1; }
                        (Some(x), None) => { sum.push(*x); a += 1; }
                        (None, Some(y)) => { sum.push(*y); b += 1; }
                        (None, None) => break,
                    }
                }
                let mut out: Vec<LinEq> = Vec::with_capacity(ci.len() + cj.len() - 1);
                out.extend(ci.iter().enumerate().filter(|(k, _)| *k != pi).map(|(_, e)| e.clone()));
                out.extend(cj.iter().enumerate().filter(|(k, _)| *k != pj).map(|(_, e)| e.clone()));
                out.push(LinEq { vars: sum, rhs: ei.rhs ^ ej.rhs });
                out
            }
            LinStep::Drop { i, p } => {
                let (i, p) = (*i as usize, *p as usize);
                if i >= ln {
                    return Err(reject(format!("line {ln}: drops from a line that is not earlier")));
                }
                let c = &derived[i];
                if p >= c.len() || !c[p].vars.is_empty() || !c[p].rhs {
                    return Err(reject(format!(
                        "line {ln}: only an equation `0 = 1` can be dropped"
                    )));
                }
                c.iter().enumerate().filter(|(k, _)| *k != p).map(|(_, e)| e.clone()).collect()
            }
        };
        derived.push(clause);
    }
    Ok(derived)
}

/// Replay a theory witness, if this checker knows how.
///
/// Returns `Ok(true)` when the witness was replayed and held, `Ok(false)`
/// when it is of a kind this checker cannot replay, and `Err` when it was
/// replayed and FAILED — which is the case that matters: a witness that
/// does not support its own step must stop the certificate here rather
/// than be emitted as fact.
fn check_witness(
    id: u32,
    witness: &crate::witness::TheoryWitness,
    result: &Sequent,
    premises: &[&Term],
) -> Result<bool, RecheckError> {
    use crate::witness::TheoryWitness as W;
    match witness {
        // A DRAT refutation is replayed (and bound to its step) by
        // [`check_drat`]; `recheck` never routes it here.
        W::Drat { .. } | W::LinRes(_) => Ok(false),
        // A congruence chain computes its own conclusion, so it can be
        // checked against what the step claims.
        //
        // The chain proves an EQUALITY. A step that claims that equality
        // is justified directly; a CONFLICT step (concluding `false`) is
        // justified only if the chain's equality is contradicted by one
        // of the step's premises — that pairing is the whole content of
        // an EUF conflict, and checking the chain alone would accept a
        // witness that proves a true equality nobody denied.
        W::Euf(w) => {
            let Some(last) = w.steps.last() else {
                return Err(RecheckError::WitnessRejected {
                    step: id,
                    kind: "EUF",
                    why: "the witness has no steps".into(),
                });
            };
            let derived = euf_conclusion(id, last)?;
            if derived.alpha_eq(&result.concl) {
                return Ok(true);
            }
            if is_false(&result.concl) {
                // Premises are flattened through `and` first: an
                // assertion like `(and (not (f a = f b)) …)` denies the
                // equality just as much as a bare `not`, and a checker
                // that only looked at the top level would reject a
                // perfectly good witness. `or` is NOT flattened — only
                // one disjunct need hold, so a denial inside one proves
                // nothing.
                let mut flat: Vec<Term> = Vec::new();
                for p in premises {
                    flatten_conjunction(p, &mut flat);
                }
                let refuted = flat
                    .iter()
                    .any(|p| p.dest_not().is_some_and(|inner| inner.alpha_eq(&derived)));
                if refuted {
                    return Ok(true);
                }
                return Err(RecheckError::WitnessRejected {
                    step: id,
                    kind: "EUF",
                    why: format!(
                        "the chain proves `{derived}`, but no premise denies it, so \
`false` does not follow"
                    ),
                });
            }
            Err(RecheckError::WitnessRejected {
                step: id,
                kind: "EUF",
                why: format!(
                    "the chain proves `{derived}`, but the step claims `{}`",
                    result.concl
                ),
            })
        }
        // Farkas: a nonnegative combination of the bounds must add up to
        // an evidently false one. That alone shows only that the BOUNDS are
        // inconsistent — a witness could invent `x ≤ 0, x ≥ 1` and re-sum
        // perfectly. A witness counts as verified only when its provenance
        // also shows that every weighted bound follows from a literal the
        // premises assert (see `check_linarith_provenance`); the conclusion
        // must be `false`, the only thing a refutation of the premises
        // derives.
        W::LinArith(w) => {
            check_farkas(id, w)?;
            if !is_false(&result.concl) {
                return Err(RecheckError::WitnessRejected {
                    step: id,
                    kind: "Farkas",
                    why: format!(
                        "a Farkas refutation derives `false`, but the step claims `{}`",
                        result.concl
                    ),
                });
            }
            check_linarith_provenance(id, w, premises)
        }
        // `Cas` IS re-checkable, but only by `adsmt-cas` (which owns the
        // exact-arithmetic `admit`); `adsmt-cert` stays dependency-light,
        // so from here it counts as unreplayed rather than verified.
        // Consumers must run `CasProof::recheck` themselves.
        W::Cas { .. } => Ok(false),
        // A datatype witness names the LAW that was violated and the
        // constructors involved. That is structured — a consumer reads
        // the reason mechanically instead of parsing prose — but it is
        // not a replayable derivation, so it stays UNVERIFIED in the
        // tally. What can be checked is internal consistency: a witness
        // that contradicts its own shape is rejected rather than
        // counted as evidence of anything.
        W::Datatypes(w) => {
            use crate::witness::DatatypeReason as R;
            let bad = |why: String| RecheckError::WitnessRejected {
                step: id,
                kind: "datatype",
                why,
            };
            match w.kind {
                R::Disjointness => {
                    if w.constructors.len() != 2 {
                        return Err(bad(format!(
                            "disjointness names {} constructor(s), not 2",
                            w.constructors.len()
                        )));
                    }
                    if w.constructors[0] == w.constructors[1] {
                        return Err(bad(format!(
                            "disjointness names `{}` twice — two DISTINCT constructors \
are what makes it a conflict",
                            w.constructors[0]
                        )));
                    }
                }
                R::CaseSplit => {
                    if w.constructors.is_empty() {
                        return Err(bad(
                            "an exhaustiveness conflict must name the constructors the \
value was excluded from".into(),
                        ));
                    }
                }
                R::Acyclicity | R::Injectivity => {}
            }
            Ok(false)
        }
        W::Opaque { .. } | W::Arrays(_) | W::Polite(_) => Ok(false),
    }
}

/// Does every bound of a Farkas witness follow from what the step assumes?
///
/// `Ok(true)` when every bound with a nonzero multiplier names a source
/// literal, the premises assert that literal, and the bound follows from it
/// by a checkable rule. `Ok(false)` when the witness carries no provenance,
/// cites a source the premises do not assert, or uses a shape this checker
/// cannot read: the step then counts as unverified, not as rejected. `Err`
/// when provenance is present and WRONG: a bound that does not follow from
/// its source, or a variable table that names one term twice or one name for
/// two terms.
///
/// The rules a bound may follow by, with `C·x ⋈ k` the source and
/// `A·x op r` the bound (both normalised to `≤`/`<`/`=`):
///
/// * scaling: `A = λ·C` for some `λ > 0` (any `λ ≠ 0` from an equality);
/// * weakening: `λ·k ≤ r` (`<` where only the bound is strict);
/// * integer rounding: when every variable of the source is `Int`-sorted
///   (`A` is integral by construction), `A·x` is an integer, so `A·x ≤ v`
///   gives `A·x ≤ ⌊v⌋` and `A·x < v` gives `A·x ≤ ⌈v⌉ − 1`. This is the
///   rule behind an integer solver's tightened bounds: `x > 0` over `Int`
///   is `x ≥ 1`, and `2x ≤ 3` is `x ≤ 1`. It was accepted implicitly
///   before, since no bound was related to anything.
fn check_linarith_provenance(
    id: u32,
    w: &crate::witness::LinArithWitness,
    premises: &[&Term],
) -> Result<bool, RecheckError> {
    use crate::witness::BoundOp;
    let bad = |why: String| RecheckError::WitnessRejected { step: id, kind: "Farkas", why };
    if w.vars.is_empty() && w.sources.is_empty() {
        // Even a witness over no variable at all needs a source: a ground
        // bound like `0 ≤ -1` proves nothing about the hypotheses unless one
        // of them says it.
        return Ok(false);
    }
    if w.sources.len() != w.bounds.len() {
        return Err(bad(format!("{} sources for {} bounds", w.sources.len(), w.bounds.len())));
    }
    // The variable table must be a bijection, and leave the `\0` name space
    // to the source terms the table does not name (see `linear_term`).
    if w.vars.iter().any(|(n, _)| n.starts_with('\0')) {
        return Ok(false);
    }
    let mut by_name: HashMap<&str, &Term> = HashMap::new();
    let mut by_term: Vec<(&Term, &str)> = Vec::new();
    for (n, t) in &w.vars {
        if by_name.insert(n.as_str(), t).is_some() {
            return Err(bad(format!("variable `{n}` is named twice")));
        }
        if by_term.iter().any(|(u, _)| u.alpha_eq(t)) {
            return Err(bad(format!("term `{t}` has two variable names")));
        }
        by_term.push((t, n.as_str()));
    }
    // What the premises assert, literal by literal.
    let mut asserted: Vec<(Term, bool)> = Vec::new();
    for p in premises {
        forced_literals(p, true, &mut asserted);
    }
    for (i, (b, m)) in w.bounds.iter().zip(&w.farkas).enumerate() {
        if *m == 0 {
            continue;
        }
        let Some((atom, pol)) = &w.sources[i] else { return Ok(false) };
        if !asserted.iter().any(|(a, p)| p == pol && a.alpha_eq(atom)) {
            // Unverified, not rejected: the theory may legitimately reason
            // from a literal the certificate does not record as a premise.
            // Measured (seed-9 native differential, 356 unsat rows): three
            // steps cite `-1 = -3`, `-2 = -3` and `dt_1 p = 3`, equalities
            // datatype injectivity and selector reduction handed the
            // arithmetic theory. The step is still sound, but this checker
            // cannot see why, so it must not count it as verified (before
            // provenance it did: the bound `0 = -2` re-sums on its own).
            return Ok(false);
        }
        let Some(src) = linear_literal(atom, *pol, &by_term) else { return Ok(false) };
        for n in b.coeffs.iter().map(|(n, _)| n) {
            if !by_name.contains_key(n.as_str()) {
                return Err(bad(format!("bound {i} names `{n}`, which the variable table does not")));
            }
        }
        let mut a: Vec<(String, Q)> = Vec::new();
        for (n, c) in &b.coeffs {
            let Some(q) = Q::int(i128::from(*c)) else { return Ok(false) };
            // A name may appear twice (`x − x`, a Fourier–Motzkin self-loop):
            // its coefficient is the SUM, as `check_farkas` reads it.
            match a.iter_mut().find(|(m, _)| m == n) {
                Some((_, e)) => match e.add(q) {
                    Some(sum) => *e = sum,
                    None => return Ok(false),
                },
                None => a.push((n.clone(), q)),
            }
        }
        a.retain(|(_, c)| !c.is_zero());
        let Some(r) = Q::int(i128::from(b.rhs)) else { return Ok(false) };
        let bound = match b.op {
            BoundOp::Le => Lin { coeffs: a, rel: Rel::Le, k: r },
            BoundOp::Lt => Lin { coeffs: a, rel: Rel::Lt, k: r },
            BoundOp::Eq => Lin { coeffs: a, rel: Rel::Eq, k: r },
            BoundOp::Ge => match (Lin { coeffs: a, rel: Rel::Le, k: r }).negated() {
                Some(l) => l,
                None => return Ok(false),
            },
            BoundOp::Gt => match (Lin { coeffs: a, rel: Rel::Lt, k: r }).negated() {
                Some(l) => l,
                None => return Ok(false),
            },
            BoundOp::Ne => return Err(bad(format!("bound {i} is a disequality"))),
        };
        match implies(&src, &bound) {
            Some(true) => {}
            Some(false) => {
                return Err(bad(format!(
                    "bound {i} does not follow from its source `{}{atom}`",
                    if *pol { "" } else { "¬" }
                )));
            }
            None => return Ok(false),
        }
    }
    Ok(true)
}

/// The literals asserting `t` at `polarity` forces: through `not`, a true
/// `and`, a false `or` and a false `=>`. A disjunction forces nothing.
fn forced_literals(t: &Term, polarity: bool, out: &mut Vec<(Term, bool)>) {
    use adsmt_core::TermInner;
    if let Some(inner) = t.dest_not() {
        forced_literals(&inner, !polarity, out);
        return;
    }
    if let TermInner::App(f, b) = t.kind()
        && let TermInner::App(g, a) = f.kind()
        && let TermInner::Const(c) = g.kind()
    {
        let split = match (c.name.as_str(), polarity) {
            ("and", true) => Some((true, true)),
            ("or", false) => Some((false, false)),
            ("=>", false) => Some((true, false)),
            _ => None,
        };
        if let Some((pa, pb)) = split {
            forced_literals(a, pa, out);
            forced_literals(b, pb, out);
            return;
        }
    }
    out.push((t.clone(), polarity));
}

/// An exact rational over `i128`, CHECKED: an overflow is `None`, which makes
/// the caller give up on verifying (never on accepting).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Q {
    n: i128,
    d: i128,
}

impl Q {
    fn new(n: i128, d: i128) -> Option<Q> {
        if d == 0 {
            return None;
        }
        let g = gcd(n.checked_abs()?, d.checked_abs()?);
        let g = if g == 0 { 1 } else { g };
        let (mut n, mut d) = (n / g, d / g);
        if d < 0 {
            n = n.checked_neg()?;
            d = d.checked_neg()?;
        }
        Some(Q { n, d })
    }
    fn int(n: i128) -> Option<Q> {
        Q::new(n, 1)
    }
    fn zero() -> Q {
        Q { n: 0, d: 1 }
    }
    fn add(self, o: Q) -> Option<Q> {
        Q::new(self.n.checked_mul(o.d)?.checked_add(o.n.checked_mul(self.d)?)?, self.d.checked_mul(o.d)?)
    }
    fn neg(self) -> Option<Q> {
        Some(Q { n: self.n.checked_neg()?, d: self.d })
    }
    fn mul(self, o: Q) -> Option<Q> {
        Q::new(self.n.checked_mul(o.n)?, self.d.checked_mul(o.d)?)
    }
    fn div(self, o: Q) -> Option<Q> {
        Q::new(self.n.checked_mul(o.d)?, self.d.checked_mul(o.n)?)
    }
    fn is_zero(self) -> bool {
        self.n == 0
    }
    fn signum(self) -> i128 {
        self.n.signum()
    }
    fn le(self, o: Q) -> Option<bool> {
        Some(self.n.checked_mul(o.d)? <= o.n.checked_mul(self.d)?)
    }
    fn lt(self, o: Q) -> Option<bool> {
        Some(self.n.checked_mul(o.d)? < o.n.checked_mul(self.d)?)
    }
    fn floor(self) -> Q {
        Q { n: self.n.div_euclid(self.d), d: 1 }
    }
    fn ceil(self) -> Option<Q> {
        if self.d == 1 { Some(self) } else { Q::int(self.n.div_euclid(self.d).checked_add(1)?) }
    }
    /// A numeral as the front ends spell one.
    fn parse(s: &str) -> Option<Q> {
        let s = s.strip_prefix("int:").or_else(|| s.strip_prefix("real:")).unwrap_or(s);
        let (neg, body) = match s.strip_prefix('-') {
            Some(r) => (true, r),
            None => (false, s),
        };
        if body.is_empty() || !body.bytes().all(|b| b.is_ascii_digit() || b == b'.') {
            return None;
        }
        let q = match body.split_once('.') {
            Some((ip, fp)) => {
                let digits: i128 = format!("{ip}{fp}").parse().ok()?;
                Q::new(digits, 10i128.checked_pow(u32::try_from(fp.len()).ok()?)?)?
            }
            None => Q::int(body.parse().ok()?)?,
        };
        if neg { q.neg() } else { Some(q) }
    }
}

fn gcd(mut a: i128, mut b: i128) -> i128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Rel {
    Le,
    Lt,
    Eq,
}

/// `Σ coeffs ⋈ k` by variable name, plus whether every variable is `Int`.
#[derive(Clone, Debug)]
struct Lin {
    coeffs: Vec<(String, Q)>,
    rel: Rel,
    k: Q,
}

impl Lin {
    /// `C·x ≥ k` as `−C·x ≤ −k` (and `>` as `<`).
    fn negated(self) -> Option<Lin> {
        let mut coeffs = Vec::with_capacity(self.coeffs.len());
        for (n, c) in self.coeffs {
            coeffs.push((n, c.neg()?));
        }
        Some(Lin { coeffs, rel: self.rel, k: self.k.neg()? })
    }
    fn coeff(&self, n: &str) -> Q {
        self.coeffs.iter().find(|(m, _)| m == n).map(|(_, c)| *c).unwrap_or(Q::zero())
    }
}

/// A source literal as `Σ cᵢ·xᵢ ⋈ k` over the witness's variable names,
/// plus whether every variable in it is an integer; `None` for a shape this
/// checker does not read.
struct Source {
    lin: Lin,
    integral: bool,
}

fn linear_literal(atom: &Term, polarity: bool, by_term: &[(&Term, &str)]) -> Option<Source> {
    let mut extra: Vec<Term> = Vec::new();
    use adsmt_core::TermInner;
    let TermInner::App(f, rhs) = atom.kind() else { return None };
    let TermInner::App(g, lhs) = f.kind() else { return None };
    let TermInner::Const(c) = g.kind() else { return None };
    // `lhs op rhs` as `lhs − rhs op 0`, `op` read at `polarity`.
    let (rel, flip) = match (c.name.as_str(), polarity) {
        ("<=", true) | (">", false) => (Rel::Le, false),
        ("<", true) | (">=", false) => (Rel::Lt, false),
        (">=", true) | ("<", false) => (Rel::Le, true),
        (">", true) | ("<=", false) => (Rel::Lt, true),
        ("=", true) => (Rel::Eq, false),
        _ => return None,
    };
    // Only an arithmetic comparison is a linear constraint: `a = b` over an
    // uninterpreted sort, or `p = q` over `Bool`, is not one, whatever names
    // the witness's table gives its sides.
    if !matches!(lhs.type_of().to_string().as_str(), "Int" | "Real") {
        return None;
    }
    let mut terms: Vec<(String, Q)> = Vec::new();
    let mut konst = Q::zero();
    let mut integral = true;
    let mut acc = Acc { terms: &mut terms, konst: &mut konst, integral: &mut integral, extra: &mut extra };
    linear_term(lhs, Q::int(1)?, by_term, &mut acc)?;
    linear_term(rhs, Q::int(-1)?, by_term, &mut acc)?;
    terms.retain(|(_, c)| !c.is_zero());
    let lin = Lin { coeffs: terms, rel, k: konst.neg()? };
    let lin = if flip { lin.negated()? } else { lin };
    Some(Source { lin, integral })
}

/// Where `linear_term` accumulates.
struct Acc<'a> {
    terms: &'a mut Vec<(String, Q)>,
    konst: &'a mut Q,
    integral: &'a mut bool,
    /// Terms the witness's table does not name. They become variables of
    /// their own, named `\0<index>` (a name space the table may not use), so
    /// a source like `n + 1 > n` can cancel them. A bound may not mention
    /// them, so a relation that needs one fails.
    extra: &'a mut Vec<Term>,
}

/// Is `name` spelled as an arithmetic numeral (`int:12`, `real:1.5`, `12`,
/// `-1.5`), whether or not [`Q::parse`] can hold its value?
fn numeral_spelling(name: &str) -> bool {
    let s = name.strip_prefix("int:").or_else(|| name.strip_prefix("real:")).unwrap_or(name);
    let body = s.strip_prefix('-').unwrap_or(s);
    !body.is_empty()
        && body.bytes().all(|b| b.is_ascii_digit() || b == b'.')
        && body.bytes().filter(|b| *b == b'.').count() <= 1
        && body.bytes().next().is_some_and(|b| b.is_ascii_digit())
}

/// Add `scale · t` to the accumulator.
fn linear_term(t: &Term, scale: Q, by_term: &[(&Term, &str)], acc: &mut Acc<'_>) -> Option<()> {
    use adsmt_core::TermInner;
    let add_var = |acc: &mut Acc<'_>, n: String, ty_int: bool| -> Option<()> {
        if !ty_int {
            *acc.integral = false;
        }
        match acc.terms.iter_mut().find(|(m, _)| *m == n) {
            Some((_, c)) => *c = c.add(scale)?,
            None => acc.terms.push((n, scale)),
        }
        Some(())
    };
    if let Some((_, n)) = by_term.iter().find(|(u, _)| u.alpha_eq(t)) {
        return add_var(acc, n.to_string(), t.type_of().to_string() == "Int");
    }
    match t.kind() {
        TermInner::Const(c) => {
            if let Some(q) = Q::parse(&c.name) {
                *acc.konst = acc.konst.add(q.mul(scale)?)?;
                return Some(());
            }
            // A numeral past this checker's i128 arithmetic is not read: the
            // source stays unreplayed (faith), never an opaque variable — as
            // a variable, a genuine certificate whose producer reduced the
            // numeral exactly would be refused ("does not follow").
            if numeral_spelling(&c.name) {
                return None;
            }
        }
        TermInner::App(f, x) => {
            if let TermInner::Const(c) = f.kind() {
                match c.name.as_str() {
                    "-" => return linear_term(x, scale.neg()?, by_term, acc),
                    // The `Int → Real` coercion is the identity on values; the
                    // variable under it is still an integer.
                    "to_real" | "int2real" => return linear_term(x, scale, by_term, acc),
                    _ => {}
                }
            }
            if let TermInner::App(g, a) = f.kind()
                && let TermInner::Const(c) = g.kind()
            {
                match c.name.as_str() {
                    "+" => {
                        linear_term(a, scale, by_term, acc)?;
                        return linear_term(x, scale, by_term, acc);
                    }
                    "-" => {
                        linear_term(a, scale, by_term, acc)?;
                        return linear_term(x, scale.neg()?, by_term, acc);
                    }
                    "*" => {
                        return match (const_value(a), const_value(x)) {
                            (Some(k), _) => linear_term(x, scale.mul(k)?, by_term, acc),
                            (_, Some(k)) => linear_term(a, scale.mul(k)?, by_term, acc),
                            _ => None,
                        };
                    }
                    "/" => {
                        let k = const_value(x)?;
                        if k.is_zero() {
                            return None;
                        }
                        return linear_term(a, scale.div(k)?, by_term, acc);
                    }
                    // Other interpreted operators have a meaning this reader
                    // does not model; treating one as a variable could
                    // relate a bound to it wrongly in neither direction, but
                    // there is no need to: give up.
                    "div" | "mod" | "abs" | "ite" | "select" | "store" => return None,
                    _ => {}
                }
            }
        }
        TermInner::Var(_) => {}
        TermInner::Lam(..) => return None,
    }
    // A variable or an uninterpreted application the table does not name.
    let i = match acc.extra.iter().position(|u| u.alpha_eq(t)) {
        Some(i) => i,
        None => {
            acc.extra.push(t.clone());
            acc.extra.len() - 1
        }
    };
    add_var(acc, format!("\0{i}"), t.type_of().to_string() == "Int")
}

/// The value of a ground arithmetic term, when it is one.
fn const_value(t: &Term) -> Option<Q> {
    let (mut terms, mut k, mut integral, mut extra) = (Vec::new(), Q::zero(), true, Vec::new());
    let mut acc = Acc { terms: &mut terms, konst: &mut k, integral: &mut integral, extra: &mut extra };
    linear_term(t, Q::int(1)?, &[], &mut acc)?;
    terms.is_empty().then_some(k)
}

/// Does the source imply the bound? `None` when it cannot tell.
fn implies(src: &Source, bound: &Lin) -> Option<bool> {
    let s = &src.lin;
    // A source with no variable is a closed question: false implies
    // everything, true implies only bounds that are themselves true.
    if s.coeffs.is_empty() {
        let holds = match s.rel {
            Rel::Le => Q::zero().le(s.k)?,
            Rel::Lt => Q::zero().lt(s.k)?,
            Rel::Eq => s.k.is_zero(),
        };
        if !holds {
            return Some(true);
        }
        if !bound.coeffs.is_empty() {
            return Some(false);
        }
        return Some(match bound.rel {
            Rel::Le => Q::zero().le(bound.k)?,
            Rel::Lt => Q::zero().lt(bound.k)?,
            Rel::Eq => bound.k.is_zero(),
        });
    }
    // λ from the first variable of the source; every coefficient must agree.
    let (n0, c0) = &s.coeffs[0];
    let lambda = bound.coeff(n0).div(*c0)?;
    if lambda.is_zero() {
        return Some(false);
    }
    let names: Vec<&String> =
        s.coeffs.iter().map(|(n, _)| n).chain(bound.coeffs.iter().map(|(n, _)| n)).collect();
    for n in names {
        if s.coeff(n).mul(lambda)? != bound.coeff(n) {
            return Some(false);
        }
    }
    let v = s.k.mul(lambda)?;
    match (s.rel, bound.rel) {
        (Rel::Eq, Rel::Eq) => Some(v == bound.k),
        (_, Rel::Eq) => Some(false),
        (Rel::Le | Rel::Lt, _) if lambda.signum() < 0 => Some(false),
        (srel, brel) => {
            let strict_src = srel == Rel::Lt;
            if src.integral {
                // `A·x` is an integer: round the source's bound to one.
                let t = if strict_src { v.ceil()?.add(Q::int(-1)?)? } else { v.floor() };
                Some(if brel == Rel::Lt { t.lt(bound.k)? } else { t.le(bound.k)? })
            } else {
                Some(match brel {
                    Rel::Le => v.le(bound.k)?,
                    _ if strict_src => v.le(bound.k)?,
                    _ => v.lt(bound.k)?,
                })
            }
        }
    }
}

/// Collect the conjuncts of `t`, recursing through nested `and`s.
///
/// Everything a conjunction asserts is asserted, so splitting it is
/// sound. Only `and` is split.
fn flatten_conjunction(t: &Term, out: &mut Vec<Term>) {
    use adsmt_core::TermInner;
    // `and a b` is `App(App(and, a), b)`.
    if let TermInner::App(f, b) = t.kind()
        && let TermInner::App(g, a) = f.kind()
        && matches!(g.kind(), TermInner::Const(c) if c.name == "and")
    {
        flatten_conjunction(a, out);
        flatten_conjunction(b, out);
        return;
    }
    out.push(t.clone());
}

/// Is this the boolean constant `false`?
fn is_false(t: &Term) -> bool {
    matches!(t.kind(), adsmt_core::TermInner::Const(c) if c.name == "false")
}

/// The equation an [`crate::witness::EufStep`] chain proves.
fn euf_conclusion(
    id: u32,
    step: &crate::witness::EufStep,
) -> Result<Term, RecheckError> {
    use crate::witness::EufStep as E;
    let bad = |why: String| RecheckError::WitnessRejected { step: id, kind: "EUF", why };
    Ok(match step {
        E::Reflexivity(t) => {
            Term::mk_eq(t.clone(), t.clone()).map_err(|e| bad(e.to_string()))?
        }
        // A hypothesis must BE an equation; the chain cannot introduce
        // an arbitrary formula and call it an equality.
        E::Hypothesis(t) => {
            if t.dest_eq().is_none() {
                return Err(bad(format!("hypothesis `{t}` is not an equation")));
            }
            t.clone()
        }
        E::Congruence { head, subs } => {
            // `f(s1..sn) = f(t1..tn)` from `si = ti` — the witness form
            // of MK_COMB, applied one argument at a time.
            let (mut lhs, mut rhs) = (head.clone(), head.clone());
            for sub in subs {
                let eq = euf_conclusion(id, sub)?;
                let (l, r) = eq
                    .dest_eq()
                    .ok_or_else(|| bad(format!("sub-step proves `{eq}`, not an equation")))?;
                lhs = Term::app(lhs, l).map_err(|e| bad(e.to_string()))?;
                rhs = Term::app(rhs, r).map_err(|e| bad(e.to_string()))?;
            }
            Term::mk_eq(lhs, rhs).map_err(|e| bad(e.to_string()))?
        }
        E::Transitive(a, b) => {
            let (ea, eb) = (euf_conclusion(id, a)?, euf_conclusion(id, b)?);
            let (s, t1) = ea.dest_eq().ok_or_else(|| bad(format!("`{ea}` is not an equation")))?;
            let (t2, u) = eb.dest_eq().ok_or_else(|| bad(format!("`{eb}` is not an equation")))?;
            if !t1.alpha_eq(&t2) {
                return Err(bad(format!("middle terms differ: `{t1}` vs `{t2}`")));
            }
            Term::mk_eq(s, u).map_err(|e| bad(e.to_string()))?
        }
        E::Symmetric(a) => {
            let ea = euf_conclusion(id, a)?;
            let (s, t) = ea.dest_eq().ok_or_else(|| bad(format!("`{ea}` is not an equation")))?;
            Term::mk_eq(t, s).map_err(|e| bad(e.to_string()))?
        }
    })
}

/// Re-sum a Farkas combination and confirm it yields a false bound.
///
/// Every multiplier must be nonnegative (a negative one flips the
/// inequality and proves nothing), and the weighted sum must have all
/// variable coefficients cancel while the resulting constant bound is
/// arithmetically false — which is exactly the contradiction the
/// theory solver claimed to find.
fn check_farkas(
    id: u32,
    w: &crate::witness::LinArithWitness,
) -> Result<(), RecheckError> {
    use crate::witness::BoundOp;
    let bad = |why: String| RecheckError::WitnessRejected { step: id, kind: "Farkas", why };
    if w.farkas.len() != w.bounds.len() {
        return Err(bad(format!(
            "{} multipliers for {} bounds",
            w.farkas.len(),
            w.bounds.len()
        )));
    }
    let mut coeffs: std::collections::BTreeMap<String, i128> = Default::default();
    let mut rhs: i128 = 0;
    // The combined relation is the strictest of the parts: any strict
    // bound in the combination makes the sum strict.
    let mut strict = false;
    for (b, &m) in w.bounds.iter().zip(&w.farkas) {
        // An INEQUALITY needs a nonnegative multiplier — a negative one
        // flips it and proves nothing. An EQUALITY is two inequalities
        // at once, so its multiplier is unconstrained; requiring it
        // nonnegative would reject valid certificates that use an
        // equality in the `≥` direction.
        if m < 0 && !matches!(b.op, BoundOp::Eq) {
            return Err(bad(format!(
                "multiplier {m} is negative on a non-equality bound"
            )));
        }
        if m == 0 {
            continue;
        }
        // Normalise every bound to `expr ≤ rhs` (or `<`).
        let (flip, is_strict) = match b.op {
            BoundOp::Le => (false, false),
            BoundOp::Lt => (false, true),
            BoundOp::Ge => (true, false),
            BoundOp::Gt => (true, true),
            BoundOp::Eq => (false, false),
            BoundOp::Ne => {
                return Err(bad("a `≠` bound has no Farkas normal form".into()));
            }
        };
        let sign: i128 = if flip { -1 } else { 1 };
        strict |= is_strict;
        // Each product of two i64s fits an i128, but a SUM of them need not:
        // a wrapped sum can turn a satisfiable set of bounds into an
        // "evidently false" one. Every operation is checked, and an overflow
        // fails the witness.
        let overflow = || bad("the combination overflows 128-bit arithmetic".into());
        let term = |c: i64| sign.checked_mul(c as i128).and_then(|x| x.checked_mul(m as i128));
        for (v, c) in &b.coeffs {
            let e = coeffs.entry(v.clone()).or_default();
            *e = term(*c).and_then(|t| e.checked_add(t)).ok_or_else(overflow)?;
        }
        rhs = term(b.rhs).and_then(|t| rhs.checked_add(t)).ok_or_else(overflow)?;
    }
    if let Some((v, c)) = coeffs.iter().find(|(_, c)| **c != 0) {
        return Err(bad(format!(
            "variable `{v}` does not cancel (coefficient {c})"
        )));
    }
    // `0 ≤ rhs` is false iff rhs < 0; `0 < rhs` is false iff rhs ≤ 0.
    let contradictory = if strict { rhs <= 0 } else { rhs < 0 };
    if !contradictory {
        return Err(bad(format!(
            "the combination yields `0 {} {rhs}`, which is not false",
            if strict { "<" } else { "≤" }
        )));
    }
    Ok(())
}


/// A one-block trust tally, for an emitted file's header.
///
/// Constraint (3)(C) rule 3: "count the user assumptions and their
/// sources at certificate level, and report them alongside the
/// acceptance criterion's oracle count". A reader of the emitted theory
/// should not have to run the prover to learn what the file rests on.
///
/// Lines are prefixed with `comment`, so each backend passes its own
/// comment marker (`--`, `(*`, ...).
pub fn trust_summary(cert: &Certificate, comment: &str) -> String {
    use std::fmt::Write;
    let mut out = String::new();
    let Ok(rep) = cert.recheck() else {
        // A cert that does not re-check must say so rather than print a
        // reassuring tally: the numbers would describe a derivation that
        // does not hold.
        let _ = writeln!(
            out,
            "{comment} TRUST: this certificate does NOT re-check. Treat every \
step as unverified."
        );
        return out;
    };
    let (theory, instance, assumed) = rep.trust_counts();
    let _ = writeln!(out, "{comment} Trust surface of this file:");
    let _ = writeln!(
        out,
        "{comment}   {} step(s) re-derived from the HOL kernel rules",
        rep.structural_steps
    );
    let _ = writeln!(
        out,
        "{comment}   {theory} theory oracle(s) — {} with a witness re-checked \
offline, {} taken on faith",
        rep.verified_witnesses(),
        rep.unverified_witnesses()
    );
    if instance > 0 {
        let _ = writeln!(out, "{comment}   {instance} type-class instance witness(es)");
    }
    // The line that matters most: an assumption is NOT a proof, and
    // everything below it is conditional on it.
    let _ = writeln!(
        out,
        "{comment}   {assumed} USER-SUPPLIED assumption(s){}",
        if assumed > 0 { " — the result is conditional on these" } else { "" }
    );
    for (id, src) in &rep.trusted {
        if matches!(src, TrustSource::Assumed) {
            let _ = writeln!(out, "{comment}     - s{} (see `adsmt_assumed_s{}`)", id.0, id.0);
        }
    }
    // Premises the LOWERING asserted (the Nat/WNat refinement collapse
    // re-stating the carrier bounds). Printed only when present, so a
    // certificate without them keeps its header byte for byte.
    let conventions = rep.conventions();
    if conventions > 0 {
        let _ = writeln!(
            out,
            "{comment}   {conventions} LOWERING-CONVENTION premise(s) — Nat/WNat \
bounds the lowering asserted (the kernel's typing, restated), not the program's \
hypotheses"
        );
        for (id, src) in &rep.trusted {
            if matches!(src, TrustSource::Convention) {
                let _ = writeln!(out, "{comment}     - s{}", id.0);
            }
        }
    }
    out
}

fn rule_name(body: &StepBody) -> &'static str {
    match body {
        StepBody::Assume(_) => "ASSUME",
        StepBody::Refl(_) => "REFL",
        StepBody::Trans { .. } => "TRANS",
        StepBody::MkComb { .. } => "MK_COMB",
        StepBody::Abs { .. } => "ABS",
        StepBody::Beta { .. } => "BETA",
        StepBody::EqMp { .. } => "EQ_MP",
        StepBody::Deduct { .. } => "DEDUCT",
        StepBody::Inst { .. } => "INST",
        StepBody::InstType { .. } => "INST_TYPE",
        StepBody::Theory { .. } => "THEORY",
        StepBody::Instance { .. } => "INSTANCE",
        StepBody::Assumed { .. } => "ASSUMED",
    }
}

/// Re-derive one structural step's sequent from its parents'.
fn derive<'a>(
    id: u32,
    body: &StepBody,
    parent: &dyn Fn(StepId) -> &'a Sequent,
) -> Result<Sequent, RecheckError> {
    let rule = rule_name(body);
    let eq_of = |s: &Sequent| -> Result<(Term, Term), RecheckError> {
        s.concl.dest_eq().ok_or_else(|| RecheckError::NotAnEquation {
            step: id,
            rule,
            found: s.concl.to_string(),
        })
    };
    let ill = |why: String| RecheckError::IllFormed { step: id, rule, why };

    Ok(match body {
        StepBody::Assume(t) => Sequent { hyps: vec![t.clone()], concl: t.clone() },

        StepBody::Refl(t) => Sequent {
            hyps: Vec::new(),
            concl: Term::mk_eq(t.clone(), t.clone()).map_err(|e| ill(e.to_string()))?,
        },

        StepBody::Trans { lhs, rhs } => {
            let (a, b) = (parent(*lhs), parent(*rhs));
            let (s, t1) = eq_of(a)?;
            let (t2, u) = eq_of(b)?;
            if !t1.alpha_eq(&t2) {
                return Err(ill(format!("middle terms differ: `{t1}` vs `{t2}`")));
            }
            Sequent {
                hyps: union_hyps(&a.hyps, &b.hyps),
                concl: Term::mk_eq(s, u).map_err(|e| ill(e.to_string()))?,
            }
        }

        StepBody::MkComb { fun_eq, arg_eq } => {
            let (a, b) = (parent(*fun_eq), parent(*arg_eq));
            let (f, g) = eq_of(a)?;
            let (x, y) = eq_of(b)?;
            let lhs = Term::app(f, x).map_err(|e| ill(e.to_string()))?;
            let rhs = Term::app(g, y).map_err(|e| ill(e.to_string()))?;
            Sequent {
                hyps: union_hyps(&a.hyps, &b.hyps),
                concl: Term::mk_eq(lhs, rhs).map_err(|e| ill(e.to_string()))?,
            }
        }

        StepBody::Abs { var, eq } => {
            let a = parent(*eq);
            // The side condition is the whole content of ABS: without
            // it, `x ⊢ x = c` would abstract to `x ⊢ (λx. x) = (λx. c)`.
            if a.hyps.iter().any(|h| h.free_vars().iter().any(|fv| **fv == *var)) {
                return Err(ill(format!("`{}` is free in the hypotheses", var.name)));
            }
            let (s, t) = eq_of(a)?;
            Sequent {
                hyps: a.hyps.clone(),
                concl: Term::mk_eq(Term::lam(var.clone(), s), Term::lam(var.clone(), t))
                    .map_err(|e| ill(e.to_string()))?,
            }
        }

        StepBody::Beta { redex } => {
            let reduced = redex.beta_reduce().map_err(|e| ill(e.to_string()))?;
            Sequent {
                hyps: Vec::new(),
                concl: Term::mk_eq(redex.clone(), reduced)
                    .map_err(|e| ill(e.to_string()))?,
            }
        }

        StepBody::EqMp { iff, p } => {
            let (a, b) = (parent(*iff), parent(*p));
            let (lhs, rhs) = a.concl.dest_iff().or_else(|| a.concl.dest_eq()).ok_or_else(
                || RecheckError::NotAnEquation {
                    step: id,
                    rule,
                    found: a.concl.to_string(),
                },
            )?;
            if !lhs.alpha_eq(&b.concl) {
                return Err(ill(format!(
                    "`{}` is not the left side of `{} = {}`",
                    b.concl, lhs, rhs
                )));
            }
            Sequent { hyps: union_hyps(&a.hyps, &b.hyps), concl: rhs }
        }

        StepBody::Deduct { a, b } => {
            let (x, y) = (parent(*a), parent(*b));
            let hyps = union_hyps(
                &remove_hyp(&x.hyps, &y.concl),
                &remove_hyp(&y.hyps, &x.concl),
            );
            Sequent {
                hyps,
                concl: Term::mk_eq(x.concl.clone(), y.concl.clone())
                    .map_err(|e| ill(e.to_string()))?,
            }
        }

        StepBody::Inst { sigma, thm } => {
            let a = parent(*thm);
            let map: IndexMap<std::sync::Arc<Var>, Term> =
                sigma.iter().map(|(v, t)| (v.clone(), t.clone())).collect();
            let mut hyps = Vec::with_capacity(a.hyps.len());
            for h in &a.hyps {
                hyps.push(h.subst(&map).map_err(|e| ill(e.to_string()))?);
            }
            Sequent {
                hyps,
                concl: a.concl.subst(&map).map_err(|e| ill(e.to_string()))?,
            }
        }

        StepBody::InstType { sigma, thm } => {
            let a = parent(*thm);
            let map: IndexMap<std::sync::Arc<adsmt_core::TyVar>, Type> =
                sigma.iter().map(|(v, t)| (v.clone(), t.clone())).collect();
            Sequent {
                hyps: a.hyps.iter().map(|h| h.type_subst(&map)).collect(),
                concl: a.concl.type_subst(&map),
            }
        }

        StepBody::Theory { .. } | StepBody::Instance { .. } | StepBody::Assumed { .. } => {
            unreachable!("non-structural bodies are handled by the caller")
        }
    })
}

/// Compare a derived sequent against the recorded one.
///
/// Conclusions must be α-equivalent. Hypotheses are compared as SETS
/// modulo α: the kernel's `union_hyps` fixes an order, but a producer
/// that reorders or de-duplicates differently has still recorded the
/// same sequent, and failing on that would report tampering where there
/// is none.
fn check_matches(
    id: u32,
    rule: &'static str,
    derived: &Sequent,
    recorded: &Sequent,
) -> Result<(), RecheckError> {
    if !derived.concl.alpha_eq(&recorded.concl) {
        return Err(RecheckError::ConclusionMismatch {
            step: id,
            rule,
            recorded: recorded.concl.to_string(),
            derived: derived.concl.to_string(),
        });
    }
    if !same_hyp_set(&derived.hyps, &recorded.hyps) {
        return Err(RecheckError::HypothesisMismatch {
            step: id,
            rule,
            recorded: join(&recorded.hyps),
            derived: join(&derived.hyps),
        });
    }
    Ok(())
}

fn join(ts: &[Term]) -> String {
    ts.iter().map(|t| t.to_string()).collect::<Vec<_>>().join("; ")
}

fn same_hyp_set(a: &[Term], b: &[Term]) -> bool {
    a.iter().all(|x| b.iter().any(|y| x.alpha_eq(y)))
        && b.iter().all(|y| a.iter().any(|x| x.alpha_eq(y)))
}

/// The kernel's hypothesis union, re-implemented because
/// `adsmt_core::union_hyps` is `pub(crate)` — deliberately, since it is
/// part of how a theorem is built. Same semantics: `a`'s order, then
/// `b`'s new entries.
fn union_hyps(a: &[Term], b: &[Term]) -> Vec<Term> {
    let mut out = a.to_vec();
    let mut seen: HashMap<Term, ()> = a.iter().map(|t| (t.clone(), ())).collect();
    for h in b {
        if seen.insert(h.clone(), ()).is_none() {
            out.push(h.clone());
        }
    }
    out
}

fn remove_hyp(a: &[Term], target: &Term) -> Vec<Term> {
    a.iter().filter(|h| !h.alpha_eq(target)).cloned().collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::canonical::CertBuilder;
    use crate::recorder::{recorder as r, ProofHandle};
    use adsmt_core::{Term, Type};

    fn int_() -> Type {
        Type::const_("Int", adsmt_core::Kind::Type)
    }
    fn x() -> Term {
        Term::var("x", int_())
    }
    fn p() -> Term {
        Term::var("p", Type::bool_())
    }

    /// A lowering-convention mark: tallied apart, rendered, serialised only
    /// when present, and refused on a non-`Assume` step.
    #[test]
    fn a_convention_mark_is_tallied_rendered_and_checked() {
        let mut b = CertBuilder::default();
        let h: ProofHandle = r::assume(&mut b, p()).unwrap();
        let plain = b.snapshot(h.step());
        let plain_header = trust_summary(&plain, "--");
        b.mark_convention(h.step());
        b.mark_convention(h.step()); // idempotent
        let cert = b.snapshot(h.step());
        assert_eq!(cert.conventions, vec![h.step()]);
        let rep = cert.recheck().expect("re-checks");
        assert_eq!(rep.conventions(), 1);
        assert_eq!(rep.trust_counts(), (0, 0, 0), "not a user assumption");
        assert_eq!(rep.structural_steps, 1, "still an ASSUME premise");
        let header = trust_summary(&cert, "--");
        assert!(header.contains("1 LOWERING-CONVENTION premise(s)"), "{header}");
        assert!(header.starts_with(&plain_header), "an unmarked header is unchanged");
        assert!(!plain_header.contains("CONVENTION"), "{plain_header}");
        assert!(crate::emit::emit_certificate(&cert).contains(":convention)"));
        assert!(!crate::emit::emit_certificate(&plain).contains(":convention"));
        let lean = crate::lean_emit::emit_lean(&cert);
        assert!(lean.contains("Lowering-convention premises"), "{lean}");
        // wire: absent when empty (old shape), round-trips when present
        let j = serde_json::to_string(&plain).unwrap();
        assert!(!j.contains("conventions"), "{j}");
        let back: crate::canonical::Certificate =
            serde_json::from_str(&serde_json::to_string(&cert).unwrap()).unwrap();
        assert_eq!(back.conventions, cert.conventions);
        // a mark on a non-Assume step is refused
        let mut b = CertBuilder::default();
        let rf = r::refl(&mut b, &x()).unwrap();
        b.mark_convention(rf.step());
        let bad = b.snapshot(rf.step());
        assert!(matches!(bad.recheck(), Err(RecheckError::BadConvention(_))));
    }

    #[test]
    fn a_recorder_built_certificate_rechecks() {
        let mut b = CertBuilder::default();
        let r1: ProofHandle = r::refl(&mut b, &x()).unwrap();
        let r2 = r::refl(&mut b, &x()).unwrap();
        let t = r::trans(&mut b, &r1, &r2).unwrap();
        let cert = b.snapshot(t.step());
        let rep = cert.recheck().expect("must re-check");
        assert_eq!(rep.structural_steps, 3);
        assert!(rep.trusted.is_empty());
    }

    #[test]
    fn mk_comb_rechecks() {
        let mut b = CertBuilder::default();
        let f = Term::var("f", Type::fun(int_(), int_()).unwrap());
        let feq: ProofHandle = r::refl(&mut b, &f).unwrap();
        let xeq = r::refl(&mut b, &x()).unwrap();
        let c = r::mk_comb(&mut b, &feq, &xeq).unwrap();
        let cert = b.snapshot(c.step());
        let rep = cert.recheck().expect("must re-check");
        assert_eq!(rep.structural_steps, 3);
        // `⊢ f x = f x`
        let (l, rr) = cert.final_sequent().unwrap().concl.dest_eq().unwrap();
        assert_eq!(l.to_string(), "f x");
        assert_eq!(rr.to_string(), "f x");
    }

    /// The property that makes this worth having: an edited certificate
    /// must FAIL, not pass. Same shape as `CasProof::recheck` — a
    /// tampered witness never becomes a wrong verdict.
    #[test]
    fn a_tampered_conclusion_is_rejected() {
        let mut b = CertBuilder::default();
        let r1: ProofHandle = r::refl(&mut b, &x()).unwrap();
        let r2 = r::refl(&mut b, &x()).unwrap();
        let t = r::trans(&mut b, &r1, &r2).unwrap();
        let mut cert = b.snapshot(t.step());
        // Swap the TRANS conclusion for something it does not prove.
        cert.steps[2].result.concl = p();
        match cert.recheck() {
            Err(RecheckError::ConclusionMismatch { step, rule, .. }) => {
                assert_eq!((step, rule), (2, "TRANS"));
            }
            other => panic!("tampering must be caught, got {other:?}"),
        }
    }

    #[test]
    fn a_forward_parent_reference_is_rejected() {
        let mut b = CertBuilder::default();
        let r1: ProofHandle = r::refl(&mut b, &x()).unwrap();
        let r2 = r::refl(&mut b, &x()).unwrap();
        let t = r::trans(&mut b, &r1, &r2).unwrap();
        let mut cert = b.snapshot(t.step());
        // A step that cites itself would otherwise justify itself.
        cert.steps[2].body = StepBody::Trans { lhs: StepId(2), rhs: StepId(1) };
        assert!(matches!(cert.recheck(), Err(RecheckError::BadParent(2, 2))));
    }

    #[test]
    fn abs_side_condition_is_enforced() {
        let mut b = CertBuilder::default();
        let v = adsmt_core::Var { name: "x".into(), ty: int_() };
        // `x = x ⊢ x = x`, then ABS over `x` — which is free in the
        // hypothesis, so the rule must not apply.
        let eq = Term::mk_eq(x(), x()).unwrap();
        let h: ProofHandle = r::assume(&mut b, eq).unwrap();
        let a = r::abs(&mut b, v.clone(), &h);
        // The recorder's kernel already refuses it; the point here is
        // that a certificate carrying such a step is refused too.
        assert!(a.is_err(), "kernel must refuse ABS with the var free in hyps");
    }

    #[test]
    fn an_instance_step_is_refused() {
        // The forged shape: any conclusion, no hypotheses, sub-proofs that do
        // not exist. It used to re-check as one "trusted" step.
        let mut b = CertBuilder::default();
        let w = crate::witness::InstanceWitness {
            instance_id: "Eq_Int".into(),
            sub_proofs: vec![StepId(99), StepId(0)],
        };
        let s = r::instance(&mut b, "Eq", vec![int_()], w, vec![], p());
        let cert = b.snapshot(s);
        assert_eq!(
            cert.recheck(),
            Err(RecheckError::UncheckedInstance { step: 0, relation: "Eq".into() })
        );
    }

    #[test]
    fn trust_sources_are_counted_not_checked() {
        let mut b = CertBuilder::default();
        let h: ProofHandle = r::assume(&mut b, p()).unwrap();
        let a = r::assumed(&mut b, p(), Some("abduced".into())).unwrap();
        let cert = b.snapshot(a.step());
        let rep = cert.recheck().expect("must re-check");
        let (theory, instance, assumed) = rep.trust_counts();
        assert_eq!((theory, instance, assumed), (0, 0, 1));
        assert_eq!(rep.structural_steps, 1); // the ASSUME
        let _ = h;
    }

    #[test]
    fn a_certificate_that_survives_serialisation_still_rechecks() {
        // Round-trip through the REAL wire, not a hand-built payload:
        // a re-check that only works on in-memory certs would not
        // protect the path that actually matters.
        let mut b = CertBuilder::default();
        let f = Term::var("f", Type::fun(int_(), int_()).unwrap());
        let feq: ProofHandle = r::refl(&mut b, &f).unwrap();
        let xeq = r::refl(&mut b, &x()).unwrap();
        let c = r::mk_comb(&mut b, &feq, &xeq).unwrap();
        let cert = b.snapshot(c.step());
        let json = serde_json::to_string(&cert).unwrap();
        let back: Certificate = serde_json::from_str(&json).unwrap();
        assert_eq!(back.recheck().unwrap(), cert.recheck().unwrap());
    }

    // ---- witness re-checking ----

    use crate::witness::{
        BoundOp, EufStep, EufWitness, LinArithWitness, LinearBound, TheoryWitness,
    };

    fn drat_cert(clauses: Vec<Vec<i32>>, steps: Vec<Vec<i32>>) -> Certificate {
        let mut b = CertBuilder::default();
        let mut proof = adsmt_parser_lfsc_drat::drat::DratProof::new();
        for c in steps {
            proof.add(c);
        }
        let id = r::theory(
            &mut b,
            "SAT",
            TheoryWitness::Drat {
                clauses,
                proof,
                dimacs_bytes: Vec::new(),
                alethe_bytes: Vec::new(),
                lfsc_bytes: Vec::new(),
                coq_bytes: Vec::new(),
                atoms: Vec::new(),
            },
            Vec::new(),
            Vec::new(),
            Term::const_("false", Type::bool_()),
        );
        b.snapshot(id)
    }

    /// A refutation over bare numbers proves nothing about the step it sits
    /// in: it is valid as DRAT but UNBOUND, so it counts as taken on faith.
    #[test]
    fn an_unbound_drat_witness_is_valid_but_counted_as_faith() {
        // (p) ∧ (¬p) is refuted by deriving the empty clause.
        let cert = drat_cert(vec![vec![1], vec![-1]], vec![vec![]]);
        let rep = cert.recheck().expect("must re-check");
        assert_eq!(rep.verified_witnesses(), 0);
        assert_eq!(rep.unverified_witnesses(), 1);
    }

    fn bool_var(n: &str) -> Term { Term::var(n, Type::bool_()) }
    fn fls() -> Term { Term::const_("false", Type::bool_()) }

    /// A SAT-level refutation of the assumptions `phis`, bound by `atoms`.
    /// `tweak` may edit the theory step's fields to build a forgery.
    fn bound_drat_cert(
        phis: &[Term],
        atoms: Vec<Term>,
        clauses: Vec<Vec<i32>>,
        steps: Vec<Vec<i32>>,
        tweak: impl FnOnce(&mut Vec<StepId>, &mut Vec<Term>, &mut Term),
    ) -> Certificate {
        let mut b = CertBuilder::default();
        let mut parents: Vec<StepId> = Vec::new();
        let mut hyps: Vec<Term> = Vec::new();
        for phi in phis {
            let h = r::assume(&mut b, phi.clone()).unwrap();
            parents.push(h.step);
            hyps.push(phi.clone());
        }
        let mut concl = fls();
        tweak(&mut parents, &mut hyps, &mut concl);
        let mut proof = adsmt_parser_lfsc_drat::drat::DratProof::new();
        for c in steps { proof.add(c); }
        let id = r::theory(
            &mut b,
            "SAT",
            TheoryWitness::Drat {
                clauses,
                proof,
                dimacs_bytes: Vec::new(),
                alethe_bytes: Vec::new(),
                lfsc_bytes: Vec::new(),
                coq_bytes: Vec::new(),
                atoms,
            },
            parents,
            hyps,
            concl,
        );
        b.snapshot(id)
    }

    fn p_and_not_p(tweak: impl FnOnce(&mut Vec<StepId>, &mut Vec<Term>, &mut Term)) -> Certificate {
        let p = bool_var("p");
        let np = Term::mk_not(p.clone()).unwrap();
        bound_drat_cert(&[p.clone(), np], vec![p], vec![vec![1], vec![-1]], vec![vec![]], tweak)
    }

    fn rejected(c: Certificate) -> bool {
        matches!(c.recheck(), Err(RecheckError::WitnessRejected { kind: "DRAT", .. }))
    }

    #[test]
    fn an_asserted_false_is_bound_without_any_atoms() {
        // (assert false): the clause set is just the empty clause.
        let f = fls();
        let c = bound_drat_cert(&[f], vec![], vec![vec![]], vec![vec![]], |_, _, _| {});
        let rep = c.recheck().expect("genuine cert");
        assert_eq!(rep.verified_witnesses(), 1);
        // ...and the same witness without the premise is not
        let c2 = bound_drat_cert(&[], vec![], vec![vec![]], vec![vec![]], |_, _, _| {});
        assert!(rejected(c2));
    }

    #[test]
    fn a_bound_drat_witness_is_verified() {
        let rep = p_and_not_p(|_, _, _| {}).recheck().expect("genuine cert");
        assert_eq!(rep.verified_witnesses(), 1);
        assert_eq!(rep.unverified_witnesses(), 0);
    }

    /// The four forgeries from the lukb design survey: each used to pass
    /// because only the proof was checked, never what it was a proof OF.
    #[test]
    fn forged_drat_steps_are_rejected() {
        // (a) drop one hypothesis from the step's result
        assert!(rejected(p_and_not_p(|_, hyps, _| { hyps.pop(); })));
        // (b) conclude something other than `false`
        assert!(rejected(p_and_not_p(|_, _, concl| { *concl = bool_var("p"); })));
        // (c) claim `|- false` with no hypotheses at all
        assert!(rejected(p_and_not_p(|_, hyps, _| { hyps.clear(); })));
        // (d) additionally cut the parents
        assert!(rejected(p_and_not_p(|parents, hyps, _| { hyps.clear(); parents.clear(); })));
    }

    #[test]
    fn a_clause_the_premises_do_not_give_is_rejected() {
        let p = bool_var("p");
        let q = bool_var("q");
        // premises: only `p`; the witness refutes {q, ¬q}, which p does not entail
        let c = bound_drat_cert(
            &[p.clone()],
            vec![q.clone(), p],
            vec![vec![1], vec![-1]],
            vec![vec![]],
            |_, _, _| {},
        );
        assert!(rejected(c));
    }

    #[test]
    fn a_premise_in_the_translators_reserved_namespace_is_rejected() {
        // `!tseitin!…` atoms are the CNF translator's definitions; a premise
        // that mentions one could capture a definition it does not entail.
        let aux = bool_var("!tseitin!(and p q)");
        let naux = Term::mk_not(aux.clone()).unwrap();
        let c = bound_drat_cert(
            &[aux.clone(), naux],
            vec![aux],
            vec![vec![1], vec![-1]],
            vec![vec![]],
            |_, _, _| {},
        );
        assert!(rejected(c));
    }

    #[test]
    fn a_malformed_atom_map_is_rejected() {
        let p = bool_var("p");
        let np = Term::mk_not(p.clone()).unwrap();
        // the same atom listed twice
        let dup = bound_drat_cert(
            &[p.clone(), np.clone()],
            vec![p.clone(), p.clone()],
            vec![vec![1], vec![-1]],
            vec![vec![]],
            |_, _, _| {},
        );
        assert!(rejected(dup));
        // a clause over a variable the map does not cover
        let far = bound_drat_cert(
            &[p.clone(), np],
            vec![p],
            vec![vec![1], vec![-1], vec![2, -2]],
            vec![vec![]],
            |_, _, _| {},
        );
        assert!(rejected(far));
    }

    /// Tseitin definitions are re-derived by the checker, so a refutation
    /// that needs them stays bound.
    #[test]
    fn a_refutation_through_tseitin_definitions_is_bound() {
        // (p ∨ (q ∧ r)) ∧ ¬p ∧ ¬q  is unsat; the translator introduces an
        // auxiliary atom for (q ∧ r).
        let (p, q, r_) = (bool_var("p"), bool_var("q"), bool_var("r"));
        let qr = Term::mk_and(q.clone(), r_.clone()).unwrap();
        let top = Term::mk_or(p.clone(), qr).unwrap();
        let np = Term::mk_not(p.clone()).unwrap();
        let nq = Term::mk_not(q.clone()).unwrap();
        let phis = [top, np, nq];
        let cs = phis
            .iter()
            .flat_map(|t| crate::cnf::flatten_to_clauses(t).unwrap())
            .collect::<Vec<_>>();
        let mut atoms: Vec<Term> = Vec::new();
        let mut enc: Vec<Vec<i32>> = Vec::new();
        for c in &cs {
            let mut row = Vec::new();
            for l in c {
                let i = match atoms.iter().position(|a| a == &l.atom) {
                    Some(i) => i,
                    None => { atoms.push(l.atom.clone()); atoms.len() - 1 }
                };
                row.push(if l.polarity { i as i32 + 1 } else { -(i as i32 + 1) });
            }
            enc.push(row);
        }
        // empty-clause-only proof is RUP here: p,q forced false -> aux false -> conflict
        let cert = bound_drat_cert(&phis, atoms, enc, vec![vec![]], |_, _, _| {});
        let rep = cert.recheck().expect("genuine Tseitin cert");
        assert_eq!(rep.verified_witnesses(), 1, "aux definitions must re-derive");
    }

    // ---- Res(⊕) ----

    use crate::witness::{LinResWitness, LinStep};

    fn linres_cert(
        phis: &[Term],
        atoms: Vec<Term>,
        steps: Vec<LinStep>,
        tweak: impl FnOnce(&mut Vec<StepId>, &mut Vec<Term>, &mut Term),
    ) -> Certificate {
        let mut b = CertBuilder::default();
        let mut parents: Vec<StepId> = Vec::new();
        let mut hyps: Vec<Term> = Vec::new();
        for phi in phis {
            let h = r::assume(&mut b, phi.clone()).unwrap();
            parents.push(h.step);
            hyps.push(phi.clone());
        }
        let mut concl = fls();
        tweak(&mut parents, &mut hyps, &mut concl);
        let id = r::theory(
            &mut b,
            "SAT",
            TheoryWitness::LinRes(LinResWitness { atoms, steps }),
            parents,
            hyps,
            concl,
        );
        b.snapshot(id)
    }

    fn lin_rejected(c: Certificate) -> bool {
        matches!(c.recheck(), Err(RecheckError::WitnessRejected { kind: "LinRes", .. }))
    }

    /// The two clauses that say `x ⊕ y = rhs`, written as `or` premises so the
    /// gadget is literally in their CNF.
    fn xor_premises(x: &Term, y: &Term, rhs: bool) -> Vec<Term> {
        let nx = Term::mk_not(x.clone()).unwrap();
        let ny = Term::mk_not(y.clone()).unwrap();
        if rhs {
            // x ⊕ y = 1 forbids (0,0) and (1,1)
            vec![Term::mk_or(x.clone(), y.clone()).unwrap(), Term::mk_or(nx, ny).unwrap()]
        } else {
            // x ⊕ y = 0 forbids (1,0) and (0,1)
            vec![Term::mk_or(nx, y.clone()).unwrap(), Term::mk_or(x.clone(), ny).unwrap()]
        }
    }

    fn triangle_premises() -> (Vec<Term>, Vec<Term>) {
        let (a, b, c) = (bool_var("a"), bool_var("b"), bool_var("c"));
        let mut phis = xor_premises(&a, &b, false);
        phis.extend(xor_premises(&b, &c, false));
        phis.extend(xor_premises(&a, &c, true));
        (phis, vec![a, b, c])
    }

    /// a = b, b = c, a != c: three parity facts that sum to 0 = 1.
    fn xor_triangle(steps: Vec<LinStep>) -> Certificate {
        let (phis, atoms) = triangle_premises();
        linres_cert(&phis, atoms, steps, |_, _, _| {})
    }

    fn triangle_steps() -> Vec<LinStep> {
        vec![
            LinStep::Xor { vars: vec![1, 2], rhs: false },     // 0: a ⊕ b = 0
            LinStep::Xor { vars: vec![2, 3], rhs: false },     // 1: b ⊕ c = 0
            LinStep::Xor { vars: vec![1, 3], rhs: true },      // 2: a ⊕ c = 1
            LinStep::Res { i: 0, pi: 0, j: 1, pj: 0 },         // 3: a ⊕ c = 0
            LinStep::Res { i: 3, pi: 0, j: 2, pj: 0 },         // 4: 0 = 1
            LinStep::Drop { i: 4, p: 0 },                      // 5: the empty clause
        ]
    }

    #[test]
    fn a_parity_refutation_bound_to_its_premises_is_verified() {
        let rep = xor_triangle(triangle_steps()).recheck().expect("genuine Res(+) cert");
        assert_eq!(rep.verified_witnesses(), 1);
        assert_eq!(rep.unverified_witnesses(), 0);
    }

    #[test]
    fn a_unit_resolution_is_the_boolean_special_case() {
        // p and ¬p: Cnf [1] is `p = 1`, Cnf [-1] is `p = 0`; their sum is 0 = 1.
        let p = bool_var("p");
        let np = Term::mk_not(p.clone()).unwrap();
        let c = linres_cert(
            &[p.clone(), np],
            vec![p],
            vec![
                LinStep::Cnf(vec![1]),
                LinStep::Cnf(vec![-1]),
                LinStep::Res { i: 0, pi: 0, j: 1, pj: 0 },
                LinStep::Drop { i: 2, p: 0 },
            ],
            |_, _, _| {},
        );
        assert_eq!(c.recheck().expect("genuine").verified_witnesses(), 1);
    }

    #[test]
    fn forged_res_xor_certificates_are_rejected() {
        let base = triangle_steps();
        // an xor the premises do not back: a ⊕ b = 1 (they say 0)
        let mut s = base.clone();
        s[0] = LinStep::Xor { vars: vec![1, 2], rhs: true };
        assert!(lin_rejected(xor_triangle(s)));
        // resolve with the wrong pivot index
        let mut s = base.clone();
        s[3] = LinStep::Res { i: 0, pi: 1, j: 1, pj: 0 };
        assert!(lin_rejected(xor_triangle(s)));
        // drop an equation that is not 0 = 1 (line 3 is a ⊕ c = 0)
        let mut s = base.clone();
        s[4] = LinStep::Drop { i: 3, p: 0 };
        assert!(lin_rejected(xor_triangle(s)));
        // stop before the empty clause
        let mut s = base.clone();
        s.pop();
        assert!(lin_rejected(xor_triangle(s)));
        // resolve on a line that is not earlier
        let mut s = base.clone();
        s[3] = LinStep::Res { i: 0, pi: 0, j: 3, pj: 0 };
        assert!(lin_rejected(xor_triangle(s)));
        // an unsorted / out-of-map xor
        let mut s = base.clone();
        s[0] = LinStep::Xor { vars: vec![2, 1], rhs: false };
        assert!(lin_rejected(xor_triangle(s)));
        let mut s = base.clone();
        s[0] = LinStep::Xor { vars: vec![1, 9], rhs: false };
        assert!(lin_rejected(xor_triangle(s)));
        // no lines at all
        assert!(lin_rejected(xor_triangle(vec![])));
    }

    #[test]
    fn a_res_xor_step_is_bound_like_a_drat_step() {
        let (phis, atoms) = triangle_premises();
        // hypothesis dropped / none / no parents and no hyps / wrong conclusion
        let t = |f: &dyn Fn(&mut Vec<StepId>, &mut Vec<Term>, &mut Term)| {
            let mut parents = Vec::new();
            let mut hyps = Vec::new();
            let mut concl = fls();
            // rebuild with the tweak applied in place
            let mut b2 = CertBuilder::default();
            for phi in &phis {
                let h = r::assume(&mut b2, phi.clone()).unwrap();
                parents.push(h.step);
                hyps.push(phi.clone());
            }
            f(&mut parents, &mut hyps, &mut concl);
            let id = r::theory(
                &mut b2,
                "SAT",
                TheoryWitness::LinRes(LinResWitness { atoms: atoms.clone(), steps: triangle_steps() }),
                parents,
                hyps,
                concl,
            );
            b2.snapshot(id)
        };
        assert!(lin_rejected(t(&|_, h, _| { h.pop(); })));
        assert!(lin_rejected(t(&|_, h, _| { h.clear(); })));
        assert!(lin_rejected(t(&|p, h, _| { h.clear(); p.clear(); })));
        assert!(lin_rejected(t(&|_, _, c| { *c = bool_var("a"); })));
        assert!(!lin_rejected(t(&|_, _, _| {})));
    }

    #[test]
    fn serde_roundtrips_a_res_xor_witness() {
        let w = TheoryWitness::LinRes(LinResWitness {
            atoms: vec![bool_var("p"), bool_var("q")],
            steps: triangle_steps(),
        });
        let j = serde_json::to_string(&w).unwrap();
        let back: TheoryWitness = serde_json::from_str(&j).unwrap();
        assert_eq!(w, back);
    }

    /// The checker's rules are the ones proved sound in Verus; this checks the
    /// Rust against them on random inputs: every clause a random (accepted)
    /// derivation yields holds under every assignment that satisfies the
    /// input clauses.
    #[test]
    fn random_res_xor_derivations_are_semantically_sound() {
        fn lcg(s: &mut u64) -> u64 {
            *s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            *s >> 33
        }
        let mut seed = 2024u64;
        let mut accepted_lines = 0usize;
        for _ in 0..300 {
            let n = 3 + (lcg(&mut seed) % 4) as usize; // 3..6 variables
            let atoms: Vec<Term> = (0..n).map(|i| bool_var(&format!("v{i}"))).collect();
            let m = 3 + (lcg(&mut seed) % 6) as usize;
            let mut clauses: Vec<Vec<i32>> = Vec::new();
            let mut phis: Vec<Term> = Vec::new();
            for _ in 0..m {
                let w = 1 + (lcg(&mut seed) % 3) as usize;
                let mut c: Vec<i32> = Vec::new();
                let mut t: Option<Term> = None;
                for _ in 0..w {
                    let v = (lcg(&mut seed) % n as u64) as usize;
                    let pol = lcg(&mut seed) % 2 == 0;
                    c.push(if pol { v as i32 + 1 } else { -(v as i32 + 1) });
                    let lit = if pol { atoms[v].clone() } else { Term::mk_not(atoms[v].clone()).unwrap() };
                    t = Some(match t { None => lit, Some(x) => Term::mk_or(x, lit).unwrap() });
                }
                clauses.push(c);
                phis.push(t.unwrap());
            }
            // expected = CNF of the premises, in signed-variable form
            let var_of: std::collections::HashMap<&Term, i32> =
                atoms.iter().enumerate().map(|(i, a)| (a, i as i32 + 1)).collect();
            let mut expected = std::collections::HashSet::new();
            for p in &phis {
                for cl in crate::cnf::flatten_to_clauses(p).unwrap() {
                    let mut k: Vec<i32> = cl
                        .iter()
                        .map(|l| { let v = var_of[&l.atom]; if l.polarity { v } else { -v } })
                        .collect();
                    k.sort_unstable();
                    k.dedup();
                    expected.insert(k);
                }
            }
            // random steps; keep those the checker accepts
            let mut steps: Vec<LinStep> = clauses.iter().map(|c| LinStep::Cnf(c.clone())).collect();
            let mut lens: Vec<usize> = clauses.iter().map(|c| c.len()).collect();
            for _ in 0..25 {
                let ln = steps.len();
                let st = match lcg(&mut seed) % 5 {
                    0 | 1 | 2 => {
                        let i = (lcg(&mut seed) % ln as u64) as usize;
                        let j = (lcg(&mut seed) % ln as u64) as usize;
                        if lens[i] == 0 || lens[j] == 0 { continue; }
                        LinStep::Res {
                            i: i as u32,
                            pi: (lcg(&mut seed) % lens[i] as u64) as u32,
                            j: j as u32,
                            pj: (lcg(&mut seed) % lens[j] as u64) as u32,
                        }
                    }
                    3 => {
                        let i = (lcg(&mut seed) % ln as u64) as usize;
                        if lens[i] == 0 { continue; }
                        LinStep::Drop { i: i as u32, p: (lcg(&mut seed) % lens[i] as u64) as u32 }
                    }
                    _ => {
                        let k = 1 + (lcg(&mut seed) % 2) as usize;
                        let mut vs: Vec<u32> = (0..k).map(|_| 1 + (lcg(&mut seed) % n as u64) as u32).collect();
                        vs.sort_unstable();
                        vs.dedup();
                        LinStep::Xor { vars: vs, rhs: lcg(&mut seed) % 2 == 0 }
                    }
                };
                let mut trial = steps.clone();
                trial.push(st.clone());
                let w = LinResWitness { atoms: atoms.clone(), steps: trial };
                if let Ok(lines) = linres_lines(0, &w, &expected) {
                    lens.push(lines.last().unwrap().len());
                    steps.push(st);
                }
            }
            let w = LinResWitness { atoms: atoms.clone(), steps };
            let lines = linres_lines(0, &w, &expected).expect("accepted prefix replays");
            accepted_lines += lines.len();
            // semantics: every assignment satisfying the input clauses satisfies every derived clause
            for asg in 0u32..(1u32 << n) {
                let val = |v: u32| (asg >> (v - 1)) & 1 == 1;
                let inputs_hold = expected.iter().all(|c| c.iter().any(|&l| val(l.unsigned_abs()) == (l > 0)));
                if !inputs_hold { continue; }
                for (k, cl) in lines.iter().enumerate() {
                    let holds = cl.iter().any(|e| {
                        e.vars.iter().fold(false, |acc, &v| acc ^ val(v)) == e.rhs
                    });
                    assert!(holds, "line {k} of {:?} fails under {asg:b}", w.steps);
                }
            }
        }
        assert!(accepted_lines > 2000, "the generator must exercise the rules ({accepted_lines})");
    }

    #[test]
    fn a_drat_witness_that_does_not_refute_its_clauses_is_rejected() {
        // (p) alone is satisfiable: the empty clause is NOT RUP here, so
        // the "proof" must be refused rather than emitted as fact.
        let cert = drat_cert(vec![vec![1]], vec![vec![]]);
        match cert.recheck() {
            Err(RecheckError::WitnessRejected { kind: "DRAT", .. }) => {}
            other => panic!("a bogus DRAT proof must be caught, got {other:?}"),
        }
    }

    fn euf_cert(w: EufWitness, concl: Term) -> Certificate {
        let mut b = CertBuilder::default();
        let id = r::theory(
            &mut b,
            "EUF",
            TheoryWitness::Euf(w),
            Vec::new(),
            Vec::new(),
            concl,
        );
        b.snapshot(id)
    }

    #[test]
    fn a_congruence_chain_is_re_derived_and_compared() {
        let f = Term::var("f", Type::fun(int_(), int_()).unwrap());
        let a = Term::var("a", int_());
        let bb = Term::var("b", int_());
        let hyp = Term::mk_eq(a.clone(), bb.clone()).unwrap();
        // `f a = f b` from `a = b`, which is MK_COMB in witness form.
        let w = EufWitness {
            steps: vec![EufStep::Congruence {
                head: f.clone(),
                subs: vec![EufStep::Hypothesis(hyp)],
            }],
        };
        let concl = Term::mk_eq(
            Term::app(f.clone(), a).unwrap(),
            Term::app(f, bb).unwrap(),
        )
        .unwrap();
        assert_eq!(euf_cert(w, concl).recheck().unwrap().verified_witnesses(), 1);
    }

    #[test]
    fn a_congruence_chain_that_proves_something_else_is_rejected() {
        let f = Term::var("f", Type::fun(int_(), int_()).unwrap());
        let a = Term::var("a", int_());
        let bb = Term::var("b", int_());
        let w = EufWitness {
            steps: vec![EufStep::Congruence {
                head: f.clone(),
                subs: vec![EufStep::Hypothesis(
                    Term::mk_eq(a.clone(), bb.clone()).unwrap(),
                )],
            }],
        };
        // The step CLAIMS `a = b` while the chain proves `f a = f b`.
        let concl = Term::mk_eq(a, bb).unwrap();
        match euf_cert(w, concl).recheck() {
            Err(RecheckError::WitnessRejected { kind: "EUF", .. }) => {}
            other => panic!("a mismatched chain must be caught, got {other:?}"),
        }
    }

    fn farkas_cert(bounds: Vec<LinearBound>, farkas: Vec<i64>) -> Certificate {
        let mut b = CertBuilder::default();
        let id = r::theory(
            &mut b,
            "LIA",
            TheoryWitness::LinArith(LinArithWitness { bounds, farkas, ..Default::default() }),
            Vec::new(),
            Vec::new(),
            Term::const_("false", Type::bool_()),
        );
        b.snapshot(id)
    }

    #[test]
    fn a_farkas_combination_without_provenance_is_summed_but_not_verified() {
        // `x ≤ 1` and `x ≥ 3` — i.e. `-x ≤ -3`. Adding them gives
        // `0 ≤ -2`, false. The sum is checked, but nothing says the step's
        // hypotheses imply either bound, so the step stays a trusted
        // `Theory` step rather than a `TheoryVerified` one. Before the
        // provenance check this counted as verified (1), which certified the
        // arithmetic of bounds no hypothesis was ever shown to imply.
        let bounds = vec![
            LinearBound { coeffs: vec![("x".into(), 1)], op: BoundOp::Le, rhs: 1 },
            LinearBound { coeffs: vec![("x".into(), 1)], op: BoundOp::Ge, rhs: 3 },
        ];
        let rep = farkas_cert(bounds, vec![1, 1]).recheck().unwrap();
        assert_eq!(rep.verified_witnesses(), 0, "{rep:?}");
        assert_eq!(rep.unverified_witnesses(), 1, "{rep:?}");
    }

    fn real_() -> Type {
        Type::const_("Real", adsmt_core::Kind::Type)
    }

    fn cmp(op: &str, a: Term, b: Term) -> Term {
        let ty = a.type_of();
        let f = Term::const_(op, Type::fun(ty.clone(), Type::fun(ty, Type::bool_()).unwrap()).unwrap());
        Term::app(Term::app(f, a).unwrap(), b).unwrap()
    }

    fn num(k: i64, ty: &Type) -> Term {
        let pre = if ty.to_string() == "Int" { "int" } else { "real" };
        Term::const_(&format!("{pre}:{k}"), ty.clone())
    }

    /// A LIA step with hypotheses `hyps`, the given bounds and multipliers,
    /// and provenance: `vars` and one source per bound.
    fn provenance_cert(
        hyps: Vec<Term>,
        bounds: Vec<LinearBound>,
        farkas: Vec<i64>,
        vars: Vec<(String, Term)>,
        sources: Vec<Option<(Term, bool)>>,
    ) -> Certificate {
        let mut b = CertBuilder::default();
        let id = r::theory(
            &mut b,
            "LIA",
            TheoryWitness::LinArith(LinArithWitness { bounds, farkas, vars, sources }),
            Vec::new(),
            hyps,
            Term::const_("false", Type::bool_()),
        );
        b.snapshot(id)
    }

    /// `x > 0, x < 1` over `ty`, refuted by the tightened bounds `x ≥ 1`,
    /// `x ≤ 0` that an integer solver works with.
    fn tightened(ty: &Type, sources: Option<Vec<Option<(Term, bool)>>>) -> Certificate {
        let x = Term::var("x", ty.clone());
        let gt = cmp(">", x.clone(), num(0, ty));
        let lt = cmp("<", x.clone(), num(1, ty));
        let bounds = vec![
            LinearBound { coeffs: vec![("x".into(), 1)], op: BoundOp::Ge, rhs: 1 },
            LinearBound { coeffs: vec![("x".into(), 1)], op: BoundOp::Le, rhs: 0 },
        ];
        let sources = sources.unwrap_or_else(|| vec![Some((gt.clone(), true)), Some((lt.clone(), true))]);
        provenance_cert(vec![gt, lt], bounds, vec![1, 1], vec![("x".into(), x)], sources)
    }

    #[test]
    fn a_bound_tightened_over_int_is_checked_and_verified() {
        // `x > 0` gives `x ≥ 1` only because `x` is an integer; the checker
        // derives that by rounding, it does not take it on trust.
        let rep = tightened(&int_(), None).recheck().unwrap();
        assert_eq!(rep.verified_witnesses(), 1, "{rep:?}");
    }

    #[test]
    fn the_same_tightening_over_real_is_rejected() {
        // Over `Real`, `x > 0, x < 1` is satisfiable (x = 1/2): the bound
        // `x ≥ 1` does not follow and the witness must be refused.
        match tightened(&real_(), None).recheck() {
            Err(RecheckError::WitnessRejected { kind: "Farkas", why, .. }) => {
                assert!(why.contains("does not follow"), "{why}");
            }
            other => panic!("an unsound tightening must be caught, got {other:?}"),
        }
    }

    #[test]
    fn a_bound_stronger_than_its_source_is_rejected() {
        // `x > 0` claimed as the source of `x ≥ 2`: the Farkas sum of
        // `x ≥ 2, x ≤ 1` cancels, but the first bound does not follow.
        let x = Term::var("x", int_());
        let gt = cmp(">", x.clone(), num(0, &int_()));
        let le = cmp("<=", x.clone(), num(1, &int_()));
        let bounds = vec![
            LinearBound { coeffs: vec![("x".into(), 1)], op: BoundOp::Ge, rhs: 2 },
            LinearBound { coeffs: vec![("x".into(), 1)], op: BoundOp::Le, rhs: 1 },
        ];
        let cert = provenance_cert(
            vec![gt.clone(), le.clone()],
            bounds,
            vec![1, 1],
            vec![("x".into(), x)],
            vec![Some((gt, true)), Some((le, true))],
        );
        match cert.recheck() {
            Err(RecheckError::WitnessRejected { kind: "Farkas", why, .. }) => {
                assert!(why.contains("bound 0 does not follow"), "{why}");
            }
            other => panic!("must be caught, got {other:?}"),
        }
    }

    #[test]
    fn a_source_the_hypotheses_do_not_assert_is_not_verified() {
        let x = Term::var("x", int_());
        // The step assumes `x > 0` and `x < 1`, but the witness cites
        // `x > 5`, which would justify `x ≥ 1` just as well.
        let stray = cmp(">", x.clone(), num(5, &int_()));
        let lt = cmp("<", x, num(1, &int_()));
        let rep = tightened(&int_(), Some(vec![Some((stray, true)), Some((lt, true))])).recheck().unwrap();
        assert_eq!(rep.verified_witnesses(), 0, "{rep:?}");
    }

    #[test]
    fn a_source_at_the_wrong_polarity_is_not_verified() {
        let x = Term::var("x", int_());
        let gt = cmp(">", x.clone(), num(0, &int_()));
        let lt = cmp("<", x, num(1, &int_()));
        let rep = tightened(&int_(), Some(vec![Some((gt, false)), Some((lt, true))])).recheck().unwrap();
        assert_eq!(rep.verified_witnesses(), 0, "{rep:?}");
    }

    #[test]
    fn a_variable_table_that_is_not_a_bijection_is_rejected() {
        // Two names for one term would let `x ≥ 1` and `y ≤ 0` refute
        // nothing while their names keep the Farkas sum from cancelling; one
        // name for two terms would let a bound about `y` borrow `x`'s source.
        let x = Term::var("x", int_());
        let y = Term::var("y", int_());
        let gt = cmp(">", x.clone(), num(0, &int_()));
        let lt = cmp("<", x.clone(), num(1, &int_()));
        let bounds = || {
            vec![
                LinearBound { coeffs: vec![("x".into(), 1)], op: BoundOp::Ge, rhs: 1 },
                LinearBound { coeffs: vec![("x".into(), 1)], op: BoundOp::Le, rhs: 0 },
            ]
        };
        let srcs = || vec![Some((gt.clone(), true)), Some((lt.clone(), true))];
        let hyps = || vec![gt.clone(), lt.clone()];
        for vars in [
            vec![("x".to_string(), x.clone()), ("x".to_string(), y.clone())],
            vec![("x".to_string(), x.clone()), ("y".to_string(), x.clone())],
        ] {
            match provenance_cert(hyps(), bounds(), vec![1, 1], vars, srcs()).recheck() {
                Err(RecheckError::WitnessRejected { kind: "Farkas", .. }) => {}
                other => panic!("must be caught, got {other:?}"),
            }
        }
    }

    #[test]
    fn an_equality_over_an_uninterpreted_sort_is_not_a_linear_source() {
        // `a = b` over a sort `U` names no arithmetic fact, however the
        // witness's table names `a` and `b`; an `Int` one does.
        let u = Type::const_("U", adsmt_core::Kind::Type);
        let (a, bb) = (Term::var("a", u.clone()), Term::var("b", u));
        let table = [(&a, "a"), (&bb, "b")];
        let eq = Term::mk_eq(a.clone(), bb.clone()).unwrap();
        assert!(linear_literal(&eq, true, &table).is_none());
        let (i, j) = (Term::var("i", int_()), Term::var("j", int_()));
        let eq = Term::mk_eq(i.clone(), j.clone()).unwrap();
        let src = linear_literal(&eq, true, &[(&i, "i"), (&j, "j")]).expect("an Int equality is linear");
        assert_eq!(src.lin.rel, Rel::Eq);
        assert!(src.integral);
    }

    #[test]
    fn a_term_the_table_does_not_name_cancels_but_cannot_be_bounded() {
        // `¬(n + 1 > n)` is `1 ≤ 0` whatever `n` is, so a ground bound
        // `0 ≤ -1` follows; the table need not name `n`.
        let n = Term::var("n", int_());
        let plus = Term::const_("+", Type::fun(int_(), Type::fun(int_(), int_()).unwrap()).unwrap());
        let n1 = Term::app(Term::app(plus, n.clone()).unwrap(), num(1, &int_())).unwrap();
        let gt = cmp(">", n1, n.clone());
        let ground = vec![LinearBound { coeffs: vec![], op: BoundOp::Le, rhs: -1 }];
        let rep = provenance_cert(
            vec![Term::mk_not(gt.clone()).unwrap()],
            ground,
            vec![1],
            vec![],
            vec![Some((gt.clone(), false))],
        )
        .recheck()
        .unwrap();
        assert_eq!(rep.verified_witnesses(), 1, "{rep:?}");
        // `n > 0` cannot justify a bound on a name the table lacks.
        let pos = cmp(">", n, num(0, &int_()));
        let cert = provenance_cert(
            vec![pos.clone()],
            vec![LinearBound { coeffs: vec![("n".into(), 1)], op: BoundOp::Le, rhs: 0 }],
            vec![1],
            vec![],
            vec![Some((pos, true))],
        );
        assert!(cert.recheck().is_err());
    }


    // ---- defect P4: invented bounds, forged provenance ----

    /// A bound may name one variable twice (`x − x ≤ 0`, the shape a
    /// Fourier–Motzkin self-loop produces); its coefficient is the SUM, 0,
    /// as `check_farkas` reads it. Read as the first coefficient alone, the
    /// bound became `x ≤ 0`, which the true source `x ≤ x` does not give,
    /// and a sound certificate was refused.
    #[test]
    fn a_bound_naming_a_variable_twice_is_read_with_its_summed_coefficient() {
        let x = Term::var("x", int_());
        let n = Term::var("n", int_());
        let refl = cmp("<=", x.clone(), x.clone());
        let plus = Term::const_("+", Type::fun(int_(), Type::fun(int_(), int_()).unwrap()).unwrap());
        let n1 = Term::app(Term::app(plus, n.clone()).unwrap(), num(1, &int_())).unwrap();
        let gt = cmp(">", n1, n);
        let bounds = vec![
            LinearBound { coeffs: vec![("x".into(), 1), ("x".into(), -1)], op: BoundOp::Le, rhs: 0 },
            LinearBound { coeffs: vec![], op: BoundOp::Le, rhs: -1 },
        ];
        let rep = provenance_cert(
            vec![refl.clone(), Term::mk_not(gt.clone()).unwrap()],
            bounds,
            vec![1, 1],
            vec![("x".into(), x)],
            vec![Some((refl, true)), Some((gt, false))],
        )
        .recheck()
        .unwrap();
        assert_eq!(rep.verified_witnesses(), 1, "{rep:?}");
    }

    /// The defect as reported: the step assumes only `x ≥ 0`, and the
    /// witness invents `x ≤ 0, x ≥ 1`, which re-sum to `0 ≤ -1`. Without
    /// provenance that was `TheoryVerified`. It must not be any more.
    #[test]
    fn invented_bounds_without_provenance_are_not_verified() {
        let x = Term::var("x", int_());
        let ge0 = cmp(">=", x.clone(), num(0, &int_()));
        let bounds = vec![
            LinearBound { coeffs: vec![("x".into(), 1)], op: BoundOp::Le, rhs: 0 },
            LinearBound { coeffs: vec![("x".into(), 1)], op: BoundOp::Ge, rhs: 1 },
        ];
        let rep = provenance_cert(vec![ge0], bounds, vec![1, 1], Vec::new(), Vec::new())
            .recheck()
            .unwrap();
        assert_eq!(rep.verified_witnesses(), 0, "{rep:?}");
        assert_eq!(rep.unverified_witnesses(), 1, "{rep:?}");
    }

    /// The same invented bounds, now citing the one premise there is:
    /// `x ≥ 0` gives neither `x ≤ 0` nor `x ≥ 1`, so the witness is refused.
    #[test]
    fn invented_bounds_citing_a_real_premise_are_rejected() {
        let x = Term::var("x", int_());
        let ge0 = cmp(">=", x.clone(), num(0, &int_()));
        let bounds = vec![
            LinearBound { coeffs: vec![("x".into(), 1)], op: BoundOp::Le, rhs: 0 },
            LinearBound { coeffs: vec![("x".into(), 1)], op: BoundOp::Ge, rhs: 1 },
        ];
        let cert = provenance_cert(
            vec![ge0.clone()],
            bounds,
            vec![1, 1],
            vec![("x".into(), x)],
            vec![Some((ge0.clone(), true)), Some((ge0, true))],
        );
        match cert.recheck() {
            Err(RecheckError::WitnessRejected { kind: "Farkas", why, .. }) => {
                assert!(why.contains("bound 0 does not follow"), "{why}");
            }
            other => panic!("an invented bound must be refused, got {other:?}"),
        }
    }

    /// Strictness is part of what a bound says. Over `Real`, `x > 0, x ≤ 0`
    /// is refuted only because `x > 0` is strict; a witness that moves the
    /// strictness to the other bound (`x ≥ 0` from `x > 0` — a legal
    /// weakening — with `x < 0` from `x ≤ 0` — not legal) still re-sums to
    /// `0 < 0`, and must be refused. (Integer tightening, which turns a
    /// strict bound into a non-strict one a unit away, is checked by
    /// `a_bound_tightened_over_int_is_checked_and_verified` and refused over
    /// `Real` by `the_same_tightening_over_real_is_rejected`.)
    #[test]
    fn a_bound_stricter_than_its_source_is_rejected() {
        let x = Term::var("x", real_());
        let gt = cmp(">", x.clone(), num(0, &real_()));
        let le = cmp("<=", x.clone(), num(0, &real_()));
        // Honest: `x > 0, x ≤ 0` refuted by `x > 0` (kept strict) and `x ≤ 0`.
        let honest = vec![
            LinearBound { coeffs: vec![("x".into(), 1)], op: BoundOp::Gt, rhs: 0 },
            LinearBound { coeffs: vec![("x".into(), 1)], op: BoundOp::Le, rhs: 0 },
        ];
        let srcs = vec![Some((gt.clone(), true)), Some((le.clone(), true))];
        let rep = provenance_cert(
            vec![gt.clone(), le.clone()],
            honest,
            vec![1, 1],
            vec![("x".into(), x.clone())],
            srcs.clone(),
        )
        .recheck()
        .unwrap();
        assert_eq!(rep.verified_witnesses(), 1, "{rep:?}");
        // Forged: `x ≥ 0` from `x > 0` is fine (weaker), but `x < 0` from
        // `x ≤ 0` is STRONGER than its source — the strictness was added.
        let forged = vec![
            LinearBound { coeffs: vec![("x".into(), 1)], op: BoundOp::Ge, rhs: 0 },
            LinearBound { coeffs: vec![("x".into(), 1)], op: BoundOp::Lt, rhs: 0 },
        ];
        match provenance_cert(vec![gt, le], forged, vec![1, 1], vec![("x".into(), x)], srcs)
            .recheck()
        {
            Err(RecheckError::WitnessRejected { kind: "Farkas", why, .. }) => {
                assert!(why.contains("bound 1 does not follow"), "{why}");
            }
            other => panic!("an added strictness must be refused, got {other:?}"),
        }
    }

    /// A bound whose direction is flipped relative to its source: `x ≥ 3`
    /// does not give `x ≤ 3`.
    #[test]
    fn a_bound_with_its_sources_sign_flipped_is_rejected() {
        let x = Term::var("x", int_());
        let ge3 = cmp(">=", x.clone(), num(3, &int_()));
        let ge5 = cmp(">=", x.clone(), num(5, &int_()));
        let bounds = vec![
            LinearBound { coeffs: vec![("x".into(), 1)], op: BoundOp::Le, rhs: 3 },
            LinearBound { coeffs: vec![("x".into(), 1)], op: BoundOp::Ge, rhs: 5 },
        ];
        let cert = provenance_cert(
            vec![ge3.clone(), ge5.clone()],
            bounds,
            vec![1, 1],
            vec![("x".into(), x)],
            vec![Some((ge3, true)), Some((ge5, true))],
        );
        match cert.recheck() {
            Err(RecheckError::WitnessRejected { kind: "Farkas", why, .. }) => {
                assert!(why.contains("bound 0 does not follow"), "{why}");
            }
            other => panic!("a flipped bound must be refused, got {other:?}"),
        }
    }

    /// A negated atom is a source at polarity `false`: `¬(x ≤ 2)` is
    /// `x > 2`, which over `Int` is `x ≥ 3`.
    #[test]
    fn a_negated_atom_is_a_source_at_its_polarity() {
        let x = Term::var("x", int_());
        let le2 = cmp("<=", x.clone(), num(2, &int_()));
        let le1 = cmp("<=", x.clone(), num(1, &int_()));
        let bounds = vec![
            LinearBound { coeffs: vec![("x".into(), 1)], op: BoundOp::Ge, rhs: 3 },
            LinearBound { coeffs: vec![("x".into(), 1)], op: BoundOp::Le, rhs: 1 },
        ];
        let rep = provenance_cert(
            vec![Term::mk_not(le2.clone()).unwrap(), le1.clone()],
            bounds,
            vec![1, 1],
            vec![("x".into(), x)],
            vec![Some((le2, false)), Some((le1, true))],
        )
        .recheck()
        .unwrap();
        assert_eq!(rep.verified_witnesses(), 1, "{rep:?}");
    }

    /// A Farkas refutation derives `false`; a step that claims anything
    /// else from it is refused, as an EUF chain that proves something other
    /// than its step's claim is.
    #[test]
    fn a_farkas_step_that_claims_something_other_than_false_is_rejected() {
        let x = Term::var("x", int_());
        let le1 = cmp("<=", x.clone(), num(1, &int_()));
        let ge3 = cmp(">=", x.clone(), num(3, &int_()));
        let mut b = CertBuilder::default();
        let id = r::theory(
            &mut b,
            "LIA",
            TheoryWitness::LinArith(LinArithWitness {
                bounds: vec![
                    LinearBound { coeffs: vec![("x".into(), 1)], op: BoundOp::Le, rhs: 1 },
                    LinearBound { coeffs: vec![("x".into(), 1)], op: BoundOp::Ge, rhs: 3 },
                ],
                farkas: vec![1, 1],
                vars: vec![("x".into(), x.clone())],
                sources: vec![Some((le1.clone(), true)), Some((ge3.clone(), true))],
            }),
            Vec::new(),
            vec![le1, ge3],
            // claims `x = x`, not `false`
            Term::mk_eq(x.clone(), x).unwrap(),
        );
        match b.snapshot(id).recheck() {
            Err(RecheckError::WitnessRejected { kind: "Farkas", why, .. }) => {
                assert!(why.contains("derives `false`"), "{why}");
            }
            other => panic!("must be caught, got {other:?}"),
        }
    }

    /// Sixteen copies of `-2^62·x ≤ 2^61` with multipliers 2^62 sum to
    /// `-2^128·x ≤ 2^127`: `x` does not cancel and the bound is not false.
    /// In 128-bit wrapping arithmetic both sums wrapped (`0 ≤ -2^127`). It
    /// must be rejected, not accepted and not a panic.
    #[test]
    fn a_farkas_sum_that_overflows_is_rejected() {
        let b = LinearBound { coeffs: vec![("x".into(), -(1i64 << 62))], op: BoundOp::Le, rhs: 1i64 << 61 };
        let cert = farkas_cert(vec![b; 16], vec![1i64 << 62; 16]);
        match cert.recheck() {
            Err(RecheckError::WitnessRejected { kind: "Farkas", .. }) => {}
            other => panic!("an overflowing combination must be refused, got {other:?}"),
        }
    }

    #[test]
    fn a_farkas_combination_that_does_not_cancel_is_rejected() {
        let bounds = vec![
            LinearBound { coeffs: vec![("x".into(), 1)], op: BoundOp::Le, rhs: 1 },
            LinearBound { coeffs: vec![("y".into(), 1)], op: BoundOp::Ge, rhs: 3 },
        ];
        match farkas_cert(bounds, vec![1, 1]).recheck() {
            Err(RecheckError::WitnessRejected { kind: "Farkas", why, .. }) => {
                assert!(why.contains("does not cancel"), "{why}");
            }
            other => panic!("must be caught, got {other:?}"),
        }
    }

    #[test]
    fn a_negative_farkas_multiplier_is_rejected() {
        // A negative multiplier flips the inequality: allowing it would
        // let any pair of bounds "prove" a contradiction.
        let bounds = vec![
            LinearBound { coeffs: vec![("x".into(), 1)], op: BoundOp::Le, rhs: 1 },
            LinearBound { coeffs: vec![("x".into(), 1)], op: BoundOp::Le, rhs: 3 },
        ];
        match farkas_cert(bounds, vec![1, -1]).recheck() {
            Err(RecheckError::WitnessRejected { kind: "Farkas", why, .. }) => {
                assert!(why.contains("negative"), "{why}");
            }
            other => panic!("must be caught, got {other:?}"),
        }
    }

    #[test]
    fn an_unreplayable_witness_is_counted_separately_not_claimed_as_verified() {
        let mut b = CertBuilder::default();
        let id = r::theory(
            &mut b,
            "BV",
            TheoryWitness::Opaque { kind: "BV".into(), notes: String::new() },
            Vec::new(),
            Vec::new(),
            Term::const_("false", Type::bool_()),
        );
        let rep = b.snapshot(id).recheck().unwrap();
        assert_eq!(rep.verified_witnesses(), 0);
        assert_eq!(rep.unverified_witnesses(), 1);
    }

    /// A conflict witness proves an EQUALITY; the step concludes
    /// `false`. That only follows if a premise DENIES the equality, and
    /// the denial is commonly buried in a conjunction — measured on
    /// `431-incremental-euf-false-sat.smt2`, whose assertion is
    /// `(and (not (= …)) …)`. A checker that read only the top level
    /// rejected a correct witness.
    #[test]
    fn a_denial_inside_a_conjunction_still_refutes() {
        let f = Term::var("f", Type::fun(int_(), int_()).unwrap());
        let a = Term::var("a", int_());
        let bb = Term::var("b", int_());
        let fa = Term::app(f.clone(), a.clone()).unwrap();
        let fb = Term::app(f.clone(), bb.clone()).unwrap();
        let eq_fab = Term::mk_eq(fa, fb).unwrap();
        let denial = Term::mk_not(eq_fab).unwrap();
        // `(and (not (f a = f b)) p)` — the denial is a conjunct.
        let buried = Term::mk_and(denial, p()).unwrap();

        let mut b = CertBuilder::default();
        let h: ProofHandle = r::assume(&mut b, buried).unwrap();
        let w = EufWitness {
            steps: vec![EufStep::Congruence {
                head: f,
                subs: vec![EufStep::Hypothesis(Term::mk_eq(a, bb).unwrap())],
            }],
        };
        let id = r::theory(
            &mut b,
            "EUF",
            TheoryWitness::Euf(w),
            vec![h.step()],
            Vec::new(),
            Term::const_("false", Type::bool_()),
        );
        let rep = b.snapshot(id).recheck().expect("the denial is in the conjunct");
        assert_eq!(rep.verified_witnesses(), 1);
    }

    /// The other direction: nothing denies the equality, so `false` does
    /// NOT follow and the witness must be refused rather than counted.
    #[test]
    fn an_undenied_equality_does_not_prove_false() {
        let f = Term::var("f", Type::fun(int_(), int_()).unwrap());
        let a = Term::var("a", int_());
        let bb = Term::var("b", int_());
        let mut b = CertBuilder::default();
        let h: ProofHandle = r::assume(&mut b, p()).unwrap();
        let w = EufWitness {
            steps: vec![EufStep::Congruence {
                head: f,
                subs: vec![EufStep::Hypothesis(Term::mk_eq(a, bb).unwrap())],
            }],
        };
        let id = r::theory(
            &mut b,
            "EUF",
            TheoryWitness::Euf(w),
            vec![h.step()],
            Vec::new(),
            Term::const_("false", Type::bool_()),
        );
        match b.snapshot(id).recheck() {
            Err(RecheckError::WitnessRejected { kind: "EUF", why, .. }) => {
                assert!(why.contains("no premise denies it"), "{why}");
            }
            other => panic!("must be refused, got {other:?}"),
        }
    }

}
