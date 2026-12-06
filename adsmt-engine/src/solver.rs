//! Public `Solver` API.

use std::collections::HashMap;

use indexmap::IndexSet;

use adsmt_abduce::abducible::AbducibleSet;
use adsmt_abduce::sld::SldEngine;
use adsmt_abduce::workflow::AbductionState;
use adsmt_abduce::{minimize, rank_candidates, rank_candidates_weighted, MinimizePolicy};
use adsmt_cert::canonical::Sequent;
use adsmt_cert::witness::TheoryWitness;
use adsmt_cert::{CertBuilder, StepBody, StepId};
use adsmt_core::{Term, TermInner};
use adsmt_theory::arrays::Arrays;
use adsmt_theory::bv::Bv;
use adsmt_theory::datatypes::Datatypes;
use adsmt_theory::polite::Combination;
use adsmt_theory::uf::Uf;

#[allow(unused_imports)]
use crate::bool_solver::{dpll, dpll_with_restarts, BoolResult};
#[allow(unused_imports)]
use crate::cdcl::cdcl_with_restarts;
use crate::cnf::{flatten_to_clauses, Clause, Lit};
use crate::dpllt::{self, LoopOutcome};
use crate::result::{Abductive, SatResult};
use crate::state::Scope;

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum ProofMode { None, Always }

/// Outcome of [`Solver::replay_aot_cdcl_trace`] — the §3.5.F
/// guard-evaluation gate + minimal event-replay scan.
#[derive(Clone, Debug)]
pub enum ReplayOutcome {
    /// At least one of the trace's guards no longer holds
    /// against the current engine state; the caller should
    /// fall through to the regular `check_sat_with_deadline`
    /// path.  v0 uses the agreed "full discard on miss"
    /// semantic from the §3.5 counter-ack §5.4 — partial-replay
    /// fallback is the v1 follow-up that consumes
    /// `CdclTrace::checkpoints`.
    GuardMiss,
    /// Every guard held but the dispatcher chose not to fire
    /// the trace's `events` end-to-end (e.g. the trace carries
    /// no decisive event, or the v0.x dispatcher's
    /// internal-consistency scan deferred to full CDCL).  The
    /// caller falls through to `check_sat_with_deadline` the
    /// same way `GuardMiss` does.
    GuardsPassed,
    /// Every guard held + the recorded event stream replayed to
    /// a verdict without re-entering CDCL.  The `verdict` is the
    /// [`SatResult`] the dispatcher reconstructed from the trace
    /// (an `Unsat` confirmed by an exact §3.5.E signature match or
    /// the prelude-clause backstop); the caller surfaces it
    /// directly.
    Replayed { verdict: SatResult },
}

// `adsmt_jit` is the §3.2 / §3.5.D companion crate; `Solver::
// replay_aot_cdcl_trace` borrows its `CdclTrace` / `JitGuard` /
// `check_guard` machinery so the replay path and the recorder
// share one vocabulary (per the §3.5 counter-ack §5.5
// vocabulary-reuse).  No `use` needed — the dep entry in
// Cargo.toml brings the crate into scope; call sites name
// the type via `adsmt_jit::...`.

/// Stable `u32` projection of an atom-key string for the v0.x
/// JIT trace recorder.  The `CdclTraceEvent::Propagate /
/// Decide` variants carry `atom: u32` (a `.luart` v0 pool
/// index when the bake side runs); the in-engine recorder
/// doesn't have a Term-DAG pool to consult, so it surfaces a
/// 32-bit DefaultHasher digest of the atom-key string as a
/// stable surrogate.  Collisions are statistically irrelevant
/// at the trace cache sizes the v0.x dispatcher inspects;
/// the §3.5.F / v1 follow-up replaces this with the real pool
/// index once the engine recorder hooks fire inside CDCL.
/// §3.5.D/F — the recorder ⇔ replay atom key. The `CdclTracerSink`
/// records each event's atom as `atom_key_hash_u32(term.to_string())`;
/// the replay ([`crate::cdcl::replay_events`]) resolves that hash back
/// through a live-formula atom map keyed the SAME way (see
/// [`Solver::live_atom_map`]). Both sides MUST agree, so this is
/// `pub(crate)`.
pub(crate) fn atom_key_hash_u32(atom_key: &str) -> u32 {
    use std::collections::hash_map::DefaultHasher;
    use std::hash::Hasher;
    let mut h = DefaultHasher::new();
    h.write(atom_key.as_bytes());
    h.finish() as u32
}

/// rc.34.4 — an **order-independent, incremental clause-set fold**:
/// the running `(sum, count)` accumulator the §3.5.J exact-match
/// digest is built from. `sum` is a 256-bit AdHash accumulator
/// (KangarooTwelve-256 per-clause hashes added mod 2³⁵⁶, little-
/// endian); `count` is the clause multiplicity.
///
/// The fold is a homomorphism from the clause **multiset** into the
/// abelian group `(ℤ/2³⁵⁶) × ℤ`, so two folds compose exactly:
/// `fold(A ⊎ B) == combine(fold(A), fold(B))`. That is the whole
/// point — the *prelude's* fold is computed **once** (at `--aot-bake`,
/// stored in the bank; or once at `--aot-load`), and every
/// `(check-sat)` only folds the per-query delta and `combine`s, so the
/// consult is `O(#query clauses)` instead of re-canonicalising the
/// whole prelude∪query formula (verus-fork's rc.34.3 measurement: the
/// residual ~0.38 s was exactly that whole-formula re-canonicalisation).
///
/// **Why sum, not XOR.** An XOR fold is also order-independent, but it
/// is a poor *cryptographic* multiset hash: it is linear over GF(2)
/// (sub-multiset collisions fall out of Gaussian elimination) and a
/// duplicated clause self-cancels (`h ⊕ h == 0`), which would alias
/// `{C, C, D}` onto `{D}`. Modular addition (AdHash) has neither flaw —
/// it is collision-resistant under the standard random-oracle
/// assumption — and the digest is **soundness-critical** (an exact
/// match makes the consult trust a recorded verdict), so the stronger
/// combiner is the right call.
pub type ClauseFold = portable_algebraic_aotjit::ClauseFold;

/// Outcome of one inner theory check on a fixed boolean model
/// ([`Solver::check_via_theories_inner`]). Either a final SMT
/// [`SatResult`], or — when the model is theory-infeasible — a
/// theory-valid blocking clause for the bounded DPLL(T) refinement
/// loop to add and re-solve.
enum TheoryCheck {
    Verdict(SatResult),
    Infeasible { block: crate::cnf::Clause },
}

/// Maximum DPLL(T) theory-refinement rounds per `(check-sat)`. Each
/// round adds one theory-valid blocking clause (sound for any bound)
/// and re-solves; the cap converts a non-converging refinement into a
/// sound `Unknown` (→ delegation) instead of spinning. Small because
/// the target obligations (datatype case-splits, disjoint arith
/// intervals) collapse the few free disjunct atoms in 1–3 rounds — a
/// problem that needs more is one this whole-model blocking scheme
/// would not finish anyway, so abstaining early is the right trade.
const THEORY_REFINE_BOUND: usize = 16;

/// [`THEORY_REFINE_BOUND`], overridable at run time by
/// `ADSMT_THEORY_REFINE_BOUND` for A/B attribution.
///
/// #N4 made this bound BIND. Reaching quantifiers nested in propositional
/// structure multiplies the ground instances, and with more instances the
/// number of theory-infeasible boolean models to block grows past 16 — the
/// corpus abstain histogram moved 58 rows from "quantifier not reached" onto
/// this cap in one step. The constant's own comment assumed 1-3 rounds, which
/// was true of the shapes that could reach the loop before.
fn theory_refine_bound() -> usize {
    std::env::var("ADSMT_THEORY_REFINE_BOUND")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .filter(|&n| n > 0)
        .unwrap_or(THEORY_REFINE_BOUND)
}

/// Maximum theory re-checks spent shrinking ONE conflict to a core
/// (#N5, [`Solver::minimize_conflict_core`]). Deletion-based
/// minimization is quadratic in the assignment size, so this is what
/// keeps a large model from turning each refinement round into a
/// re-solve storm. Exceeding it stops the shrink and keeps the core
/// found so far, which is still a valid — merely longer — blocking
/// clause, so the bound trades clause strength for time and never
/// soundness.
const CORE_MIN_BUDGET: usize = 64;

/// [`CORE_MIN_BUDGET`], overridable by `ADSMT_CORE_MIN_BUDGET` so the
/// clause-strength/time trade can be measured rather than assumed.
fn core_min_budget() -> usize {
    std::env::var("ADSMT_CORE_MIN_BUDGET")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(CORE_MIN_BUDGET)
}

/// `ADSMT_NO_CORE_MIN=1` restores the pre-#N5 whole-model blocking
/// clause, so the corpus effect of core learning can be attributed by
/// A/B rather than argued.
fn core_min_disabled() -> bool {
    std::env::var("ADSMT_NO_CORE_MIN").is_ok_and(|v| v == "1")
}

/// The canonical KangarooTwelve-256 hash of a single clause, keyed by
/// **atom name** (not a global index). Literals are rendered as
/// `(atom.to_string(), polarity)` pairs, sorted + de-duplicated within
/// the clause, then length-prefix serialised. Name-keying is what makes
/// a clause's hash independent of the rest of the formula's atom set —
/// the property the rc.34.3 global-index DIMACS lacked, and the reason
/// the prelude's fold could not be precomputed there.
pub(crate) fn clause_name_hash(clause: &crate::cnf::Clause) -> [u8; 32] {
    // Delegate to the portable crate — one implementation. The
    // `(name, polarity)` view is byte-identical to the prior in-tree
    // serialization (length-prefixed, sorted + de-duplicated names),
    // so digests stay wire-compatible with every baked `.luart` bank
    // and recorded `.lutrace`. The owned `String`s back the `&str`
    // refs the portable hasher re-collects + sorts.
    let owned: Vec<(String, bool)> = clause
        .iter()
        .map(|lit| (lit.atom.to_string(), lit.polarity))
        .collect();
    portable_algebraic_aotjit::clause_name_hash(owned.iter().map(|(n, p)| (n.as_str(), *p)))
}

/// Compose two folds: `(sum, count)` add component-wise. Exact, so
/// `combine(fold(A), fold(B)) == fold(A ⊎ B)`. Delegates to the
/// portable AdHash combiner.
pub(crate) fn combine_fold(a: ClauseFold, b: ClauseFold) -> ClauseFold {
    portable_algebraic_aotjit::combine_fold(a, b)
}

/// Fold a clause multiset from scratch — `combine` over every clause's
/// [`clause_name_hash`], starting from the identity `([0; 32], 0)`.
///
/// `pub` so the `--aot-bake` path (`adsmt-cli`) can precompute the
/// prelude's fold from the engine's flattened clause set and store it
/// in the bank's trailing v1.3 field — the *exact* algorithm the
/// `--aot-load` consult folds with, so the two are byte-identical.
pub fn clause_set_fold<'a>(
    clauses: impl Iterator<Item = &'a crate::cnf::Clause>,
) -> ClauseFold {
    let mut fold: ClauseFold = portable_algebraic_aotjit::EMPTY_FOLD;
    for c in clauses {
        fold = portable_algebraic_aotjit::combine_fold(fold, (clause_name_hash(c), 1));
    }
    fold
}

// The §3.5.J digest collapse (`fold_to_digest`) now lives only in the
// portable crate — §Phase3 routed the engine's one caller
// (`jit_trace_digest`) through `portable_algebraic_aotjit::compose_digest`,
// so the in-tree thin wrapper became dead. Call sites (and tests) use
// `portable_algebraic_aotjit::fold_to_digest` directly.

/// `CdclEventSink` adapter that funnels every engine-side
/// state-transition event into a borrowed
/// [`adsmt_jit::CdclTracer`].  Atom-key strings flow through
/// [`atom_key_hash_u32`] so the recorded
/// [`adsmt_jit::CdclTraceEvent`]'s `atom: u32` shape stays
/// stable across the recorder ⇔ replay-time guard checks.
///
/// The adapter sits in `solver.rs` rather than `adsmt-jit`
/// because the [`crate::cdcl::CdclEventSink`] trait is
/// `adsmt-engine` private — keeping the impl beside the
/// hook avoids exposing the engine-internal sink trait
/// through the JIT crate's public API.
struct CdclTracerSink<'a> {
    tracer: &'a mut adsmt_jit::CdclTracer,
}

impl crate::cdcl::CdclEventSink for CdclTracerSink<'_> {
    fn on_propagate(&mut self, atom_key: &str, polarity: bool, antecedent: i64) {
        self.tracer.record(adsmt_jit::CdclTraceEvent::Propagate {
            atom: atom_key_hash_u32(atom_key),
            polarity,
            antecedent,
        });
    }

    fn on_conflict(&mut self, learnt: &[(String, bool)], lbd: u32) {
        let learnt_event: Vec<(u32, bool)> = learnt
            .iter()
            .map(|(k, p)| (atom_key_hash_u32(k), *p))
            .collect();
        self.tracer.record(adsmt_jit::CdclTraceEvent::Conflict {
            learnt: learnt_event,
            lbd,
        });
    }

    fn on_backjump(&mut self, to_scope: u32) {
        self.tracer
            .record(adsmt_jit::CdclTraceEvent::Backjump { to_scope });
    }

    fn on_decide(&mut self, atom_key: &str, polarity: bool) {
        self.tracer.record(adsmt_jit::CdclTraceEvent::Decide {
            atom: atom_key_hash_u32(atom_key),
            polarity,
        });
    }

    fn on_restart(&mut self) {
        self.tracer.record(adsmt_jit::CdclTraceEvent::Restart);
    }
}

/// Upper bound on the instances one finite-sort quantifier prefix is
/// expanded into in a single round (see `Solver::finite_instances`).
const FINITE_PRODUCT_CAP: usize = 4096;

pub struct Solver {
    scopes: Vec<Scope>,
    theories: Combination,
    /// rc.30 (Y4) — selector name → (constructor name, arg index),
    /// cached from every `declare_datatype` so the assert path can
    /// apply the definitional rewrite `sel(C(a₁..aₙ)) → aᵢ` before
    /// solving (a sound, unconditional selector-reduction pass).
    datatype_selectors: std::collections::HashMap<String, (String, usize)>,
    /// rc.30 (Y4) — tester name (`is-C`) → constructor name `C`, for
    /// the definitional tester rewrite `is-C(D(…)) → (C == D)`.
    datatype_testers: std::collections::HashMap<String, String>,
    /// rc.30 (Y4) — every registered constructor name, so the tester
    /// rewrite only fires when the argument is a *known* constructor
    /// application (otherwise the tester stays uninterpreted).
    datatype_ctors: std::collections::HashSet<String>,
    /// Finite (enumeration) sorts → their constructor constants, in
    /// declaration order. Populated by [`Solver::declare_datatype`] for a
    /// monomorphic datatype whose constructors are ALL nullary; such a sort
    /// has exactly these elements (constructors are pairwise distinct and
    /// exhaustive). The quantifier loop instantiates every `∀x:S` over the
    /// whole domain and adds the exhaustiveness lemma `t = C₁ ∨ … ∨ Cₙ` for
    /// every ground `S`-term, which makes "no new instances" a genuine
    /// model check for these sorts. A datatype with an argument-bearing or
    /// parametric constructor is never recorded here (infinite, or not
    /// known finite).
    finite_domains: std::collections::HashMap<adsmt_core::Type, Vec<Term>>,
    abducibles: AbducibleSet,
    abduction_state: AbductionState,
    cert_builder: CertBuilder,
    /// The GOAL this session is refuting, as passed to
    /// [`Solver::assert_goal_negation`] — i.e. the un-negated `G` whose
    /// negation was asserted. Used to mark
    /// [`adsmt_cert::Certificate::goal_step`] when the certificate is
    /// assembled. `None` when the caller never said which assertion is
    /// the goal.
    goal_negation: Option<Term>,
    /// Quantifier instances (and residual quantifiers) derived, during the
    /// current `check_sat`, from a convention quantifier — a convention's
    /// consequence is a convention too. Reset per `check_sat`.
    convention_instances: std::collections::HashSet<Term>,
    proof_mode: ProofMode,
    /// §3.5.B/C — cached CDCL scope-0 snapshot loaded from a
    /// `.luart-cdcl` v1 artefact via [`Self::with_aot_cdcl`].
    /// Consumed by [`Self::replay_aot_cdcl_trace`]'s replay path
    /// + [`Self::restore_cdcl_state_into`] when constructing
    /// the per-query CDCL fresh state.
    aot_cdcl_state: Option<adsmt_aot::CdclSection>,
    /// rc.20 / verus-fork rc.19 retry — pre-flattened CNF
    /// clause set the `restore_cdcl_state_into` pass lifted
    /// from a `.luart-cdcl` v1 artefact's CDCL section.  Every
    /// per-query `check_sat_with_deadline` prepends these
    /// clauses to the freshly-flattened per-query CNF so the
    /// prelude's clause set does not need to be re-derived from
    /// the (Term, Lit) ground formulas on every `(check-sat)`.
    /// Empty (and therefore zero-cost) unless
    /// `restore_cdcl_state_into` ran.
    aot_prelude_clauses: Vec<crate::cnf::Clause>,
    /// rc.28 (S.1-AOT) / verus-fork rc.27 retry — set when the
    /// baked prelude contained at least one opaque assertion that
    /// `flatten_to_clauses` could not encode (an OR-of-AND or
    /// similar).  Mirrors `check_ground`'s baseline `had_opaque`
    /// bookkeeping onto the `--aot-load` path: a later theory
    /// `Sat` must downgrade to `Unknown` because the dropped
    /// opaque structure might have constrained the model.  An
    /// `Unsat` (empty clause survived into the baked subset) stays
    /// `Unsat` — soundness asymmetry.  Loaded from
    /// `CdclSection::had_opaque` by `restore_cdcl_state_into`.
    aot_prelude_had_opaque: bool,
    /// rc.34.4 — the prelude's precomputed order-independent
    /// clause-fold (`(sum, count)`; see [`ClauseFold`]).  The
    /// prelude is fixed across a session's `(check-sat)`s, so its
    /// share of the §3.5.J exact-match digest is folded **once** —
    /// at `--aot-bake` (stored in the bank's trailing field) or, for
    /// banks that predate the field, once at `--aot-load` from the
    /// reconstructed `aot_prelude_clauses`.  Each `(check-sat)` then
    /// `combine`s this with the fold of only the per-query delta
    /// clauses, so `jit_trace_digest` is `O(#query clauses)` rather
    /// than `O(#prelude + #query)`.  `None` until a CDCL-section
    /// prelude is loaded (`restore_cdcl_state_into`).
    aot_prelude_clause_fold: Option<ClauseFold>,
    /// rc.34.5 — the prelude's precomputed §3.5.F replay atom map:
    /// `(hash → Term, internal-collision)` over `aot_pool_terms` ∪ the
    /// prelude clause/assertion atoms, built **once** at `--aot-load`
    /// (`with_aot_cdcl`).  The prelude is fixed across a session, so the
    /// per-`(check-sat)` consult chains a small per-query atom map over
    /// this base (`query_atom_map`) instead of re-flattening + re-hashing
    /// the whole prelude every consult — the residual `O(whole formula)`
    /// term verus-fork measured at rc.34.4 (~0.38 s = the prelude
    /// re-canonicalisation inside `live_atom_map`).  `None` keeps the
    /// pre-rc.34.5 full-rebuild fallback (no bank loaded / direct-field
    /// test construction).
    ///
    /// §Phase3 — the prelude base is now carried as a
    /// [`portable_algebraic_aotjit::Method`] (the meta-method "compiled
    /// prelude unit"): the same precomputed handle→`Term` resolver +
    /// the prelude clause-fold (its region key). The consult drives the
    /// loaded trace through [`portable_algebraic_aotjit::replay_hybrid`]
    /// against it — for a trace with no leading `MethodInvoke` (every
    /// trace today) this is byte-identical to the prior chained-resolver
    /// `replay_events`, so the hybrid path is now LIVE, not dormant.
    aot_prelude_method: Option<portable_algebraic_aotjit::Method<Term>>,
    /// rc.20 / verus-fork rc.19 retry — set of prelude
    /// assertion `Term`s.  `Term`'s `Hash` / `Eq` impls are
    /// `Arc::ptr_eq`-based (post-rc.10 hash-cons), so a
    /// `HashSet<Term>` lookup is O(1) without the
    /// `to_string()` cost the v0.x prototype paid.
    /// Populated by `with_aot_prelude` so the per-query
    /// `check_sat_with_deadline` can skip re-flattening any
    /// literal whose Term already lives in the cached
    /// `aot_prelude_clauses` payload.
    aot_prelude_term_set: std::collections::HashSet<Term>,
    /// rc.21 / verus-fork rc.20 retry — pool-index → Term
    /// table the `restore_cdcl_state_into` pass kept around
    /// so the `_with_seed` variant's seed-builder can resolve
    /// the CDCL section's trail / VSIDS / saved-phase fields'
    /// `atom_pool_idx: u32` references into engine-side
    /// `atom_key: String` shapes.  Empty unless
    /// `with_aot_cdcl` consumed a `.luart-cdcl` v1 prelude.
    aot_pool_terms: Vec<Term>,
    /// §3.5.D — append-only JIT-trace recorder.  When `Some`,
    /// every CDCL state transition the per-query solve walks
    /// through is appended.  Activated via
    /// [`Self::start_jit_recording`]; drained via
    /// [`Self::take_jit_recording`].
    jit_tracer: Option<adsmt_jit::CdclTracer>,
    /// §3.2 — joint `(JitCache, KernelStore)` registry.  When
    /// `Some`, [`Self::replay_aot_cdcl_trace`]'s `GuardsPassed`
    /// / `Replayed` arms can invoke a registered compiled
    /// kernel after the guard gate; `None` keeps the v0.x
    /// pure-interpreter behaviour.  Activated via
    /// [`Self::start_jit_caching`].
    jit_registry: Option<adsmt_jit::JitRegistry>,
    /// §3.5.F — a `.lutrace` loaded via `--jit-trace-load`.  When
    /// `Some`, [`Self::check_sat_inner`] consults
    /// [`Self::replay_aot_cdcl_trace`] before the full per-query
    /// search: if the trace's guards certify the live query and the
    /// replay reaches a verdict, that verdict short-circuits the
    /// solve.  Installed via [`Self::set_loaded_jit_trace`].
    loaded_jit_trace: Option<adsmt_jit::CdclTrace>,
}

impl Default for Solver {
    fn default() -> Self {
        let mut theories = Combination::new();
        // Default theory roster: UF, Datatypes, Arrays, BV, and
        // LinArith (LIA + LRA). LinArith uses the v0.13 Simplex
        // tableau (`adsmt-theory/src/arith_simplex.rs`).
        theories.register(Box::new(Uf::new()));
        theories.register(Box::new(Datatypes::new()));
        theories.register(Box::new(Arrays::new()));
        theories.register(Box::new(Bv::new()));
        theories.register(Box::new(adsmt_theory::arith::LinArith::lia()));
        theories.register(Box::new(adsmt_theory::arith::LinArith::lra()));
        Self {
            scopes: vec![Scope::new()],
            theories,
            datatype_selectors: std::collections::HashMap::new(),
            datatype_testers: std::collections::HashMap::new(),
            datatype_ctors: std::collections::HashSet::new(),
            finite_domains: std::collections::HashMap::new(),
            abducibles: AbducibleSet::new(),
            abduction_state: AbductionState::new(),
            cert_builder: CertBuilder::new(),
            goal_negation: None,
            convention_instances: std::collections::HashSet::new(),
            // v0.15: default to recording certificates. Callers
            // that don't need them can opt out with
            // `.with_proof_mode(ProofMode::None)` to skip the
            // bookkeeping cost.
            proof_mode: ProofMode::Always,
            aot_cdcl_state: None,
            aot_prelude_clauses: Vec::new(),
            aot_prelude_had_opaque: false,
            aot_prelude_clause_fold: None,
            aot_prelude_method: None,
            aot_prelude_term_set: std::collections::HashSet::new(),
            aot_pool_terms: Vec::new(),
            jit_tracer: None,
            jit_registry: None,
            loaded_jit_trace: None,
        }
    }
}

impl Solver {
    pub fn new() -> Self { Self::default() }

    pub fn with_proof_mode(mut self, mode: ProofMode) -> Self {
        self.proof_mode = mode;
        self
    }

    pub fn proof_mode(&self) -> ProofMode { self.proof_mode }

    pub fn register_theory(&mut self, t: Box<dyn adsmt_theory::trait_::Theory>) {
        self.theories.register(t);
    }

    /// Register the §3.4 GF(2) Gröbner-basis theory plugin per the
    /// verus-fork engine-refactor request (`§3.4` of
    /// `.local-requests-from/verus-fork/2026-06-04-engine-refactor-and-meta-compiler.md`).
    ///
    /// The plugin sits in `Combination::register` alongside the
    /// other theories.  Its behaviour is governed by the
    /// [`adsmt_theory_finite_field::FiniteFieldConfig`] knobs:
    ///
    /// - `periodic_interval: usize` (default `0` = disabled) —
    ///   runs one F4 pass every `N`-th call to the theory's
    ///   `check`; a `1 ∈ basis` verdict surfaces as
    ///   `CheckResult::Unsat` and the engine short-circuits with
    ///   the FiniteField `TheoryWitness`.
    /// - `try_at_budget_exhaustion: bool` (default `false`) —
    ///   when `check_sat_with_deadline` is about to return
    ///   `Unknown` the engine first calls
    ///   `FiniteFieldTheory::force_check`; an UNSAT verdict
    ///   replaces the `Unknown` with a real `Unsat` carrying an
    ///   empty `core` (a structured `core` populated from the
    ///   basis is a v1.x follow-up).
    ///
    /// **Scope caveat**: the plugin only sees the CNF flattened
    /// from the user's top-level assertions, *not* quantifier
    /// instantiations or learnt clauses produced inside the
    /// DPLL(T) loop.  If a UNSAT proof requires those, the
    /// plugin's F4 pass cannot certify it — but it also cannot
    /// claim a spurious UNSAT.  In practice this is the right
    /// trade-off for the verus-fork bit-vector queries §3.4
    /// targets (mask invariants, overflow guards, witnessed AEAD
    /// lemmas), which reduce to propositional `GF(2)` ideals
    /// directly from the top-level CNF.
    ///
    /// Builder-pattern style:
    /// `Solver::default().with_finite_field(config)`.
    pub fn with_finite_field(
        mut self,
        config: adsmt_theory_finite_field::FiniteFieldConfig,
    ) -> Self {
        let theory = adsmt_theory_finite_field::FiniteFieldTheory::new(config);
        self.theories.register(Box::new(theory));
        self
    }

    /// Pre-assert every term in a reconstructed `.luart` prelude
    /// bank (§3.1.D — the load half of the §3.1 AOT pipeline).
    /// Routes each prelude term through `intern_external` so its
    /// `Arc<TermInner>` identity merges with anything per-query
    /// input rebuilds structurally, then funnels through the
    /// regular `assert_at` path so the cert ledger records each
    /// prelude axiom with a synthetic `(line=0, col=<index>)`
    /// source location.  The optional per-axiom `qid` carried in
    /// the prelude is currently ignored — §3.2's JIT-guard
    /// metadata is the natural consumer; v0 keeps the wire field
    /// available without yet routing it into the engine.
    ///
    /// Builder-pattern style:
    /// `Solver::default().with_aot_prelude(prelude)`.
    pub fn with_aot_prelude(mut self, prelude: adsmt_aot::ReconstructedPrelude) -> Self {
        for (idx, (term, _qid)) in prelude.assertions.into_iter().enumerate() {
            // §3.1.D / verus-fork rc.18 retry (c') — drop
            // the per-term `intern_external` call.  Pre-
            // rc.19 every prelude assertion ran through a
            // redundant post-order walk on top of what
            // `adsmt_aot::reconstruct` had already done at
            // file-decode time, paying a recursive cache-
            // hit loop with no observable effect (the
            // reader's `Term::var / Term::const_ / Term::
            // app / Term::lam` chain installs canonical
            // hash-cons entries before this point).  The
            // term enters the cert ledger directly; the
            // hash-cons cache continues to do its job
            // anywhere structurally-equal atoms surface
            // from the per-query input later.
            //
            // rc.20 — stash the prelude term on
            // `Self::aot_prelude_term_set` (Arc::ptr_eq-keyed
            // `HashSet<Term>`) so the per-query
            // `check_sat_with_deadline` can skip re-flattening
            // any assertion already cached in
            // `aot_prelude_clauses`.  No `to_string()` cost —
            // the hash-cons cache makes Term lookup O(1).
            self.aot_prelude_term_set.insert(term.clone());
            let loc = adsmt_cert::SourceLoc::new(0, idx as u32);
            self.assert_at(term, loc);
        }
        self
    }

    /// §3.5.C entry point — consume a
    /// [`adsmt_aot::ReconstructedCdclPrelude`] (Term-DAG +
    /// optional CDCL scope-0 snapshot from the v1 `.luart-cdcl`
    /// artefact).
    ///
    /// v0 semantics: the prelude assertions thread through
    /// [`Self::with_aot_prelude`] exactly as before; the CDCL
    /// section is stashed away for the §3.5.F replay-or-fallback
    /// dispatcher (which lands in a follow-up patch on the
    /// `check_sat_with_deadline` path).  The skeleton currently
    /// drops the section because the engine's CDCL state is not
    /// yet exposed for external restoration — once §3.5.F wires
    /// `restore_cdcl_state(...)`, the bytes recovered here become
    /// the head-start the per-query solve inherits.
    ///
    /// Surfacing the builder now (v0 = behaves like
    /// `with_aot_prelude`) lets `lu-smt --aot-load` exercise the
    /// new artefact shape end-to-end without coupling the CLI
    /// landing to the engine-side state-restoration work.
    pub fn with_aot_cdcl(
        mut self,
        prelude: adsmt_aot::ReconstructedCdclPrelude,
    ) -> Self {
        // §3.5.C — stash the CDCL scope-0 snapshot on the
        // solver.  At rc.20 the stash flows directly into
        // `restore_cdcl_state_into` so the per-query
        // `check_sat_with_deadline` skips re-flattening the
        // prelude on every `(check-sat)`.  The prelude
        // assertions still thread through `with_aot_prelude`
        // for the cert ledger / `(get-unsat-core)` / audit
        // surface, so callers that ignore the CDCL snapshot
        // (e.g. legacy v0 readers) keep seeing the prelude
        // axioms as if `with_aot_prelude` had been called
        // directly.
        if let Some(section) = prelude.cdcl_section.as_ref() {
            self.restore_cdcl_state_into(section, &prelude.prelude.pool_terms);
        }
        // rc.21 — stash the pool terms so the
        // `cdcl_solve_with_model_deadline_with_seed` builder
        // can resolve the v1 section's `atom_pool_idx: u32`
        // references when assembling the BCP-fixpoint seed.
        self.aot_pool_terms = prelude.prelude.pool_terms.clone();
        self.aot_cdcl_state = prelude.cdcl_section;
        // rc.34.5 — the prelude §3.5.F replay atom map is NOT precomputed
        // here.  It is only ever read by `replay_events`, which only runs
        // when a `--jit-trace-load` trace is active; building it on every
        // `--aot-load` would tax the AOT-only path (`verify-adsmt-fast` /
        // any `VERUS_ADSMT_AOT_LUART`-without-`VERUS_ADSMT_JIT_TRACE`
        // consumer) with a prelude-scale build it never uses.  It is built
        // instead in `set_loaded_jit_trace` — gated on a trace actually
        // being installed.  (`with_aot_cdcl` always runs before
        // `set_loaded_jit_trace` in the lu-smt driver, so the bank pool +
        // prelude clauses + prelude assertions are all in place by then.)
        self.with_aot_prelude(prelude.prelude)
    }

    /// rc.20 / verus-fork rc.19 retry §3.5.J gate — consume a
    /// `.luart-cdcl` v1 [`adsmt_aot::CdclSection`] and rebuild
    /// the engine-side CNF clause set the bake side captured.
    ///
    /// v0.x scope (this rev): the section's `clauses` field is
    /// projected back into `Vec<crate::cnf::Clause>` and stashed
    /// on `Self::aot_prelude_clauses`.  Every per-query
    /// `check_sat_with_deadline` prepends the stash to the
    /// freshly-flattened CNF before running CDCL, so the
    /// prelude's clause set does not need to be re-derived from
    /// the assertion DAG on every `(check-sat)`.  This is the
    /// single largest payoff the §3.5.J smoke matrix expected
    /// from `restore_cdcl_state_into`'s landing — the §1.1 bake
    /// captures clauses + trail + watches + VSIDS + saved-phase
    /// in the artefact, the load side picks up the clause vec
    /// here.
    ///
    /// Trail / watches / VSIDS / saved-phase are *not* restored
    /// at this rev — the engine's CDCL inner loop allocates its
    /// own `CdclState::new()` per call.  Promoting the
    /// remaining four CDCL state fields needs a CDCL-loop
    /// signature change (a `_with_seed` variant of
    /// `cdcl_solve_with_model_deadline`) and lands in the
    /// follow-up.  The clause-set cache lifted by the v0.x
    /// scope here already shortcuts the bulk of the work the
    /// verus_smoke prelude pays per-`(check-sat)`.
    ///
    /// `pool_terms` is the index → `Term` map
    /// `adsmt_aot::reader::reconstruct` produced; we use it to
    /// translate the section's `atom_pool_idx: u32` references
    /// back into engine-side `Lit::atom: Term` shapes.
    pub fn restore_cdcl_state_into(
        &mut self,
        section: &adsmt_aot::CdclSection,
        pool_terms: &[adsmt_core::Term],
    ) {
        let mut clauses: Vec<crate::cnf::Clause> = Vec::with_capacity(section.clauses.len());
        for c in &section.clauses {
            let mut lits: Vec<crate::cnf::Lit> = Vec::with_capacity(c.lits.len());
            // rc.28 (S.1-AOT): an empty `c.lits` is a *genuine*
            // empty clause — the flattened `(assert false)` /
            // `(assert (not true))` contradiction baked into the
            // prelude — and MUST be kept so the seeded CDCL solve
            // sees the conflict and returns `unsat`.  Only the
            // defensive out-of-range case below drops the clause,
            // tracked by `ok` so we never confuse "decode failure,
            // drop" with "genuinely empty, keep".  Before rc.28 the
            // blanket `if !lits.is_empty()` silently swallowed the
            // empty clause, which is exactly the AOT-load
            // `sat`-for-unsat soundness gap verus-fork reported.
            let mut ok = true;
            for (atom_idx, polarity) in &c.lits {
                let Some(atom) = pool_terms.get(*atom_idx as usize).cloned() else {
                    // Defence-in-depth: out-of-range atom
                    // index in the v1 section.  Drop the
                    // entire clause rather than emit a bogus
                    // Lit; v1 readers already reject this
                    // shape on decode but the cross-check is
                    // cheap.
                    ok = false;
                    break;
                };
                lits.push(crate::cnf::Lit {
                    atom,
                    polarity: *polarity,
                });
            }
            if ok {
                clauses.push(lits);
            }
        }
        self.aot_prelude_clauses = clauses;
        self.aot_prelude_had_opaque = section.had_opaque;
        // rc.34.4 — pick up the precomputed prelude clause-fold the
        // baker stored in the bank's trailing field.  A bank that
        // predates the field (`None`) is folded once here from the
        // reconstructed clauses, so the per-`(check-sat)` consult is
        // `O(query)` either way; storing it merely turns this
        // one-time `O(prelude)` fold into an `O(1)` bank read.
        self.aot_prelude_clause_fold = Some(
            section
                .prelude_clause_fold
                .unwrap_or_else(|| clause_set_fold(self.aot_prelude_clauses.iter())),
        );
    }

    /// rc.20 read-only borrow of the prelude clause-set cache
    /// — used by `check_sat_with_deadline` to prepend the
    /// cached clauses to the freshly-flattened per-query CNF
    /// before running CDCL.  Empty until
    /// [`Self::restore_cdcl_state_into`] runs.
    pub fn aot_prelude_clauses(&self) -> &[crate::cnf::Clause] {
        &self.aot_prelude_clauses
    }

    /// rc.21 / verus-fork rc.20 retry §3.5.J gate — build the
    /// `CdclState` seed
    /// [`crate::cdcl::cdcl_solve_with_model_deadline_with_seed`]
    /// consumes.  Translates the stashed `.luart-cdcl` v1 CDCL
    /// section's `trail` / `activity` / `saved_phase` records
    /// (which carry `atom_pool_idx: u32` references) into the
    /// engine-side `atom_key: String` shapes the CDCL inner
    /// loop expects.
    ///
    /// Returns `None` when no v1 artefact has been loaded —
    /// the seed-aware CDCL entry point falls through to the
    /// fresh-state path in that case.
    ///
    /// The `watches` / `clause_watches` fields are *not*
    /// populated here — the v1 section's watch-graph indices
    /// are stale against the per-query clause vector, so the
    /// CDCL inner loop rebuilds them via `build_watches`
    /// after consuming the seed.
    fn prepare_cdcl_seed(&self) -> Option<crate::cdcl::CdclState> {
        let section = self.aot_cdcl_state.as_ref()?;
        if self.aot_pool_terms.is_empty() {
            return None;
        }
        let mut state = crate::cdcl::CdclState::default();
        let pool = &self.aot_pool_terms;
        // Trail — every entry the v1 section captured is at
        // decision level 0 (BCP fixpoint, no decisions yet),
        // so we tag each with `decision_level = 0` regardless
        // of what the on-disk `reason_clause_idx` field
        // implied.  The `Reason::Decision` synthetic shape is
        // safe at root level — conflict analysis short-circuits
        // before walking past it.
        for entry in &section.trail {
            let term = pool.get(entry.atom_pool_idx as usize)?.clone();
            state.assign.insert(term.clone(), entry.polarity);
            state.trail.push(crate::cdcl::TrailEntry {
                atom: term,
                polarity: entry.polarity,
                decision_level: 0,
                reason: crate::cdcl::Reason::Decision,
            });
        }
        for entry in &section.vsids {
            let term = pool.get(entry.atom_pool_idx as usize)?.clone();
            state.activity.insert(term, entry.activity);
        }
        for entry in &section.saved_phase {
            let term = pool.get(entry.atom_pool_idx as usize)?.clone();
            state.saved_phase.insert(term, entry.polarity);
        }
        Some(state)
    }

    /// §3.5.B real-bake helper — flatten every assertion the
    /// solver currently holds into CNF, then run initial BCP to
    /// fixpoint without making any decisions.  Returns the
    /// resulting `(clauses, state)` pair so callers (e.g.
    /// `lu-smt --aot-bake --aot-include-cdcl`) can serialise it
    /// into a `.luart-cdcl` v1 [`adsmt_aot::CdclSection`].
    ///
    /// Stays Term-DAG-agnostic — the `state.trail[*].atom_key`
    /// `String` rendering of `Lit::atom: Term` is what callers
    /// map to the `.luart` v0 pool index they own; the engine
    /// does not know about the pool layout.
    pub fn dump_cdcl_state(
        &self,
    ) -> (Vec<crate::cnf::Clause>, crate::cdcl::CdclState, bool) {
        let mut all_clauses: Vec<crate::cnf::Clause> = Vec::new();
        // rc.28 (S.1-AOT) — track whether any assertion is
        // un-encodable, so the baked section can carry the
        // `had_opaque` flag the load-side `check_ground` needs to
        // downgrade a `Sat` to `Unknown` (mirroring the baseline
        // soundness fix).  An opaque assertion's clauses are
        // dropped here (the `Some` arm only appends what flattens),
        // exactly as the baseline drops them — but the flag
        // records the drop so the verdict stays honest at load.
        let mut had_opaque = false;
        for term in self.all_assertions() {
            match crate::cnf::flatten_to_clauses(&term) {
                Some(mut cs) => all_clauses.append(&mut cs),
                None => had_opaque = true,
            }
        }
        let state = crate::cdcl::initial_bcp(&all_clauses);
        (all_clauses, state, had_opaque)
    }

    /// §3.5.B / `--aot-include-cdcl` consumer — read-only
    /// borrow of the cached CDCL snapshot (if any) that was
    /// installed via [`Self::with_aot_cdcl`].  Returns `None`
    /// for solvers loaded from a v0 `.luart` artefact (or
    /// constructed without ever loading one).
    pub fn aot_cdcl_state(&self) -> Option<&adsmt_aot::CdclSection> {
        self.aot_cdcl_state.as_ref()
    }

    /// §3.5.D recorder activation — install an empty
    /// [`adsmt_jit::CdclTracer`] so subsequent
    /// `(check-sat)` calls append CDCL state transitions to
    /// it.  Idempotent: calling twice resets the recorder.
    pub fn start_jit_recording(&mut self) {
        self.jit_tracer = Some(adsmt_jit::CdclTracer::new());
    }

    /// §3.5.D recorder drain — pull the active tracer (if any)
    /// out of the solver.  Returns `None` if no recording was
    /// started via [`Self::start_jit_recording`].
    pub fn take_jit_recording(&mut self) -> Option<adsmt_jit::CdclTracer> {
        self.jit_tracer.take()
    }

    /// §3.5.F load activation — install a `.lutrace` (decoded by
    /// the `--jit-trace-load` CLI surface) so subsequent
    /// `(check-sat)` calls consult [`Self::replay_aot_cdcl_trace`]
    /// before the full per-query search.  The replay only
    /// short-circuits when the trace carries a guard set / signature
    /// that certifies the live query (see `check_sat_inner`'s
    /// consult); otherwise the solve proceeds unchanged.
    pub fn set_loaded_jit_trace(&mut self, trace: adsmt_jit::CdclTrace) {
        self.loaded_jit_trace = Some(trace);
        // rc.34.5 — now that a trace IS loaded, precompute the prelude's
        // replay atom map once (the consult chains the per-query delta
        // over it; see `replay_aot_cdcl_trace`/`query_atom_map`).  Gating
        // the build here — rather than in `with_aot_cdcl` — keeps the
        // AOT-only `--aot-load` path (no trace) from paying a
        // prelude-scale build it never reads.  Built from the FIXED
        // prelude sources only, so it stays the prelude base even if a
        // trace is ever installed mid-session.
        self.aot_prelude_method = Some(self.build_prelude_method());
    }

    /// §Phase3 — compile the prelude into a
    /// [`portable_algebraic_aotjit::Method`]: the precomputed handle→`Term`
    /// resolver ([`Self::build_prelude_atom_map`]) plus the prelude
    /// clause-fold that is its region key (the same fold
    /// [`Self::jit_trace_digest`] composes the query delta against). Built
    /// once when a trace is installed; the consult clones nothing per
    /// `(check-sat)`.
    fn build_prelude_method(&self) -> portable_algebraic_aotjit::Method<Term> {
        let (atom_map, collision) = self.build_prelude_atom_map();
        let prelude_fold = if self.aot_prelude_clauses.is_empty() {
            portable_algebraic_aotjit::EMPTY_FOLD
        } else {
            self.aot_prelude_clause_fold
                .unwrap_or_else(|| clause_set_fold(self.aot_prelude_clauses.iter()))
        };
        portable_algebraic_aotjit::Method::new(prelude_fold, atom_map, collision)
    }

    /// §3.2 registry activation — install an empty
    /// [`adsmt_jit::JitRegistry`] so subsequent
    /// `Self::register_jit_trace` calls emit + cache
    /// compiled kernels.  Idempotent: calling twice resets
    /// the registry.
    pub fn start_jit_caching(&mut self) {
        self.jit_registry = Some(adsmt_jit::JitRegistry::new());
    }

    /// §3.2 — register a recorded trace with the JIT
    /// registry.  No-op + `Ok(None)` when the registry is
    /// not active; otherwise emits a kernel + caches the
    /// trace + returns the assigned kernel id.
    pub fn register_jit_trace(
        &mut self,
        trace: adsmt_jit::Trace,
    ) -> Result<Option<u32>, adsmt_jit::KernelError> {
        match self.jit_registry.as_mut() {
            Some(registry) => Ok(Some(registry.register_trace(trace)?)),
            None => Ok(None),
        }
    }

    /// §3.2 — read-only borrow of the JIT registry (if any).
    /// Used by `replay_aot_cdcl_trace`'s post-guard hook +
    /// integration tests.
    pub fn jit_registry(&self) -> Option<&adsmt_jit::JitRegistry> {
        self.jit_registry.as_ref()
    }

    /// §3.5.F/E replay dispatcher.  Evaluates every guard in
    /// `trace.guards` against the **live** GF(2) basis + the live
    /// skeleton ([`ReplayOutcome::GuardMiss`] on the first failure —
    /// the "full discard on miss" semantics of the §3.5 counter-ack
    /// §5.4; partial-replay via mid-trace checkpoints is a follow-up),
    /// then **replays the recorded event stream** through
    /// [`crate::cdcl::replay_events`] to reconstruct the prior solve's
    /// trail.
    ///
    /// On a replayed level-0 (root) conflict it returns
    /// [`ReplayOutcome::Replayed`] `{ Unsat }` iff the recorded §3.5.E
    /// signature matches the live formula's canonical encoding EXACTLY
    /// (`classes` and `basis` equal) — or the
    /// `level0_falsifies_prelude_clause` backstop holds for an
    /// empty-signature trace.  Otherwise [`ReplayOutcome::GuardsPassed`]
    /// (consistent replay / unconfirmed conflict) or
    /// [`ReplayOutcome::GuardMiss`] (guard failure / out-of-pool atom),
    /// and the caller (the lu-smt `(check-sat)` consult, §3.5.G CLI)
    /// falls through to full CDCL.  Replayed `Sat` is deliberately NOT
    /// trusted by the consult (it carries no model).
    pub fn replay_aot_cdcl_trace(
        &self,
        trace: &adsmt_jit::CdclTrace,
        classes: &[(String, u32)],
    ) -> ReplayOutcome {
        // §3.5.F live-skeleton computation — depth-3
        // SkeletonShape hash of the per-query top-level
        // formula.  The v0 dispatcher hard-coded
        // `SkeletonShape(0)`; promoting the computation here
        // makes `JitGuard::SkeletonShape` checks consult the
        // actual query rather than the constant.
        let live_skeleton = self.compute_live_skeleton();
        // Guards (if any) evaluate against the LIVE GF(2) basis — but
        // computing that basis means the polynomial encoding, which
        // rc.34.3's digest exact-match exists to AVOID. §3.5.E/J traces
        // carry no guards, so skip the encode entirely in the common
        // case; only pay it when a guard is actually present.
        if !trace.guards.is_empty() {
            let live = self.canonical_gf2_signature();
            for guard in &trace.guards {
                let pass = adsmt_jit::check_guard(
                    guard,
                    &live.basis,
                    classes,
                    live_skeleton,
                );
                if pass == adsmt_jit::guard::GuardResult::Fail {
                    return ReplayOutcome::GuardMiss;
                }
            }
        }
        // §3.2 compiled-kernel invocation (v0.x post-guard
        // hook).  When the JIT registry is active + the
        // trace was previously registered via
        // `register_jit_trace`, lookup the compiled kernel
        // and invoke it before the event replay.  v0.x
        // kernels are `emit_noop_kernel`-produced (zero
        // payload — a single `xor rax, rax; ret`), so the
        // invocation is observable only as a function-call
        // overhead.  Specialised kernels lifted from
        // `trace.events` land alongside the v1 follow-up.
        if let Some(registry) = self.jit_registry.as_ref()
            && let Some(kernel) = registry.lookup_kernel(
                live_skeleton,
                &trace.signature.basis,
                classes,
            )
        {
            // SAFETY: the noop kernel emitted by
            // `emit_noop_kernel` matches the `unsafe extern
            // "C" fn() -> i64` shape; v0.x guarantees no
            // other emitter is in flight.
            let _ = unsafe { kernel.invoke() };
        }

        // §3.5.F real event replay — re-fire the recorded
        // `Decide`/`Propagate`/`Backjump`/`Restart`/`Conflict` stream
        // onto a fresh CDCL state (`cdcl::replay_events`), reconstructing
        // the prior solve's trail instead of re-running the search. This
        // replaces the v0.x heuristic scan, whose
        // `Conflict`-without-`Restart` ⇒ Unsat rule mis-read a
        // mid-search conflict that a later backjump resolved; threading
        // `decision_level` through the events makes a *level-0* terminal
        // conflict the only thing that means Unsat.
        if trace.events.is_empty() {
            return ReplayOutcome::Replayed {
                verdict: SatResult::Sat { model: crate::result::Model::new() },
            };
        }
        // Resolve the recorded event atoms (content hashes) through the
        // live formula's atom map (bank ∪ per-query), NOT the bank-only
        // `aot_pool_terms` slice indexed by position — the recorder
        // writes `atom_key_hash_u32(term)`, not a pool index, and a real
        // trace's per-query atoms aren't in the bank pool (the §3.5.J
        // short-circuit-never-fires fix).
        // rc.34.5 — resolve recorded event atoms through a CHAINED map:
        // the small per-query atom map (`query_atom_map`) over the
        // precomputed prelude base, built once at `--aot-load`.  A
        // slim/digest trace references no query atom, so its replay never
        // touches the prelude — the consult is O(query delta).  Without a
        // precomputed base (no bank / test-built solver) fall back to the
        // full whole-formula `live_atom_map`.
        //
        // §Phase3 — the prelude base is a
        // `portable_algebraic_aotjit::Method`, and the consult drives the
        // trace through `replay_hybrid` against it: a leading
        // `MethodInvoke{region_key}` (none in any trace today) would gate
        // method reuse on the prelude digest, and `replay_hybrid` chains
        // our per-query `qmap` over `method.resolve` exactly as the prior
        // hand-rolled `qmap.get(i).or_else(|| base.get(i))` did — so this
        // is byte-identical for every current trace while making the
        // hybrid path LIVE.
        let (replayed, atom_map_collision) = match &self.aot_prelude_method {
            Some(method) => {
                let (qmap, q_collision) = self.query_atom_map(method.atom_map());
                let replayed = portable_algebraic_aotjit::replay_hybrid(
                    crate::cdcl::CdclState::new(),
                    method,
                    &trace.events,
                    |i| qmap.get(&i).cloned(),
                );
                (replayed, !method.is_collision_free() || q_collision)
            }
            None => {
                let (atom_map, collision) = self.live_atom_map();
                let replayed =
                    crate::cdcl::replay_events(&trace.events, |i| atom_map.get(&i).cloned());
                (replayed, collision)
            }
        };
        if replayed.diverged {
            // A recorded atom didn't resolve in the live formula — the
            // trace references an atom this query doesn't carry, so it
            // can't be trusted.
            return ReplayOutcome::GuardsPassed;
        }
        if replayed.root_conflict {
            // The recorded formula is unsat — a level-0 conflict needs
            // no decisions. Two independent, sufficient conditions let
            // the consult carry that Unsat to the live query:
            //
            // (1) Exact-signature match. The live formula must be
            //     structurally identical to the recorded one; then the
            //     recorded verdict applies verbatim (the same
            //     cache-of-a-prior-sound-solve trust `--aot-load`
            //     already uses for baked prelude clauses). rc.34.3:
            //     compare the canonical clause-set **digest** (32 bytes,
            //     no GF(2) encoding) — `jit_trace_digest()` on the live
            //     formula vs `trace.signature_digest`. Legacy v1 traces
            //     carry no digest, so fall back to the §3.5.E GF(2)
            //     `(classes, basis)` equality (we use an EXACT match,
            //     not "recorded ⊆ live" via reduction — multivariate
            //     reduction against a non-Gröbner basis is not a
            //     reliable ideal-membership test, e.g.
            //     `reduce(x, [1+x, x])` → `1`).
            //
            // (2) Backstop, ONLY for traces with NO exact-match
            //     certificate (no digest AND no GF(2) basis — the
            //     degenerate/legacy empty-signature case): an *original*
            //     prelude clause is fully falsified by the level-0
            //     (decision-free) trail. Mutually exclusive with (1) so
            //     a certificate-carrying trace that does NOT match falls
            //     through rather than trusting its (possibly
            //     query-driven) recorded level-0 trail; also disabled
            //     under a live atom-map hash collision. (The exact-match
            //     path is term-independent, so it stays sound regardless.)
            let has_exact_cert =
                trace.signature_digest.is_some() || !trace.signature.basis.is_empty();
            let exact_match = match trace.signature_digest {
                Some(recorded) => recorded == self.jit_trace_digest(),
                None if !trace.signature.basis.is_empty() => {
                    let live = self.canonical_gf2_signature();
                    trace.signature.classes == live.classes
                        && trace.signature.basis == live.basis
                }
                None => false,
            };
            let backstop = !has_exact_cert
                && !atom_map_collision
                && self.level0_falsifies_prelude_clause(&replayed.state);
            if exact_match || backstop {
                return ReplayOutcome::Replayed {
                    verdict: SatResult::Unsat {
                        certificate: None,
                        core: crate::result::UnsatCore::new(),
                    },
                };
            }
        }
        // Consistent prelude replay (or a conflict not confirmable
        // against an original clause): the reconstructed trail seeds the
        // per-query CDCL the caller runs — fall through.
        ReplayOutcome::GuardsPassed
    }

    /// §3.5.F soundness backstop — true iff some **original** prelude
    /// clause is fully falsified by the level-0 (decision-free) prefix
    /// of `state`'s trail. Confirms a replayed root conflict against the
    /// original clause set, so a trace-driven `Unsat` never rests on a
    /// recorded learnt clause's derivation (an empty clause — a baked
    /// `(assert false)` — falsifies vacuously, the genuine-empty-clause
    /// contradiction).
    fn level0_falsifies_prelude_clause(&self, state: &crate::cdcl::CdclState) -> bool {
        let level0: std::collections::HashMap<&Term, bool> = state
            .trail
            .iter()
            .filter(|e| e.decision_level == 0)
            .map(|e| (&e.atom, e.polarity))
            .collect();
        self.aot_prelude_clauses.iter().any(|clause| {
            clause.iter().all(|lit| {
                level0
                    .get(&lit.atom)
                    .map(|&v| v != lit.polarity)
                    .unwrap_or(false)
            })
        })
    }

    /// §3.5.E — the canonical GF(2) algebraic signature of the live
    /// formula: the per-query assertions (flattened to CNF) ∪ the AOT
    /// prelude clauses, encoded as one polynomial per clause via the
    /// shared `cnf_to_generators` kernel.
    ///
    /// The encoding is **fully canonical**, so the *same* formula
    /// produces a byte-for-byte identical `(basis, classes)` regardless
    /// of input order — and, crucially, regardless of whether the
    /// prelude arrived inline (in the recording process) or via
    /// `--aot-load` (in the replay process):
    ///
    /// - variables: atom names are sorted and assigned 1-based indices
    ///   (the `(name → index)` map is returned in `classes`);
    /// - clauses: literals are sorted within each clause, clauses are
    ///   sorted and de-duplicated, so the generator `Vec` has a
    ///   canonical order.
    ///
    /// The replay then trusts a recorded verdict only on an **exact**
    /// match (`classes` and `basis` both equal), i.e. the live formula
    /// is structurally the recorded one — sound for either verdict.
    /// No Gröbner / Buchberger run: this is the cheap CNF→polynomial
    /// pass only (multivariate reduction against a non-Gröbner basis is
    /// *not* a reliable ideal-membership test, so an exact-match check
    /// is both cheaper and correct), affordable on every `(check-sat)`.
    ///
    /// Computed without the `FiniteField` plugin, so it is available
    /// whether or not `--finite-field` is active.
    fn canonical_gf2_signature(&self) -> adsmt_jit::GF2Snapshot {
        use adsmt_theory_finite_field::monomial::MonomialOrder;
        let (names, dimacs) = self.canonical_clause_set();
        let n_vars = names.len();
        let basis = adsmt_theory_finite_field::sat_encoder::cnf_to_generators(
            &dimacs,
            n_vars,
            MonomialOrder::Grevlex,
        );
        let classes: Vec<(String, u32)> = names
            .into_iter()
            .enumerate()
            .map(|(i, n)| (n, i as u32 + 1))
            .collect();
        adsmt_jit::GF2Snapshot { basis, classes }
    }

    /// §3.5.E/J — the live formula's **canonical clause set**: the
    /// sorted atom-name var map + signed-literal DIMACS clauses, with
    /// literals sorted within each clause and the clause list sorted +
    /// de-duplicated. Order-independent of how the formula was assembled
    /// (inline assertions vs an `--aot-load` prelude), so the same
    /// formula produces the same canonical form across the record and
    /// replay processes. Shared by `canonical_gf2_signature` (which then
    /// encodes it to GF(2) polynomials) and `canonical_formula_digest`
    /// (which hashes it, skipping the polynomial encoding).
    fn canonical_clause_set(&self) -> (Vec<String>, Vec<Vec<i32>>) {
        let mut clauses: Vec<crate::cnf::Clause> = Vec::new();
        for term in self.all_assertions() {
            if let Some(mut cs) = crate::cnf::flatten_to_clauses(&term) {
                clauses.append(&mut cs);
            }
        }
        clauses.extend(self.aot_prelude_clauses.iter().cloned());
        let mut names: Vec<String> = clauses
            .iter()
            .flat_map(|c| c.iter().map(|lit| lit.atom.to_string()))
            .collect();
        names.sort();
        names.dedup();
        let index: std::collections::HashMap<&str, i32> = names
            .iter()
            .enumerate()
            .map(|(i, n)| (n.as_str(), i as i32 + 1))
            .collect();
        let mut dimacs: Vec<Vec<i32>> = clauses
            .iter()
            .map(|c| {
                let mut lits: Vec<i32> = c
                    .iter()
                    .map(|lit| {
                        let key = lit.atom.to_string();
                        let id = index[key.as_str()];
                        if lit.polarity { id } else { -id }
                    })
                    .collect();
                lits.sort();
                lits.dedup();
                lits
            })
            .collect();
        dimacs.sort();
        dimacs.dedup();
        (names, dimacs)
    }

    /// §3.5.J — a 32-byte KangarooTwelve-256 digest of the live
    /// formula's clause **multiset**: the **exact-match certificate**
    /// the `--jit-trace-load` consult compares. Computed WITHOUT the
    /// GF(2) polynomial encoding (the irreducible per-`(check-sat)`
    /// cost `canonical_gf2_signature` paid). Two formulas with the
    /// same clause multiset hash equal; collision-resistant (AdHash
    /// over K12-256, see [`clause_set_fold`]), so distinct formulas
    /// hash distinct with overwhelming probability.
    ///
    /// rc.34.4 — **incremental**: the digest is
    /// `fold_to_digest(combine(prelude_fold, query_delta_fold))`. The
    /// prelude's fold is precomputed (once, at bake or load — see
    /// `aot_prelude_clause_fold`), so each `(check-sat)` only folds the
    /// per-query (non-prelude) assertion clauses. That is what makes
    /// the consult `O(#query clauses)` rather than re-canonicalising
    /// the whole prelude∪query formula every query — the residual cost
    /// verus-fork measured at rc.34.3 (~0.38 s = the live
    /// whole-formula canonicalisation).
    ///
    /// Sound and order-independent regardless of how the prelude
    /// arrived: when the CDCL-section clause cache is populated, the
    /// prelude is folded once via `aot_prelude_clauses` and its
    /// assertion `Term`s are skipped in the per-query pass (so it is
    /// counted exactly once); otherwise the prelude (if any) is folded
    /// inline with the query. The fold is a multiset homomorphism, so
    /// the incremental result is byte-identical to a from-scratch fold
    /// of the whole clause multiset.
    pub fn jit_trace_digest(&self) -> [u8; 32] {
        // §Phase3 single-source-of-truth digest: the prelude half and
        // the per-query delta half are combined + collapsed in exactly
        // ONE place — the portable `compose_digest` (the same expression
        // `Method::region_key` flows through). Keeping the prelude/query
        // split to a single fold expression is the soundness discipline
        // that prevents a stale prelude half from ever silently matching
        // a query it should not. `compose_digest(P, Q)` is byte-identical
        // to the prior `fold_to_digest(combine_fold(P, Q))` since
        // `combine_fold` is an exact multiset homomorphism.
        let prelude_fold = if self.aot_prelude_clauses.is_empty() {
            portable_algebraic_aotjit::EMPTY_FOLD
        } else {
            self.aot_prelude_clause_fold
                .unwrap_or_else(|| clause_set_fold(self.aot_prelude_clauses.iter()))
        };
        portable_algebraic_aotjit::compose_digest(prelude_fold, self.query_delta_fold())
    }

    /// §Phase3 — the per-query delta half of the §3.5.J digest: the
    /// AdHash fold over every assertion whose clauses are NOT already
    /// accounted for by the cached prelude fold. When the prelude cache
    /// is populated, prelude assertion `Term`s are skipped (their
    /// clauses live in `aot_prelude_clauses`); when it is not, every
    /// assertion — including any inline prelude — folds here. Combined
    /// with the prelude half through the single [`Self::jit_trace_digest`]
    /// `compose_digest` call.
    fn query_delta_fold(&self) -> ClauseFold {
        let prelude_from_cache = !self.aot_prelude_clauses.is_empty();
        let mut delta = portable_algebraic_aotjit::EMPTY_FOLD;
        for term in self.all_assertions() {
            if prelude_from_cache && self.aot_prelude_term_set.contains(&term) {
                continue;
            }
            if let Some(cs) = crate::cnf::flatten_to_clauses(&term) {
                delta = combine_fold(delta, clause_set_fold(cs.iter()));
            }
        }
        delta
    }

    /// §3.5.E — the algebraic signature to stamp on a `--jit-trace-emit`
    /// artefact. The recorded `signature` is the certificate the replay
    /// checks for an exact match against the live formula before
    /// trusting the recorded verdict; the guard list stays empty because
    /// the whole-signature equality check at replay subsumes a
    /// per-generator `PolyInvariant` guard recipe (and is robust to a
    /// partial / forged guard list). Returns `(signature, guards)` to
    /// match [`adsmt_jit::CdclTracer::finalize`]'s shape.
    pub fn jit_trace_signature(&self) -> (adsmt_jit::GF2Snapshot, Vec<adsmt_jit::JitGuard>) {
        (self.canonical_gf2_signature(), Vec::new())
    }

    /// §3.5.J slim-trace (verdict-only) — build the minimal `.lutrace`
    /// the replay consult's **exact-match** route actually reads, for a
    /// session that decided **Unsat**: the canonical §3.5.E signature +
    /// a synthetic terminal `[Restart, Conflict @ level 0]`. The
    /// `Restart` resets the replay's `decision_level` to 0 so the
    /// `Conflict` is a root conflict (`replayed.root_conflict = true`),
    /// after which the exact signature match certifies Unsat — the
    /// identical verdict a full trace yields, minus the entire recorded
    /// `Decide`/`Propagate`/`Backjump` stream (which the exact-match
    /// route never inspects). Caller emits this only on a clean Unsat.
    ///
    /// Sound by construction: a slim trace carries the §3.5.J
    /// `signature_digest` (an exact-match certificate), so the consult
    /// takes the exact-match route and never reaches the
    /// `level0_falsifies_prelude_clause` backstop — the only path that
    /// reads the level-0 trail the dropped events would have built.
    ///
    /// rc.34.3: the trace carries the 32-byte clause-set **digest**, not
    /// the megabyte GF(2) `basis` (which verus-fork measured as 99.4% of
    /// a prelude-scale trace and which the exact-match route never read).
    pub fn build_slim_jit_trace(&self) -> adsmt_jit::CdclTrace {
        let mut trace = adsmt_jit::CdclTrace::new(adsmt_jit::GF2Snapshot::empty())
            .with_signature_digest(self.jit_trace_digest());
        trace.events.push(adsmt_jit::CdclTraceEvent::Restart);
        trace
            .events
            .push(adsmt_jit::CdclTraceEvent::Conflict { learnt: Vec::new(), lbd: 0 });
        trace
    }

    /// rc.34.5 — the **prelude-only** §3.5.F replay atom map: the FIXED
    /// part of [`Self::live_atom_map`] (the AOT bank `aot_pool_terms` +
    /// the prelude clause atoms + the prelude *assertion* atoms — those
    /// in `aot_prelude_term_set`), with NO per-query assertions. Built
    /// once when a trace is installed (`set_loaded_jit_trace`) and cached
    /// in `aot_prelude_method`; the per-`(check-sat)` consult chains a
    /// small `query_atom_map` over it. Restricting to the prelude via
    /// `aot_prelude_term_set` (rather than relying on `all_assertions()`
    /// happening to be prelude-only) keeps it correct even if a trace is
    /// installed after some per-query assertions exist.
    fn build_prelude_atom_map(&self) -> (std::collections::HashMap<u32, Term>, bool) {
        use std::collections::hash_map::Entry;
        let mut map: std::collections::HashMap<u32, Term> =
            std::collections::HashMap::new();
        let mut collision = false;
        let mut insert = |t: &Term| {
            let k = atom_key_hash_u32(&t.to_string());
            match map.entry(k) {
                Entry::Vacant(e) => {
                    e.insert(t.clone());
                }
                Entry::Occupied(e) => {
                    if !(*e.get() == *t) {
                        collision = true;
                    }
                }
            }
        };
        for t in &self.aot_pool_terms {
            insert(t);
        }
        for clause in &self.aot_prelude_clauses {
            for lit in clause {
                insert(&lit.atom);
            }
        }
        for term in self.all_assertions() {
            if self.aot_prelude_term_set.contains(&term) {
                if let Some(cs) = crate::cnf::flatten_to_clauses(&term) {
                    for clause in &cs {
                        for lit in clause {
                            insert(&lit.atom);
                        }
                    }
                }
            }
        }
        (map, collision)
    }

    /// §3.5.F — the live-formula atom map the replay resolves recorded
    /// event atoms through. Keyed by `atom_key_hash_u32(term.to_string())`
    /// — identical to how `CdclTracerSink` recorded them — over EVERY
    /// atom the live formula carries: the AOT bank (`aot_pool_terms` +
    /// the prelude clauses' literals) AND the per-query assertions
    /// (flattened to CNF). The bank-only `aot_pool_terms` slice the
    /// pre-fix replay indexed into omitted the per-query atoms, so a
    /// real trace's per-query propagations never resolved.
    ///
    /// rc.34.5: this full whole-formula build is now the **fallback**
    /// (no precomputed prelude base — no bank loaded, or a test-built
    /// solver). The `--aot-load` consult takes the chained
    /// `query_atom_map` over `aot_prelude_method` instead.
    ///
    /// Returns `(map, collision)`. `collision` is `true` if two
    /// structurally-distinct live atoms hash to the same `u32` (a
    /// lossy-key birthday collision). The exact-signature-match verdict
    /// path is term-independent and stays sound under a collision; the
    /// term-dependent `level0_falsifies_prelude_clause` backstop is
    /// disabled when `collision` holds (a wrong-term trail entry could
    /// otherwise falsify a prelude clause spuriously).
    fn live_atom_map(&self) -> (std::collections::HashMap<u32, Term>, bool) {
        use std::collections::hash_map::Entry;
        let mut map: std::collections::HashMap<u32, Term> =
            std::collections::HashMap::new();
        let mut collision = false;
        let mut insert = |t: &Term| {
            let k = atom_key_hash_u32(&t.to_string());
            match map.entry(k) {
                Entry::Vacant(e) => {
                    e.insert(t.clone());
                }
                Entry::Occupied(e) => {
                    // Same hash, different term ⇒ a genuine collision;
                    // same term ⇒ a harmless repeat.
                    if !(*e.get() == *t) {
                        collision = true;
                    }
                }
            }
        };
        for t in &self.aot_pool_terms {
            insert(t);
        }
        for clause in &self.aot_prelude_clauses {
            for lit in clause {
                insert(&lit.atom);
            }
        }
        for term in self.all_assertions() {
            if let Some(cs) = crate::cnf::flatten_to_clauses(&term) {
                for clause in &cs {
                    for lit in clause {
                        insert(&lit.atom);
                    }
                }
            }
        }
        (map, collision)
    }

    /// rc.34.5 — the **per-query** half of the §3.5.F replay atom map:
    /// only the atoms the per-query (non-prelude) assertions carry,
    /// keyed identically to [`Self::live_atom_map`]. The §3.5.J consult
    /// chains this over the precomputed prelude base
    /// (`aot_prelude_method`), so it never re-flattens or re-hashes the
    /// prelude — the work is `O(#query atoms)`, not `O(whole formula)`.
    ///
    /// Prelude assertion `Term`s (those in `aot_prelude_term_set`) are
    /// skipped: their atoms already live in `base`, and re-flattening
    /// them is exactly the prelude cost this avoids. An atom whose hash
    /// is already in `base` is left there (not duplicated into the query
    /// map); a hash that lands on a `base` entry with a structurally
    /// **different** term is a cross-collision and flips the flag (the
    /// union of this with the base's internal-collision flag matches what
    /// the old whole-formula `live_atom_map` would have reported).
    fn query_atom_map(
        &self,
        base: &std::collections::HashMap<u32, Term>,
    ) -> (std::collections::HashMap<u32, Term>, bool) {
        use std::collections::hash_map::Entry;
        let mut map: std::collections::HashMap<u32, Term> =
            std::collections::HashMap::new();
        let mut collision = false;
        let mut insert = |t: &Term| {
            let k = atom_key_hash_u32(&t.to_string());
            // Already resolvable through the prelude base: don't
            // duplicate it into the query map, but a same-hash/
            // different-term landing is a genuine cross-collision.
            if let Some(bt) = base.get(&k) {
                if !(*bt == *t) {
                    collision = true;
                }
                return;
            }
            match map.entry(k) {
                Entry::Vacant(e) => {
                    e.insert(t.clone());
                }
                Entry::Occupied(e) => {
                    if !(*e.get() == *t) {
                        collision = true;
                    }
                }
            }
        };
        for term in self.all_assertions() {
            // Prelude assertions are covered by `base`; skipping them is
            // what keeps this `O(query)` (their flatten/hash is the
            // prelude cost rc.34.5 removes from the consult).
            if self.aot_prelude_term_set.contains(&term) {
                continue;
            }
            if let Some(cs) = crate::cnf::flatten_to_clauses(&term) {
                for clause in &cs {
                    for lit in clause {
                        insert(&lit.atom);
                    }
                }
            }
        }
        (map, collision)
    }

    /// Internal helper — depth-3 skeleton hash of the
    /// per-query top-level formula.  v0.x reads the first
    /// asserted term (the most-recently-pushed top-level fact
    /// the engine has not yet popped) as the representative;
    /// an empty assertion ledger surfaces `SkeletonShape(0)`.
    fn compute_live_skeleton(&self) -> adsmt_jit::SkeletonShape {
        if let Some(first) = self.all_assertions().first() {
            adsmt_jit::SkeletonShape::of(first)
        } else {
            adsmt_jit::SkeletonShape(0)
        }
    }

    /// `true` iff the GF(2) Gröbner theory plugin has been
    /// registered via [`Self::with_finite_field`].  Internal
    /// helper for the engine hooks below; downstream code that
    /// cares about the plugin's configuration should instead poke
    /// at it directly through [`Self::finite_field_mut`].
    fn has_finite_field(&self) -> bool {
        self.theories
            .theories()
            .iter()
            .any(|t| t.name() == "FiniteField")
    }

    /// Mutable handle to the registered
    /// [`adsmt_theory_finite_field::FiniteFieldTheory`], if any.
    /// Used by the budget-exhaustion + clause-install hooks
    /// inside `check_sat_with_deadline` and exposed publicly so
    /// callers can re-tune the configuration mid-session.
    pub fn finite_field_mut(
        &mut self,
    ) -> Option<&mut adsmt_theory_finite_field::FiniteFieldTheory> {
        for t in self.theories.theories_mut() {
            if t.name() != "FiniteField" {
                continue;
            }
            if let Some(any) = t.as_any_mut()
                && let Some(ff) = any
                    .downcast_mut::<adsmt_theory_finite_field::FiniteFieldTheory>(
                )
            {
                return Some(ff);
            }
        }
        None
    }

    /// Translate the engine's current CNF clause set into the
    /// DIMACS shape the standalone GF(2) decider consumes and
    /// install it on the registered FiniteField plugin.  Called by
    /// `check_sat_with_deadline` at the top of every `check_sat`
    /// so the plugin's `force_check` / periodic pass always sees
    /// the live clause set.  Assertions that `flatten_to_clauses`
    /// returns `None` for (non-Bool top-level terms — equalities,
    /// theory-shaped literals, etc.) are conservatively skipped;
    /// the GF(2) decider only reasons about the propositional
    /// fragment, so missing those rows is sound (it can only
    /// under-approximate UNSAT, never claim spurious UNSAT).
    fn install_finite_field_clauses(&mut self) {
        if !self.has_finite_field() {
            return;
        }
        let mut all_clauses: Vec<crate::cnf::Clause> = Vec::new();
        for term in self.all_assertions() {
            if let Some(mut cs) = crate::cnf::flatten_to_clauses(&term) {
                all_clauses.append(&mut cs);
            }
        }
        use std::collections::HashMap;
        let mut var_map: HashMap<String, u32> = HashMap::new();
        let mut next_var: u32 = 1;
        let dimacs: Vec<Vec<i32>> = all_clauses
            .iter()
            .map(|c| {
                c.iter()
                    .map(|lit| {
                        let key = lit.atom.to_string();
                        let id = *var_map.entry(key).or_insert_with(|| {
                            let v = next_var;
                            next_var += 1;
                            v
                        });
                        if lit.polarity {
                            id as i32
                        } else {
                            -(id as i32)
                        }
                    })
                    .collect()
            })
            .collect();
        let n_vars = next_var - 1;
        if let Some(ff) = self.finite_field_mut() {
            ff.install_dimacs_clauses(dimacs, n_vars);
        }
    }

    /// Last-resort GF(2) Gröbner check.  Returns `Some(witness)`
    /// when `try_at_budget_exhaustion` is on and the F4 pass
    /// finds `1 ∈ basis`.  Otherwise `None`.
    fn try_finite_field_at_budget_exhaustion(
        &mut self,
    ) -> Option<adsmt_cert::witness::TheoryWitness> {
        let ff = self.finite_field_mut()?;
        if !ff.config().try_at_budget_exhaustion {
            return None;
        }
        ff.force_check()
    }

    /// Declare a datatype to the solver's `Datatypes` theory.
    /// Returns `true` if the declaration was accepted, `false` if no
    /// `Datatypes` theory was registered.
    pub fn declare_datatype(
        &mut self,
        decl: adsmt_theory::datatypes::DatatypeDecl,
    ) -> bool {
        // rc.30 — cache selectors / testers / constructor names for
        // the engine-side normalization pass (assert_with_polarity_at).
        for (ci, ctor) in decl.constructors.iter().enumerate() {
            self.datatype_ctors.insert(ctor.clone());
            self.datatype_testers
                .insert(format!("is-{ctor}"), ctor.clone());
            if let Some(sels) = decl.selectors.get(ci) {
                for (si, sel) in sels.iter().enumerate() {
                    self.datatype_selectors
                        .insert(sel.clone(), (ctor.clone(), si));
                }
            }
        }
        // A pure enumeration sort: record its whole domain. Checked here
        // rather than trusting `is_finite` alone — a parametric decl or one
        // whose arities disagree with its constructor list is NOT treated as
        // finite (that would make the quantifier loop claim a complete
        // enumeration it did not do).
        if decl.is_finite
            && decl.params.is_empty()
            && !decl.constructors.is_empty()
            && decl.arities.len() == decl.constructors.len()
            && decl.arities.iter().all(|&a| a == 0)
        {
            let ty = adsmt_core::Type::const_(&decl.sort_name, adsmt_core::Kind::Type);
            let elems = decl
                .constructors
                .iter()
                .map(|c| Term::const_(c, ty.clone()))
                .collect();
            self.finite_domains.insert(ty, elems);
        }
        for t in self.theories.theories_mut() {
            if t.name() != "Datatypes" { continue; }
            if let Some(any) = t.as_any_mut()
                && let Some(dt) = any.downcast_mut::<adsmt_theory::datatypes::Datatypes>() {
                    dt.declare(decl);
                    return true;
                }
        }
        false
    }

    pub fn register_abducible(&mut self, a: adsmt_abduce::Abducible) {
        self.abducibles.insert(a);
    }

    /// Assert `t` as a positive literal.
    pub fn assert(&mut self, t: Term) {
        self.assert_with_polarity(t, true);
    }

    /// Assert `t` as a negative literal (equivalent to asserting `¬t`).
    pub fn assert_negated(&mut self, t: Term) {
        self.assert_with_polarity(t, false);
    }

    /// Assert `t` with explicit polarity. Routes through
    /// [`Self::assert_with_polarity_at`] so the NNF + Skolemization
    /// pre-pass fires for quantified asserts regardless of whether
    /// the caller supplied a source location.
    pub fn assert_with_polarity(&mut self, t: Term, polarity: bool) {
        self.assert_with_polarity_at(t, polarity, None);
    }

    /// Assert `t` as a positive literal with a source position
    /// (line/column) attached. The position rides through to the
    /// `Assume` cert step's `source_loc` field in the unsat
    /// certificate. Callers without a position should use [`assert`].
    pub fn assert_at(&mut self, t: Term, loc: adsmt_cert::SourceLoc) {
        self.assert_with_polarity_at(t, true, Some(loc));
    }

    /// Like [`Self::assert_negated`] but with a source position.
    pub fn assert_negated_at(&mut self, t: Term, loc: adsmt_cert::SourceLoc) {
        self.assert_with_polarity_at(t, false, Some(loc));
    }

    /// Assert `¬goal` AND record that this assertion is the negated
    /// goal, so an `unsat` certificate can mark which of its
    /// jointly-unsatisfiable `Assume`s is the obligation.
    ///
    /// Without the mark a consumer sees an undifferentiated hypothesis
    /// list and can only reconstruct `⊢ False` — which is what let
    /// `adsmt-emit-isabelle` render every assumption as a global axiom
    /// and emit an INCONSISTENT theory (verus-fork P0, 2026-09-01).
    ///
    /// LIMITATION, stated rather than papered over: the mark is
    /// attached by matching the recorded goal against the literal the
    /// theory layer conflicts on. A QUANTIFIED goal goes through
    /// NNF + Skolemization on the way in, so the literal no longer
    /// equals `goal` and no mark is set. The certificate is then
    /// exactly as it was before this existed — `goal_step: None`, and a
    /// consumer must degrade to "cannot reproduce goal-directed", never
    /// to guessing. Ground goals, which is what the lu-kb driver and
    /// the Verus obligation path produce, do get marked.
    pub fn assert_goal_negation(&mut self, goal: Term) {
        // Remember the goal in the SAME shape the assert will store it in.
        // `assert_with_polarity` canonicalises (selectors, then linear
        // arithmetic), so remembering the raw term here would leave
        // `goal_step` looking for an assumption that no longer exists under
        // that spelling — the mark would silently go missing.
        self.goal_negation = Some(Self::normalize_arith(&self.normalize_selectors(&goal)));
        self.assert_with_polarity(goal, false);
    }

    /// Assert `t` (positively) and record it as a **lowering convention**: a
    /// fact the caller's lowering added to stay faithful to its source
    /// language (the lu-kb `Nat`/`WNat` refinement bounds), not one the
    /// program stated. Solving is unaffected; an `unsat` certificate lists
    /// the `Assume` steps of these literals — and of their quantifier
    /// instances — in [`adsmt_cert::Certificate::conventions`].
    pub fn assert_convention(&mut self, t: Term) {
        let (ft, fp) = self.stored_form(t, true);
        let scope = self.scopes.last_mut().expect("base scope");
        scope.conventions.push((ft.clone(), fp));
        scope.assert_at(ft, fp, None);
    }

    /// Is the stored literal `(t, p)` a lowering convention (asserted by
    /// [`Self::assert_convention`] in a live scope, or derived from one in
    /// the current check)?
    fn is_convention_literal(&self, t: &Term, p: bool) -> bool {
        (p && self.convention_instances.contains(t))
            || self.scopes.iter().any(|sc| sc.conventions.iter().any(|(ct, cp)| *cp == p && ct == t))
    }

    /// [`Self::assert_goal_negation`] with a source position.
    pub fn assert_goal_negation_at(&mut self, goal: Term, loc: adsmt_cert::SourceLoc) {
        // Same canonicalisation as `assert_goal_negation` — see there.
        self.goal_negation = Some(Self::normalize_arith(&self.normalize_selectors(&goal)));
        self.assert_with_polarity_at(goal, false, Some(loc));
    }

    /// Full-control variant: pick polarity and optionally attach a loc.
    ///
    /// Quantified asserts are first oriented (the polarity is folded
    /// into the term via `not`) and then passed through
    /// [`adsmt_quant::normalize_for_engine`] for NNF + Skolemization,
    /// so the rest of the pipeline (`partition_quantifiers`,
    /// E-matching, theory layer) only ever sees positive
    /// `forall`s and ground formulas. Pure-propositional asserts
    /// short-circuit the rewrite and keep their original Term shape
    /// — useful for the cert and for tests that pattern-match the
    /// asserted form.
    /// rc.30 (Y4) — definitional selector reduction:
    /// rewrite every `sel(C(a₁..aₙ))` sub-term to `aᵢ` (where `sel`
    /// is the `i`-th selector of constructor `C`).  This is the
    /// selector axiom applied as an unconditional rewrite — sound
    /// (the field value equals the selector applied to the
    /// constructor) and it makes selector reasoning complete without
    /// depending on which sort the enclosing literal routes to.
    fn normalize_selectors(&self, t: &Term) -> Term {
        if self.datatype_selectors.is_empty() && self.datatype_testers.is_empty() {
            return t.clone();
        }
        match t.kind() {
            TermInner::App(f, x) => {
                let nf = self.normalize_selectors(f);
                let nx = self.normalize_selectors(x);
                let head_name = match nf.kind() {
                    TermInner::Const(c) => Some(c.name.clone()),
                    TermInner::Var(v) => Some(v.name.clone()),
                    _ => None,
                };
                if let Some(name) = head_name {
                    // `sel(C(args))` → `args[idx]`.
                    if let Some((ctor, idx)) = self.datatype_selectors.get(&name)
                        && let Some((cname, args)) = decompose_app(&nx)
                        && &cname == ctor
                        && *idx < args.len()
                    {
                        return args[*idx].clone();
                    }
                    // `is-C(D(args))` → `true`/`false` when `D` is a
                    // known constructor (otherwise stays uninterpreted).
                    if let Some(ctor) = self.datatype_testers.get(&name)
                        && let Some((cname, _)) = decompose_app(&nx)
                        && self.datatype_ctors.contains(&cname)
                    {
                        return if &cname == ctor {
                            Term::true_const()
                        } else {
                            Term::false_const()
                        };
                    }
                }
                Term::app(nf, nx).unwrap_or_else(|_| t.clone())
            }
            // Ground assertions are quantifier-free post-skolemization;
            // datatype apps under a binder are left to the (routed)
            // theory-level reduction.
            _ => t.clone(),
        }
    }

    /// The assert-path canonicalisation (selectors, then linear arithmetic),
    /// applied to a quantifier instance before it joins the assertion set.
    /// Substitution can rebuild exactly the shapes the assert path removed:
    /// `∀x. P(x + 1)` at the universe term `n + -1` is `P((n + -1) + 1)`,
    /// which UF would not equate with `P(n)`.
    fn normalize_instance(&self, t: &Term) -> Term {
        Self::normalize_arith(&self.normalize_selectors(t))
    }

    /// Rewrite every linear-arithmetic sub-term to its canonical
    /// `Σ cᵢ·xᵢ + c` form.
    ///
    /// Why this is needed at all: a *disequality* `¬(a = b)` is a disjunction
    /// of strict bounds that a single bound store cannot represent, so
    /// `LinArith::assert` leaves it `Ignored` and UF takes it. UF compares
    /// terms STRUCTURALLY, and `n + 0` is not structurally `n` — so nothing in
    /// the engine knew `n + 0 = n`, and its negation looked satisfiable.
    /// Measured before this: a bare `goal: n + 0 = n` with no hypotheses came
    /// back **`sat`**, and so did `n - n = 0`, `0 + n = n`, `n * 1 = n`.
    /// `n = n` and `n + 1 = n + 1` were fine — both sides already syntactically
    /// equal, which is exactly the tell.
    ///
    /// Canonicalising fixes it at the source rather than by adding reasoning:
    /// once `n + 0` and `n` intern to the SAME hash-consed term, UF sees one
    /// term and the disequality is an immediate conflict.
    ///
    /// Applied to every sub-term, so a canonical shape nested inside an
    /// uninterpreted application (`f (n + 0)`) is normalised too — that is
    /// what makes congruence see `f (n + 0)` and `f n` as one term.
    ///
    /// Integer sums are canonicalised with every non-arithmetic sub-term as an
    /// opaque atom ([`adsmt_theory::arith::canonical_linear_int_atoms`]), so
    /// `f(a) + 0`, `sk(y) + 0` and a quantifier instance `g(f(c) + 0)` collapse
    /// too, not just sums of variables. The walk descends under binders: a
    /// bound variable is just another atom, nothing moves across its binder,
    /// and the rebuild is structural, so shadowing is preserved.
    fn normalize_arith(t: &Term) -> Term {
        // Whole term first: if it linearises, that IS the answer — its atoms
        // were normalised on the way in, and there is nothing else below.
        if let Some(c) = adsmt_theory::arith::canonical_linear_int_atoms(
            t,
            &mut |a: &Term| Self::normalize_arith_children(a),
        ) {
            return c;
        }
        if let Some(c) = adsmt_theory::arith::canonical_linear(t) {
            return c;
        }
        Self::normalize_arith_children(t)
    }

    /// [`Self::normalize_arith`] applied to the immediate sub-terms of `t`.
    ///
    /// An equation whose two sides canonicalise to the SAME term is folded to
    /// `true` (reflexivity). Canonicalisation produces exactly these —
    /// `g(x + 0) = g(x)` becomes `g(x) = g(x)` — and leaving the atom in place
    /// hands it to a theory that may not interpret it (an integer equation
    /// between two applications is not LIA's, and its drop path then abstains)
    /// when it is simply true.
    fn normalize_arith_children(t: &Term) -> Term {
        match t.kind() {
            TermInner::App(f, x) => {
                let nf = Self::normalize_arith(f);
                let nx = Self::normalize_arith(x);
                if let TermInner::App(eq, lhs) = nf.kind()
                    && let TermInner::Const(c) = eq.kind()
                    && c.name == "="
                    && *lhs == nx
                {
                    return Term::true_const();
                }
                if nf == *f && nx == *x {
                    return t.clone();
                }
                match Term::app(nf, nx) {
                    Ok(a) => a,
                    // Rebuilding cannot change typing, but never trade a
                    // well-formed term for a panic.
                    Err(_) => t.clone(),
                }
            }
            TermInner::Lam(v, body) => {
                let nb = Self::normalize_arith(body);
                if nb == *body {
                    return t.clone();
                }
                Term::lam((**v).clone(), nb)
            }
            _ => t.clone(),
        }
    }

    pub fn assert_with_polarity_at(
        &mut self,
        t: Term,
        polarity: bool,
        loc: Option<adsmt_cert::SourceLoc>,
    ) {
        let (final_term, final_polarity) = self.stored_form(t, polarity);
        self.scopes
            .last_mut()
            .expect("base scope")
            .assert_at(final_term, final_polarity, loc);
    }

    /// The `(term, polarity)` literal an assertion of `t` at `polarity` is
    /// stored as: selectors and linear arithmetic canonicalised, and a
    /// quantified assertion oriented, NNF'd and Skolemized.
    fn stored_form(&self, t: Term, polarity: bool) -> (Term, bool) {
        let t = self.normalize_selectors(&t);
        let t = Self::normalize_arith(&t);
        if adsmt_quant::skolemize::contains_quantifier(&t) {
            let oriented = if polarity {
                t
            } else {
                Term::mk_not(t).expect("Bool")
            };
            // Again AFTER NNF + Skolemization: skolemizing `¬∀x. g(x+0) = g(x)`
            // introduces `g(sk + 0) ≠ g(sk)`-shaped terms the first pass could
            // not see (a Skolem function of outer binders is an atom).
            (
                Self::normalize_arith(&adsmt_quant::normalize_for_engine(&oriented)),
                true,
            )
        } else {
            (t, polarity)
        }
    }

    pub fn push(&mut self) {
        self.scopes.push(Scope::new());
        self.theories.push();
    }

    pub fn pop(&mut self, levels: u32) {
        for _ in 0..levels {
            if self.scopes.len() > 1 {
                self.scopes.pop();
            }
        }
        self.theories.pop(levels);
    }

    pub fn reset(&mut self) {
        self.scopes.clear();
        self.scopes.push(Scope::new());
        self.theories.reset();
        self.abduction_state = AbductionState::new();
        self.cert_builder = CertBuilder::new();
        self.goal_negation = None;
        self.convention_instances.clear();
    }

    /// Collected (atom, polarity) literals across every active scope,
    /// plus promoted abductive hypotheses (which live at Level 0,
    /// asserted positively).
    pub fn all_literals(&self) -> Vec<(Term, bool)> {
        let mut out: Vec<(Term, bool)> = Vec::new();
        for h in self.abduction_state.accepted() {
            out.push((h.hypothesis.clone(), true));
        }
        for sc in &self.scopes {
            out.extend(sc.literals.iter().cloned());
        }
        out
    }

    /// Attach the known [`SourceLoc`] (from the solver state) to each
    /// `(term, polarity)` in `lits`, returning a parallel
    /// `(term, polarity, loc)` Vec. Locations are looked up by
    /// `(Term, bool)` equality; literals not found in the state map
    /// to `None`, which covers quantifier instantiations and other
    /// solver-internal derivations.
    fn attach_locs(
        &self,
        lits: &[(Term, bool)],
    ) -> Vec<(Term, bool, Option<adsmt_cert::SourceLoc>)> {
        let table = self.all_literals_with_locs();
        lits.iter()
            .map(|(t, p)| {
                let loc = table.iter().find_map(|(tt, pp, l)| {
                    if pp == p && tt == t {
                        *l
                    } else {
                        None
                    }
                });
                (t.clone(), *p, loc)
            })
            .collect()
    }

    /// Like [`Self::all_literals`] but also carries each literal's
    /// optional [`SourceLoc`](adsmt_cert::SourceLoc). Abductively-accepted hypotheses have
    /// `None` (no parser source position). Used by the unsat-cert
    /// path so each `Assume` step's `:loc` is set when known.
    pub fn all_literals_with_locs(&self) -> Vec<(Term, bool, Option<adsmt_cert::SourceLoc>)> {
        let mut out: Vec<(Term, bool, Option<adsmt_cert::SourceLoc>)> = Vec::new();
        for h in self.abduction_state.accepted() {
            out.push((h.hypothesis.clone(), true, None));
        }
        for sc in &self.scopes {
            for (i, (t, p)) in sc.literals.iter().enumerate() {
                let loc = sc.source_locs.get(i).copied().flatten();
                out.push((t.clone(), *p, loc));
            }
        }
        out
    }

    /// Convenience: positive-only assertions (for compatibility with
    /// pre-polarity v0.1 callers).
    pub fn all_assertions(&self) -> Vec<Term> {
        self.all_literals()
            .into_iter()
            .filter_map(|(t, p)| if p { Some(t) } else { None })
            .collect()
    }

    pub fn check_sat(&mut self) -> SatResult {
        self.check_sat_with_deadline(None)
    }

    /// `check_sat` with an optional wall-clock deadline.  Callers
    /// translate `(set-option :rlimit N)` / `(set-option :timeout N)`
    /// from SMT-LIB into an absolute `Instant` here; the engine
    /// short-circuits the Tier-1/2/3 instantiation loop the moment
    /// `Instant::now() >= deadline` and returns Unknown with
    /// `:reason-unknown "rlimit exceeded"` — the same outcome a Z3
    /// `:rlimit` exhaustion produces.  `None` reverts to the
    /// previous unbounded behaviour.
    pub fn check_sat_with_deadline(
        &mut self,
        deadline: Option<std::time::Instant>,
    ) -> SatResult {
        // §3.4 hook: install the live CNF clause set into the
        // GF(2) Gröbner theory plugin (if registered via
        // `with_finite_field`) so its periodic-interval pass and
        // budget-exhaustion `force_check` both see the up-to-date
        // formula.  No-op when the plugin isn't registered.
        self.install_finite_field_clauses();

        let original_result = self.check_sat_inner(deadline);

        // §1.3 / §3.5.D engine recorder hook (rc.17+).  The
        // tracer is now wired through `cdcl::*_recording`'s
        // inner-loop sink (see `check_sat_inner`'s
        // model-carrying CDCL path), so every state
        // transition the engine walks through is captured
        // per-Propagate / per-Conflict / per-Backjump /
        // per-Decide / per-Restart.
        //
        // rc.21 / verus-fork rc.20 retry (b''') — session
        // boundary fallback.  Some exit paths surface
        // SatResult::Unknown without the inner-loop sink ever
        // firing (deadline-cancel inside `flatten_to_clauses`,
        // theory check on a quantifier-heavy prelude that
        // never reaches CDCL, etc.).  The verus-fork retry
        // measured this on the verus_smoke prelude — Unknown
        // verdicts dropped a 56-byte header-only `.lutrace`.
        // The fallback below records a single Restart event
        // (and on the verdict side, a Conflict or Decide
        // shape) when the tracer is active and otherwise
        // empty, so the load-back path's session-shape
        // diagnostics always have *something* to inspect.
        if let Some(tracer) = self.jit_tracer.as_mut() {
            if tracer.is_empty() {
                tracer.record(adsmt_jit::CdclTraceEvent::Restart);
                match &original_result {
                    SatResult::Unsat { .. } => {
                        tracer.record(adsmt_jit::CdclTraceEvent::Conflict {
                            learnt: Vec::new(),
                            lbd: 0,
                        });
                    }
                    SatResult::Sat { model } => {
                        for (atom, polarity) in &model.bool_assignments {
                            let atom_u32 = atom_key_hash_u32(atom);
                            tracer.record(adsmt_jit::CdclTraceEvent::Decide {
                                atom: atom_u32,
                                polarity: *polarity,
                            });
                        }
                    }
                    _ => {}
                }
            } else if matches!(original_result, SatResult::Unsat { .. }) {
                // §3.5.J fix — the inner recorder fired, but the CDCL
                // returns Unsat directly on a ROOT conflict (level-0 or
                // empty-learnt) WITHOUT recording it: `on_conflict` only
                // fires for a 1-UIP-analysable conflict, never for the
                // root contradiction. So the recorded stream carries
                // propagations but no terminal `Conflict`, leaving the
                // replay's `root_conflict` false → the consult can never
                // conclude Unsat (verus §3.5.J: the short-circuit never
                // fired). Append a `Restart` (resets the replay's
                // `decision_level` to 0) + a level-0 `Conflict` so the
                // replay recognises the unconditional contradiction the
                // `Unsat` verdict established. Sound: the verdict IS
                // Unsat, and the replay only acts on it under an exact
                // §3.5.E signature match (identical live formula).
                tracer.record(adsmt_jit::CdclTraceEvent::Restart);
                tracer.record(adsmt_jit::CdclTraceEvent::Conflict {
                    learnt: Vec::new(),
                    lbd: 0,
                });
            }
        }

        // §3.4 budget-exhaustion hook: if CDCL+Tier-1/2/3 ran out
        // of time and the registered FiniteField plugin has
        // `try_at_budget_exhaustion = true`, give the GF(2) basis
        // one final shot.  An `1 ∈ basis` certificate replaces
        // the Unknown verdict with a real Unsat carrying the
        // FiniteField `TheoryWitness`.
        if let SatResult::Unknown { .. } = &original_result
            && self.try_finite_field_at_budget_exhaustion().is_some()
        {
            let core =
                crate::result::UnsatCore::from_assertions(&self.all_assertions());
            return SatResult::Unsat { certificate: None, core };
        }
        original_result
    }

    /// The original `check_sat` body extracted so the §3.4 hooks
    /// can wrap it without complicating the body's already busy
    /// closure-capture environment.
    fn check_sat_inner(
        &mut self,
        deadline: Option<std::time::Instant>,
    ) -> SatResult {
        const QUANTIFIER_ROUNDS: usize = 3;

        // §3.5.F/E replay consult — when a `.lutrace` was loaded
        // (`--jit-trace-load`) on top of an AOT prelude
        // (`--aot-load`), try replaying the recorded solve before
        // committing to a full per-query search.  This is the
        // payoff site for the whole §3.5 sub-cycle: a signature-
        // certified trace lets `(check-sat)` skip the prelude search.
        //
        // SOUNDNESS GATE — two layers:
        //
        // (a) Certificate present. A trace must carry an algebraic
        //     signature (`signature.basis`, §3.5.E) or a guard set
        //     before its verdict is even considered. The v0/v1 emit
        //     shape (`GF2Snapshot::empty()` + no guards) carries no
        //     certificate, so it falls straight through to the full
        //     solve. `replay_aot_cdcl_trace` then requires the recorded
        //     signature to match the live formula EXACTLY before
        //     trusting a replayed verdict — robust to trace provenance.
        //
        // (b) Unsat only. Even with an exact match (which would justify
        //     either verdict — the live formula IS the recorded one),
        //     we short-circuit only a replayed `Unsat`: it carries no
        //     model, whereas a replayed `Sat` would hand back an empty
        //     `Model`, so we let Sat fall through to the full solve
        //     (which materialises the real model). For the verus
        //     obligation case (the proof goal is unsat) this is exactly
        //     the verdict that matters.
        if !self.aot_pool_terms.is_empty()
            && let Some(trace) = self.loaded_jit_trace.take()
        {
            let has_certificate = trace.signature_digest.is_some()
                || !trace.signature.basis.is_empty()
                || !trace.guards.is_empty();
            // `&[]` live equivalence classes: §3.5.E/J carries its
            // certificate in the `signature_digest` (rc.34.3) or the
            // GF(2) `signature` (legacy), not in `EquivClass` guards, so
            // the per-query UF class view is not needed here (an
            // `EquivClass` guard, if any, fails closed ⇒ GuardMiss ⇒
            // full solve).
            let outcome = if has_certificate {
                self.replay_aot_cdcl_trace(&trace, &[])
            } else {
                ReplayOutcome::GuardsPassed
            };
            // Keep the trace installed for the next `(check-sat)` in
            // this session (the prelude is fixed; only the per-query
            // delta changes).
            self.loaded_jit_trace = Some(trace);
            if let ReplayOutcome::Replayed { verdict: verdict @ SatResult::Unsat { .. } } =
                outcome
            {
                return verdict;
            }
        }

        // Closure capturing the deadline for compact early-exit
        // sites inside the instantiation loop.
        let expired = |d: Option<std::time::Instant>| -> bool {
            d.is_some_and(|dl| std::time::Instant::now() >= dl)
        };

        // v0.3 quantifier loop: at each round, partition asserted
        // formulas into quantifiers and ground, then run the ground
        // solver. If Sat, run a Miller-pattern E-matching pass and
        // add fresh instantiations as ground assertions; loop again
        // until either fixpoint or the round budget is exhausted.
        // rc.24 (e'''.2) — `instantiations` is an
        // `IndexSet<Term>`, not a `Vec<Term>`.  The three
        // dedup sites below were each
        // `if !instantiations.iter().any(|t| t.alpha_eq(&inst))`
        // — an O(N) scan per candidate instantiation, quadratic
        // across the quantifier loop on a verus_smoke-sized
        // prelude.  `IndexSet::insert` dedups in O(1) on the
        // rc.10 hash-cons handles while preserving insertion
        // order (the `for inst in &instantiations` rebuild of
        // `combined` + the `instantiations.len()` fixpoint check
        // both stay deterministic).
        let mut instantiations: IndexSet<Term> = IndexSet::new();
        // Convention provenance is per check (see `convention_instances`).
        self.convention_instances.clear();
        // Set when a finite-sort quantifier could not be instantiated at some
        // domain element; a later `sat` must then downgrade to `Unknown`.
        let mut finite_enumeration_incomplete = false;
        // A re-check that only adds finite-sort exhaustiveness lemmas (see
        // `add_exhaustiveness_lemmas`) does not consume a quantifier round:
        // it adds no instance and no new non-constructor term, so it happens
        // at most once between two counted rounds.
        let mut round = 0usize;
        let mut lemma_recheck = false;
        // The reason of the last round's ground abstain, if it abstained (see
        // the instantiation-after-`Unknown` note in the loop).
        let mut last_ground_unknown: Option<String> = None;
        loop {
            if lemma_recheck {
                lemma_recheck = false;
            } else {
                if round == QUANTIFIER_ROUNDS {
                    break;
                }
                round += 1;
            }
            if expired(deadline) {
                return SatResult::Unknown {
                    reason: "rlimit exceeded".to_string(),
                };
            }
            let mut combined = self.all_literals();
            for inst in &instantiations {
                combined.push((inst.clone(), true));
            }
            let outcome = self.check_ground_with_deadline(&combined, deadline);
            // A ground `Unknown` that is not a deadline still INSTANTIATES the
            // lowering's CONVENTION quantifiers (`assert_convention`: the
            // `Nat`/`WNat` range axioms), through the usual tiers. Restricted to those
            // because the general form — every quantifier, every tier — turned
            // 25 ms abstains on the verus-fork lu-kb corpus into 1-60 s
            // searches; with no convention quantifier the abstain returns at
            // once, as it always did.
            // The ground layer abstains when it cannot vouch for a model
            // (an arithmetic atom over an application, kept as a
            // Nelson-Oppen interface variable whose arrangement with EUF is
            // unchecked), but the instances are consequences of the
            // quantifiers either way, and one of them may close an `unsat`
            // the ground set alone could not: `∀d. sel(d) ≥ 1` against the
            // negated goal `¬(sel(sk) ≥ 1)` was `unknown` because the loop
            // stopped at the first ground abstain and never instantiated.
            // Such a round can end in `unsat` or `unknown`, never `sat`: the
            // reason is carried and returned wherever `sat` would have been.
            let ground_unknown = match &outcome {
                SatResult::Unknown { reason }
                    if reason != "rlimit exceeded" && !expired(deadline) =>
                {
                    Some(reason.clone())
                }
                _ => None,
            };
            last_ground_unknown = ground_unknown.clone();
            let outcome = match (outcome, ground_unknown) {
                (SatResult::Unknown { .. }, Some(_)) => {
                    SatResult::Sat { model: crate::result::Model::default() }
                }
                (o, _) => o,
            };
            let sat_or_unknown = |model: crate::result::Model| match &last_ground_unknown {
                Some(reason) => SatResult::Unknown { reason: reason.clone() },
                None => SatResult::Sat { model },
            };
            match outcome {
                SatResult::Sat { model: ground_model } => {
                    // Try quantifier instantiation; if no new
                    // instances, we're done at Sat.
                    // #N4 — hoist quantifiers out of `and`/`⟹` first, so the
                    // partition sees the ones the AIR prelude buries under a
                    // guard (`fuel_defaults ==> forall id. …`). Equivalence-
                    // preserving, so this only widens REACH.
                    let hoisted = crate::quant::hoist_quantifiers(
                        &combined,
                        crate::quant::HOIST_BUDGET,
                    );
                    let (quants, rest) = crate::quant::partition_quantifiers(&hoisted);
                    // A ground abstain continues only for the lowering's
                    // convention quantifiers (the range axioms): with none
                    // among `quants` it ends here exactly as it always did.
                    let any_conventions =
                        self.scopes.iter().any(|sc| !sc.conventions.is_empty());
                    if let Some(reason) = &last_ground_unknown
                        && !(any_conventions && quants.iter().any(|(v, b)| {
                            Term::mk_forall(v.clone(), b.clone())
                                .is_ok_and(|q| self.is_convention_literal(&q, true))
                        }))
                    {
                        return SatResult::Unknown { reason: reason.clone() };
                    }
                    if quants.is_empty() {
                        if self.add_exhaustiveness_lemmas(&combined, &mut instantiations) {
                            lemma_recheck = true;
                            continue;
                        }
                        return sat_or_unknown(ground_model);
                    }
                    let universe = crate::quant::collect_universe(&rest);
                    let prev = instantiations.len();
                    for (var, body) in &quants {
                        if expired(deadline) {
                            return SatResult::Unknown {
                                reason: "rlimit exceeded".to_string(),
                            };
                        }
                        // Certificate provenance only: the instances a
                        // lowering-convention quantifier produces this round
                        // are conventions too (`Certificate::conventions`).
                        let q_start = instantiations.len();
                        let conv_q = any_conventions
                            && Term::mk_forall(var.clone(), body.clone())
                                .is_ok_and(|q| self.is_convention_literal(&q, true));
                        // After a ground abstain only CONVENTION quantifiers
                        // are instantiated (see the note at the loop head).
                        if last_ground_unknown.is_some() && !conv_q {
                            continue;
                        }
                        let note_conv = |solver: &mut Self, insts: &IndexSet<Term>| {
                            if conv_q {
                                for t in insts.iter().skip(q_start) {
                                    solver.convention_instances.insert(t.clone());
                                }
                            }
                        };
                        // A quantifier over a finite (enumeration) sort is
                        // instantiated over its WHOLE domain, every round —
                        // no E-matching, no budget, no fresh-constant
                        // fallback. Together with the exhaustiveness lemma
                        // above this makes "no new instances" an actual model
                        // check for the quantifier: the ground model fixes
                        // every `D`-term to a constructor, and the body holds
                        // at every constructor. (Before this the universe
                        // held only ground SUBTERMS; with no `A`/`B` in the
                        // input, tier 3 instantiated `∀x∀y. x = y` at one
                        // fresh constant, the instance was trivially true,
                        // and the loop answered `sat` to a valid goal's
                        // negation.)
                        if self.finite_domains.contains_key(&var.ty) {
                            // An instance we could not build means the
                            // enumeration is NOT complete; a `sat` from this
                            // round would then be unjustified.
                            match self.finite_instances(var, body) {
                                Some(insts) => {
                                    for inst in insts {
                                        instantiations.insert(self.normalize_instance(&inst));
                                    }
                                }
                                None => finite_enumeration_incomplete = true,
                            }
                            // Tiers 1-2 as well: not needed for completeness,
                            // but an instance at a ground term (`p(c)` from
                            // `∀x. p(x)`) refutes propositionally where the
                            // enumeration needs a case split over the
                            // exhaustiveness lemma — and the native DPLL(T)
                            // loop is bounded. Tier 3 is subsumed by the
                            // enumeration (and measured: adding it back over
                            // the ground terms of the sort cost answers to
                            // the round budget).
                            for inst in crate::quant::instantiate_one(var, body, &universe) {
                                instantiations.insert(self.normalize_instance(&inst));
                            }
                            for inst in crate::quant_conflict::conflict_instantiate(var, body, &rest) {
                                instantiations.insert(self.normalize_instance(&inst));
                            }
                            note_conv(self, &instantiations);
                            continue;
                        }
                        let before_tier1 = instantiations.len();
                        // Tier 1: Miller-pattern E-matching.
                        for inst in crate::quant::instantiate_one(var, body, &universe) {
                            instantiations.insert(self.normalize_instance(&inst));
                        }
                        // Tier 1b: E-matching MODULO linear arithmetic, when
                        // the syntactic match found nothing new. The assert
                        // path canonicalises integer sums, which reorders
                        // them: `g(v + m)` no longer matches the ground
                        // `g((g(m) + m) + n)` syntactically, although
                        // `v := g(m) + n` is exactly the witness. Losing it
                        // is not just incompleteness — the loop's "no new
                        // instances ⇒ sat" is not a model check, so a lost
                        // witness can turn into a wrong `sat` (measured).
                        let after_tier1 = instantiations.len();
                        if after_tier1 == before_tier1 {
                            for inst in self.arith_match_instances(var, body, &universe) {
                                instantiations.insert(inst);
                            }
                        }
                        let arith_added = instantiations.len() - after_tier1;
                        // Tier 2: conflict-based — pick instantiations
                        // that directly contradict an existing negative
                        // ground assertion.
                        for inst in crate::quant_conflict::conflict_instantiate(var, body, &rest) {
                            instantiations.insert(self.normalize_instance(&inst));
                        }
                        // Tier 3: bounded enumeration. Fires only when
                        // Tier 1 and Tier 2 produced nothing new for
                        // this quantifier — keeps universe-wide blowup
                        // off the hot path. (Tier 1b's instances do not
                        // count: they are added on top, never instead.)
                        if instantiations.len() - arith_added == before_tier1 {
                            for inst in adsmt_quant::enumerate::enumerate(
                                var,
                                body,
                                &universe,
                                adsmt_quant::enumerate::DEFAULT_TIER3_BUDGET,
                            ) {
                                if expired(deadline) {
                                    return SatResult::Unknown {
                                        reason: "rlimit exceeded".to_string(),
                                    };
                                }
                                instantiations.insert(self.normalize_instance(&inst));
                            }
                        }
                        note_conv(self, &instantiations);
                    }
                    if instantiations.len() == prev {
                        if self.add_exhaustiveness_lemmas(&combined, &mut instantiations) {
                            lemma_recheck = true;
                            continue;
                        }
                        if finite_enumeration_incomplete {
                            return SatResult::Unknown {
                                reason: "finite-sort quantifier not fully enumerated".to_string(),
                            };
                        }
                        return sat_or_unknown(ground_model);
                    }
                    // else loop with the extended assertion set
                }
                other => return other,
            }
        }
        // A budget exhausted on rounds whose ground check abstained keeps the
        // abstain: the abductive escalation below is for a quantifier that
        // stood between a ground MODEL and `sat`, and there was none.
        if let Some(reason) = last_ground_unknown {
            return SatResult::Unknown { reason };
        }
        // Tier 4 (v0.19 D.1): budget exhausted → abductive escalation,
        // now run through `minimize` + `rank_candidates` before
        // returning. The minimisation step drops candidates that are
        // strictly subsumed by another remaining quantifier (so
        // duplicated `∀x. P x` assertions don't emit two `sorry`
        // suggestions) and the ranking step orders the survivors by
        // hypothesis-count then by depth so the UI can surface the
        // most actionable candidate first.
        let lits = self.all_literals();
        let (quants, _) = crate::quant::partition_quantifiers(&lits);
        if !quants.is_empty() {
            let mut candidates: Vec<adsmt_abduce::sld::Candidate> = Vec::new();
            for (var, body) in &quants {
                let formula = Term::mk_forall(var.clone(), body.clone())
                    .unwrap_or_else(|_| body.clone());
                candidates.push(adsmt_abduce::sld::Candidate {
                    hypotheses: vec![formula],
                    explanations: vec![Some(format!(
                        "quantifier `∀{}:{}. {}` needs a witness instantiation \
                         the engine could not synthesize (tier 4 escalation)",
                        var.name, var.ty, body
                    ))],
                    sources: vec!["quant-tier4".into()],
                });
            }
            let minimized = minimize(candidates, MinimizePolicy::Standard);
            let ranked = rank_candidates(minimized);
            return SatResult::Abductive { candidates: ranked };
        }
        SatResult::Unknown {
            reason: format!("quantifier instantiation budget ({QUANTIFIER_ROUNDS} rounds) exhausted"),
        }
    }

    /// Ground (quantifier-free) reasoning over the given literals.
    /// Internal helper kept for symmetry with the deadline-aware
    /// variant; currently every internal call site already has a
    /// deadline to thread (the unbounded path simply passes `None`
    /// to `check_ground_with_deadline` directly), so this thin
    /// wrapper sees no in-tree use yet.  Kept reachable for
    /// downstream tests and for future Tier-4 escalation paths
    /// that may want the unbounded shape; the dead-code lint is
    /// silenced accordingly.
    /// Every instance of `∀var. body` over the finite domain of `var`'s sort.
    ///
    /// A directly nested prefix `∀y:D'. …` over further finite sorts is
    /// expanded in the SAME call (the product of the domains, capped at
    /// [`FINITE_PRODUCT_CAP`]), so `∃x∃y∃z:D. …` does not need one quantifier
    /// round per binder — with `QUANTIFIER_ROUNDS = 3` a three-deep prefix
    /// would otherwise exhaust the budget. Past the cap only the outer levels
    /// that fit are expanded; the remaining inner quantifiers come back as
    /// (positive, top-level) `∀` instances and are enumerated next round.
    ///
    /// `None` if some substitution failed — the enumeration is then not
    /// complete and the caller must not conclude `sat`.
    fn finite_instances(&self, var: &adsmt_core::Var, body: &Term) -> Option<Vec<Term>> {
        // How many binders of the prefix fit under the cap. Types are not
        // affected by shadowing, so peeling the un-instantiated body is exact.
        let mut levels = 0usize;
        let mut product = 1usize;
        let (mut cur_ty, mut cur_body) = (var.ty.clone(), body.clone());
        loop {
            let Some(dom) = self.finite_domains.get(&cur_ty) else { break };
            let next = product.saturating_mul(dom.len());
            if levels > 0 && next > FINITE_PRODUCT_CAP {
                break;
            }
            product = next;
            levels += 1;
            match cur_body.dest_forall() {
                Some((v, b)) => {
                    cur_ty = v.ty;
                    cur_body = b;
                }
                None => break,
            }
        }
        let mut out = Vec::new();
        self.finite_expand(var, body, levels, &mut out)?;
        Some(out)
    }

    fn finite_expand(
        &self,
        var: &adsmt_core::Var,
        body: &Term,
        levels: usize,
        out: &mut Vec<Term>,
    ) -> Option<()> {
        let domain = self.finite_domains.get(&var.ty)?;
        let v_arc = std::sync::Arc::new(var.clone());
        for elem in domain {
            let mut sigma = indexmap::IndexMap::new();
            sigma.insert(v_arc.clone(), elem.clone());
            let inst = body.subst(&sigma).ok()?;
            if levels > 1
                && let Some((v2, b2)) = inst.dest_forall()
                && self.finite_domains.contains_key(&v2.ty)
            {
                self.finite_expand(&v2, &b2, levels - 1, out)?;
            } else {
                out.push(inst);
            }
        }
        Some(())
    }

    /// Tier 1b — instances of `∀var:Int. body` found by matching MODULO
    /// linear integer arithmetic.
    ///
    /// For every application `h(…, a, …)` in `body` whose head is an
    /// uninterpreted symbol and whose `i`-th argument `a` is an integer sum
    /// in which `var` occurs once, with coefficient `±1`, at top level
    /// (`a = c·var + rest`, `var ∉ rest`), and every ground universe term
    /// `h(…, b, …)` with the same head and arity: `var := c·(b − rest)`,
    /// which makes the two arguments equal. Computed as the canonical form of
    /// `c·(b − a) + var`, then occurs-checked. Any instantiation of a
    /// universal is a sound consequence, so this can only help find an
    /// existing `unsat`. Capped at [`adsmt_quant::enumerate::DEFAULT_TIER3_BUDGET`].
    fn arith_match_instances(
        &self,
        var: &adsmt_core::Var,
        body: &Term,
        universe: &adsmt_quant::ematch::TermUniverse,
    ) -> Vec<Term> {
        let int_ty = adsmt_core::Type::const_("Int", adsmt_core::Kind::Type);
        if var.ty != int_ty {
            return Vec::new();
        }
        let var_t = Term::Var(std::sync::Arc::new(var.clone()));
        // (head, arity, arg index, arg, coefficient of var)
        let mut sites: Vec<(Term, usize, usize, Term, i128)> = Vec::new();
        collect_arith_sites(body, var, &var_t, &int_ty, &mut sites);
        if sites.is_empty() {
            return Vec::new();
        }
        let op = |name: &str, a: Term, b: Term| -> Option<Term> {
            let ft = adsmt_core::Type::fun(
                int_ty.clone(),
                adsmt_core::Type::fun(int_ty.clone(), int_ty.clone()).ok()?,
            )
            .ok()?;
            Term::app(Term::app(Term::const_(name, ft), a).ok()?, b).ok()
        };
        let v_arc = std::sync::Arc::new(var.clone());
        let mut values: IndexSet<Term> = IndexSet::new();
        let mut out = Vec::new();
        for u in universe.iter() {
            let Some((uhead, uargs)) = decompose_uninterpreted_app(u) else { continue };
            for (head, arity, idx, arg, c) in &sites {
                if uhead != *head || uargs.len() != *arity {
                    continue;
                }
                let b = &uargs[*idx];
                if b.type_of() != int_ty {
                    continue;
                }
                // c·(b − a) + var  ==  c·(b − rest)  since  a = c·var + rest, c = ±1.
                let Some(diff) = op("-", b.clone(), arg.clone()) else { continue };
                let scaled = if *c == 1 {
                    diff
                } else {
                    let Some(t) = op("*", Term::const_("int:-1", int_ty.clone()), diff) else {
                        continue;
                    };
                    t
                };
                let Some(raw) = op("+", scaled, var_t.clone()) else { continue };
                let value = Self::normalize_arith(&raw);
                if occurs_free(&value, var) || !values.insert(value.clone()) {
                    continue;
                }
                let mut sigma = indexmap::IndexMap::new();
                sigma.insert(v_arc.clone(), value);
                if let Ok(inst) = body.subst(&sigma) {
                    out.push(self.normalize_instance(&inst));
                    if out.len() >= adsmt_quant::enumerate::DEFAULT_TIER3_BUDGET {
                        return out;
                    }
                }
            }
        }
        out
    }

    /// Before a `sat` is concluded: add the exhaustiveness lemma
    /// `t = C₁ ∨ … ∨ Cₙ` for every ground finite-sort term `t` the checked
    /// assertion set mentions (outside binders). Returns `true` if any lemma
    /// was NEW — the ground check must then run again before `sat` stands.
    ///
    /// Why: every element of an enumeration sort IS one of its constructors,
    /// but the Datatypes theory has no case split, so a ground model may put
    /// `c : D` outside `{A, B}` — and then even a complete enumeration of
    /// `∀x:D` over the constructors is not a model check. Valid in the theory
    /// of the sort, so it can never fabricate `unsat`. Added lazily (only when
    /// `sat` is about to be claimed) because eagerly it multiplies the case
    /// splits the bounded native DPLL(T) loop has to make on the way to an
    /// `unsat` that does not need it.
    fn add_exhaustiveness_lemmas(
        &self,
        combined: &[(Term, bool)],
        instantiations: &mut IndexSet<Term>,
    ) -> bool {
        if self.finite_domains.is_empty() {
            return false;
        }
        let mut ground_terms = adsmt_quant::ematch::TermUniverse::new();
        for (t, _) in combined {
            gather_ground_subterms(t, &mut ground_terms);
        }
        let mut added = false;
        for lemma in self.finite_exhaustiveness_lemmas(&ground_terms) {
            added |= instantiations.insert(lemma);
        }
        added
    }

    /// The exhaustiveness lemma `t = C₁ ∨ … ∨ Cₙ` for every term `t` of
    /// `universe` whose sort is a finite (enumeration) sort, except the
    /// constructors themselves. In `universe` order, so deterministic.
    fn finite_exhaustiveness_lemmas(&self, universe: &adsmt_quant::ematch::TermUniverse) -> Vec<Term> {
        let mut out = Vec::new();
        for t in universe.iter() {
            let Some(domain) = self.finite_domains.get(&t.type_of()) else { continue };
            if domain.contains(t) {
                continue;
            }
            let mut disj: Option<Term> = None;
            for c in domain {
                let Ok(eq) = Term::mk_eq(t.clone(), c.clone()) else { continue };
                disj = Some(match disj {
                    None => eq,
                    Some(acc) => match Term::mk_or(acc.clone(), eq) {
                        Ok(o) => o,
                        Err(_) => acc,
                    },
                });
            }
            if let Some(d) = disj {
                out.push(d);
            }
        }
        out
    }

    #[allow(dead_code)]
    fn check_ground(&mut self, lits: &[(Term, bool)]) -> SatResult {
        self.check_ground_with_deadline(lits, None)
    }

    /// Deadline-aware variant of [`Self::check_ground`].  Threads
    /// the wall-clock budget into the CDCL restart loop and checks
    /// it once more before the (potentially expensive) theory-check
    /// fallback fires.  Returns Unknown with `:reason-unknown
    /// "rlimit exceeded"` whenever the deadline lapses inside the
    /// ground path.
    fn check_ground_with_deadline(
        &mut self,
        lits: &[(Term, bool)],
        deadline: Option<std::time::Instant>,
    ) -> SatResult {
        let expired = |d: Option<std::time::Instant>| -> bool {
            d.is_some_and(|dl| std::time::Instant::now() >= dl)
        };
        if expired(deadline) {
            return SatResult::Unknown {
                reason: "rlimit exceeded".to_string(),
            };
        }
        // Strip quantifier asserts from the ground path — they're
        // handled by the surrounding instantiation loop.
        let (_quants, lits): (Vec<_>, Vec<_>) = lits
            .iter()
            .cloned()
            .partition(|(t, p)| *p && t.dest_forall().is_some());
        // rc.20 / verus-fork rc.19 retry §3.5.J gate — skip
        // any prelude assertion the `restore_cdcl_state_into`
        // pass already lifted into `aot_prelude_clauses`.  The
        // per-query CNF flatten step below then runs over the
        // delta only.
        let lits: Vec<_> = if !self.aot_prelude_clauses.is_empty() {
            lits.into_iter()
                .filter(|(t, _)| !self.aot_prelude_term_set.contains(t))
                .collect()
        } else {
            lits
        };
        // (1) Decompose every asserted (term, polarity) into CNF clauses.
        let mut clauses: Vec<Clause> = Vec::new();
        // rc.27 (S.1) — set when *some* assertion's boolean
        // structure is not CNF-encodable by the v0.3 flattener
        // (e.g. a nested OR-of-AND, or a term exceeding
        // `MAX_FLATTEN_NODES`).  Such an assertion is *skipped*
        // from the clause set rather than routed to a theory-only
        // path that drops the whole accumulator — see the `None`
        // arm below.  The flag downgrades a final `Sat` verdict to
        // `Unknown` (we cannot claim satisfiability while ignoring
        // an assertion we could not encode), while leaving `Unsat`
        // sound (the flattenable subset being unsat ⟹ the full,
        // larger constraint set is unsat).
        // rc.28 (S.1-AOT): seed from the baked-prelude flag so an
        // opaque assertion that was dropped at *bake* time still
        // forces the `Sat`→`Unknown` downgrade on the `--aot-load`
        // path, exactly as a per-query opaque assert does on the
        // baseline path.  `false` for any non-AOT solve.
        let mut had_opaque = self.aot_prelude_had_opaque;
        // #347 — set when an assertion carries a quantifier NESTED inside
        // propositional structure (e.g. `(and (forall x q) ¬q)`, the
        // skolemization of `(and (forall x q) (not (forall x q)))`). The
        // partition above strips only *top-level* positive `forall`s (which the
        // instantiation loop reaches via `partition_quantifiers`); a quantifier
        // buried under `and`/`or`/`=>`/`ite` is left for `flatten_to_clauses`,
        // which treats it as an OPAQUE propositional atom whose ∀/∃ semantics
        // are never enforced. That is a *relaxation* (the atom is free): sound
        // for `Unsat` (a relaxation only has MORE models), but a resulting `Sat`
        // is unjustified — the engine must downgrade to `Unknown` (so the
        // lu-smt CLI's OxiZ delegation, which fires on Unknown, runs its MBQI),
        // NOT report a confident spurious `sat` (which would defeat the
        // delegation safety net). Mirrors the `had_opaque` discipline below.
        let mut had_unhandled_quantifier = false;
        // rc.20 — prepend the prelude clause-set cache when
        // `restore_cdcl_state_into` has populated it.  v0.x
        // scope ships the clause vec only; trail / watches /
        // VSIDS / saved-phase restoration sits behind the
        // CDCL-loop signature change queued for the follow-up.
        clauses.extend(self.aot_prelude_clauses.iter().cloned());
        for (term, polarity) in &lits {
            if expired(deadline) {
                return SatResult::Unknown {
                    reason: "rlimit exceeded".to_string(),
                };
            }
            // #347 — a quantifier surviving the top-level-forall partition is
            // nested in propositional structure: the CNF flattener will leave it
            // an opaque atom whose semantics go unenforced, so a final `Sat`
            // must downgrade to `Unknown` (see the flag's declaration above).
            // #N4 — ask the question AFTER hoisting: a quantifier this pass can
            // lift to the top level IS reached by the instantiation loop, so it
            // must not arm the downgrade. Only a quantifier that survives the
            // hoist (under a disjunction, an `ite`, or a guard that binds the
            // same variable) is genuinely unenforced.
            let survives_hoist = crate::quant::hoist_quantifiers(
                &[(term.clone(), *polarity)],
                crate::quant::HOIST_BUDGET,
            )
            .into_iter()
            .any(|(t, p)| {
                !(p && t.dest_forall().is_some())
                    && adsmt_quant::skolemize::contains_quantifier(&t)
            });
            if survives_hoist {
                had_unhandled_quantifier = true;
            }
            let asserted = if *polarity {
                term.clone()
            } else {
                match Term::mk_not(term.clone()) {
                    Ok(t) => t,
                    Err(_) => {
                        return SatResult::Unknown {
                            reason: format!(
                                "non-Boolean asserted negatively: {}",
                                term.type_of()
                            ),
                        };
                    }
                }
            };
            match crate::cnf::flatten_to_clauses_with_deadline(&asserted, deadline) {
                Some(cs) => clauses.extend(cs),
                None => {
                    if expired(deadline) {
                        return SatResult::Unknown {
                            reason: "rlimit exceeded".to_string(),
                        };
                    }
                    // rc.27 (S.1) — soundness fix.  Pre-rc.27 this
                    // did `return self.check_via_theories(&lits)`,
                    // which **abandoned the entire `clauses`
                    // accumulator** (including the empty clause an
                    // `(assert false)` contributes) and re-routed
                    // through the theory path — and that path skips
                    // every compound `and`/`or`/`=>` term and never
                    // evaluates a bare propositional `false`, so it
                    // returned an unsound `sat` whenever an
                    // un-flattenable assertion co-occurred with a
                    // contradiction (verus-fork rc.26 retry P0:
                    // `(=> P (and Q R))` + `(assert false)` → `sat`).
                    //
                    // The sound behaviour: keep the flattenable
                    // clauses (skip *only* this un-encodable
                    // assertion) and mark `had_opaque`.  The SAT
                    // solve below then runs on the flattenable
                    // subset; if that is unsat the whole set is
                    // unsat (sound), and if it is sat the verdict
                    // downgrades to `Unknown` rather than claiming a
                    // satisfiability we cannot justify.
                    had_opaque = true;
                }
            }
        }
        if expired(deadline) {
            return SatResult::Unknown {
                reason: "rlimit exceeded".to_string(),
            };
        }

        // (2) Run the configured SAT backend. Priority order:
        //     `oxiz` (Path A+B default, see oxiz_relationship.md)
        //     > `cadical` (C++ FFI) > built-in CDCL.
        //
        // v0.19 B.1 wrapped the legacy DPLL fallback in Luby
        // restarts. v0.21 B.1 replaces that path with the full
        // CDCL solver (`adsmt-engine::cdcl::cdcl_with_restarts`)
        // — trail + 1-UIP + learnt clauses + non-chronological
        // backjump + Luby restarts + VSIDS. `base_conflicts=64`
        // × `restarts=12` covers the canonical 1,1,2,1,1,2,4,…
        // schedule scaled into 64 / 64 / 128 / 64 / 64 / 128 /
        // 256 / … conflict budgets, which is enough to close all
        // 76 workspace-level tests without measurable
        // easy-case regression.
        #[cfg(feature = "oxiz")]
        let sat_result = crate::oxiz_backend::solve(&clauses);
        #[cfg(all(feature = "cadical", not(feature = "oxiz")))]
        let sat_result = crate::cadical_backend::solve(&clauses);
        // rc.21 / verus-fork rc.20 retry §3.5.J gate — when
        // the v1.1 artefact's CDCL section sits stashed on
        // `self.aot_cdcl_state`, build a seed from it so the
        // first Luby epoch's `cdcl_solve_with_model_deadline`
        // call reuses the BCP-fixpoint trail / VSIDS / saved-
        // phase the bake side captured.  This is the piece
        // that finally drops the §3.5.J wall below the
        // ~5.3 s prelude-BCP floor the v0.x clause-cache
        // shortcut left in place.
        //
        // §1.3 v1 / verus-fork rc.19 retry (b'') — when the
        // JIT tracer is active, route the satisfiability-only
        // first stage through the recording variant so the
        // recorder captures events on Unsat / Unknown verdicts
        // (pre-rc.20 only the model-carrying second-stage call
        // ran through the recording variant, so Sat traces
        // populated but Unsat / deadline-cancelled
        // `(check-sat)`s emitted vacuous artefacts).
        //
        // Note: the seed-aware `_recording` variant doesn't
        // exist yet; tracer-active + seed-active is rare in
        // practice (tracer for warm-up runs, seed for
        // per-query runs), so the v0.x scope picks
        // whichever takes priority on the live path —
        // recording wins when both are set, because losing a
        // ~5.3 s shortcut to log per-event Propagate stream
        // is acceptable for a one-shot diagnostic run, while
        // losing the per-query shortcut is a recurring cost.
        #[allow(unused_mut)]
        let mut sat_lemmas: Vec<crate::cnf::Clause> = Vec::new();
        #[cfg(not(any(feature = "oxiz", feature = "cadical")))]
        let sat_result = if self.jit_tracer.is_some() {
            let mut sink = CdclTracerSink {
                tracer: self
                    .jit_tracer
                    .as_mut()
                    .expect("is_some checked above"),
            };
            crate::cdcl::cdcl_with_restarts_deadline_recording(
                &clauses,
                crate::cdcl::engine_base_conflicts(clauses.len()),
                crate::cdcl::ENGINE_RESTARTS,
                deadline,
                &mut sink,
            )
        } else {
            let seed = self.prepare_cdcl_seed();
            // The seeded trail is the prelude's level-0 BCP fixpoint, so
            // every seeded literal is unit-propagation-implied by the
            // clauses and the learnt clauses stay RUP against the input
            // alone: log them for the DRAT witness with or without a seed.
            crate::cdcl::cdcl_with_restarts_deadline_logged(
                &clauses,
                crate::cdcl::engine_base_conflicts(clauses.len()),
                crate::cdcl::ENGINE_RESTARTS,
                deadline,
                seed,
                &mut sat_lemmas,
            )
        };
        match sat_result {
            BoolResult::Sat => {
                // The model-extracting re-run must carry the same
                // wall-clock deadline as the first CDCL call.
                // Otherwise a large prelude (verus emits 1000+
                // assertions before the first `(check-sat)`) can
                // burn the entire `:rlimit` budget on the
                // satisfiability check, leave nothing for the
                // model-carrying re-run, and then hang forever
                // here while ostensibly under a tight rlimit.
                // §1.3 / §3.5.D — when the JIT tracer is
                // active, route the model-carrying CDCL run
                // through the recording variant so every
                // `Propagate` / `Conflict` / `Backjump` /
                // `Decide` / `Restart` transition is
                // captured for the §3.5.G `.lutrace`
                // artefact (the verus-fork rc.17 retry
                // pointed at this hook as the gating piece
                // for a non-vacuous trace on the
                // verus_smoke prelude).
                let model = if self.jit_tracer.is_some() {
                    let mut sink = CdclTracerSink {
                        tracer: self.jit_tracer.as_mut().expect(
                            "is_some checked above",
                        ),
                    };
                    match crate::cdcl::cdcl_with_restarts_with_model_deadline_recording(
                        &clauses,
                        crate::cdcl::engine_base_conflicts(clauses.len()),
                        crate::cdcl::ENGINE_RESTARTS,
                        deadline,
                        &mut sink,
                    ) {
                        crate::cdcl::CdclOutcome::Sat { model } => model,
                        _ => HashMap::new(),
                    }
                } else {
                    let seed = self.prepare_cdcl_seed();
                    match crate::cdcl::cdcl_with_restarts_with_model_deadline_with_seed(
                        &clauses,
                        crate::cdcl::engine_base_conflicts(clauses.len()),
                        crate::cdcl::ENGINE_RESTARTS,
                        deadline,
                        seed,
                    ) {
                        crate::cdcl::CdclOutcome::Sat { model } => model,
                        _ => HashMap::new(),
                    }
                };
                if expired(deadline) {
                    return SatResult::Unknown {
                        reason: "rlimit exceeded".to_string(),
                    };
                }
                let theory_result =
                    self.check_via_theories_with_model(&lits, &clauses, model, deadline);
                // rc.27 (S.1) — never report `sat` when some
                // assertion was un-encodable: the flattenable
                // subset is satisfiable but the opaque remainder
                // is unresolved, so the honest verdict is
                // `Unknown`.  (`Unsat` / `Unknown` from the theory
                // layer pass through unchanged — both are sound
                // even with an ignored constraint.)
                if (had_opaque || had_unhandled_quantifier)
                    && matches!(theory_result, SatResult::Sat { .. })
                {
                    return SatResult::Unknown {
                        reason: if had_unhandled_quantifier {
                            // #347 — a quantifier nested in propositional
                            // structure was left an opaque atom; the ground
                            // instantiation loop only reaches top-level
                            // `forall` asserts, so the satisfying assignment
                            // does not enforce the quantifier and `sat` cannot
                            // be justified (delegate to the OxiZ MBQI fallback).
                            "assertion set contains a quantifier nested in \
                             propositional structure that the ground \
                             instantiation loop does not reach; the \
                             propositional model leaves the quantifier atom \
                             uninterpreted, so satisfiability cannot be claimed"
                                .to_string()
                        } else {
                            "assertion set contains a boolean structure \
                             the CNF flattener cannot encode (e.g. nested \
                             OR-of-AND); the flattenable subset is \
                             satisfiable but the un-encoded assertions are \
                             unresolved"
                                .to_string()
                        },
                    };
                }
                theory_result
            }
            BoolResult::Unsat => {
                let (encoded, drat, drat_atoms) =
                    crate::proof_bridge::extract_drat_bound(&clauses, &sat_lemmas);
                // Re-emit the same SAT-level unsat verdict in four
                // byte formats via oxiz crates (P3, v0.15):
                //   - DIMACS DRAT through oxiz-sat (feature `oxiz`)
                //   - Alethe, LFSC, and Coq through oxiz-proof
                //     (feature `oxiz-proof`)
                // When the relevant feature is off the helper
                // returns an empty `Vec` and the cert simply omits
                // that payload.
                let dimacs_bytes = crate::oxiz_drat::emit_via_oxiz_writer(&drat);
                let alethe_bytes = crate::oxiz_proof_emit::emit_alethe_via_oxiz(&encoded);
                let lfsc_bytes = crate::oxiz_proof_emit::emit_lfsc_via_oxiz(&encoded);
                let coq_bytes = crate::oxiz_proof_emit::emit_coq_via_oxiz(&encoded, &drat);
                let witness = TheoryWitness::Drat {
                    clauses: encoded,
                    proof: drat,
                    dimacs_bytes,
                    alethe_bytes,
                    lfsc_bytes,
                    coq_bytes,
                    // With a baked prelude the clause set holds prelude clauses
                    // that are not among the step's premises: leave the proof
                    // unbound (counted as faith) rather than claim a binding the
                    // checker would refute.
                    atoms: if self.aot_prelude_clauses.is_empty() {
                        drat_atoms
                    } else {
                        Vec::new()
                    },
                };
                let lits_with_locs = self.attach_locs(&lits);
                let cert = self.build_unsat_cert_opt_with_locs(&lits_with_locs, "SAT", witness);
                let core = crate::result::UnsatCore::from_assertions(&self.all_assertions());
                SatResult::Unsat {
                    certificate: cert,
                    core,
                }
            }
            BoolResult::Unknown => {
                SatResult::Unknown {
                    reason: "SAT backend returned Unknown (oxiz-sat / CaDiCaL gave up; rare path)".into(),
                }
            }
        }
    }

    /// Build a [`Certificate`](adsmt_cert::Certificate) for an unsat
    /// verdict. Records every literal in `lits` as an `Assume` step,
    /// then a `Theory` step with the supplied name and witness whose
    /// parents are the assumption ids. Returns the snapshot
    /// certificate; the builder keeps its steps so subsequent calls
    /// can emit incremental deltas (see Q49).
    ///
    /// Returns `None` when [`ProofMode::None`] is set — the engine
    /// then surfaces `SatResult::Unsat { certificate: None, .. }`,
    /// skipping the bookkeeping cost.
    /// Build the unsat certificate with per-literal source locs
    /// attached. Both the SAT-level unsat path
    /// (`build_unsat_cert_opt_with_locs` called from
    /// [`check_ground`]) and the theory-unsat path (called from
    /// [`check_via_theories_with_model`]) feed positions through
    /// [`attach_locs`], so every `Assume` step that traces back to
    /// a parser-supplied `assert_at` carries a `:loc` annotation.
    ///
    /// Returns `None` when [`ProofMode::None`] is set — the engine
    /// then surfaces `SatResult::Unsat { certificate: None, .. }`,
    /// skipping the bookkeeping cost.
    fn build_unsat_cert_opt_with_locs(
        &mut self,
        lits: &[(Term, bool, Option<adsmt_cert::SourceLoc>)],
        theory_name: &str,
        witness: TheoryWitness,
    ) -> Option<adsmt_cert::Certificate> {
        if matches!(self.proof_mode, ProofMode::None) {
            return None;
        }
        Some(self.build_unsat_cert_with_locs(lits, theory_name, witness))
    }

    fn build_unsat_cert_with_locs(
        &mut self,
        lits: &[(Term, bool, Option<adsmt_cert::SourceLoc>)],
        theory_name: &str,
        witness: TheoryWitness,
    ) -> adsmt_cert::Certificate {
        let mut assume_ids: Vec<StepId> = Vec::new();
        let mut hyps: Vec<Term> = Vec::new();
        for (t, p, loc) in lits {
            let phi = if *p {
                t.clone()
            } else {
                Term::mk_not(t.clone()).unwrap_or_else(|_| t.clone())
            };
            let id = self.cert_builder.add_with_loc(
                StepBody::Assume(phi.clone()),
                Sequent { hyps: vec![phi.clone()], concl: phi.clone() },
                *loc,
            );
            // Mark the negated goal, if the caller named one and this
            // literal is it. Matching on `(term, polarity)` rather than
            // on the built `phi` keeps it exact: `phi` is `mk_not(t)`
            // here, and re-deriving it to compare would just reintroduce
            // the chance of a near-miss.
            if !*p && self.goal_negation.as_ref().is_some_and(|g| g == t) {
                // A second match would mean the same goal was asserted
                // twice; keeping the first is right and the builder
                // rejects a CONFLICTING id rather than overwriting.
                let _ = self.cert_builder.set_goal_step(id);
            }
            if self.is_convention_literal(t, *p) {
                self.cert_builder.mark_convention(id);
            }
            assume_ids.push(id);
            hyps.push(phi);
        }
        let conclusion = self.cert_builder.add(
            StepBody::Theory {
                name: theory_name.into(),
                witness,
                parents: assume_ids,
            },
            Sequent { hyps, concl: Term::false_const() },
        );
        self.cert_builder.snapshot(conclusion)
    }

    /// rc.33 (verus-fork "Gap A") — build a certificate for an `unsat`
    /// reached by **delegation**: the native engine returned `Unknown`
    /// (or the session was `degraded`) and an external solver — OxiZ —
    /// decided the buffered SMT-LIB `unsat`. Without this the delegated
    /// verdict carried no cert, so `--emit-cert*` was a no-op on every
    /// real (Poly/fuel-prelude) obligation Verus verifies.
    ///
    /// The cert records each asserted formula as an `Assume` and a
    /// final `⊢ false` justified by an opaque `oxiz-delegation`
    /// witness; an ITP emitter renders that final step as an axiom —
    /// adsmt produced no kernel proof here, it trusted the delegate,
    /// the same trust status the SAT/DRAT step already has. Built on a
    /// **fresh** [`CertBuilder`] so it is independent of any partial
    /// state the inconclusive native check left in `self.cert_builder`.
    /// `None` under [`ProofMode::None`].
    pub fn build_delegated_unsat_cert(
        &self,
        delegate: &str,
    ) -> Option<adsmt_cert::Certificate> {
        self.build_delegated_unsat_cert_with(TheoryWitness::Opaque {
            kind: "oxiz-delegation".into(),
            notes: format!("unsat decided by the delegated solver ({delegate})"),
        })
    }

    /// Build an unsat certificate for a DELEGATED verdict carrying a caller-supplied
    /// theory `witness` — e.g. a re-checkable [`TheoryWitness::Cas`] (the obligation +
    /// CAS witness), so the cert re-verifies OFFLINE without re-running the CAS. Same
    /// skeleton as [`build_delegated_unsat_cert`]: assume each current assertion, then
    /// one `Theory` step concluding `false` from them.
    pub fn build_delegated_unsat_cert_with(
        &self,
        witness: TheoryWitness,
    ) -> Option<adsmt_cert::Certificate> {
        if matches!(self.proof_mode, ProofMode::None) {
            return None;
        }
        let mut builder = CertBuilder::new();
        let mut assume_ids: Vec<StepId> = Vec::new();
        let mut hyps: Vec<Term> = Vec::new();
        for phi in self.all_assertions() {
            let id = builder.add(
                StepBody::Assume(phi.clone()),
                Sequent { hyps: vec![phi.clone()], concl: phi.clone() },
            );
            if self.is_convention_literal(&phi, true) {
                builder.mark_convention(id);
            }
            assume_ids.push(id);
            hyps.push(phi);
        }
        let conclusion = builder.add(
            StepBody::Theory {
                name: "delegation".into(),
                witness,
                parents: assume_ids,
            },
            Sequent { hyps, concl: Term::false_const() },
        );
        Some(builder.snapshot(conclusion))
    }

    /// Route raw literals through the theory layer with a **bounded
    /// DPLL(T) theory-refinement loop**, threading the boolean
    /// assignment from the SAT layer through to the verdict's
    /// `SatResult::Sat::model`.
    ///
    /// The first CDCL model commits truth values to the atoms *inside*
    /// disjunctions (`(or (< x 0) (> x 0))` with `(= x 0)` picks one
    /// disjunct; a datatype case-split `not(C(x) ⇒ φ)` forces a
    /// selector atom). Those choices are not entailed, so a theory
    /// conflict among them does not make the formula unsat — but it
    /// does make THIS boolean model dead. Each refinement round adds
    /// the **theory-valid blocking clause** the inner check returns
    /// (the negation of the infeasible literal conjunction) and
    /// re-solves the augmented propositional problem:
    ///
    /// * a fresh CDCL model ⇒ re-check it (next round);
    /// * CDCL `Unsat` ⇒ every theory-infeasible model has been blocked
    ///   and no propositional model survives, so the original formula
    ///   is **`Unsat`** (each blocking clause is theory-valid, hence
    ///   adds no models — soundness holds for *any* iteration bound);
    /// * the [`THEORY_REFINE_BOUND`] cap ⇒ **`Unknown`** (→ OxiZ
    ///   delegation), never an unsound `sat`.
    ///
    /// This is the piece that lets native datatype / disjoint-interval
    /// obligations reach a sound `unsat` verdict instead of always
    /// punting to delegation — without the full incremental lazy-SMT
    /// machinery (no theory propagation, no learnt-clause minimization;
    /// the block is the whole model, which collapses the handful of
    /// free disjunct atoms in 1–3 rounds for the target shapes).
    fn check_via_theories_with_model(
        &mut self,
        lits: &[(Term, bool)],
        clauses: &[Clause],
        bool_assignment: HashMap<String, bool>,
        deadline: Option<std::time::Instant>,
    ) -> SatResult {
        // `work_clauses` is materialized lazily: a formula whose first
        // model is already theory-feasible (the overwhelming common
        // case) never pays the clause-set clone.
        let mut work_clauses: Option<Vec<Clause>> = None;
        let mut model = bool_assignment;
        for round in 0..theory_refine_bound() {
            let clauses_ref: &[Clause] = work_clauses.as_deref().unwrap_or(clauses);
            match self.check_via_theories_inner(lits, clauses_ref, &model, deadline) {
                TheoryCheck::Verdict(v) => return v,
                TheoryCheck::Infeasible { block } => {
                    if deadline.is_some_and(|dl| std::time::Instant::now() >= dl) {
                        return SatResult::Unknown {
                            reason: "rlimit exceeded during theory refinement".to_string(),
                        };
                    }
                    let wc = work_clauses.get_or_insert_with(|| clauses.to_vec());
                    wc.push(block);
                    match crate::cdcl::cdcl_with_restarts_with_model_deadline_with_seed(
                        wc,
                        crate::cdcl::engine_base_conflicts(wc.len()),
                        crate::cdcl::ENGINE_RESTARTS,
                        deadline,
                        None,
                    ) {
                        crate::cdcl::CdclOutcome::Sat { model: m } => model = m,
                        crate::cdcl::CdclOutcome::Unsat => {
                            return self.build_refinement_unsat(lits, round + 1);
                        }
                        crate::cdcl::CdclOutcome::Unknown => {
                            return SatResult::Unknown {
                                reason: "SAT backend returned Unknown during theory \
                                         refinement"
                                    .to_string(),
                            };
                        }
                    }
                }
            }
        }
        // Refinement budget exhausted: theory-infeasible models persisted.
        // Abstaining is sound (→ delegation); reporting `sat` would not be.
        SatResult::Unknown {
            reason: "theory-infeasible boolean models persisted past the native \
                     DPLL(T) refinement bound"
                .to_string(),
        }
    }

    /// Build the `Unsat` verdict for a refutation closed by the bounded
    /// DPLL(T) refinement loop: the propositional residue (original
    /// clauses + the theory-valid blocking clauses accumulated over
    /// `rounds` rounds) is unsatisfiable. The witness is `Opaque` — the
    /// proof rests on theory lemmas the SAT-level DRAT trace does not
    /// carry — but the verdict is sound and the per-assertion `:loc`
    /// trail is preserved exactly like the other unsat paths.
    fn build_refinement_unsat(&mut self, lits: &[(Term, bool)], rounds: usize) -> SatResult {
        let witness = TheoryWitness::Opaque {
            kind: "dpllt-refinement".to_string(),
            notes: format!(
                "unsat after {rounds} theory-refinement round(s): every satisfying \
                 boolean model was theory-infeasible and the propositional residue \
                 (original clauses + theory-valid blocking clauses) is unsatisfiable"
            ),
        };
        let lits_with_locs = self.attach_locs(lits);
        let cert =
            self.build_unsat_cert_opt_with_locs(&lits_with_locs, "dpllt-refinement", witness);
        let core = crate::result::UnsatCore::from_assertions(&self.all_assertions());
        SatResult::Unsat { certificate: cert, core }
    }

    /// Route raw literals through the theory layer, threading the
    /// boolean assignment from the SAT layer through to the
    /// verdict's `SatResult::Sat::model`.
    ///
    /// rc.27 (S.1) — the no-model `check_via_theories` wrapper was
    /// removed when the opaque-flatten fallback that called it
    /// (`return self.check_via_theories(&lits)`) was replaced by
    /// the sound `had_opaque` path; this is the only theory-route
    /// entry point now, always reached *after* the SAT solve on
    /// the flattenable clause subset.
    fn check_via_theories_inner(
        &mut self,
        lits: &[(Term, bool)],
        clauses: &[Clause],
        bool_assignment: &HashMap<String, bool>,
        deadline: Option<std::time::Instant>,
    ) -> TheoryCheck {
        self.theories.reset();
        // rc.27 (S.3) — defence-in-depth: the theory layer only
        // reasons about equalities and never evaluates a bare
        // propositional constant, so an asserted `false` (or
        // `(not true)`) that reaches this path must short-circuit
        // to `Unsat` *before* `dpllt::run_once` — otherwise the
        // theory loop would return `Sat` for an obviously
        // contradictory set.  With the (S.1) fix above this path
        // no longer receives the empty-clause-bearing accumulator,
        // but the guard is cheap and closes the hole independently.
        for (t, p) in lits {
            let asserts_false = (*p && t.is_false_const())
                || (!*p && t.is_true_const());
            if asserts_false {
                let witness = TheoryWitness::Opaque {
                    kind: "propositional".into(),
                    notes: "asserted constant false".into(),
                };
                let lits_with_locs = self.attach_locs(lits);
                let cert = self.build_unsat_cert_opt_with_locs(
                    &lits_with_locs,
                    "propositional",
                    witness,
                );
                let core =
                    crate::result::UnsatCore::from_assertions(&self.all_assertions());
                return TheoryCheck::Verdict(SatResult::Unsat { certificate: cert, core });
            }
        }
        // ── Stage 1: forced literals ── can soundly conclude `Unsat`.
        //
        // rc.32.x: the prior code routed only top-level *atomic* literals
        // and skipped every `and`/`or`/`=>` wholesale — so the conjuncts
        // of `(assert (and (> x 0) (< x 0)))` never reached LinArith and
        // the formula was an unsound `sat`. A conjunct of an asserted
        // conjunction MUST hold in every model, so `collect_forced_literals`
        // descends through asserted-true `and` (and the De Morgan duals
        // `¬(A∨B)`, `¬(A⇒B)`) to surface the *entailed* literals, leaving
        // genuine disjunctions opaque. Routing only forced literals keeps
        // `Unsat` sound: every routed literal is entailed, so theory-
        // infeasibility of the routed set ⟹ the whole set is unsat.
        let mut forced: Vec<(Term, bool)> = Vec::new();
        for (t, p) in lits {
            collect_forced_literals(t, *p, &mut forced);
        }
        let forced_uninterpreted = match dpllt::run_once_with_deadline(
            &mut self.theories,
            &forced,
            deadline,
        ) {
            LoopOutcome::Unsat { theory, witness, .. } => {
                // Theory unsat threads `:loc` through the cert exactly
                // like the SAT-level unsat path.
                let lits_with_locs = self.attach_locs(lits);
                let cert = self.build_unsat_cert_opt_with_locs(
                    &lits_with_locs,
                    &theory,
                    witness,
                );
                let core = crate::result::UnsatCore::from_assertions(&self.all_assertions());
                return TheoryCheck::Verdict(SatResult::Unsat { certificate: cert, core });
            }
            LoopOutcome::Unknown { theory, reason } => {
                return TheoryCheck::Verdict(SatResult::Unknown {
                    reason: format!("{theory}: {reason}"),
                });
            }
            // Forced literals are theory-consistent; record whether any
            // was uninterpreted for the backstop below, then validate
            // the model's disjunct choices in stage 2.
            LoopOutcome::Sat => self.theories.had_uninterpreted_atom(),
        };

        // ── Stage 2: validate the SAT model's chosen disjunct atoms ──
        //
        // The forced literals are consistent, but the SAT model also
        // committed truth values to the atoms *inside* disjunctions
        // (`(or (< x 0) (> x 0))` with `(= x 0)` picks one disjunct).
        // Those choices are not entailed, so a theory conflict among
        // them does NOT make the formula unsat — but it does mean THIS
        // boolean model is theory-infeasible. Re-check the full model's
        // atoms (each clause atom at its model polarity); on a conflict,
        // return `Infeasible { block }` so the caller's bounded
        // DPLL(T) refinement loop ([`check_via_theories_with_model`])
        // can add the theory-valid blocking clause and re-solve — sound
        // for any bound, and never an unsound `sat`.
        self.theories.reset();
        let mut model_lits: Vec<(Term, bool)> = Vec::new();
        let mut seen: std::collections::HashSet<Term> = std::collections::HashSet::new();
        for clause in clauses {
            for lit in clause {
                if seen.insert(lit.atom.clone())
                    && let Some(&pol) = bool_assignment.get(&lit.atom.to_string())
                {
                    model_lits.push((lit.atom.clone(), pol));
                }
            }
        }
        match dpllt::run_once_with_deadline(&mut self.theories, &model_lits, deadline) {
            LoopOutcome::Sat => {
                // rc.32.x soundness backstop — even a theory-consistent
                // model is unsound to report as `Sat` if it rests on an
                // atom a sort-specialized theory could not interpret (a
                // nonlinear `(> (* x x) 0)`); UF then accepted it only as
                // an opaque boolean. Downgrade to `Unknown` so the
                // verdict is sound AND delegation (gated on `unknown`)
                // fires — rc.27 (S.1) `had_opaque` → `Unknown`, here
                // generalized from nested boolean structure to theory
                // atoms.
                if forced_uninterpreted || self.theories.had_uninterpreted_atom() {
                    // Plain detail — the CLI wraps it as the Verus-canonical
                    // `(incomplete …)` reason-unknown (do not pre-wrap here).
                    // Name the dropped atoms when we have them: the bare flag
                    // keeps the verdict sound but says nothing about WHAT is
                    // missing, and a corpus-wide abstain count with no
                    // attribution is not a work list.
                    let samples = self.theories.uninterpreted_atom_samples();
                    let detail = if samples.is_empty() {
                        String::new()
                    } else {
                        let shown: Vec<String> = samples
                            .iter()
                            .map(|(th, at)| format!("{th}:{at}"))
                            .collect();
                        format!(" [{}]", shown.join(", "))
                    };
                    TheoryCheck::Verdict(SatResult::Unknown {
                        reason: format!(
                            "native theory abstraction: a theory atom was \
                             assigned without theory interpretation{detail}"
                        ),
                    })
                } else {
                    TheoryCheck::Verdict(SatResult::Sat {
                        model: crate::result::Model::from_assignment(bool_assignment.clone()),
                    })
                }
            }
            // The full boolean model is theory-infeasible. This does NOT make
            // the formula unsat (the disjunct choices are not entailed), but it
            // does make THIS assignment dead — so hand the caller a theory-valid
            // blocking clause (the negation of the infeasible literal
            // conjunction). Adding it to the SAT problem rules out exactly this
            // assignment and no model (every model already falsifies the
            // conjunction), so the bounded DPLL(T) refinement loop in
            // [`check_via_theories_with_model`] stays sound for any iteration
            // bound: CDCL exhaustion ⇒ sound `Unsat`, the cap ⇒ `Unknown`.
            LoopOutcome::Unsat { asserted, .. } => {
                // #N5 — block the CONFLICT CORE, not the whole model.
                //
                // Negating the entire assignment rules out exactly ONE
                // boolean model per round, so the refinement bound would
                // have to be exponential to converge (measured: raising
                // it 16 -> 256 converts nothing, the rows time out
                // instead). A shorter clause subsumes exponentially many
                // assignments, which is what a real DPLL(T) learns.
                let core = if core_min_disabled() {
                    model_lits.clone()
                } else {
                    self.minimize_conflict_core(
                        &model_lits,
                        asserted,
                        core_min_budget(),
                        deadline,
                    )
                };
                let block: Clause = core
                    .iter()
                    .map(|(atom, pol)| Lit::new(atom.clone(), !pol))
                    .collect();
                TheoryCheck::Infeasible { block }
            }
            LoopOutcome::Unknown { theory, reason } => {
                TheoryCheck::Verdict(SatResult::Unknown {
                    reason: format!("{theory}: {reason}"),
                })
            }
        }
    }

    /// Shrink a theory-infeasible assignment to a CONFLICT CORE whose
    /// negation is still theory-valid (#N5).
    ///
    /// # Why the whole model is the wrong thing to block
    ///
    /// `¬(l₁ ∧ … ∧ lₙ)` for the full assignment kills exactly one
    /// boolean model. With `n` atoms the refinement loop would need
    /// `2ⁿ` rounds in the worst case, which is why raising
    /// `ADSMT_THEORY_REFINE_BOUND` from 16 to 256 converted nothing on
    /// the lu-kb corpus — the rows time out rather than converge. A core
    /// of size `k` subsumes `2ⁿ⁻ᵏ` assignments at once.
    ///
    /// # Why every shrink is re-checked and never reasoned about
    ///
    /// A core that is too SMALL is a blocking clause that is not
    /// theory-valid, which turns straight into a false `unsat` — the
    /// expensive direction. So this never infers that a literal is
    /// irrelevant: it removes the literal, re-runs the theory
    /// combination, and keeps the removal ONLY on a measured conflict.
    /// `Unknown` counts as "cannot remove", not as "still infeasible" —
    /// a theory that gave up has not testified to anything.
    ///
    /// Two facts make the result sound for any budget or bailout point:
    /// the starting set `lits[..asserted]` is measured infeasible (it is
    /// what the caller's own conflict fired on), and any SUPERSET of an
    /// infeasible set is infeasible. So stopping early always leaves a
    /// valid — merely weaker — blocking clause.
    ///
    /// `budget` caps the re-checks — the caller passes
    /// [`core_min_budget`]; a budget of 0 keeps the free prefix and
    /// spends nothing.
    fn minimize_conflict_core(
        &mut self,
        lits: &[(Term, bool)],
        asserted: usize,
        budget: usize,
        deadline: Option<std::time::Instant>,
    ) -> Vec<(Term, bool)> {
        // The free half: the eager-conflict short-circuit already told us
        // the literals after `asserted` were never broadcast, so they
        // cannot have participated. Costs nothing and is often most of
        // the reduction.
        let mut core: Vec<(Term, bool)> = lits[..asserted.min(lits.len())].to_vec();
        if core.is_empty() {
            // `asserted == 0` should not happen (the conflict fired on
            // SOME literal), but a zero-length block is the empty clause
            // — a false `unsat` in one step. Fall back to the whole model
            // rather than emit it.
            return lits.to_vec();
        }

        let mut spent = 0usize;
        // Walk from the back: the literal that TRIGGERED the conflict is
        // the last one, and the early literals are the likelier
        // bystanders, so a bounded budget is spent where it pays.
        let mut i = core.len();
        while i > 0 && spent < budget {
            i -= 1;
            if core.len() == 1 {
                break;
            }
            if deadline.is_some_and(|d| std::time::Instant::now() >= d) {
                break;
            }
            let mut trial = core.clone();
            let dropped = trial.remove(i);
            self.theories.reset();
            spent += 1;
            match dpllt::run_once_with_deadline(&mut self.theories, &trial, deadline) {
                // Still a conflict WITHOUT it — the literal was a
                // bystander, and the shorter clause is still valid.
                LoopOutcome::Unsat { .. } => core = trial,
                // Satisfiable without it, or the theories could not say:
                // either way we have no testimony that dropping it is
                // safe, so it stays.
                LoopOutcome::Sat | LoopOutcome::Unknown { .. } => {
                    let _ = dropped;
                }
            }
        }
        self.theories.reset();
        core
    }

    /// Expose the flattened literals as classical CNF — useful for
    /// debugging the boundary between Boolean and theory reasoning.
    #[doc(hidden)]
    pub fn debug_clauses(&self) -> Vec<Clause> {
        let lits = self.all_literals();
        let mut clauses = Vec::new();
        for (t, p) in &lits {
            let asserted = if *p { t.clone() }
                else { Term::mk_not(t.clone()).unwrap_or_else(|_| t.clone()) };
            if let Some(cs) = flatten_to_clauses(&asserted) {
                clauses.extend(cs);
            } else {
                clauses.push(vec![Lit::new(t.clone(), *p)]);
            }
        }
        clauses
    }

    pub fn abduce(&mut self, goal: &Term) -> Abductive {
        let engine = SldEngine::new(&self.abducibles);
        let raw = engine.candidates(goal);
        let filtered = self.abduction_state.filter_non_rejected(raw);
        let minimized = minimize(filtered, MinimizePolicy::Standard);
        // P3 (weighted abduction) — `self.abducibles` is the same
        // `AbducibleSet` `register_abducible` populates (the CLI's
        // `declare_abducible` writes into it via that call), so any
        // declared `:weight` is visible here. Undeclared / non-abducible
        // hypotheses (there are none on THIS path — every SLD hypothesis
        // originates from an `Abducible` match or a Horn-rule body atom
        // resolved down to one) default to `1.0` via
        // `rank_candidates_weighted`'s own fallback.
        let weights: HashMap<Term, f64> =
            self.abducibles.iter().map(|a| (a.pattern.clone(), a.weight)).collect();
        let ranked = rank_candidates_weighted(minimized, &weights);
        Abductive { candidates: ranked }
    }

    pub fn promote(&mut self, candidate: &adsmt_abduce::sld::Candidate) {
        self.abduction_state.promote(candidate);
    }

    pub fn reject(&mut self, candidate: &adsmt_abduce::sld::Candidate) {
        self.abduction_state.reject(candidate);
    }

    pub fn abduction_state(&self) -> &AbductionState { &self.abduction_state }
}

/// rc.32.x — collect the literals **forced** to a definite truth value
/// by asserting `term` at `polarity`, pushing each as `(atom, polarity)`
/// into `out`. A conjunct of an asserted-true conjunction must hold in
/// every model, so it is forced; a disjunct of an asserted-true
/// disjunction is not. We descend through `not` (flipping polarity) and
/// the connectives whose forced structure is a conjunction —
/// asserted-true `and`, asserted-false `or` (`¬(A∨B) = ¬A ∧ ¬B`),
/// asserted-false `=>` (`¬(A⇒B) = A ∧ ¬B`) — and stop at a genuine
/// disjunction (asserted-true `or`/`=>`, asserted-false `and`), which
/// forces nothing. The leaves are the atomic theory literals the
/// theory layer must check; routing only these keeps the single-model
/// theory check sound for `unsat` (every routed literal is entailed).
fn collect_forced_literals(term: &Term, polarity: bool, out: &mut Vec<(Term, bool)>) {
    if let Some(inner) = term.dest_not() {
        collect_forced_literals(&inner, !polarity, out);
        return;
    }
    if polarity {
        if let Some((a, b)) = term.dest_and() {
            collect_forced_literals(&a, true, out);
            collect_forced_literals(&b, true, out);
            return;
        }
        if term.dest_or().is_some() || term.dest_imp().is_some() {
            return; // asserted-true disjunction — nothing forced
        }
    } else {
        if let Some((a, b)) = term.dest_or() {
            collect_forced_literals(&a, false, out);
            collect_forced_literals(&b, false, out);
            return;
        }
        if let Some((a, b)) = term.dest_imp() {
            collect_forced_literals(&a, true, out);
            collect_forced_literals(&b, false, out);
            return;
        }
        if term.dest_and().is_some() {
            return; // asserted-false conjunction — disjunctive, nothing forced
        }
    }
    out.push((term.clone(), polarity));
}

/// rc.30 (Y4) — decompose `App(App(…Const(name), a₁)…, aₙ)` into
/// `(name, [a₁, …, aₙ])`; a bare `Const(name)` yields `(name, [])`.
/// `None` for any other head shape.
/// Does `v` occur free in `t`?
fn occurs_free(t: &Term, v: &adsmt_core::Var) -> bool {
    match t.kind() {
        TermInner::Var(x) => **x == *v,
        TermInner::Const(_) => false,
        TermInner::App(f, x) => occurs_free(f, v) || occurs_free(x, v),
        TermInner::Lam(b, body) => **b != *v && occurs_free(body, v),
    }
}

/// `h a₁ … aₙ` (n ≥ 1) with `h` an UNINTERPRETED symbol — a constant that is
/// not a built-in operator, or a free variable (the lu-kb lowering spells a
/// declared `fn` as a variable) — as `(h, [a₁ … aₙ])`.
fn decompose_uninterpreted_app(t: &Term) -> Option<(Term, Vec<Term>)> {
    let mut args: Vec<Term> = Vec::new();
    let mut cur = t.clone();
    while let TermInner::App(f, x) = cur.kind() {
        args.push(x.clone());
        let f = f.clone();
        cur = f;
    }
    if args.is_empty() {
        return None;
    }
    match cur.kind() {
        TermInner::Const(c) if !is_interpreted_head(&c.name) => {}
        TermInner::Var(_) => {}
        _ => return None,
    }
    args.reverse();
    Some((cur, args))
}

/// Symbols that are interpreted, never a site for [`Solver::arith_match_instances`].
fn is_interpreted_head(name: &str) -> bool {
    matches!(
        name,
        "+" | "-" | "*" | "/" | "div" | "mod" | "abs" | "=" | "<=" | "<" | ">=" | ">"
            | "and" | "or" | "not" | "=>" | "ite" | "forall" | "exists" | "to_real"
            | "to_int" | "is_int"
    )
}

/// The pattern sites of tier 1b: `(head, arity, arg index, arg, coeff)` for
/// every uninterpreted application in `t` (outside a binder that shadows
/// `var`) with an integer argument linear in `var` with coefficient ±1, `var`
/// not occurring inside any other atom of that argument.
fn collect_arith_sites(
    t: &Term,
    var: &adsmt_core::Var,
    var_t: &Term,
    int_ty: &adsmt_core::Type,
    out: &mut Vec<(Term, usize, usize, Term, i128)>,
) {
    match t.kind() {
        TermInner::Lam(b, body) => {
            if **b != *var {
                collect_arith_sites(body, var, var_t, int_ty, out);
            }
        }
        TermInner::App(f, x) => {
            if let Some((head, args)) = decompose_uninterpreted_app(t)
                && !occurs_free(&head, var)
            {
                for (i, a) in args.iter().enumerate() {
                    if a.type_of() != *int_ty || !occurs_free(a, var) {
                        continue;
                    }
                    if let Some(c) = adsmt_theory::arith::int_linear_coefficient(a, var_t)
                        && (c == 1 || c == -1)
                    {
                        out.push((head.clone(), args.len(), i, a.clone(), c));
                    }
                }
            }
            collect_arith_sites(f, var, var_t, int_ty, out);
            collect_arith_sites(x, var, var_t, int_ty, out);
        }
        _ => {}
    }
}

/// Collect the sub-terms of `t` that lie OUTSIDE every binder — the ground
/// terms an assertion actually mentions. A term under a `λ` may contain the
/// bound variable; it becomes ground (and is collected) once instantiated.
fn gather_ground_subterms(t: &Term, u: &mut adsmt_quant::ematch::TermUniverse) {
    match t.kind() {
        TermInner::Lam(..) => {}
        TermInner::App(f, x) => {
            u.insert(t.clone());
            gather_ground_subterms(f, u);
            gather_ground_subterms(x, u);
        }
        _ => u.insert(t.clone()),
    }
}

fn decompose_app(t: &Term) -> Option<(String, Vec<Term>)> {
    let mut args: Vec<Term> = Vec::new();
    let mut cur = t.clone();
    loop {
        match cur.kind() {
            TermInner::App(f, x) => {
                args.push(x.clone());
                cur = f.clone();
            }
            TermInner::Const(c) => {
                args.reverse();
                return Some((c.name.clone(), args));
            }
            _ => return None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use adsmt_abduce::Abducible;
    use adsmt_core::{Term, Type};

    #[test]
    fn empty_state_is_sat() {
        let mut s = Solver::new();
        assert!(matches!(s.check_sat(), SatResult::Sat { .. }));
    }

    #[test]
    fn polarity_contradiction_is_unsat() {
        let mut s = Solver::new();
        let p = Term::var("p", Type::bool_());
        s.assert(p.clone());
        s.assert_negated(p);
        assert!(matches!(s.check_sat(), SatResult::Unsat { .. }));
    }

    /// rc.30 (Y4) — the selector-normalization pass rewrites
    /// `value(Some_int_ x)` to `x`, so `value(Some_int_ x) ≠ x` is
    /// unsat end-to-end through the Solver.
    #[test]
    fn selector_normalization_makes_field_access_unsat() {
        use adsmt_theory::datatypes::DatatypeDecl;
        let opt = Type::const_("Option_int_", adsmt_core::Kind::Type);
        let int = Type::const_("Int", adsmt_core::Kind::Type);
        let mut s = Solver::new();
        s.declare_datatype(
            DatatypeDecl::inductive("Option_int_", vec!["None".into(), "Some_int_".into()])
                .with_selectors(vec![vec![], vec!["value".into()]]),
        );
        let some = Term::const_("Some_int_", Type::fun(int.clone(), opt).unwrap());
        let value = Term::var("value", Type::fun(opt_const(), int.clone()).unwrap());
        let x = Term::var("x", int);
        // value(Some_int_ x) ≠ x  → unsat (selector reduction)
        let some_x = Term::app(some, x.clone()).unwrap();
        let val = Term::app(value, some_x).unwrap();
        let eq = Term::mk_eq(val, x).unwrap();
        s.assert_negated(eq);
        assert!(matches!(s.check_sat(), SatResult::Unsat { .. }));
    }

    fn opt_const() -> Type {
        Type::const_("Option_int_", adsmt_core::Kind::Type)
    }

    #[test]
    fn positive_only_assertions_stay_sat() {
        let mut s = Solver::new();
        let p = Term::var("p", Type::bool_());
        let q = Term::var("q", Type::bool_());
        s.assert(p);
        s.assert(q);
        assert!(matches!(s.check_sat(), SatResult::Sat { .. }));
    }

    #[test]
    fn push_pop_undoes_contradiction() {
        let mut s = Solver::new();
        let p = Term::var("p", Type::bool_());
        s.assert(p.clone());
        s.push();
        s.assert_negated(p);
        assert!(matches!(s.check_sat(), SatResult::Unsat { .. }));
        s.pop(1);
        assert!(matches!(s.check_sat(), SatResult::Sat { .. }));
    }

    #[test]
    fn push_pop_preserves_assertions_at_base() {
        let mut s = Solver::new();
        let p = Term::var("p", Type::bool_());
        s.assert(p.clone());
        s.push();
        let q = Term::var("q", Type::bool_());
        s.assert(q);
        assert_eq!(s.all_literals().len(), 2);
        s.pop(1);
        assert_eq!(s.all_literals().len(), 1);
    }

    #[test]
    fn abduce_returns_candidates_for_registered_abducible() {
        let mut s = Solver::new();
        let p = Term::var("p", Type::bool_());
        s.register_abducible(Abducible::new(p.clone(), "x").with_explanation("hint"));
        let r = s.abduce(&p);
        assert_eq!(r.candidates.len(), 1);
    }

    #[test]
    fn promote_persists_hypothesis_across_pop() {
        let mut s = Solver::new();
        let p = Term::var("p", Type::bool_());
        s.register_abducible(Abducible::new(p.clone(), "x"));
        s.push();
        let candidates = s.abduce(&p).candidates;
        s.promote(&candidates[0].candidate);
        s.pop(1);
        let after = s.all_literals();
        assert!(after.iter().any(|(t, polarity)| t.alpha_eq(&p) && *polarity));
    }

    #[test]
    fn reject_blocks_future_candidate() {
        let mut s = Solver::new();
        let p = Term::var("p", Type::bool_());
        s.register_abducible(Abducible::new(p.clone(), "x"));
        let cands = s.abduce(&p).candidates;
        s.reject(&cands[0].candidate);
        let again = s.abduce(&p).candidates;
        assert!(again.is_empty());
    }

    // === v0.3 Boolean structure tests ===

    #[test]
    fn conjunction_decomposes_to_units() {
        let mut s = Solver::new();
        let p = Term::var("p", Type::bool_());
        let q = Term::var("q", Type::bool_());
        s.assert(Term::mk_and(p, q).unwrap());
        assert!(matches!(s.check_sat(), SatResult::Sat { .. }));
    }

    #[test]
    fn conjunction_with_contradiction_is_unsat() {
        let mut s = Solver::new();
        let p = Term::var("p", Type::bool_());
        let conj = Term::mk_and(p.clone(), Term::mk_not(p).unwrap()).unwrap();
        s.assert(conj);
        assert!(matches!(s.check_sat(), SatResult::Unsat { .. }));
    }

    #[test]
    fn implication_modus_ponens() {
        // p, p → q  ⟹  sat (and q forced)
        let mut s = Solver::new();
        let p = Term::var("p", Type::bool_());
        let q = Term::var("q", Type::bool_());
        s.assert(p.clone());
        s.assert(Term::mk_imp(p, q).unwrap());
        assert!(matches!(s.check_sat(), SatResult::Sat { .. }));
    }

    #[test]
    fn implication_modus_tollens_is_unsat() {
        // p, p → q, ¬q  ⟹  unsat
        let mut s = Solver::new();
        let p = Term::var("p", Type::bool_());
        let q = Term::var("q", Type::bool_());
        s.assert(p.clone());
        s.assert(Term::mk_imp(p, q.clone()).unwrap());
        s.assert(Term::mk_not(q).unwrap());
        assert!(matches!(s.check_sat(), SatResult::Unsat { .. }));
    }

    #[test]
    fn disjunction_alone_is_sat_via_decision_splitting() {
        // (p ∨ q) alone — DPLL tries p=true → satisfies clause.
        let mut s = Solver::new();
        let p = Term::var("p", Type::bool_());
        let q = Term::var("q", Type::bool_());
        s.assert(Term::mk_or(p, q).unwrap());
        assert!(matches!(s.check_sat(), SatResult::Sat { .. }));
    }

    #[test]
    fn unsat_requiring_branching() {
        // (p ∨ q), (¬p ∨ q), (p ∨ ¬q), (¬p ∨ ¬q) → unsat (needs DPLL)
        let mut s = Solver::new();
        let p = Term::var("p", Type::bool_());
        let q = Term::var("q", Type::bool_());
        s.assert(Term::mk_or(p.clone(), q.clone()).unwrap());
        s.assert(Term::mk_or(Term::mk_not(p.clone()).unwrap(), q.clone()).unwrap());
        s.assert(Term::mk_or(p.clone(), Term::mk_not(q.clone()).unwrap()).unwrap());
        s.assert(Term::mk_or(Term::mk_not(p).unwrap(), Term::mk_not(q).unwrap()).unwrap());
        assert!(matches!(s.check_sat(), SatResult::Unsat { .. }));
    }

    #[test]
    fn disjunction_with_unit_premise_propagates() {
        // p, p ∨ q  ⟹  sat (propagation handles it)
        let mut s = Solver::new();
        let p = Term::var("p", Type::bool_());
        let q = Term::var("q", Type::bool_());
        s.assert(p.clone());
        s.assert(Term::mk_or(p, q).unwrap());
        assert!(matches!(s.check_sat(), SatResult::Sat { .. }));
    }

    #[test]
    fn false_assertion_is_immediately_unsat() {
        let mut s = Solver::new();
        s.assert(Term::false_const());
        assert!(matches!(s.check_sat(), SatResult::Unsat { .. }));
    }

    #[test]
    fn de_morgan_negated_conjunction() {
        // ¬(p ∧ q) ∧ p ∧ q → unsat
        let mut s = Solver::new();
        let p = Term::var("p", Type::bool_());
        let q = Term::var("q", Type::bool_());
        let conj = Term::mk_and(p.clone(), q.clone()).unwrap();
        s.assert(Term::mk_not(conj).unwrap());
        s.assert(p);
        s.assert(q);
        assert!(matches!(s.check_sat(), SatResult::Unsat { .. }));
    }

    // === v0.3 theory tests (UF congruence) ===

    #[test]
    fn uf_transitive_equality_over_int_sort() {
        use adsmt_core::Kind;
        let int_ = Type::const_("Int", Kind::Type);
        let mut s = Solver::new();
        let a = Term::var("a", int_.clone());
        let b = Term::var("b", int_.clone());
        let c = Term::var("c", int_);
        s.assert(Term::mk_eq(a.clone(), b.clone()).unwrap());
        s.assert(Term::mk_eq(b, c.clone()).unwrap());
        s.assert(Term::mk_not(Term::mk_eq(a, c).unwrap()).unwrap());
        assert!(matches!(s.check_sat(), SatResult::Unsat { .. }));
    }

    #[test]
    fn uf_congruence_under_function_application() {
        use adsmt_core::Kind;
        let int_ = Type::const_("Int", Kind::Type);
        let f = Term::const_("f", Type::fun(int_.clone(), int_.clone()).unwrap());
        let mut s = Solver::new();
        let a = Term::var("a", int_.clone());
        let b = Term::var("b", int_);
        let fa = Term::app(f.clone(), a.clone()).unwrap();
        let fb = Term::app(f, b.clone()).unwrap();
        s.assert(Term::mk_eq(a, b).unwrap());
        s.assert(Term::mk_not(Term::mk_eq(fa, fb).unwrap()).unwrap());
        assert!(matches!(s.check_sat(), SatResult::Unsat { .. }));
    }

    // === rc.32.x — native theory-atom soundness (verus-fork P0) ===
    //
    // The native path used to abstract every arithmetic atom to a free
    // boolean (comparison atoms routed by their Bool result sort, never
    // reaching LinArith; conjuncts of an asserted `(and …)` never
    // surfaced to the theory check), so theory-`unsat` formulas returned
    // a confident, unsound `sat`. These pin the routing fix + LinArith
    // positive-equality + forced-literal decomposition + the two-stage
    // model validation + the uninterpreted-atom backstop.

    fn int_ty() -> Type { Type::const_("Int", adsmt_core::Kind::Type) }

    fn cmp(op: &str, lhs: Term, rhs: Term) -> Term {
        let int = int_ty();
        let opty = Type::fun(int.clone(), Type::fun(int, Type::bool_()).unwrap()).unwrap();
        let head = Term::const_(op, opty);
        Term::app(Term::app(head, lhs).unwrap(), rhs).unwrap()
    }

    fn int_lit(n: &str) -> Term { Term::const_(n, int_ty()) }

    #[test]
    fn theory_unsat_conjunction_is_not_sat() {
        // (and (> x 0) (< x 0)) — the verus-fork repro. Both conjuncts
        // are forced, route to LinArith, and conflict → unsat.
        let mut s = Solver::new();
        let x = Term::var("x", int_ty());
        let gt = cmp(">", x.clone(), int_lit("0"));
        let lt = cmp("<", x, int_lit("0"));
        s.assert(Term::mk_and(gt, lt).unwrap());
        assert!(matches!(s.check_sat(), SatResult::Unsat { .. }));
    }

    #[test]
    fn numeral_equality_conflict_is_unsat() {
        // (and (= x 5) (= x 6)) — LinArith positive-equality turns each
        // into bounds; x ≥ 6 ∧ x ≤ 5 conflicts. (UF alone can't see that
        // 5 and 6 are distinct numerals, which is why this was `sat`.)
        let mut s = Solver::new();
        let x = Term::var("x", int_ty());
        let e5 = Term::mk_eq(x.clone(), int_lit("5")).unwrap();
        let e6 = Term::mk_eq(x, int_lit("6")).unwrap();
        s.assert(Term::mk_and(e5, e6).unwrap());
        assert!(matches!(s.check_sat(), SatResult::Unsat { .. }));
    }

    #[test]
    fn single_comparison_is_sat() {
        let mut s = Solver::new();
        let x = Term::var("x", int_ty());
        s.assert(cmp(">", x, int_lit("0")));
        assert!(matches!(s.check_sat(), SatResult::Sat { .. }));
    }

    #[test]
    fn bool_equality_propositional_conflict_is_unsat() {
        // (= p q) ∧ p ∧ ¬q over plain Bool constants is structurally
        // UNSAT — the iff forces q whenever p holds. Pre-fix the CNF
        // flattener treated `(= p q)` as an opaque atom (never tied to
        // the literals p, q), so this was a spurious `sat`. Now Bool-eq
        // is encoded as the iff `(and (=> p q) (=> q p))`. (verus-fork
        // request 3b: the predicate-trigger e-matching soundness item.)
        let mut s = Solver::new();
        let p = Term::var("p", Type::bool_());
        let q = Term::var("q", Type::bool_());
        let eq = Term::mk_eq(p.clone(), q.clone()).unwrap();
        let body = Term::mk_and(p, Term::mk_not(q).unwrap()).unwrap();
        s.assert(Term::mk_and(eq, body).unwrap());
        assert!(
            matches!(s.check_sat(), SatResult::Unsat { .. }),
            "(p ⟺ q) ∧ p ∧ ¬q must be unsat"
        );
    }

    #[test]
    fn bool_equality_consistent_is_sat() {
        // (= p q) ∧ p ∧ q is satisfiable (p = q = true) — the iff
        // encoding must not over-constrain into a spurious unsat.
        let mut s = Solver::new();
        let p = Term::var("p", Type::bool_());
        let q = Term::var("q", Type::bool_());
        let eq = Term::mk_eq(p.clone(), q.clone()).unwrap();
        let body = Term::mk_and(p, q).unwrap();
        s.assert(Term::mk_and(eq, body).unwrap());
        assert!(matches!(s.check_sat(), SatResult::Sat { .. }));
    }

    #[test]
    fn predicate_definition_axiom_refutes_via_ematch() {
        // The verus-fork `ens%L` shape on a small F:
        //   ∀x. (ensL x) ⟺ (x > 5)        [:pattern (ensL x)]
        //   (ensL xc) ∧ ¬(xc > 5)
        // e-matching instantiates x ↦ xc → (ensL xc) ⟺ (xc > 5), and the
        // iff encoding (Bug 2 fix) then refutes it against the assumed
        // (ensL xc) ∧ ¬(xc > 5). Requires BOTH the trigger-extraction
        // equality recursion (quant.rs) AND the Bool-eq iff encoding.
        use adsmt_core::{Kind, Var};
        use std::sync::Arc;
        let mut s = Solver::new();
        let int_ = Type::const_("Int", Kind::Type);
        let ens = Term::const_("ensL", Type::fun(int_.clone(), Type::bool_()).unwrap());
        let xc = Term::var("xc", int_.clone());
        let x_var = Var { name: "x".into(), ty: int_.clone() };
        let bx = Term::Var(Arc::new(x_var.clone()));
        // body: (= (ensL x) (> x 5))
        let body = Term::mk_eq(
            Term::app(ens.clone(), bx.clone()).unwrap(),
            cmp(">", bx, int_lit("5")),
        )
        .unwrap();
        let axiom = Term::mk_forall(x_var, body).unwrap();
        s.assert(axiom);
        s.assert(Term::app(ens, xc.clone()).unwrap());
        s.assert(Term::mk_not(cmp(">", xc, int_lit("5"))).unwrap());
        assert!(
            matches!(s.check_sat(), SatResult::Unsat { .. }),
            "the instantiated predicate definition must refute (ensL xc) ∧ ¬(xc>5)"
        );
    }

    #[test]
    fn int_equality_is_sat_not_over_downgraded() {
        // (= x y) must stay a definite `Sat` — LinArith accepts the
        // equality (x − y ≤ 0 ∧ x − y ≥ 0); the backstop exempts
        // equality-shaped atoms, so this is not downgraded to Unknown.
        let mut s = Solver::new();
        let x = Term::var("x", int_ty());
        let y = Term::var("y", int_ty());
        s.assert(Term::mk_eq(x, y).unwrap());
        assert!(matches!(s.check_sat(), SatResult::Sat { .. }));
    }

    #[test]
    fn satisfiable_arith_range_is_sat() {
        // (and (> x 0) (< x 10)) — both forced, consistent → sat.
        let mut s = Solver::new();
        let x = Term::var("x", int_ty());
        let gt = cmp(">", x.clone(), int_lit("0"));
        let lt = cmp("<", x, int_lit("10"));
        s.assert(Term::mk_and(gt, lt).unwrap());
        assert!(matches!(s.check_sat(), SatResult::Sat { .. }));
    }

    #[test]
    fn disjunctive_theory_conflict_is_never_sat() {
        // (or (< x 0) (> x 0)) ∧ (= x 0) is theory-UNSAT (0 is neither
        // < 0 nor > 0). The single-model native path can't refine across
        // the disjunct choice, but it must never return `sat`: the
        // two-stage model validation downgrades to Unknown (→ delegation).
        let mut s = Solver::new();
        let x = Term::var("x", int_ty());
        let lt = cmp("<", x.clone(), int_lit("0"));
        let gt = cmp(">", x.clone(), int_lit("0"));
        s.assert(Term::mk_or(lt, gt).unwrap());
        s.assert(Term::mk_eq(x, int_lit("0")).unwrap());
        assert!(!matches!(s.check_sat(), SatResult::Sat { .. }));
    }

    #[test]
    fn nonlinear_atom_is_never_sat() {
        // (> (* x x) 0) — LinArith can't parse the nonlinear term, so it
        // `Ignored`s the atom; the backstop downgrades the would-be
        // free-boolean `sat` to Unknown rather than trusting it.
        let mut s = Solver::new();
        let x = Term::var("x", int_ty());
        let int = int_ty();
        let mul = Term::const_(
            "*",
            Type::fun(int.clone(), Type::fun(int.clone(), int).unwrap()).unwrap(),
        );
        let xx = Term::app(Term::app(mul, x.clone()).unwrap(), x).unwrap();
        s.assert(cmp(">", xx, int_lit("0")));
        assert!(!matches!(s.check_sat(), SatResult::Sat { .. }));
    }

    #[test]
    fn boolean_disjunction_stays_sat() {
        // Pure-propositional disjunction has no theory atoms; the
        // backstop and the two-stage check leave it a definite `Sat`.
        let mut s = Solver::new();
        let p = Term::var("p", Type::bool_());
        let q = Term::var("q", Type::bool_());
        s.assert(Term::mk_or(p, q).unwrap());
        assert!(matches!(s.check_sat(), SatResult::Sat { .. }));
    }

    // === v0.13 cert wiring tests ===

    #[test]
    fn unsat_verdict_carries_certificate() {
        // p ∧ ¬p → unsat with a non-empty Certificate
        let mut s = Solver::new();
        let p = Term::var("p", Type::bool_());
        s.assert(p.clone());
        s.assert(Term::mk_not(p).unwrap());
        match s.check_sat() {
            SatResult::Unsat { certificate: Some(c), .. } => {
                // Should have at least the two Assume steps + the
                // Theory closing step.
                assert!(
                    c.steps.len() >= 3,
                    "expected ≥3 cert steps, got {}",
                    c.steps.len(),
                );
                // Final step must be a Theory step.
                let final_step = &c.steps[c.conclusion.0 as usize];
                assert!(matches!(final_step.body, adsmt_cert::StepBody::Theory { .. }));
            }
            other => panic!("expected Unsat with certificate, got {other:?}"),
        }
    }

    #[test]
    fn delegated_unsat_cert_records_assumptions_and_delegation_witness() {
        // rc.33 (Gap A): a cert synthesised for an externally-decided
        // (delegated) `unsat` records each assertion as an `Assume`,
        // closes with a Theory step over `false`, and carries the
        // `oxiz-delegation` opaque witness — so `--emit-cert*` covers
        // obligations only OxiZ can decide.
        let mut s = Solver::new();
        let x = Term::var("x", int_ty());
        s.assert(cmp(">", x.clone(), int_lit("0")));
        s.assert(cmp("<", x, int_lit("0")));
        let cert = s
            .build_delegated_unsat_cert("oxiz")
            .expect("proof mode default Always → Some cert");
        assert!(cert.steps.len() >= 3, "two assumes + a closing step");
        let final_step = &cert.steps[cert.conclusion.0 as usize];
        match &final_step.body {
            adsmt_cert::StepBody::Theory { name, witness, .. } => {
                assert_eq!(name, "delegation");
                assert!(
                    matches!(witness, adsmt_cert::witness::TheoryWitness::Opaque { kind, .. } if kind == "oxiz-delegation"),
                    "expected the oxiz-delegation opaque witness",
                );
            }
            other => panic!("expected a Theory closing step, got {other:?}"),
        }
        assert!(final_step.result.concl.is_false_const());
    }

    #[test]
    fn proof_mode_none_skips_delegated_cert() {
        let s = Solver::new().with_proof_mode(ProofMode::None);
        assert!(s.build_delegated_unsat_cert("oxiz").is_none());
    }

    #[test]
    fn proof_mode_none_skips_certificate() {
        let mut s = Solver::new().with_proof_mode(ProofMode::None);
        let p = Term::var("p", Type::bool_());
        s.assert(p.clone());
        s.assert(Term::mk_not(p).unwrap());
        match s.check_sat() {
            SatResult::Unsat { certificate: None, .. } => {} // expected
            other => panic!("expected Unsat with None cert, got {other:?}"),
        }
    }

    #[test]
    fn proof_mode_always_is_default_after_with_call() {
        let mut s = Solver::new().with_proof_mode(ProofMode::Always);
        let p = Term::var("p", Type::bool_());
        s.assert(p.clone());
        s.assert(Term::mk_not(p).unwrap());
        match s.check_sat() {
            SatResult::Unsat { certificate: Some(_), .. } => {} // expected
            other => panic!("expected Unsat with Some cert, got {other:?}"),
        }
    }

    #[test]
    fn sat_level_unsat_carries_drat_witness() {
        let mut s = Solver::new();
        let p = Term::var("p", Type::bool_());
        s.assert(p.clone());
        s.assert(Term::mk_not(p).unwrap());
        match s.check_sat() {
            SatResult::Unsat { certificate: Some(cert), .. } => {
                let final_step = &cert.steps[cert.conclusion.0 as usize];
                match &final_step.body {
                    adsmt_cert::StepBody::Theory { name, witness, .. } => {
                        assert_eq!(name, "SAT");
                        match witness {
                            adsmt_cert::witness::TheoryWitness::Drat {
                                clauses,
                                proof,
                                dimacs_bytes,
                                alethe_bytes,
                                lfsc_bytes,
                                coq_bytes,
                                ..
                            } => {
                                assert!(!clauses.is_empty(), "DRAT clauses must include input");
                                assert!(!proof.steps.is_empty(), "DRAT proof must have ≥1 step");
                                // Verify the DRAT proof itself checks out.
                                assert!(
                                    proof.verify(clauses),
                                    "DRAT witness must self-verify"
                                );
                                // Under the `oxiz` feature, the
                                // witness also carries the same
                                // proof as DIMACS DRAT bytes
                                // emitted via oxiz-sat's writer.
                                #[cfg(feature = "oxiz")]
                                {
                                    assert_eq!(
                                        dimacs_bytes, b"0\n",
                                        "oxiz-emitted bytes for the empty-clause proof",
                                    );
                                }
                                #[cfg(not(feature = "oxiz"))]
                                {
                                    assert!(dimacs_bytes.is_empty());
                                }
                                // Under the `oxiz-proof` feature,
                                // Alethe + LFSC byte streams are
                                // produced via oxiz-proof's writers.
                                #[cfg(feature = "oxiz-proof")]
                                {
                                    let alethe = std::str::from_utf8(alethe_bytes).unwrap();
                                    assert!(alethe.contains(":rule resolution"));
                                    let lfsc = std::str::from_utf8(lfsc_bytes).unwrap();
                                    assert!(lfsc.contains("(check"));
                                    let coq = std::str::from_utf8(coq_bytes).unwrap();
                                    assert!(coq.contains("Theorem main_result"));
                                }
                                #[cfg(not(feature = "oxiz-proof"))]
                                {
                                    assert!(alethe_bytes.is_empty());
                                    assert!(lfsc_bytes.is_empty());
                                    assert!(coq_bytes.is_empty());
                                }
                            }
                            other => panic!("expected Drat witness, got {other:?}"),
                        }
                    }
                    _ => panic!("expected Theory step"),
                }
            }
            other => panic!("expected Unsat with cert, got {other:?}"),
        }
    }

    #[test]
    fn unsat_certificate_emits_to_sexpr() {
        let mut s = Solver::new();
        let p = Term::var("p", Type::bool_());
        s.assert(p.clone());
        s.assert(Term::mk_not(p).unwrap());
        match s.check_sat() {
            SatResult::Unsat { certificate: Some(cert), .. } => {
                let out = adsmt_cert::emit_certificate(&cert);
                assert!(out.starts_with("(proof"));
                assert!(out.contains("(assume "));
                assert!(out.contains("(theory :name"));
                assert!(out.contains("(conclude "));
            }
            other => panic!("expected Unsat with cert, got {other:?}"),
        }
    }

    #[test]
    fn assert_at_threads_source_loc_into_cert_assume_step() {
        use adsmt_cert::{SourceLoc, StepBody};
        let mut s = Solver::new();
        let p = Term::var("p", Type::bool_());
        s.assert_at(p.clone(), SourceLoc::new(3, 8));
        s.assert_negated_at(p, SourceLoc::new(4, 12));
        let SatResult::Unsat { certificate: Some(cert), .. } = s.check_sat()
        else {
            panic!("expected Unsat with cert");
        };
        // Find the two Assume steps and check their locs match what
        // we passed in via assert_at / assert_negated_at.
        let mut found = std::collections::HashSet::new();
        for step in &cert.steps {
            if matches!(step.body, StepBody::Assume(_)) {
                if let Some(loc) = step.source_loc {
                    found.insert((loc.line, loc.column));
                }
            }
        }
        assert!(found.contains(&(3, 8)), "assume @ (3,8) missing in {found:?}");
        assert!(found.contains(&(4, 12)), "assume @ (4,12) missing in {found:?}");
        // Emit must surface :loc attribute in S-expr form.
        let out = adsmt_cert::emit_certificate(&cert);
        assert!(out.contains(":loc 3:8"));
        assert!(out.contains(":loc 4:12"));
    }

    #[test]
    fn plain_assert_keeps_source_loc_none() {
        use adsmt_cert::StepBody;
        let mut s = Solver::new();
        let p = Term::var("p", Type::bool_());
        s.assert(p.clone());
        s.assert(Term::mk_not(p).unwrap());
        let SatResult::Unsat { certificate: Some(cert), .. } = s.check_sat()
        else {
            panic!("expected Unsat with cert");
        };
        for step in &cert.steps {
            if matches!(step.body, StepBody::Assume(_)) {
                assert!(step.source_loc.is_none());
            }
        }
    }

    #[test]
    fn cert_records_theory_name_for_theory_unsat() {
        // (= a b), (= b c), (not (= a c)) — UF congruence closure
        use adsmt_core::Kind;
        let int_ = Type::const_("Int", Kind::Type);
        let mut s = Solver::new();
        let a = Term::var("a", int_.clone());
        let b = Term::var("b", int_.clone());
        let c = Term::var("c", int_);
        s.assert(Term::mk_eq(a.clone(), b.clone()).unwrap());
        s.assert(Term::mk_eq(b, c.clone()).unwrap());
        s.assert(Term::mk_not(Term::mk_eq(a, c).unwrap()).unwrap());
        match s.check_sat() {
            SatResult::Unsat { certificate: Some(cert), .. } => {
                // Find the final Theory step and check its name.
                let last = &cert.steps[cert.conclusion.0 as usize];
                match &last.body {
                    adsmt_cert::StepBody::Theory { name, .. } => {
                        // Could be "UF" or "polite" depending on which
                        // theory surfaced the conflict first.
                        assert!(
                            name == "UF" || name == "polite",
                            "unexpected theory name in cert: {name}"
                        );
                    }
                    other => panic!("expected Theory step, got {other:?}"),
                }
            }
            other => panic!("expected Unsat with cert, got {other:?}"),
        }
    }

    #[test]
    fn theory_unsat_path_threads_source_loc_into_assume_steps() {
        // UF congruence — falls through to `check_via_theories_with_model`
        // because the CNF flattener sees only flat equalities.
        // Each `assert_at` position must arrive at the
        // corresponding `Assume` cert step's `source_loc`.
        use adsmt_cert::{SourceLoc, StepBody};
        use adsmt_core::Kind;
        let int_ = Type::const_("Int", Kind::Type);
        let mut s = Solver::new();
        let a = Term::var("a", int_.clone());
        let b = Term::var("b", int_.clone());
        let c = Term::var("c", int_);
        s.assert_at(
            Term::mk_eq(a.clone(), b.clone()).unwrap(),
            SourceLoc::new(10, 1),
        );
        s.assert_at(
            Term::mk_eq(b, c.clone()).unwrap(),
            SourceLoc::new(11, 1),
        );
        s.assert_negated_at(
            Term::mk_eq(a, c).unwrap(),
            SourceLoc::new(12, 1),
        );
        let SatResult::Unsat { certificate: Some(cert), .. } = s.check_sat()
        else {
            panic!("expected Unsat with cert");
        };
        let mut found: std::collections::HashSet<(u32, u32)> =
            std::collections::HashSet::new();
        for step in &cert.steps {
            if matches!(step.body, StepBody::Assume(_)) {
                if let Some(loc) = step.source_loc {
                    found.insert((loc.line, loc.column));
                }
            }
        }
        assert!(found.contains(&(10, 1)), "assume @ (10,1) missing in {found:?}");
        assert!(found.contains(&(11, 1)), "assume @ (11,1) missing in {found:?}");
        assert!(found.contains(&(12, 1)), "assume @ (12,1) missing in {found:?}");
    }

    #[test]
    fn datatypes_distinct_constructors_is_unsat() {
        use adsmt_core::Kind;
        use adsmt_theory::datatypes::DatatypeDecl;
        let mut s = Solver::new();
        s.declare_datatype(DatatypeDecl::finite_enum(
            "Color",
            vec!["Red".into(), "Green".into(), "Blue".into()],
        ));
        let color = Type::const_("Color", Kind::Type);
        let red = Term::const_("Red", color.clone());
        let green = Term::const_("Green", color);
        s.assert(Term::mk_eq(red, green).unwrap());
        assert!(matches!(s.check_sat(), SatResult::Unsat { .. }));
    }

    // === v0.3 quantifier instantiation ===

    #[test]
    fn forall_with_ground_witness_routes_to_uf() {
        // ∀x:Int. P x  ∧  P a is ground witness
        //   ⟹  instantiation gives P a, which is already asserted → sat
        use adsmt_core::Kind;
        let int_ = Type::const_("Int", Kind::Type);
        let p = Term::const_("P", Type::fun(int_.clone(), Type::bool_()).unwrap());
        let a = Term::var("a", int_.clone());
        let x = adsmt_core::Var { name: "x".into(), ty: int_.clone() };
        let body = Term::app(p.clone(), Term::Var(std::sync::Arc::new(x.clone()))).unwrap();
        let forall = Term::mk_forall(x, body).unwrap();
        let mut s = Solver::new();
        s.assert(forall);
        s.assert(Term::app(p, a).unwrap());
        assert!(matches!(s.check_sat(), SatResult::Sat { .. }));
    }

    #[test]
    fn nelson_oppen_uf_to_datatypes() {
        // f a = Red, a = b, f b = Green
        //   ⟹  UF congruence: Red = Green
        //   ⟹  Nelson-Oppen propagation routes the equality to
        //       Datatypes which rejects distinct-constructor.
        use adsmt_core::Kind;
        use adsmt_theory::datatypes::DatatypeDecl;
        let mut s = Solver::new();
        s.declare_datatype(DatatypeDecl::finite_enum(
            "Color",
            vec!["Red".into(), "Green".into(), "Blue".into()],
        ));
        let color = Type::const_("Color", Kind::Type);
        let int_ = Type::const_("Int", Kind::Type);
        let f = Term::const_("f", Type::fun(int_.clone(), color.clone()).unwrap());
        let a = Term::var("a", int_.clone());
        let b = Term::var("b", int_);
        let red = Term::const_("Red", color.clone());
        let green = Term::const_("Green", color);
        s.assert(Term::mk_eq(Term::app(f.clone(), a.clone()).unwrap(), red).unwrap());
        s.assert(Term::mk_eq(a, b.clone()).unwrap());
        s.assert(Term::mk_eq(Term::app(f, b).unwrap(), green).unwrap());
        assert!(matches!(s.check_sat(), SatResult::Unsat { .. }));
    }

    #[test]
    fn forall_combined_with_negation_is_unsat() {
        // ∀x:Int. P x  ∧  ¬(P a)  ⟹  instantiate at a → contradiction.
        use adsmt_core::Kind;
        let int_ = Type::const_("Int", Kind::Type);
        let p = Term::const_("P", Type::fun(int_.clone(), Type::bool_()).unwrap());
        let a = Term::var("a", int_.clone());
        let x = adsmt_core::Var { name: "x".into(), ty: int_ };
        let body = Term::app(p.clone(), Term::Var(std::sync::Arc::new(x.clone()))).unwrap();
        let forall = Term::mk_forall(x, body).unwrap();
        let mut s = Solver::new();
        s.assert(forall);
        s.assert(Term::mk_not(Term::app(p, a).unwrap()).unwrap());
        assert!(matches!(s.check_sat(), SatResult::Unsat { .. }));
    }

    #[test]
    fn forall_contradictory_body_over_empty_universe_sort_is_unsat() {
        // ∀x:U. (p x ∧ ¬(p x)) over an UNINTERPRETED sort `U` with NO ground
        // term in the universe. The body is `false` for every x, so over a
        // non-empty sort the universal is UNSAT — but with no ground `U`-term to
        // instantiate at, native used to saturate ("no new instantiations ⇒
        // sat") and return a spurious `sat` (verus-fork 2026-06-21 finding ii).
        // The Tier-3 fresh-witness fallback (adsmt-quant::enumerate) instantiates
        // at a fresh constant so the contradiction surfaces.
        use adsmt_core::Kind;
        let u = Type::const_("U", Kind::Type);
        let p = unary_pred("p", u.clone());
        let x = adsmt_core::Var { name: "x".into(), ty: u };
        let px = Term::app(p, Term::Var(std::sync::Arc::new(x.clone()))).unwrap();
        let body = Term::mk_and(px.clone(), Term::mk_not(px).unwrap()).unwrap();
        let forall = Term::mk_forall(x, body).unwrap();
        let mut s = Solver::new();
        s.assert(forall);
        assert!(matches!(s.check_sat(), SatResult::Unsat { .. }));
    }

    #[test]
    fn forall_satisfiable_body_over_empty_universe_sort_stays_sat() {
        // The dual guard: ∀x:U. (p x) over an empty-universe sort must NOT become
        // a spurious `unsat` from the fresh witness — the fresh point completes
        // freely (`p := true`), so it stays `sat`. (Adding `body[fresh]` is a
        // sound consequence, so it can only expose an unsat, never fabricate one.)
        use adsmt_core::Kind;
        let u = Type::const_("U", Kind::Type);
        let p = unary_pred("p", u.clone());
        let x = adsmt_core::Var { name: "x".into(), ty: u };
        let body = Term::app(p, Term::Var(std::sync::Arc::new(x.clone()))).unwrap();
        let forall = Term::mk_forall(x, body).unwrap();
        let mut s = Solver::new();
        s.assert(forall);
        assert!(matches!(s.check_sat(), SatResult::Sat { .. }));
    }

    #[test]
    fn nested_forall_and_its_negation_is_not_spurious_sat() {
        // #347 — `(and (∀x:S. q) (not (∀x:S. q)))` is `A ∧ ¬A`, propositionally
        // UNSAT. But the NNF/skolemize pre-pass turns it into `(and (∀x:S. q) ¬q)`
        // with the `forall` NESTED inside the `and`; the instantiation loop only
        // reaches TOP-LEVEL `forall` asserts (`partition_quantifiers`), so the
        // CNF flattener left the nested `forall` an opaque atom and the SAT layer
        // satisfied `{forall-atom}, {¬q}` with `forall-atom = true, q = false` —
        // a confident spurious `sat` that defeated the OxiZ-delegation safety net
        // (which only fires on `Unknown`). The fix downgrades a `Sat` to
        // `Unknown` whenever an assertion carries a quantifier nested in
        // propositional structure (a relaxation: `Unsat` stays sound, `Sat`
        // cannot be justified). The bare solver must therefore NOT return `Sat`.
        use adsmt_core::Kind;
        let s_sort = Type::const_("S", Kind::Type);
        let q = Term::var("q", Type::bool_());
        let x = adsmt_core::Var { name: "x".into(), ty: s_sort };
        let forall = Term::mk_forall(x, q).unwrap();
        let term = Term::mk_and(forall.clone(), Term::mk_not(forall).unwrap()).unwrap();
        let mut s = Solver::new();
        s.assert(term);
        assert!(
            !matches!(s.check_sat(), SatResult::Sat { .. }),
            "A ∧ ¬A over a nested quantifier must not be a spurious `sat` \
             (sound verdict is `Unknown` on the bare engine → delegate)"
        );
    }

    // === NNF + Skolemization pre-assert pipeline ===

    fn unary_pred(name: &str, dom: Type) -> Term {
        // Mirror the lu-smt CLI convention: declared predicates are
        // `Term::var` (so congruence closure can carry their
        // equalities), not `Term::const_`.
        Term::var(name, Type::fun(dom, Type::bool_()).unwrap())
    }

    #[test]
    fn negated_exists_via_nnf_is_unsat() {
        // P a  ∧  ¬∃x:Int. P x   normalises to
        // P a  ∧   ∀x:Int. ¬P x  which instantiates at a → ⊥.
        use adsmt_core::Kind;
        let int_ = Type::const_("Int", Kind::Type);
        let p = unary_pred("P", int_.clone());
        let a = Term::var("a", int_.clone());
        let x = adsmt_core::Var { name: "x".into(), ty: int_ };
        let body = Term::app(p.clone(), Term::Var(std::sync::Arc::new(x.clone()))).unwrap();
        let exists = Term::mk_exists(x, body).unwrap();
        let mut s = Solver::new();
        s.assert(Term::app(p, a).unwrap());
        s.assert(Term::mk_not(exists).unwrap());
        assert!(matches!(s.check_sat(), SatResult::Unsat { .. }));
    }

    #[test]
    fn top_level_existential_is_skolemized_to_sat() {
        // ∃x:Int. P x  on its own is satisfiable — Skolemization
        // replaces x with a fresh constant and the engine accepts the
        // resulting ground assertion.
        use adsmt_core::Kind;
        let int_ = Type::const_("Int", Kind::Type);
        let p = unary_pred("P", int_.clone());
        let x = adsmt_core::Var { name: "x".into(), ty: int_ };
        let body = Term::app(p, Term::Var(std::sync::Arc::new(x.clone()))).unwrap();
        let exists = Term::mk_exists(x, body).unwrap();
        let mut s = Solver::new();
        s.assert(exists);
        assert!(matches!(s.check_sat(), SatResult::Sat { .. }));
    }

    #[test]
    fn negated_forall_via_skolem_is_unsat() {
        // ∀x:Int. P x   ∧   ¬∀x:Int. P x    — the negated forall
        // becomes ∃x. ¬P x, which Skolemizes to ¬P(c) for a fresh c,
        // and the universal instantiates at c → contradiction.
        use adsmt_core::Kind;
        let int_ = Type::const_("Int", Kind::Type);
        let p = unary_pred("P", int_.clone());
        let x = adsmt_core::Var { name: "x".into(), ty: int_ };
        let body = Term::app(p, Term::Var(std::sync::Arc::new(x.clone()))).unwrap();
        let forall = Term::mk_forall(x, body).unwrap();
        let mut s = Solver::new();
        s.assert(forall.clone());
        s.assert(Term::mk_not(forall).unwrap());
        assert!(matches!(s.check_sat(), SatResult::Unsat { .. }));
    }

    // === v0.19 D.1 — Tier 4 escalation goes through minimize + rank ===

    #[test]
    fn tier4_minimize_rank_pipeline_subsumes_strictly_smaller_candidate() {
        // Pin the post-minimize-rank shape that D.1 wires into Tier
        // 4: a strictly-smaller candidate subsumes a strictly-larger
        // one, and rank preserves the survivor. The solver-side path
        // emitting these candidates fires when the quant
        // instantiation loop exhausts its budget — covered by the
        // forall integration tests above.
        let p = Term::var("p", Type::bool_());
        let q = Term::var("q", Type::bool_());
        let small = adsmt_abduce::sld::Candidate {
            hypotheses: vec![p.clone()],
            explanations: vec![Some("tier4 escalation: needs p".into())],
            sources: vec!["quant-tier4".into()],
        };
        let big = adsmt_abduce::sld::Candidate {
            hypotheses: vec![p, q],
            explanations: vec![
                Some("tier4 escalation: needs p".into()),
                Some("tier4 escalation: needs q".into()),
            ],
            sources: vec!["quant-tier4".into(), "quant-tier4".into()],
        };
        let minimized = minimize(vec![big, small], MinimizePolicy::Standard);
        assert_eq!(minimized.len(), 1, "smaller candidate subsumes bigger");
        assert_eq!(minimized[0].hypotheses.len(), 1);
        let ranked = rank_candidates(minimized);
        assert_eq!(ranked.len(), 1);
        assert_eq!(ranked[0].candidate.sources[0], "quant-tier4");
    }

    // === §3.4 GF(2) Gröbner theory plugin integration ===

    #[test]
    fn finite_field_plugin_registers_via_builder() {
        let s = Solver::default().with_finite_field(
            adsmt_theory_finite_field::FiniteFieldConfig::default(),
        );
        assert!(
            s.theories
                .theories()
                .iter()
                .any(|t| t.name() == "FiniteField"),
            "FiniteField theory not found in Combination roster",
        );
    }

    #[test]
    fn finite_field_disabled_default_does_not_intervene() {
        // Default config: periodic_interval = 0, try_at_budget_exhaustion = false.
        // The plugin must not change verdicts for instances CDCL
        // already decides.
        let p = Term::var("ff_default_p", Type::bool_());
        let mut s = Solver::default().with_finite_field(
            adsmt_theory_finite_field::FiniteFieldConfig::default(),
        );
        s.assert(p.clone());
        s.assert(Term::mk_not(p).unwrap());
        let r = s.check_sat();
        // CDCL detects the polarity contradiction on its own.
        assert!(matches!(r, SatResult::Unsat { .. }));
    }

    #[test]
    fn finite_field_budget_exhaustion_converts_unknown_to_unsat() {
        // Force CDCL to give up by passing an already-elapsed
        // deadline.  Without `try_at_budget_exhaustion = true`
        // this would surface as Unknown; with it on, the GF(2)
        // Gröbner pass kicks in and certifies UNSAT on
        // `(x) ∧ (¬x)`.
        let p = Term::var("ff_budget_p", Type::bool_());
        let mut s = Solver::default().with_finite_field(
            adsmt_theory_finite_field::FiniteFieldConfig {
                periodic_interval: 0,
                try_at_budget_exhaustion: true,
            },
        );
        s.assert(p.clone());
        s.assert(Term::mk_not(p).unwrap());
        let past_deadline = std::time::Instant::now()
            - std::time::Duration::from_millis(1);
        let r = s.check_sat_with_deadline(Some(past_deadline));
        assert!(
            matches!(r, SatResult::Unsat { .. }),
            "expected Unsat via FiniteField fallback, got {r:?}",
        );
    }

    #[test]
    fn finite_field_mut_returns_registered_handle() {
        let mut s = Solver::default().with_finite_field(
            adsmt_theory_finite_field::FiniteFieldConfig {
                periodic_interval: 7,
                try_at_budget_exhaustion: false,
            },
        );
        let ff = s.finite_field_mut().expect("plugin registered");
        assert_eq!(ff.config().periodic_interval, 7);
    }

    #[test]
    fn finite_field_unregistered_returns_none() {
        let mut s = Solver::default();
        assert!(s.finite_field_mut().is_none());
    }

    // §3.5.F regression — guard-evaluation gate + event-replay
    // scan semantics.

    #[test]
    fn replay_returns_replayed_sat_on_empty_guard_set_and_empty_events() {
        let s = Solver::default();
        let trace = adsmt_jit::CdclTrace::new(adsmt_jit::GF2Snapshot::empty());
        let outcome = s.replay_aot_cdcl_trace(&trace, &[]);
        match outcome {
            ReplayOutcome::Replayed { verdict: SatResult::Sat { .. } } => {}
            other => panic!("expected Replayed{{Sat}} on vacuous trace, got {other:?}"),
        }
    }

    #[test]
    fn replay_returns_guard_miss_on_failed_skeleton_guard() {
        let s = Solver::default();
        let mut trace = adsmt_jit::CdclTrace::new(adsmt_jit::GF2Snapshot::empty());
        // Live skeleton is `SkeletonShape(0)` on a solver with
        // no assertions; a guard pinned to a non-zero hash misses.
        trace.guards.push(adsmt_jit::JitGuard::SkeletonShape(
            adsmt_jit::SkeletonShape(0xdead_beef),
        ));
        let outcome = s.replay_aot_cdcl_trace(&trace, &[]);
        assert!(matches!(outcome, ReplayOutcome::GuardMiss));
    }

    #[test]
    fn replay_returns_replayed_when_equiv_class_holds() {
        let s = Solver::default();
        let mut trace = adsmt_jit::CdclTrace::new(adsmt_jit::GF2Snapshot::empty());
        trace.guards.push(adsmt_jit::JitGuard::EquivClass {
            a: "a".to_string(),
            b: "b".to_string(),
        });
        let classes = vec![("a".to_string(), 1), ("b".to_string(), 1)];
        let outcome = s.replay_aot_cdcl_trace(&trace, &classes);
        match outcome {
            ReplayOutcome::Replayed { verdict: SatResult::Sat { .. } } => {}
            other => panic!("expected Replayed{{Sat}}, got {other:?}"),
        }
    }

    #[test]
    fn replay_returns_replayed_unsat_on_confirmed_level0_conflict() {
        // §3.5.F real replay: `p` propagated true at level 0, then a
        // level-0 conflict; the prelude clause `[¬p]` is falsified by
        // that assignment, so the replay is independently confirmed
        // Unsat (not merely trusted from the trace).
        let mut s = Solver::default();
        let p = Term::var("p", Type::bool_());
        let p_hash = atom_key_hash_u32(&p.to_string());
        s.aot_pool_terms = vec![p.clone()];
        s.aot_prelude_clauses = vec![vec![crate::cnf::Lit { atom: p, polarity: false }]];
        let mut trace = adsmt_jit::CdclTrace::new(adsmt_jit::GF2Snapshot::empty());
        trace.events.push(adsmt_jit::CdclTraceEvent::Propagate {
            atom: p_hash,
            polarity: true,
            antecedent: -1,
        });
        trace.events.push(adsmt_jit::CdclTraceEvent::Conflict { learnt: vec![], lbd: 0 });
        match s.replay_aot_cdcl_trace(&trace, &[]) {
            ReplayOutcome::Replayed { verdict: SatResult::Unsat { .. } } => {}
            other => panic!("expected Replayed{{Unsat}}, got {other:?}"),
        }
    }

    #[test]
    fn replay_does_not_unsat_on_a_non_root_conflict() {
        // A conflict that fires *after a decision* (level 1) is a
        // mid-search conflict, not a terminal root conflict; the old
        // heuristic wrongly reported Unsat here. The real replay falls
        // through (GuardsPassed) — the per-query CDCL decides it.
        let mut s = Solver::default();
        let p = Term::var("p", Type::bool_());
        let q = Term::var("q", Type::bool_());
        let p_hash = atom_key_hash_u32(&p.to_string());
        let q_hash = atom_key_hash_u32(&q.to_string());
        s.aot_pool_terms = vec![p, q];
        let mut trace = adsmt_jit::CdclTrace::new(adsmt_jit::GF2Snapshot::empty());
        trace.events.push(adsmt_jit::CdclTraceEvent::Decide { atom: p_hash, polarity: true });
        trace.events.push(adsmt_jit::CdclTraceEvent::Conflict {
            learnt: vec![(q_hash, false)],
            lbd: 1,
        });
        assert!(
            !matches!(
                s.replay_aot_cdcl_trace(&trace, &[]),
                ReplayOutcome::Replayed { verdict: SatResult::Unsat { .. } }
            ),
            "a non-root conflict must not be reported Unsat"
        );
    }

    #[test]
    fn replay_returns_guards_passed_on_conflict_with_restart_followup() {
        // Restart after the conflict means the trace's final
        // verdict is no longer pinned — caller must fall through
        // to full CDCL.
        let s = Solver::default();
        let mut trace = adsmt_jit::CdclTrace::new(adsmt_jit::GF2Snapshot::empty());
        trace.events.push(adsmt_jit::CdclTraceEvent::Conflict {
            learnt: vec![(1, false)],
            lbd: 1,
        });
        trace.events.push(adsmt_jit::CdclTraceEvent::Restart);
        let outcome = s.replay_aot_cdcl_trace(&trace, &[]);
        assert!(matches!(outcome, ReplayOutcome::GuardsPassed));
    }

    // §3.5.F check-sat consult policy — the guard-gated dispatch
    // wired into `check_sat_inner`.  These pin the soundness gate:
    // a replayed verdict is trusted ONLY through a passing, non-empty
    // guard set (the §3.5.E certificate that the live query matches
    // the recorded solve); empty guards / guard misses fall through
    // to the full solve.

    #[test]
    fn check_sat_consult_ignores_empty_guard_trace() {
        // An empty guard set carries no certificate that the live
        // query matches the recorded solve, so even a trace whose
        // events would replay to a confirmed level-0 Unsat must be
        // ignored.  The loaded prelude `[¬p]` is satisfiable (p=false),
        // so the genuine verdict is Sat — the consult must fall through
        // to it rather than short-circuit to the trace's Unsat.
        let mut s = Solver::default();
        let p = Term::var("p", Type::bool_());
        let p_hash = atom_key_hash_u32(&p.to_string());
        s.aot_pool_terms = vec![p.clone()];
        s.aot_prelude_clauses =
            vec![vec![crate::cnf::Lit { atom: p, polarity: false }]];
        let mut trace =
            adsmt_jit::CdclTrace::new(adsmt_jit::GF2Snapshot::empty());
        // No guards.  Events that, if trusted, would claim Unsat.
        trace.events.push(adsmt_jit::CdclTraceEvent::Propagate {
            atom: p_hash,
            polarity: true,
            antecedent: -1,
        });
        trace
            .events
            .push(adsmt_jit::CdclTraceEvent::Conflict { learnt: vec![], lbd: 0 });
        s.set_loaded_jit_trace(trace);
        assert!(
            matches!(s.check_sat(), SatResult::Sat { .. }),
            "an empty-guard trace must not short-circuit a satisfiable query to Unsat"
        );
    }

    #[test]
    fn check_sat_consult_short_circuits_unsat_on_certified_contradiction() {
        // A contradictory prelude `[p] ∧ [¬p]` is Unsat for ANY query,
        // so trusting the trace's replayed Unsat is sound here
        // regardless of guard adequacy.  The `SkeletonShape(0)` guard
        // matches the live skeleton of the (unasserted) query, so the
        // consult fires and the replay short-circuits to Unsat.
        let mut s = Solver::default();
        let p = Term::var("p", Type::bool_());
        let p_hash = atom_key_hash_u32(&p.to_string());
        s.aot_pool_terms = vec![p.clone()];
        s.aot_prelude_clauses = vec![
            vec![crate::cnf::Lit { atom: p.clone(), polarity: true }],
            vec![crate::cnf::Lit { atom: p, polarity: false }],
        ];
        let mut trace =
            adsmt_jit::CdclTrace::new(adsmt_jit::GF2Snapshot::empty());
        trace
            .guards
            .push(adsmt_jit::JitGuard::SkeletonShape(adsmt_jit::SkeletonShape(0)));
        trace.events.push(adsmt_jit::CdclTraceEvent::Propagate {
            atom: p_hash,
            polarity: true,
            antecedent: 0,
        });
        trace
            .events
            .push(adsmt_jit::CdclTraceEvent::Conflict { learnt: vec![], lbd: 0 });
        s.set_loaded_jit_trace(trace);
        assert!(matches!(s.check_sat(), SatResult::Unsat { .. }));
    }

    #[test]
    fn check_sat_consult_falls_through_on_guard_miss() {
        // A `SkeletonShape` guard that does not match the live skeleton
        // is a miss; the consult must fall through to the full solve.
        // The loaded prelude `[¬p]` is satisfiable and the trace's
        // (inconsistent) Unsat-claiming events are never trusted —
        // verdict is Sat.
        let mut s = Solver::default();
        let p = Term::var("p", Type::bool_());
        let p_hash = atom_key_hash_u32(&p.to_string());
        s.aot_pool_terms = vec![p.clone()];
        s.aot_prelude_clauses =
            vec![vec![crate::cnf::Lit { atom: p, polarity: false }]];
        let mut trace =
            adsmt_jit::CdclTrace::new(adsmt_jit::GF2Snapshot::empty());
        trace.guards.push(adsmt_jit::JitGuard::SkeletonShape(
            adsmt_jit::SkeletonShape(0xdead_beef),
        ));
        trace.events.push(adsmt_jit::CdclTraceEvent::Propagate {
            atom: p_hash,
            polarity: true,
            antecedent: -1,
        });
        trace
            .events
            .push(adsmt_jit::CdclTraceEvent::Conflict { learnt: vec![], lbd: 0 });
        s.set_loaded_jit_trace(trace);
        assert!(
            matches!(s.check_sat(), SatResult::Sat { .. }),
            "a guard miss must fall through to the full solve (Sat), not trust the trace's Unsat"
        );
    }

    // §3.5.E GF(2) algebraic signature — the canonical-encoding +
    // monotone-soundness certificate that turns the verdict
    // short-circuit on.

    #[test]
    fn canonical_signature_is_clause_order_independent() {
        // The same formula must encode the same basis + atom→index map
        // regardless of clause order, so the recording process and the
        // replay process agree on the polynomials.
        use adsmt_theory_finite_field::reduction::reduce;
        let p = Term::var("p", Type::bool_());
        let q = Term::var("q", Type::bool_());
        let c_p = vec![crate::cnf::Lit { atom: p, polarity: true }];
        let c_q = vec![crate::cnf::Lit { atom: q, polarity: false }];
        let mut a = Solver::default();
        a.aot_prelude_clauses = vec![c_p.clone(), c_q.clone()];
        let mut b = Solver::default();
        b.aot_prelude_clauses = vec![c_q, c_p]; // reversed
        let sa = a.canonical_gf2_signature();
        let sb = b.canonical_gf2_signature();
        assert_eq!(
            sa.classes, sb.classes,
            "atom→index map must be order-independent"
        );
        // Mutual reduction to zero ⇒ the two bases generate the same
        // ideal (order-independent up to ideal equality).
        assert!(sa.basis.iter().all(|g| reduce(g, &sb.basis).is_zero()));
        assert!(sb.basis.iter().all(|g| reduce(g, &sa.basis).is_zero()));
    }

    #[test]
    fn jit_signature_certifies_unsat_replay_via_exact_match_alone() {
        // A trace stamped with the signature of a contradictory prelude,
        // carrying ONLY a level-0 `Conflict` (empty trail, so the
        // `level0_falsifies_prelude_clause` backstop CANNOT fire), is
        // trusted as Unsat purely via the algebraic certificate: the
        // recorded canonical GF(2) signature matches the live formula's
        // exactly, so the recorded Unsat verdict applies.
        let p = Term::var("p", Type::bool_());
        let mut rec = Solver::default();
        rec.aot_prelude_clauses = vec![
            vec![crate::cnf::Lit { atom: p.clone(), polarity: true }],
            vec![crate::cnf::Lit { atom: p.clone(), polarity: false }],
        ];
        let (sig, guards) = rec.jit_trace_signature();
        assert!(!sig.basis.is_empty());
        let mut trace = adsmt_jit::CdclTrace::new(sig);
        trace.guards = guards; // empty — signature is the certificate
        // ONLY a root conflict; no propagations ⇒ empty level-0 trail.
        trace
            .events
            .push(adsmt_jit::CdclTraceEvent::Conflict { learnt: vec![], lbd: 0 });

        let mut live = Solver::default();
        live.aot_pool_terms = vec![p.clone()];
        live.aot_prelude_clauses = vec![
            vec![crate::cnf::Lit { atom: p.clone(), polarity: true }],
            vec![crate::cnf::Lit { atom: p, polarity: false }],
        ];
        match live.replay_aot_cdcl_trace(&trace, &[]) {
            ReplayOutcome::Replayed { verdict: SatResult::Unsat { .. } } => {}
            other => panic!(
                "expected Replayed{{Unsat}} via algebraic monotonicity, got {other:?}"
            ),
        }
    }

    #[test]
    fn check_sat_consult_signature_miss_falls_through_to_sat() {
        // THE §3.5.E SOUNDNESS TEST: a trace recorded from a
        // contradictory prelude over `p`, loaded against a DIFFERENT,
        // satisfiable prelude over `q`. The signature's atom map
        // doesn't match the live formula, so ⟨recorded⟩ ⊆ ⟨live⟩ is NOT
        // established and the backstop can't fire (empty level-0 trail)
        // — the recorded Unsat must NOT be imported. Verdict = Sat.
        let p = Term::var("p", Type::bool_());
        let q = Term::var("q", Type::bool_());
        let mut rec = Solver::default();
        rec.aot_prelude_clauses = vec![
            vec![crate::cnf::Lit { atom: p.clone(), polarity: true }],
            vec![crate::cnf::Lit { atom: p, polarity: false }],
        ];
        let (sig, guards) = rec.jit_trace_signature();
        let mut trace = adsmt_jit::CdclTrace::new(sig);
        trace.guards = guards;
        trace
            .events
            .push(adsmt_jit::CdclTraceEvent::Conflict { learnt: vec![], lbd: 0 });

        let mut live = Solver::default();
        live.aot_pool_terms = vec![q.clone()];
        live.aot_prelude_clauses =
            vec![vec![crate::cnf::Lit { atom: q, polarity: true }]];
        live.set_loaded_jit_trace(trace);
        assert!(
            matches!(live.check_sat(), SatResult::Sat { .. }),
            "a signature that doesn't match the live formula must not import the recorded Unsat"
        );
    }

    #[test]
    fn check_sat_consult_trusts_signature_certified_unsat_end_to_end() {
        // The positive end-to-end: a §3.5.E trace (signature of the
        // contradictory prelude, no guards) loaded against the SAME
        // prelude short-circuits `check_sat` to Unsat through the
        // consult's algebraic certificate.
        let p = Term::var("p", Type::bool_());
        let mut rec = Solver::default();
        rec.aot_prelude_clauses = vec![
            vec![crate::cnf::Lit { atom: p.clone(), polarity: true }],
            vec![crate::cnf::Lit { atom: p.clone(), polarity: false }],
        ];
        let (sig, guards) = rec.jit_trace_signature();
        let mut trace = adsmt_jit::CdclTrace::new(sig);
        trace.guards = guards;
        trace
            .events
            .push(adsmt_jit::CdclTraceEvent::Conflict { learnt: vec![], lbd: 0 });

        let mut live = Solver::default();
        live.aot_pool_terms = vec![p.clone()];
        live.aot_prelude_clauses = vec![
            vec![crate::cnf::Lit { atom: p.clone(), polarity: true }],
            vec![crate::cnf::Lit { atom: p, polarity: false }],
        ];
        live.set_loaded_jit_trace(trace);
        assert!(matches!(live.check_sat(), SatResult::Unsat { .. }));
    }

    #[test]
    fn real_recorder_trace_replays_through_hash_atom_map() {
        // THE §3.5.J REGRESSION GUARD. Record a trace through the REAL
        // engine recorder (`CdclTracerSink` writes each atom as
        // `atom_key_hash_u32(term)`), then replay it. The pre-fix replay
        // indexed `aot_pool_terms[atom_hash]` — treating a content hash
        // as a pool position — so every recorder-produced trace
        // `diverged` → `GuardsPassed` → the consult never fired (verus
        // §3.5.J: the threshold never dropped). The hand-built unit
        // tests masked this by using small pool indices as atoms; this
        // test exercises the real recorder→finalize→replay round-trip.
        let p = Term::var("p", Type::bool_());

        // (1) RECORD: an unsat formula that hits a level-0 conflict,
        // through the live engine recorder.
        let mut rec = Solver::default();
        rec.start_jit_recording();
        rec.assert(p.clone());
        rec.assert(Term::mk_not(p.clone()).unwrap());
        assert!(matches!(rec.check_sat(), SatResult::Unsat { .. }));
        let tracer = rec.take_jit_recording().expect("recording was started");
        let (sig, guards) = rec.jit_trace_signature();
        let trace = tracer.finalize(sig, guards);
        assert!(
            !trace.events.is_empty(),
            "the recorded solve must carry events to replay"
        );
        assert!(
            !trace.signature.basis.is_empty(),
            "§3.5.E must stamp a non-empty signature for a non-trivial formula"
        );

        // (2) REPLAY against the SAME formula, delivered as an
        // `--aot-load`-shaped prelude (the §3.5.J shape: the canonical
        // signature is identical whether the formula arrived inline or
        // via the bank). Every recorded atom must resolve through the
        // live atom map (no divergence) and the exact signature match
        // must carry the recorded level-0 conflict to Unsat.
        let mut live = Solver::default();
        live.aot_pool_terms = vec![p.clone()];
        live.aot_prelude_clauses = vec![
            vec![crate::cnf::Lit { atom: p.clone(), polarity: true }],
            vec![crate::cnf::Lit { atom: p, polarity: false }],
        ];
        match live.replay_aot_cdcl_trace(&trace, &[]) {
            ReplayOutcome::Replayed { verdict: SatResult::Unsat { .. } } => {}
            other => panic!(
                "a real recorder trace must replay to Replayed{{Unsat}} \
                 (pre-fix: GuardsPassed via spurious divergence), got {other:?}"
            ),
        }
    }

    #[test]
    fn slim_trace_is_verdict_equivalent_to_full_and_tiny() {
        // §3.5.J slim-trace: a verdict-only trace (signature + synthetic
        // `[Restart, Conflict@0]`, no propagation stream) replays to the
        // SAME `Replayed{Unsat}` as a full recorder trace on the same
        // formula — via the exact-match route, which never reads the
        // dropped events. And it's tiny (2 events).
        let p = Term::var("p", Type::bool_());

        // Build a slim trace from a contradictory formula.
        let mut rec = Solver::default();
        rec.aot_prelude_clauses = vec![
            vec![crate::cnf::Lit { atom: p.clone(), polarity: true }],
            vec![crate::cnf::Lit { atom: p.clone(), polarity: false }],
        ];
        let slim = rec.build_slim_jit_trace();
        assert_eq!(
            slim.events.len(),
            2,
            "a slim trace carries only the terminal [Restart, Conflict]"
        );
        assert!(
            slim.signature_digest.is_some(),
            "a slim trace carries the §3.5.J clause-set digest certificate"
        );
        assert!(
            slim.signature.basis.is_empty(),
            "rc.34.3: a slim trace drops the megabyte GF(2) basis (digest replaces it)"
        );

        // Replay against the SAME formula (delivered as an --aot-load
        // prelude) — exact signature match + the synthetic root conflict
        // ⇒ Unsat, with no recorded propagations to resolve.
        let mut live = Solver::default();
        live.aot_pool_terms = vec![p.clone()];
        live.aot_prelude_clauses = vec![
            vec![crate::cnf::Lit { atom: p.clone(), polarity: true }],
            vec![crate::cnf::Lit { atom: p, polarity: false }],
        ];
        match live.replay_aot_cdcl_trace(&slim, &[]) {
            ReplayOutcome::Replayed { verdict: SatResult::Unsat { .. } } => {}
            other => panic!(
                "a slim trace must replay to Replayed{{Unsat}} on a matching \
                 formula (exact-match route), got {other:?}"
            ),
        }

        // And a slim trace whose signature does NOT match the live
        // formula must NOT short-circuit (no backstop reliance — it
        // carries a signature, so the backstop is gated off).
        let q = Term::var("q", Type::bool_());
        let mut other_live = Solver::default();
        other_live.aot_pool_terms = vec![q.clone()];
        other_live.aot_prelude_clauses =
            vec![vec![crate::cnf::Lit { atom: q, polarity: true }]];
        assert!(
            !matches!(
                other_live.replay_aot_cdcl_trace(&slim, &[]),
                ReplayOutcome::Replayed { verdict: SatResult::Unsat { .. } }
            ),
            "a slim trace must not import its Unsat into a non-matching formula"
        );
    }

    #[test]
    fn jit_trace_digest_is_clause_order_independent_and_formula_sensitive() {
        // §3.5.J — the canonical clause-set digest is the exact-match
        // certificate: equal for the same formula regardless of clause
        // order, and distinct for a different formula.
        let p = Term::var("p", Type::bool_());
        let q = Term::var("q", Type::bool_());
        let cp = vec![crate::cnf::Lit { atom: p.clone(), polarity: true }];
        let cq = vec![crate::cnf::Lit { atom: q.clone(), polarity: false }];

        let mut a = Solver::default();
        a.aot_prelude_clauses = vec![cp.clone(), cq.clone()];
        let mut b = Solver::default();
        b.aot_prelude_clauses = vec![cq, cp]; // reversed
        assert_eq!(
            a.jit_trace_digest(),
            b.jit_trace_digest(),
            "the digest must be clause-order-independent"
        );

        let mut c = Solver::default();
        c.aot_prelude_clauses =
            vec![vec![crate::cnf::Lit { atom: p, polarity: true }]]; // drop the q clause
        assert_ne!(
            a.jit_trace_digest(),
            c.jit_trace_digest(),
            "a different formula must yield a different digest"
        );
    }

    #[test]
    fn clause_fold_is_an_exact_multiset_homomorphism() {
        // rc.34.4 — the core invariant the incremental digest rests on:
        // `combine(fold(P), fold(Q)) == fold(P ⊎ Q)`, exactly (not just
        // the final digest). Order of the two halves doesn't matter
        // either (the group is abelian).
        let p = Term::var("p", Type::bool_());
        let q = Term::var("q", Type::bool_());
        let r = Term::var("r", Type::bool_());
        let cp = vec![crate::cnf::Lit { atom: p, polarity: true }];
        let cq = vec![crate::cnf::Lit { atom: q, polarity: false }];
        let cr = vec![crate::cnf::Lit { atom: r, polarity: true }];
        let prelude = vec![cp, cq];
        let query = vec![cr];

        let inc = combine_fold(
            clause_set_fold(prelude.iter()),
            clause_set_fold(query.iter()),
        );
        let whole: Vec<crate::cnf::Clause> =
            prelude.iter().chain(query.iter()).cloned().collect();
        assert_eq!(inc, clause_set_fold(whole.iter()));
        assert_eq!(
            portable_algebraic_aotjit::fold_to_digest(inc),
            portable_algebraic_aotjit::fold_to_digest(clause_set_fold(whole.iter())),
        );
        // Abelian: swapping the two folds is identical.
        assert_eq!(
            inc,
            combine_fold(clause_set_fold(query.iter()), clause_set_fold(prelude.iter())),
        );
    }

    #[test]
    fn engine_digest_matches_portable_over_same_atom_names() {
        // The extraction-boundary contract (Phase 2 α): the engine's
        // clause-set-fold digest helpers now delegate to
        // `portable-algebraic-aotjit`, and a from-scratch portable
        // computation over the same `(atom.to_string(), polarity)`
        // clause views is byte-identical — so every baked `.luart`
        // bank fold + recorded `.lutrace` `signature_digest` stays
        // valid across the extraction (wire-compatible).
        let p = Term::var("p", Type::bool_());
        let q = Term::var("q", Type::bool_());
        let r = Term::var("r", Type::bool_());
        let clauses: Vec<crate::cnf::Clause> = vec![
            vec![
                crate::cnf::Lit { atom: p, polarity: true },
                crate::cnf::Lit { atom: q, polarity: false },
            ],
            vec![crate::cnf::Lit { atom: r, polarity: true }],
        ];

        // Engine path (internally delegates to the portable crate).
        let engine_fold = clause_set_fold(clauses.iter());
        let engine_digest = portable_algebraic_aotjit::fold_to_digest(engine_fold);

        // Direct portable path over the same atom names.
        let names: Vec<Vec<(String, bool)>> = clauses
            .iter()
            .map(|c| {
                c.iter()
                    .map(|l| (l.atom.to_string(), l.polarity))
                    .collect()
            })
            .collect();
        let portable_fold = portable_algebraic_aotjit::clause_set_fold(
            names
                .iter()
                .map(|c| c.iter().map(|(n, pol)| (n.as_str(), *pol))),
        );
        let portable_digest = portable_algebraic_aotjit::fold_to_digest(portable_fold);

        assert_eq!(
            engine_fold, portable_fold,
            "the clause-set fold must equal the portable crate's exactly"
        );
        assert_eq!(
            engine_digest, portable_digest,
            "the 32-byte digest must match the portable crate byte-for-byte"
        );
    }

    #[test]
    fn jit_trace_digest_incremental_equals_whole_formula() {
        // rc.34.4 — the live digest computed from the precomputed
        // prelude fold + the per-query delta must be byte-identical to
        // a from-scratch fold over the whole prelude∪query multiset.
        let p = Term::var("p", Type::bool_());
        let q = Term::var("q", Type::bool_());
        let r = Term::var("r", Type::bool_());
        let cp = vec![crate::cnf::Lit { atom: p, polarity: true }];
        let cq = vec![crate::cnf::Lit { atom: q, polarity: false }];
        let prelude = vec![cp, cq];

        let mut s = Solver::default();
        s.aot_prelude_clauses = prelude.clone();
        s.aot_prelude_clause_fold = Some(clause_set_fold(prelude.iter()));
        s.assert(r); // query delta: (assert r)

        // Reference: prelude ⊎ flatten(query), folded from scratch.
        let mut whole = prelude.clone();
        for t in s.all_assertions() {
            if let Some(cs) = crate::cnf::flatten_to_clauses(&t) {
                whole.extend(cs);
            }
        }
        assert_eq!(
            s.jit_trace_digest(),
            portable_algebraic_aotjit::fold_to_digest(clause_set_fold(whole.iter())),
        );
    }

    #[test]
    fn jit_trace_digest_counts_cached_prelude_once_not_twice() {
        // rc.34.4 — the real §3.5 flow: `with_aot_cdcl` puts the prelude
        // into BOTH the assertion ledger AND `aot_prelude_clauses`. The
        // digest must fold it exactly once (the per-query pass skips
        // assertion `Term`s already in the cache), so it equals the
        // digest of the same formula with the prelude supplied only via
        // the cache. If the prelude were double-counted these would
        // differ.
        let p = Term::var("p", Type::bool_());
        let q = Term::var("q", Type::bool_());
        let cp = vec![crate::cnf::Lit { atom: p.clone(), polarity: true }];

        let mut a = Solver::default();
        a.aot_prelude_clauses = vec![cp.clone()];
        a.aot_prelude_clause_fold = Some(clause_set_fold(a.aot_prelude_clauses.iter()));
        a.aot_prelude_term_set.insert(p.clone());
        a.assert(p); // prelude assertion — must be skipped, not re-folded
        a.assert(q.clone()); // query delta

        let mut b = Solver::default();
        b.aot_prelude_clauses = vec![cp];
        b.aot_prelude_clause_fold = Some(clause_set_fold(b.aot_prelude_clauses.iter()));
        b.assert(q); // query delta only; prelude solely from the cache

        assert_eq!(
            a.jit_trace_digest(),
            b.jit_trace_digest(),
            "a cached prelude term must be folded once, not double-counted",
        );
    }

    #[test]
    fn precomputed_prelude_fold_matches_recompute() {
        // rc.34.4 — using the precomputed `aot_prelude_clause_fold`
        // must yield the same digest as recomputing the prelude fold
        // from `aot_prelude_clauses` on the fly (the bank-stored value
        // is an `O(1)` stand-in for the `O(prelude)` recompute).
        let p = Term::var("p", Type::bool_());
        let q = Term::var("q", Type::bool_());
        let prelude = vec![
            vec![crate::cnf::Lit { atom: p, polarity: true }],
            vec![crate::cnf::Lit { atom: q, polarity: false }],
        ];
        let mut with_precompute = Solver::default();
        with_precompute.aot_prelude_clauses = prelude.clone();
        with_precompute.aot_prelude_clause_fold = Some(clause_set_fold(prelude.iter()));

        let mut without = Solver::default();
        without.aot_prelude_clauses = prelude;
        without.aot_prelude_clause_fold = None; // forces the on-the-fly recompute

        assert_eq!(with_precompute.jit_trace_digest(), without.jit_trace_digest());
    }

    #[test]
    fn restore_cdcl_state_into_picks_up_or_recomputes_prelude_fold() {
        // rc.34.4 — the load side prefers the bank's stored fold and
        // falls back to recomputing it when the bank predates the v1.3
        // field.
        let p = Term::var("p", Type::bool_());
        let pool = vec![p];
        let mut section = adsmt_aot::CdclSection::empty([0u8; 32], 0);
        section.clauses.push(adsmt_aot::CdclClause { lits: vec![(0, true)] });

        // No stored fold → recompute from the reconstructed clauses.
        section.prelude_clause_fold = None;
        let mut s = Solver::default();
        s.restore_cdcl_state_into(&section, &pool);
        assert_eq!(
            s.aot_prelude_clause_fold,
            Some(clause_set_fold(s.aot_prelude_clauses.iter())),
        );

        // Stored fold → used verbatim.
        section.prelude_clause_fold = Some(([9u8; 32], 5));
        let mut s2 = Solver::default();
        s2.restore_cdcl_state_into(&section, &pool);
        assert_eq!(s2.aot_prelude_clause_fold, Some(([9u8; 32], 5)));
    }

    #[test]
    fn digest_trace_short_circuits_unsat_without_the_gf2_basis() {
        // §3.5.J rc.34.3: a digest-carrying trace (no GF(2) basis at all)
        // short-circuits to Unsat on a matching formula — the consult
        // never computes the polynomial signature, only the cheap digest.
        let p = Term::var("p", Type::bool_());
        let mut rec = Solver::default();
        rec.aot_prelude_clauses = vec![
            vec![crate::cnf::Lit { atom: p.clone(), polarity: true }],
            vec![crate::cnf::Lit { atom: p.clone(), polarity: false }],
        ];
        // A digest-only trace: empty signature + the digest + a terminal
        // root conflict (what `build_slim_jit_trace` produces).
        let mut trace = adsmt_jit::CdclTrace::new(adsmt_jit::GF2Snapshot::empty())
            .with_signature_digest(rec.jit_trace_digest());
        trace.events.push(adsmt_jit::CdclTraceEvent::Restart);
        trace
            .events
            .push(adsmt_jit::CdclTraceEvent::Conflict { learnt: vec![], lbd: 0 });
        assert!(trace.signature.basis.is_empty());

        let mut live = Solver::default();
        live.aot_pool_terms = vec![p.clone()];
        live.aot_prelude_clauses = vec![
            vec![crate::cnf::Lit { atom: p.clone(), polarity: true }],
            vec![crate::cnf::Lit { atom: p, polarity: false }],
        ];
        match live.replay_aot_cdcl_trace(&trace, &[]) {
            ReplayOutcome::Replayed { verdict: SatResult::Unsat { .. } } => {}
            other => panic!("digest trace must replay to Unsat, got {other:?}"),
        }
    }

    #[test]
    fn digest_trace_short_circuits_via_precomputed_prelude_atom_map() {
        // rc.34.5 — the same digest short-circuit, but driven through the
        // chained (precomputed prelude base + per-query) atom resolver
        // instead of the full whole-formula rebuild. Same Unsat verdict,
        // proving the `aot_prelude_method` Some-arm path is sound.
        let p = Term::var("p", Type::bool_());
        let mut rec = Solver::default();
        rec.aot_prelude_clauses = vec![
            vec![crate::cnf::Lit { atom: p.clone(), polarity: true }],
            vec![crate::cnf::Lit { atom: p.clone(), polarity: false }],
        ];
        let trace = rec.build_slim_jit_trace();

        let mut live = Solver::default();
        live.aot_pool_terms = vec![p.clone()];
        live.aot_prelude_clauses = vec![
            vec![crate::cnf::Lit { atom: p.clone(), polarity: true }],
            vec![crate::cnf::Lit { atom: p, polarity: false }],
        ];
        // Precompute the prelude method (what `set_loaded_jit_trace`
        // does on trace install); the consult must now take the
        // `replay_hybrid` Some-arm.
        live.aot_prelude_method = Some(live.build_prelude_method());

        match live.replay_aot_cdcl_trace(&trace, &[]) {
            ReplayOutcome::Replayed { verdict: SatResult::Unsat { .. } } => {}
            other => panic!("chained-resolver consult must replay to Unsat, got {other:?}"),
        }
    }

    #[test]
    fn prelude_atom_map_is_built_only_when_a_trace_is_installed() {
        // rc.34.5 — the prelude replay atom map is dead weight without a
        // trace (only `replay_events` reads it), so a bare `--aot-load`
        // must NOT build it; installing a trace is what builds it. (The
        // first rc.34.5 cut built it eagerly in `with_aot_cdcl`, which
        // taxed the AOT-only `verify-adsmt-fast` path with a
        // prelude-scale build it never used — verus-fork's regression.)
        let p = Term::var("p", Type::bool_());
        let mut s = Solver::default();
        s.aot_pool_terms = vec![p.clone()];
        s.aot_prelude_clauses =
            vec![vec![crate::cnf::Lit { atom: p.clone(), polarity: true }]];
        // Bank loaded but no trace → no precomputed method (AOT-only path).
        assert!(
            s.aot_prelude_method.is_none(),
            "a bare --aot-load must not build the prelude method"
        );
        // Installing a trace builds it, over the prelude base.
        let trace = s.build_slim_jit_trace();
        s.set_loaded_jit_trace(trace);
        let method = s
            .aot_prelude_method
            .as_ref()
            .expect("installing a trace must build the prelude method");
        assert!(
            method.resolve(atom_key_hash_u32(&p.to_string())).is_some(),
            "the prelude method must resolve the prelude atom p"
        );
    }

    #[test]
    fn query_atom_map_skips_prelude_and_chained_resolver_matches_full() {
        // rc.34.5 — `query_atom_map` carries ONLY the per-query atoms
        // (prelude assertion terms are skipped — they live in the base),
        // and the chained `query ∪ base` resolver resolves every atom
        // identically to the full whole-formula `live_atom_map`. So the
        // consult's `diverged`/`root_conflict` are unchanged while the
        // per-consult work drops to O(query).
        let p = Term::var("p", Type::bool_());
        let q = Term::var("q", Type::bool_());
        let mut s = Solver::default();
        s.aot_pool_terms = vec![p.clone()];
        s.aot_prelude_clauses =
            vec![vec![crate::cnf::Lit { atom: p.clone(), polarity: true }]];
        s.aot_prelude_term_set.insert(p.clone());
        s.assert(p.clone()); // prelude assertion present at "load"
        let base = s.live_atom_map().0; // load-time snapshot = prelude only
        s.assert(q.clone()); // now add the per-query assertion

        let (qmap, _coll) = s.query_atom_map(&base);
        let hp = atom_key_hash_u32(&p.to_string());
        let hq = atom_key_hash_u32(&q.to_string());
        assert!(
            qmap.contains_key(&hq),
            "per-query atom q must land in the query map"
        );
        assert!(
            !qmap.contains_key(&hp),
            "prelude atom p must NOT be duplicated into the query map"
        );

        // The chained resolver resolves every atom the full rebuild does.
        let (full, _) = s.live_atom_map();
        let chained = |i: u32| qmap.get(&i).or_else(|| base.get(&i)).cloned();
        for (k, v) in &full {
            assert_eq!(
                chained(*k).as_ref(),
                Some(v),
                "atom {k} must resolve identically through the chain"
            );
        }
        assert_eq!(chained(hp), Some(p));
        assert_eq!(chained(hq), Some(q));
    }

    // §1.1 / §1.2 — dump_cdcl_state + aot_cdcl_state cache.

    #[test]
    fn dump_cdcl_state_empty_solver_produces_empty_clauses_and_state() {
        let s = Solver::default();
        let (clauses, state, had_opaque) = s.dump_cdcl_state();
        assert!(clauses.is_empty());
        assert!(state.trail.is_empty());
        assert!(!had_opaque);
    }

    #[test]
    fn dump_cdcl_state_after_assert_propagates_unit() {
        // (assert p) → 1-literal clause → root-level trail entry.
        let mut s = Solver::default();
        let p = Term::var("p", Type::bool_());
        s.assert(p.clone());
        let (clauses, state, had_opaque) = s.dump_cdcl_state();
        assert_eq!(clauses.len(), 1);
        assert_eq!(state.trail.len(), 1);
        assert_eq!(state.trail[0].atom, p);
        assert!(state.trail[0].polarity);
        assert!(!had_opaque);
    }

    #[test]
    fn aot_cdcl_state_returns_none_without_with_aot_cdcl() {
        let s = Solver::default();
        assert!(s.aot_cdcl_state().is_none());
    }

    #[test]
    fn start_take_jit_recording_round_trips() {
        let mut s = Solver::default();
        assert!(s.take_jit_recording().is_none());
        s.start_jit_recording();
        let drained = s.take_jit_recording().expect("recording was started");
        assert!(drained.is_empty());
    }

    // §3.2 — JIT registry integration.

    #[test]
    fn jit_registry_defaults_to_none() {
        let s = Solver::default();
        assert!(s.jit_registry().is_none());
    }

    #[test]
    fn jit_tracer_captures_propagate_events_on_sat_check() {
        // (assert p) + (assert (or p q)) → SAT.  The recording
        // cdcl variant should surface at least one Propagate
        // event for `p` along the way.
        let mut s = Solver::default();
        let p = Term::var("p", Type::bool_());
        let q = Term::var("q", Type::bool_());
        s.assert(p);
        s.assert(Term::mk_or(
            Term::var("p", Type::bool_()),
            q,
        ).unwrap());
        s.start_jit_recording();
        let _ = s.check_sat();
        let tracer = s.take_jit_recording().expect("recording was started");
        assert!(
            !tracer.is_empty(),
            "tracer should record at least one propagate / decide event"
        );
        // At least one event should be a Propagate (root-level
        // unit-clause assignment for `p`).
        assert!(
            tracer
                .clone()
                .finalize(adsmt_jit::GF2Snapshot::empty(), vec![])
                .events
                .iter()
                .any(|e| matches!(e, adsmt_jit::CdclTraceEvent::Propagate { .. })),
            "tracer should record at least one Propagate event",
        );
    }

    #[cfg(any(target_arch = "x86_64", target_arch = "aarch64", target_arch = "riscv64"))]
    #[test]
    fn start_jit_caching_then_register_trace_returns_kernel_id() {
        let mut s = Solver::default();
        // Inactive registry — registration is a no-op.
        let trace = adsmt_jit::Trace::new(
            adsmt_jit::SkeletonShape(0xc0de),
            vec![],
            0,
        );
        let id_when_inactive = s.register_jit_trace(trace.clone()).unwrap();
        assert!(id_when_inactive.is_none());
        // Active registry — returns the assigned id.
        s.start_jit_caching();
        let id_when_active = s
            .register_jit_trace(trace)
            .expect("x86_64 noop emit must succeed");
        assert_eq!(id_when_active, Some(0));
        let registry = s.jit_registry().expect("registry was started");
        assert_eq!(registry.cached_traces(), 1);
        assert_eq!(registry.compiled_kernels(), 1);
    }

    // === rc.27 (S.1/S.3) — soundness: an opaque (un-flattenable)
    // assertion must never mask a contradiction into `sat` ===

    /// verus-fork rc.26 retry P0 reproducer: an OR-of-AND assert
    /// (`(=> P (and Q R))`, which the v0.3 CNF flattener returns
    /// `None` for) co-occurring with `(assert false)` must be
    /// `Unsat`, not `Sat`.  Pre-rc.27 the `None` arm abandoned the
    /// clause accumulator (empty clause included) and re-routed
    /// through the theory path, which ignores propositional
    /// `false` → unsound `sat`.
    #[test]
    fn opaque_assert_does_not_mask_false_into_sat() {
        let bool_ = Type::bool_();
        let p = Term::var("P", bool_.clone());
        let q = Term::var("Q", bool_.clone());
        let r = Term::var("R", bool_);
        // (=> P (and Q R)) — nested OR-of-AND, opaque to the flattener.
        let or_of_and = Term::mk_imp(
            p,
            Term::mk_and(q, r).unwrap(),
        )
        .unwrap();
        let mut s = Solver::new();
        s.assert(or_of_and);
        s.assert(Term::false_const());
        assert!(
            matches!(s.check_sat(), SatResult::Unsat { .. }),
            "asserting false alongside an opaque OR-of-AND must be unsat"
        );
    }

    /// rc.29 (S.2) — `(or P (and Q R))` was reported `Unknown` at
    /// rc.27 (sound but incomplete: the OR-of-AND was opaque to the
    /// flattener).  With the Tseitin transform it now flattens and
    /// the genuinely-satisfiable formula resolves to `Sat`
    /// (e.g. P = true).  This is the completeness win — what was
    /// `Unknown` is now the correct definite verdict.
    #[test]
    fn or_of_and_alone_is_sat_via_tseitin() {
        let bool_ = Type::bool_();
        let p = Term::var("P", bool_.clone());
        let q = Term::var("Q", bool_.clone());
        let r = Term::var("R", bool_);
        let or_of_and = Term::mk_or(p, Term::mk_and(q, r).unwrap()).unwrap();
        let mut s = Solver::new();
        s.assert(or_of_and);
        assert!(
            matches!(s.check_sat(), SatResult::Sat { .. }),
            "(or P (and Q R)) is satisfiable; Tseitin (S.2) resolves it to Sat, not Unknown"
        );
    }

    /// rc.29 (S.2) — the verus-fork canonical completeness witness:
    /// `(or (and P (not P)) (and P (not P)))` is structurally unsat
    /// (a contradiction buried inside an OR-of-AND with no companion
    /// flattenable `false`).  Pre-rc.29 this was `Unknown` (z3:
    /// `unsat`); the Tseitin aux makes the buried contradiction reach
    /// the SAT solve and resolve to `Unsat`.
    #[test]
    fn or_of_and_buried_contradiction_is_unsat() {
        let bool_ = Type::bool_();
        let p = Term::var("P", bool_);
        let pnp = || Term::mk_and(p.clone(), Term::mk_not(p.clone()).unwrap()).unwrap();
        let witness = Term::mk_or(pnp(), pnp()).unwrap();
        let mut s = Solver::new();
        s.assert(witness);
        assert!(
            matches!(s.check_sat(), SatResult::Unsat { .. }),
            "a contradiction buried in an OR-of-AND must resolve to Unsat via Tseitin (S.2)"
        );
    }

    /// Property-style guard: `false` asserted alongside an
    /// arbitrary (here: satisfiable, flattenable) prefix is unsat.
    #[test]
    fn false_alongside_satisfiable_prefix_is_unsat() {
        let bool_ = Type::bool_();
        let p = Term::var("P", bool_.clone());
        let q = Term::var("Q", bool_);
        let mut s = Solver::new();
        s.assert(Term::mk_or(p, q).unwrap()); // satisfiable
        s.assert(Term::false_const());
        assert!(matches!(s.check_sat(), SatResult::Unsat { .. }));
    }

    /// rc.28 (S.1-AOT) — the AOT-load analogue of
    /// `opaque_assert_does_not_mask_false_into_sat`.  A baked
    /// prelude whose flattenable subset contains the empty clause
    /// (the `(assert false)` / `(assert (not true))` contradiction)
    /// must reach the seeded CDCL solve and produce `Unsat` — the
    /// pre-rc.28 `restore_cdcl_state_into` swallowed the empty
    /// clause via a blanket `if !lits.is_empty()`, which is exactly
    /// the verus-fork-reported `sat`-for-unsat AOT soundness gap.
    #[test]
    fn restored_empty_clause_is_kept_and_yields_unsat() {
        // A baked section carrying a single *genuine* empty clause.
        let mut section = adsmt_aot::CdclSection::empty([0u8; 32], 0);
        section.clauses.push(adsmt_aot::CdclClause { lits: Vec::new() });
        let mut s = Solver::new();
        // No pool atoms needed — the empty clause references none.
        s.restore_cdcl_state_into(&section, &[]);
        assert_eq!(
            s.aot_prelude_clauses().len(),
            1,
            "the genuine empty clause must survive restore, not be dropped"
        );
        assert!(
            s.aot_prelude_clauses()[0].is_empty(),
            "the surviving clause is the empty (contradiction) clause"
        );
        // With the empty clause prepended, any check is unsat.
        assert!(
            matches!(s.check_sat(), SatResult::Unsat { .. }),
            "a baked empty clause must make --aot-load report unsat"
        );
    }

    /// rc.28 (S.1-AOT) — the AOT-load analogue of
    /// `opaque_assert_alone_is_unknown_not_sat`.  When the baked
    /// prelude dropped an opaque assertion (`had_opaque`), a later
    /// theory `Sat` on load must downgrade to `Unknown`, never
    /// `Sat` — mirroring the baseline `had_opaque` discipline.
    #[test]
    fn restored_had_opaque_downgrades_sat_to_unknown() {
        let mut section = adsmt_aot::CdclSection::empty([0u8; 32], 0);
        section.had_opaque = true; // bake-time dropped an opaque assert
        let mut s = Solver::new();
        s.restore_cdcl_state_into(&section, &[]);
        // No clauses, no contradiction — theory would say Sat, but
        // the opaque drop forces Unknown.
        assert!(
            matches!(s.check_sat(), SatResult::Unknown { .. }),
            "a baked opaque assertion must not be reported sat under --aot-load"
        );
    }

    // ── #N5 — conflict-core learning ────────────────────────────────
    //
    // `minimize_conflict_core` shrinks a theory-infeasible assignment
    // before its negation becomes a blocking clause. The clause must
    // stay THEORY-VALID: a core that dropped a participating literal
    // would block satisfiable assignments, i.e. a false `unsat`. These
    // pin both directions — that it does shrink, and that it refuses to
    // shrink past the truth.

    /// `x = 5 ∧ x = 6` conflicts on its own; five unrelated literals
    /// riding along must be dropped, because the shorter clause is what
    /// subsumes the 2⁵ assignments they span.
    #[test]
    fn a_core_drops_the_literals_that_did_not_participate() {
        let mut s = Solver::new();
        let x = Term::var("x", int_ty());
        let mut lits = vec![
            (Term::mk_eq(x.clone(), int_lit("5")).unwrap(), true),
            (Term::mk_eq(x, int_lit("6")).unwrap(), true),
        ];
        for n in 0..5 {
            let y = Term::var(&format!("y{n}"), int_ty());
            lits.push((cmp(">", y, int_lit("0")), true));
        }
        let n = lits.len();
        let core = s.minimize_conflict_core(&lits, n, 64, None);
        assert!(core.len() < n, "the bystanders must not be in the clause");
        assert!(
            core.len() >= 2,
            "both halves of the contradiction are needed: {core:?}"
        );
    }

    /// THE SOUNDNESS PIN, stated as the property that matters: whatever
    /// the minimizer returns must STILL be theory-infeasible. If it is
    /// not, its negation is not a theory-valid clause and the refinement
    /// loop can conclude a false `unsat`.
    #[test]
    fn a_returned_core_is_still_infeasible() {
        let mut s = Solver::new();
        let x = Term::var("x", int_ty());
        let lits = vec![
            (cmp(">", x.clone(), int_lit("0")), true),
            (cmp("<", x.clone(), int_lit("10")), true),
            (Term::mk_eq(x.clone(), int_lit("5")).unwrap(), true),
            (Term::mk_eq(x, int_lit("6")).unwrap(), true),
        ];
        let core = s.minimize_conflict_core(&lits, lits.len(), 64, None);
        s.theories.reset();
        assert!(
            matches!(
                dpllt::run_once_with_deadline(&mut s.theories, &core, None),
                LoopOutcome::Unsat { .. }
            ),
            "the core must reproduce the conflict, else its negation is not valid"
        );
    }

    /// ANTI-OVER-MINIMIZATION. Here EVERY literal participates:
    /// `x > 0`, `x < 10` and `x = 20` are pairwise satisfiable, and only
    /// the trio `x < 10` + `x = 20` conflicts. Dropping a needed literal
    /// would be the false-`unsat` direction, so the core keeps what the
    /// re-check says it must.
    #[test]
    fn a_needed_literal_is_never_dropped() {
        let mut s = Solver::new();
        let x = Term::var("x", int_ty());
        let lits = vec![
            (cmp("<", x.clone(), int_lit("10")), true),
            (Term::mk_eq(x, int_lit("20")).unwrap(), true),
        ];
        let core = s.minimize_conflict_core(&lits, lits.len(), 64, None);
        assert_eq!(core.len(), 2, "neither half alone is a conflict: {core:?}");
    }

    /// The prefix is free: literals broadcast AFTER the conflict fired
    /// never reached a theory, so they are excluded with no re-check at
    /// all — budget 0 still shrinks.
    #[test]
    fn the_asserted_prefix_costs_no_budget() {
        let mut s = Solver::new();
        let x = Term::var("x", int_ty());
        let lits = vec![
            (Term::mk_eq(x.clone(), int_lit("5")).unwrap(), true),
            (Term::mk_eq(x, int_lit("6")).unwrap(), true),
            (cmp(">", Term::var("z", int_ty()), int_lit("0")), true),
        ];
        let core = s.minimize_conflict_core(&lits, 2, 0, None);
        assert_eq!(core.len(), 2, "budget 0 keeps exactly the prefix");
    }

    /// A zero-length prefix would make the blocking clause EMPTY, which
    /// is an immediate false `unsat`. The whole model is returned
    /// instead — longer, weaker, sound.
    #[test]
    fn a_zero_prefix_falls_back_to_the_whole_model() {
        let mut s = Solver::new();
        let x = Term::var("x", int_ty());
        let lits = vec![
            (Term::mk_eq(x.clone(), int_lit("5")).unwrap(), true),
            (Term::mk_eq(x, int_lit("6")).unwrap(), true),
        ];
        let core = s.minimize_conflict_core(&lits, 0, 64, None);
        assert_eq!(core.len(), 2, "never emit the empty clause");
    }

    /// END TO END, the direction that would break first: a SATISFIABLE
    /// formula whose boolean models include theory-infeasible ones. The
    /// refinement loop runs and learns cores; an over-eager core would
    /// block the satisfying assignment too and report `unsat`.
    #[test]
    fn core_learning_does_not_fabricate_an_unsat() {
        let mut s = Solver::new();
        let x = Term::var("x", int_ty());
        // (x = 1 ∨ x = 2) ∧ (x = 2 ∨ x = 3) — satisfied by x = 2.
        let e1 = Term::mk_eq(x.clone(), int_lit("1")).unwrap();
        let e2 = Term::mk_eq(x.clone(), int_lit("2")).unwrap();
        let e3 = Term::mk_eq(x, int_lit("3")).unwrap();
        s.assert(Term::mk_or(e1, e2.clone()).unwrap());
        s.assert(Term::mk_or(e2, e3).unwrap());
        assert!(
            !matches!(s.check_sat(), SatResult::Unsat { .. }),
            "x = 2 satisfies both clauses — reporting unsat is the fabricated proof"
        );
    }
}
