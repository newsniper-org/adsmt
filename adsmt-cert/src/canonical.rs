//! Canonical certificate data structures.
//!
//! A [`Certificate`] is a list of named [`Step`]s culminating in a
//! distinguished conclusion. Each step references prior steps by
//! [`StepId`] and carries the resulting [`Sequent`] so an independent
//! checker can verify the step locally without re-running the kernel.

use std::sync::Arc;

use adsmt_core::{Term, Theorem, TyVar, Type, Var};

use crate::witness::{InstanceWitness, TheoryWitness};

/// Identifier referring to a previously emitted step within a certificate.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct StepId(pub u32);

impl StepId {
    pub fn as_str_prefixed(self) -> String {
        format!("s{}", self.0)
    }
}

/// A sequent `Γ ⊢ φ`. Mirrors [`Theorem`] but is publicly constructable
/// because certificate data is untrusted by definition — the checker
/// re-verifies each step.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Sequent {
    pub hyps: Vec<Term>,
    pub concl: Term,
}

impl Sequent {
    pub fn from_theorem(t: &Theorem) -> Self {
        Self { hyps: t.hyps().to_vec(), concl: t.concl().clone() }
    }
}

impl From<&Theorem> for Sequent {
    fn from(t: &Theorem) -> Self { Self::from_theorem(t) }
}

/// Source position recorded alongside a cert step.
///
/// 1-based line / column, matching what most parsers (and editors)
/// report. `None` for cert steps that have no natural source
/// position — internal kernel applications, theory deductions, etc.
#[derive(Copy, Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct SourceLoc {
    pub line: u32,
    pub column: u32,
}

impl SourceLoc {
    pub const fn new(line: u32, column: u32) -> Self {
        Self { line, column }
    }
}

/// Cross-ITP family of classical axioms (D4 = δ in the design
/// discussion). Each variant maps to a precise per-ITP module
/// (Rocq `Classical_Prop`, Lean `Classical.em`, Isabelle no-op,
/// etc.) by per-backend table in `prover_emit`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum ClassicalModuleFamily {
    /// Propositional classical reasoning (LEM, NNPP). Rocq:
    /// `Classical_Prop`. Lean: built-in `Classical.em`. Isabelle:
    /// no-op (`Main` is classical).
    Propositional,
    /// Predicate-level classical reasoning. Rocq:
    /// `Classical_Pred_Type`. Lean: limited via `Classical.choice`.
    /// Isabelle: no-op.
    Predicate,
    /// Hilbert ε / classical choice. Rocq: `ClassicalEpsilon`.
    /// Lean: `Classical.choice`. Isabelle: no-op.
    Choice,
    /// Functional extensionality. Rocq:
    /// `FunctionalExtensionality`. Lean: `funext`. Isabelle:
    /// no-op.
    FunExt,
}

/// A set of [`ClassicalModuleFamily`] values, kept as a small
/// sorted-deduplicated `Vec` for stable comparison and emit
/// determinism.
#[derive(Clone, Debug, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
// Serialize/deserialize as a bare list; `from` routes through
// `FromIterator` so a deserialized set is re-sorted and
// deduplicated, preserving the canonical-order invariant against
// untrusted JSON.
#[serde(from = "Vec<ClassicalModuleFamily>", into = "Vec<ClassicalModuleFamily>")]
pub struct ClassicalSet {
    members: Vec<ClassicalModuleFamily>,
}

impl From<Vec<ClassicalModuleFamily>> for ClassicalSet {
    fn from(v: Vec<ClassicalModuleFamily>) -> Self {
        ClassicalSet::from_iter(v)
    }
}

impl From<ClassicalSet> for Vec<ClassicalModuleFamily> {
    fn from(s: ClassicalSet) -> Self {
        s.members
    }
}

impl FromIterator<ClassicalModuleFamily> for ClassicalSet {
    /// Construct from an iterable. Duplicates are removed and the
    /// result is kept in a canonical order.
    fn from_iter<I: IntoIterator<Item = ClassicalModuleFamily>>(iter: I) -> Self {
        let mut members: Vec<ClassicalModuleFamily> = iter.into_iter().collect();
        members.sort_by_key(family_sort_key);
        members.dedup();
        Self { members }
    }
}

impl IntoIterator for ClassicalSet {
    type Item = ClassicalModuleFamily;

    type IntoIter = <Vec<ClassicalModuleFamily> as IntoIterator>::IntoIter;

    fn into_iter(self) -> Self::IntoIter {
        self.members.into_iter()
    }
}

impl ClassicalSet {
    /// Empty set — the default for fields that haven't yet been
    /// populated by a cert producer.
    pub const fn empty() -> Self {
        Self { members: Vec::new() }
    }

    /// Add a family to the set. No-op if already present.
    pub fn insert(&mut self, fam: ClassicalModuleFamily) {
        if !self.members.contains(&fam) {
            self.members.push(fam);
            self.members.sort_by_key(family_sort_key);
        }
    }

    /// True if the family is in the set.
    pub fn contains(&self, fam: ClassicalModuleFamily) -> bool {
        self.members.contains(&fam)
    }

    /// True if the set has zero members.
    pub fn is_empty(&self) -> bool { self.members.is_empty() }

    /// Iterate in canonical order.
    pub fn iter(&self) -> impl Iterator<Item = ClassicalModuleFamily> + '_ {
        self.members.iter().copied()
    }

    /// Union with another set. The result is a new
    /// [`ClassicalSet`]; neither operand is mutated.
    pub fn union(&self, other: &ClassicalSet) -> ClassicalSet {
        let mut result = self.members.clone();
        for &fam in &other.members {
            if !result.contains(&fam) {
                result.push(fam);
            }
        }
        result.sort_by_key(family_sort_key);
        ClassicalSet { members: result }
    }
}

fn family_sort_key(fam: &ClassicalModuleFamily) -> u8 {
    match fam {
        ClassicalModuleFamily::Propositional => 0,
        ClassicalModuleFamily::Predicate => 1,
        ClassicalModuleFamily::Choice => 2,
        ClassicalModuleFamily::FunExt => 3,
    }
}

/// One `allow_to_import_classical` marker instance per the
/// D1.B truth table. An allowlist of [`ClassicalModuleFamily`]
/// together with two boolean options:
///
/// - `lazy = false` (default) — `allow` is a gatekeeper only;
///   imports happen iff other markers (`should`) explicitly
///   request them.
/// - `lazy = true, scan = false` — include iff a sibling `should`
///   in the same file requests the same module.
/// - `lazy = true, scan = true` — include iff the rendered output
///   contains the module's axioms (post-hoc text scan).
/// - `lazy = false, scan = true` — `scan` ignored; same as
///   gatekeeper.
///
/// Multiple markers with identical `(allowlist, lazy, scan)`
/// collapse to one (allowlist union); different-options markers
/// coexist and evaluate independently.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct AllowMarker {
    pub allowlist: ClassicalSet,
    pub lazy: bool,
    pub scan: bool,
}

impl AllowMarker {
    /// Default-shaped marker: gatekeeper only.
    pub fn gatekeeper(allowlist: ClassicalSet) -> Self {
        Self { allowlist, lazy: false, scan: false }
    }
}

/// A single proof step.
///
/// # Classical-axiom markers (v0.17)
///
/// Per the "Classical axiom imports (on-demand)" policy
/// (`memory/prover_emit_policy.md`), each step optionally carries
/// four marker fields that drive prover_emit's import-header
/// composition:
///
/// - [`Step::direct_required_classical`] — modules the step
///   *itself* requires (theory-witness / Bool→Prop reflection /
///   etc.).
/// - [`Step::transitive_required_classical`] — modules accumulated
///   from this step's parent chain via the pair-to-pair
///   inheritance rule (D7 = δ' in the design discussion).
/// - [`Step::should_import_classical`] — caller-injected hint
///   forcing the listed modules into the file header regardless
///   of usage analysis.
/// - [`Step::allow_to_import_classical`] — caller-injected hint
///   permitting modules into the header with `lazy` / `scan`
///   semantics per the truth table in the policy doc.
///
/// All four default to empty / `None`. Existing cert producers
/// that don't yet emit classical-axiom witnesses see no change
/// (the default empty sets contribute nothing to emit-time
/// import resolution).
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct Step {
    pub id: StepId,
    pub body: StepBody,
    pub result: Sequent,
    /// Source-file position the step traces back to, when known.
    /// Populated by recorder's `*_at` variants from parser-supplied
    /// positions; remains `None` for steps with no natural source
    /// (internal kernel applications, theory deductions).
    pub source_loc: Option<SourceLoc>,
    /// Modules this step's own kernel/theory operation requires.
    /// Empty for HOL kernel rules; non-empty for theory steps that
    /// invoke classical reasoning (currently: DRAT witnesses ⇒
    /// `{Propositional}`).
    pub direct_required_classical: ClassicalSet,
    /// Modules accumulated from the step's parent chain via
    /// pair-to-pair inheritance (D7 = δ'). The pair
    /// `(direct, transitive)` flows as a unit when a child step
    /// references a parent: the parent's `direct` contribution
    /// promotes one hop into the child's `transitive`, and the
    /// parent's `transitive` accumulates into the child's
    /// `transitive`.
    pub transitive_required_classical: ClassicalSet,
    /// `should_import_classical` marker — modules forced into the
    /// file header regardless of usage analysis. Multiple `should`
    /// markers across the cert (and its mid-blocks and
    /// emit-call layer) union additively per D1.A-2 = δ+ε.
    pub should_import_classical: ClassicalSet,
    /// `allow_to_import_classical` markers — each carries an
    /// allowlist with `(lazy, scan)` options per D1.B's truth
    /// table. Multiple markers with identical options collapse to
    /// one (allowlist union); different-options markers coexist
    /// and are evaluated independently at emit-time.
    pub allow_to_import_classical: Vec<AllowMarker>,
}

/// Which rule produced this step.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub enum StepBody {
    Assume(Term),
    Refl(Term),
    Trans { lhs: StepId, rhs: StepId },
    /// MK_COMB: `⊢ f = g`, `⊢ x = y` gives `⊢ f x = g y`. The kernel's
    /// congruence rule — the shape every EUF step is built from, which
    /// without this rule could only be recorded as an opaque oracle.
    MkComb { fun_eq: StepId, arg_eq: StepId },
    Abs { var: Var, eq: StepId },
    Beta { redex: Term },
    EqMp { iff: StepId, p: StepId },
    Deduct { a: StepId, b: StepId },
    Inst { sigma: Vec<(Arc<Var>, Term)>, thm: StepId },
    InstType { sigma: Vec<(Arc<TyVar>, Type)>, thm: StepId },
    Theory {
        name: String,
        witness: TheoryWitness,
        parents: Vec<StepId>,
    },
    Instance {
        relation: String,
        types: Vec<Type>,
        witness: InstanceWitness,
    },
    /// Abductive marker: `formula` is assumed, not proven.
    /// `explain` is the human-readable note threaded from lu-kb's
    /// `abduce ... explain "..."` directive.
    Assumed {
        formula: Term,
        explain: Option<String>,
    },
}

/// A discriminator tag for [`StepBody`], used by
/// [`StepPattern::Kind`] to pattern-match steps by their kernel
/// rule without inspecting the body's payload.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum StepKindTag {
    Assume,
    Refl,
    Trans,
    MkComb,
    Abs,
    Beta,
    EqMp,
    Deduct,
    Inst,
    InstType,
    Theory,
    Instance,
    Assumed,
}

impl StepKindTag {
    /// Derive the tag from a step body — pure inspection.
    pub fn of(body: &StepBody) -> StepKindTag {
        match body {
            StepBody::Assume(_) => StepKindTag::Assume,
            StepBody::Refl(_) => StepKindTag::Refl,
            StepBody::Trans { .. } => StepKindTag::Trans,
            StepBody::MkComb { .. } => StepKindTag::MkComb,
            StepBody::Abs { .. } => StepKindTag::Abs,
            StepBody::Beta { .. } => StepKindTag::Beta,
            StepBody::EqMp { .. } => StepKindTag::EqMp,
            StepBody::Deduct { .. } => StepKindTag::Deduct,
            StepBody::Inst { .. } => StepKindTag::Inst,
            StepBody::InstType { .. } => StepKindTag::InstType,
            StepBody::Theory { .. } => StepKindTag::Theory,
            StepBody::Instance { .. } => StepKindTag::Instance,
            StepBody::Assumed { .. } => StepKindTag::Assumed,
        }
    }
}

/// Closed-enum pattern for matching cert steps. Per D1.A-1.pat.dsl
/// = α, the boolean fragment `{And, Or, Not}` provides full
/// expressive completeness; [`StepPattern::xor`],
/// [`StepPattern::at_most_one`], and [`StepPattern::exactly_one`]
/// are desugar helpers built on top of the core constructors.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum StepPattern {
    /// Matches every `Theory` step whose `name` field equals
    /// the given string.
    Theory(String),
    /// Matches every step whose kind tag matches.
    Kind(StepKindTag),
    /// Matches every step whose id falls in the range.
    IdRange(std::ops::RangeInclusive<u32>),
    /// Logical conjunction — matches when every operand matches.
    And(Vec<StepPattern>),
    /// Logical disjunction — matches when at least one operand
    /// matches.
    Or(Vec<StepPattern>),
    /// Logical negation.
    Not(Box<StepPattern>),
}

impl StepPattern {
    /// Does this pattern match the given step?
    pub fn matches(&self, step: &Step) -> bool {
        match self {
            StepPattern::Theory(name) => match &step.body {
                StepBody::Theory { name: n, .. } => n == name,
                _ => false,
            },
            StepPattern::Kind(tag) => StepKindTag::of(&step.body) == *tag,
            StepPattern::IdRange(range) => range.contains(&step.id.0),
            StepPattern::And(ps) => ps.iter().all(|p| p.matches(step)),
            StepPattern::Or(ps) => ps.iter().any(|p| p.matches(step)),
            StepPattern::Not(p) => !p.matches(step),
        }
    }

    /// `a XOR b` desugar — `(a OR b) AND NOT (a AND b)`.
    pub fn xor(a: StepPattern, b: StepPattern) -> StepPattern {
        StepPattern::And(vec![
            StepPattern::Or(vec![a.clone(), b.clone()]),
            StepPattern::Not(Box::new(StepPattern::And(vec![a, b]))),
        ])
    }

    /// `AtMostOne(v₁, …, vₙ)` (n ≥ 2) desugar — `NOT(OR_{i<j}(v_i AND v_j))`.
    ///
    /// Panics when `vs.len() < 2` (callers should use a regular
    /// `Or` or constant for the degenerate cases).
    pub fn at_most_one(vs: Vec<StepPattern>) -> StepPattern {
        assert!(
            vs.len() >= 2,
            "StepPattern::at_most_one requires at least 2 inputs",
        );
        let mut pairs = Vec::new();
        for i in 0..vs.len() {
            for j in (i + 1)..vs.len() {
                pairs.push(StepPattern::And(vec![vs[i].clone(), vs[j].clone()]));
            }
        }
        StepPattern::Not(Box::new(StepPattern::Or(pairs)))
    }

    /// `ExactlyOne(v₁, …, vₙ)` (n ≥ 2) desugar —
    /// `AtMostOne(vs) AND Or(vs)`. At `n = 2` collapses to the
    /// usual binary XOR semantics.
    pub fn exactly_one(vs: Vec<StepPattern>) -> StepPattern {
        assert!(
            vs.len() >= 2,
            "StepPattern::exactly_one requires at least 2 inputs",
        );
        let at_most = StepPattern::at_most_one(vs.clone());
        let some_true = StepPattern::Or(vs);
        StepPattern::And(vec![at_most, some_true])
    }
}

/// A pattern marker: attaches `local_markers` to every step
/// matching `pattern`. Per D1.A-1.pat.interact = α the pattern
/// marker contributes additively alongside block markers (no
/// override semantics).
///
/// `name` and `source_loc` are optional metadata used by
/// dead-pattern audit diagnostics (IDE / VS Code consumption).
/// Cert producers that want their dead-pattern warnings to land
/// in editor squiggles should populate `source_loc` from their
/// parser-supplied position.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct PatternMarker {
    pub pattern: StepPattern,
    pub local_markers: ClassicalMarkerSet,
    /// Optional human-readable name for diagnostics. Defaults to
    /// `None`.
    pub name: Option<String>,
    /// Optional source location for IDE diagnostics. Defaults to
    /// `None`.
    pub source_loc: Option<SourceLoc>,
}

/// A `should ∪ allow` marker bundle, used by both mid-blocks
/// and pattern markers as the contribution unit.
#[derive(Clone, Debug, Default, serde::Serialize, serde::Deserialize)]
pub struct ClassicalMarkerSet {
    pub should: ClassicalSet,
    pub allow: Vec<AllowMarker>,
}

impl ClassicalMarkerSet {
    pub const fn empty() -> Self {
        Self { should: ClassicalSet::empty(), allow: Vec::new() }
    }

    /// True when both halves are empty.
    pub fn is_empty(&self) -> bool {
        self.should.is_empty() && self.allow.is_empty()
    }
}

/// One item inside a [`MidBlock`]'s `contents`: either a leaf
/// reference to a step id, or a nested sub-block.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub enum MidBlockItem {
    Step(StepId),
    NestedBlock(Box<MidBlock>),
}

/// A strictly-nested mid-block scope (Rust-block-inspired, per
/// D1.A-1.slot.γ-rust = α). Carries local markers (visible only
/// inside the block) and exported markers (re-contributed to
/// the enclosing scope) plus the sequence of step refs and
/// sub-blocks the block covers.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct MidBlock {
    pub name: Option<String>,
    pub contents: Vec<MidBlockItem>,
    pub local_markers: ClassicalMarkerSet,
    pub exported_markers: ClassicalMarkerSet,
}

impl MidBlock {
    pub fn new() -> Self {
        Self {
            name: None,
            contents: Vec::new(),
            local_markers: ClassicalMarkerSet::empty(),
            exported_markers: ClassicalMarkerSet::empty(),
        }
    }
}

impl Default for MidBlock {
    fn default() -> Self { Self::new() }
}

/// A complete proof certificate.
///
/// # Mid-block scopes (v0.18, D1.A-1.slot.γ-rust = α)
///
/// `mid_blocks` is the optional middle layer in the four-tier
/// classical-axiom marker attachment hierarchy (`per-step →
/// per-mid-block → per-cert → per-emit-call`). Each block is a
/// strictly-nested Rust-block-inspired scope: it lists the
/// step IDs (and nested sub-blocks) it covers, carries its own
/// `local_markers` + `exported_markers`, and may sit inside
/// another block.
///
/// Cert producers freely populate or omit `mid_blocks`. Per
/// D1.A-2 = δ+ε all four layers contribute additively, so an
/// empty `mid_blocks` simply means "no mid-layer contribution"
/// — the cert remains valid and the file-level resolved set is
/// unchanged.
///
/// # Pattern markers (v0.18, D1.A-1.pat.* = α)
///
/// `pattern_markers` is a cross-cutting marker layer that
/// attaches `local_markers` to any step matching the marker's
/// `StepPattern`. Pattern matching is closed-enum: `Theory /
/// Kind / IdRange / And / Or / Not`. Convenience helpers
/// (`StepPattern::xor`, `at_most_one`, `exactly_one`) desugar

// ===================================================================
// Declaration context (constraint (1) rule 1)
// ===================================================================

/// A sort the input declared, with its arity.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct SortDecl {
    pub name: String,
    pub arity: u32,
    /// True for a sort the logic supplies (`Int`, `Bool`, `Real`) rather
    /// than one the input declared. A consumer must NOT emit a fresh type
    /// for these — they map onto the target prover's own types — but it
    /// still needs to see them, because a mapping table is keyed by name
    /// and an unmapped builtin is as much a hole as an unmapped user sort.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub builtin: bool,
}

/// A function/constant signature the input declared.
///
/// Sorts are carried as rendered names rather than as `Type`, because
/// what a consumer needs is the DECLARATION as written — `(declare-fun f
/// (Int Int) Bool)` — and reconstructing that from the curried `Type`
/// loses the arity grouping.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct FunDecl {
    pub name: String,
    /// Parameter SORTS, always — `(declare-fun f (Int Int) Bool)` gives
    /// `["Int", "Int"]`. A zero-length `params` is a constant.
    pub params: Vec<String>,
    pub result: String,
    /// Parameter NAMES, present only for `define-fun`, where the body
    /// below refers to them. Aligned with `params`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub param_names: Vec<String>,
    /// `define-fun` bodies are recorded as source text; `None` for
    /// `declare-fun`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub body: Option<String>,
}

/// A datatype declaration: constructors with their arities and
/// per-constructor selector names.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct DatatypeDecl {
    pub sort_name: String,
    pub constructors: Vec<String>,
    pub arities: Vec<u32>,
    /// `selectors[i]` aligns with `constructors[i]`; inner vec is empty
    /// for a nullary constructor.
    #[serde(default)]
    pub selectors: Vec<Vec<String>>,
    /// `field_sorts[i][j]` is the sort of constructor `i`'s field `j`,
    /// aligned with `selectors`. Without this a consumer knows `cons` has
    /// two fields named `hd`/`tl` but not that they are `Int` and `Lst` —
    /// which is exactly what a target-prover datatype declaration needs.
    /// Empty when a producer didn't thread it.
    #[serde(default)]
    pub field_sorts: Vec<Vec<String>>,
    /// Type parameters of a parametric datatype (`(Seq T)` → `["T"]`).
    #[serde(default)]
    pub params: Vec<String>,
    #[serde(default)]
    pub is_finite: bool,
}

/// A user-supplied tactic to discharge a step, instead of the oracle
/// the emitter would otherwise use (constraint (3) branch (B)).
///
/// This is the `#[inline]` of the three annotation kinds: it is
/// **harmless to soundness and fails first**. The target prover still
/// checks the proof — if the tactic does not close the goal, the build
/// fails and nothing is silently believed. What it CANNOT do is make a
/// false statement true, which is why it needs no trust accounting the
/// way a user assumption does.
///
/// A hint that fires REMOVES a trust source: the step is proved rather
/// than asserted, so it stops contributing an oracle axiom.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct TacticHint {
    /// Apply to exactly this step.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub step: Option<StepId>,
    /// Apply to every theory step of this theory (`"LinArith"` →
    /// `linarith`). Ignored when `step` is set.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub theory: Option<String>,
    /// Target prover this hint is written for (`lean`, `rocq`,
    /// `isabelle`); `None` means every backend, which is rarely right
    /// since tactic languages differ.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub target: Option<String>,
    /// The tactic text, in the target's own syntax. Emitted verbatim.
    pub tactic: String,
}

/// A user-supplied mapping from an adsmt name to a target-prover name
/// (constraint (3) branch (A)).
///
/// This is the SAFE branch of "user annotation": it carries meaning the
/// emitter cannot infer — "adsmt's sort `Coin` is CryptHOL's `bool spmf`"
/// — and it is checkable, because the emitted theory either typechecks
/// or it does not. It is not a proof-force construct.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct TargetMapping {
    /// The adsmt-side name (sort, constant, or function).
    pub from: String,
    /// Target prover this mapping applies to (`lean`, `rocq`,
    /// `isabelle`); `None` means every backend.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub target: Option<String>,
    /// The name to emit instead.
    pub to: String,
    /// Optional module/import the target name needs.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub requires: Option<String>,
}

/// The declaration context a certificate carries alongside its steps.
///
/// # Why this is not optional information
///
/// A step's terms mention `f`, `Coin`, `Cons` — but a certificate that
/// carries only terms leaves the consumer to *reconstruct* the
/// declarations by scanning free variables. That reconstruction cannot
/// recover what was never in a term: a sort with no inhabitant mentioned,
/// a datatype's constructor arities, a selector name, the distinction
/// between `declare-fun` and `define-fun`.
///
/// The producing engine already knows all of it. This type is where that
/// knowledge stops being discarded.
#[derive(Clone, Debug, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Signature {
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub sorts: Vec<SortDecl>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub funs: Vec<FunDecl>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub datatypes: Vec<DatatypeDecl>,
    /// Constraint (3)(A): user-supplied name mappings. Rides the same
    /// plumbing because it answers the same question — what does this
    /// name mean in the target?
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub mappings: Vec<TargetMapping>,
    /// Constraint (3)(B): user-supplied tactics that replace an oracle
    /// for a step. Fail-first — a hint that does not close the goal
    /// breaks the build rather than being silently believed.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub tactics: Vec<TacticHint>,
}

impl Signature {
    pub fn is_empty(&self) -> bool {
        self.sorts.is_empty()
            && self.funs.is_empty()
            && self.datatypes.is_empty()
            && self.mappings.is_empty()
            && self.tactics.is_empty()
    }

    /// The name to emit for `name` in `target`, honouring any
    /// user-supplied mapping (constraint (3)(A)).
    ///
    /// A backend-specific mapping wins over a backend-agnostic one, so a
    /// certificate can carry both a general default and a per-prover
    /// override.
    pub fn mapped_name<'a>(&'a self, name: &'a str, target: &str) -> &'a str {
        let mut fallback = None;
        for m in &self.mappings {
            if m.from != name {
                continue;
            }
            match m.target.as_deref() {
                Some(t) if t == target => return &m.to,
                None => fallback = Some(m.to.as_str()),
                _ => {}
            }
        }
        fallback.unwrap_or(name)
    }

    /// Modules the mappings say the target needs, for `target`.
    pub fn required_imports(&self, target: &str) -> Vec<&str> {
        let mut out: Vec<&str> = Vec::new();
        for m in &self.mappings {
            if m.target.as_deref().is_some_and(|t| t != target) {
                continue;
            }
            if let Some(req) = &m.requires
                && !out.contains(&req.as_str())
            {
                out.push(req);
            }
        }
        out
    }

    /// The tactic to use for a step, if the user supplied one.
    ///
    /// A step-specific hint wins over a theory-wide one, and a
    /// backend-specific hint over a backend-agnostic one — tactic
    /// languages differ, so an agnostic hint is a last resort.
    pub fn tactic_for(
        &self,
        step: StepId,
        theory: Option<&str>,
        target: &str,
    ) -> Option<&str> {
        let applies_to_target = |h: &TacticHint| match h.target.as_deref() {
            Some(t) => t == target,
            None => true,
        };
        let rank = |h: &TacticHint| -> u8 {
            let specific_step = h.step == Some(step);
            let specific_target = h.target.is_some();
            match (specific_step, specific_target) {
                (true, true) => 3,
                (true, false) => 2,
                (false, true) => 1,
                (false, false) => 0,
            }
        };
        self.tactics
            .iter()
            .filter(|h| applies_to_target(h))
            .filter(|h| match (h.step, &h.theory) {
                (Some(s), _) => s == step,
                (None, Some(t)) => theory == Some(t.as_str()),
                (None, None) => false,
            })
            .max_by_key(|h| rank(h))
            .map(|h| h.tactic.as_str())
    }

    /// The target-specific name for `name`, if a mapping applies.
    pub fn mapped(&self, name: &str, target: &str) -> Option<&str> {
        self.mappings
            .iter()
            .find(|m| {
                m.from == name
                    && m.target.as_deref().is_none_or(|t| t == target)
            })
            .map(|m| m.to.as_str())
    }
}

/// via standard boolean equivalences.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct Certificate {
    /// The declaration context the terms live in (constraint (1) rule
    /// 1). Default-empty so older certificates deserialise unchanged.
    #[serde(default, skip_serializing_if = "Signature::is_empty")]
    pub signature: Signature,
    pub steps: Vec<Step>,
    pub conclusion: StepId,
    /// Optional mid-block scope tree. Per D1.A-1 = (optional +
    /// γ-rust α + strictly nested), default empty.
    pub mid_blocks: Vec<MidBlock>,
    /// Cross-cutting pattern markers. Each one attaches markers
    /// to every step that matches its pattern.
    pub pattern_markers: Vec<PatternMarker>,
    /// The [`StepBody::Assume`] step carrying this refutation's
    /// **negated goal**.
    ///
    /// # Why a consumer cannot work without it
    ///
    /// A refutation certificate's `Assume` set is, by definition,
    /// JOINTLY UNSATISFIABLE — that is what `unsat` means — and on a
    /// goal-directed path one of those assumptions is the negation of
    /// the thing being proved. Without knowing WHICH, a consumer sees
    /// an undifferentiated hypothesis list and the only thing it can
    /// reconstruct is `⊢ False`.
    ///
    /// That is not hypothetical. `adsmt-emit-isabelle` rendered every
    /// `Assume` as a global `axiomatization where …`, which makes the
    /// emitted theory INCONSISTENT: `theorem result` then passes with
    /// any proposition in it, and — the part that actually hurts — no
    /// acceptance test written against that output can fail. Reported
    /// by verus-fork 2026-09-01 and verified here.
    ///
    /// With the marker a consumer can emit the honest shape,
    /// `lemma: ⟦φ₁; …; φₖ⟧ ⟹ goal`, where the hypotheses are
    /// PREMISES rather than axioms.
    ///
    /// # Invariants
    ///
    /// * **A** — if `Some(id)`, `steps[id]` is a [`StepBody::Assume`].
    /// * **B** — the final sequent's `hyps` contain that step's
    ///   proposition. A certificate violating B proved an
    ///   inconsistency UNRELATED to the goal, which is exactly the
    ///   forgery a re-checker must reject.
    ///
    /// Both are checked by [`Certificate::validate_goal_step`].
    ///
    /// `None` means "not a goal-directed refutation" (a standalone
    /// consistency check) OR a certificate produced before this field
    /// existed — `#[serde(default)]` keeps those readable, and a
    /// consumer should degrade to "cannot reproduce goal-directed",
    /// never to "assume the goal is whatever".
    #[serde(default)]
    pub goal_step: Option<StepId>,
    /// The [`StepBody::Assume`] steps whose proposition is a **lowering
    /// convention** rather than a hypothesis the program wrote.
    ///
    /// The lu-kb lowering collapses the refinement carriers `Nat`/`WNat` to
    /// `Int` and re-asserts what the collapse forgets: the positivity of a
    /// `Nat` constant (`c ≥ 1`), the carrier bound of a closed sum or product,
    /// and the per-symbol range axiom of a `Nat`-valued selector or function
    /// (`∀d. sel(d) ≥ 1`). Each is TRUE of the kernel program — it is the
    /// kernel's own typing, restated — but it is ASSERTED by the lowering,
    /// not derived, so a certificate that leans on one rests on the
    /// lowering's convention (owner decision: positivity stays a lowering
    /// convention, tagged as such). Without this field those steps were
    /// indistinguishable from the program's hypotheses.
    ///
    /// A quantifier instance of a convention (an instance of a range axiom)
    /// is a convention too and is listed here.
    ///
    /// Invariant: every id names an `Assume` step (checked by
    /// [`Certificate::recheck`]). Empty — the default, and what an older
    /// certificate deserialises to — means "no step is marked", i.e. the
    /// behaviour before the field existed.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub conventions: Vec<StepId>,
}

impl Certificate {
    /// Is step `id` marked as a lowering convention (see
    /// [`Certificate::conventions`])?
    #[must_use]
    pub fn is_convention(&self, id: StepId) -> bool {
        self.conventions.contains(&id)
    }

    pub fn final_sequent(&self) -> Option<&Sequent> {
        self.steps.get(self.conclusion.0 as usize).map(|s| &s.result)
    }

    /// True iff the certificate contains at least one `Assumed` step,
    /// i.e. the proof relies on an abducted hypothesis.
    pub fn is_abductive(&self) -> bool {
        self.steps.iter().any(|s| matches!(s.body, StepBody::Assumed { .. }))
    }

    pub fn assumed_steps(&self) -> impl Iterator<Item = &Step> {
        self.steps
            .iter()
            .filter(|s| matches!(s.body, StepBody::Assumed { .. }))
    }

    /// Check the two [`Certificate::goal_step`] invariants.
    ///
    /// `Ok(None)` means the certificate is not goal-directed, which is
    /// legitimate (a standalone consistency check, or a certificate
    /// produced before the field existed). `Ok(Some(term))` hands back
    /// the negated goal itself, so a consumer that needs it does not
    /// have to re-derive which step it was.
    ///
    /// Invariant B is the one that matters for soundness of a
    /// downstream replay: a certificate whose final sequent does NOT
    /// depend on the negated goal proved an inconsistency that has
    /// nothing to do with the obligation. Emitting that as a discharged
    /// proof is a forgery, and it is the shape a re-checker must
    /// refuse — see the `adsmt-emit-isabelle` P0 this field was added
    /// for.
    pub fn validate_goal_step(&self) -> Result<Option<&Term>, GoalStepError> {
        let Some(id) = self.goal_step else {
            return Ok(None);
        };
        let step = self
            .steps
            .get(id.0 as usize)
            .ok_or(GoalStepError::OutOfRange(id))?;
        let StepBody::Assume(phi) = &step.body else {
            return Err(GoalStepError::NotAnAssume(id));
        };
        let seq = self.final_sequent().ok_or(GoalStepError::NoFinalSequent)?;
        if !seq.hyps.iter().any(|h| h == phi) {
            return Err(GoalStepError::GoalNotInFinalHyps(id));
        }
        Ok(Some(phi))
    }
}

/// Why a certificate's [`Certificate::goal_step`] is not usable.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GoalStepError {
    /// A producer tried to mark a second, different step as the goal.
    Conflict { prev: StepId, new: StepId },
    /// The recorded id is not a step of this certificate.
    OutOfRange(StepId),
    /// The recorded step exists but is not an `Assume` (invariant A).
    NotAnAssume(StepId),
    /// The certificate has no final sequent to check against.
    NoFinalSequent,
    /// The final sequent does not depend on the negated goal
    /// (invariant B) — the refutation is unrelated to the obligation.
    GoalNotInFinalHyps(StepId),
}

impl core::fmt::Display for GoalStepError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Conflict { prev, new } => {
                write!(f, "goal_step already set to {prev:?}, refusing to overwrite with {new:?}")
            }
            Self::OutOfRange(id) => write!(f, "goal_step {id:?} is not a step of this certificate"),
            Self::NotAnAssume(id) => write!(f, "goal_step {id:?} is not an Assume step"),
            Self::NoFinalSequent => write!(f, "certificate has no final sequent"),
            Self::GoalNotInFinalHyps(id) => write!(
                f,
                "the final sequent does not depend on goal_step {id:?} — this refutation is \
                 unrelated to the obligation"
            ),
        }
    }
}

impl std::error::Error for GoalStepError {}

/// Mutable builder that hands out fresh step ids.
#[derive(Default, Debug)]
pub struct CertBuilder {
    /// `pub(crate)` to let `prover_emit` and other in-crate
    /// modules attach classical-axiom markers and other v0.17
    /// metadata after a step has been added. External callers go
    /// through the dedicated marker-setter methods.
    pub(crate) steps: Vec<Step>,
    /// Mid-block scope tree (D1.A-1 = (optional + γ-rust α +
    /// strictly nested), v0.18). Default empty.
    pub(crate) mid_blocks: Vec<MidBlock>,
    /// Pattern markers (D1.A-1.pat.* = α, v0.18). Default empty.
    pub(crate) pattern_markers: Vec<PatternMarker>,
    /// The negated-goal `Assume` step, if this build is goal-directed.
    /// See [`Certificate::goal_step`].
    pub(crate) goal_step: Option<StepId>,
    /// Declaration context (constraint (1) rule 1). The producer fills
    /// this from what it already knows; leaving it empty means the
    /// consumer has to guess the declarations back out of the terms,
    /// which cannot recover arities, selectors, or unmentioned sorts.
    pub(crate) signature: Signature,
    /// `Assume` steps marked as lowering conventions. See
    /// [`Certificate::conventions`].
    pub(crate) conventions: Vec<StepId>,
}

impl CertBuilder {
    /// Attach the declaration context. Replaces any previous value.
    pub fn set_signature(&mut self, sig: Signature) {
        self.signature = sig;
    }

    /// The declaration context accumulated so far.
    pub fn signature(&self) -> &Signature {
        &self.signature
    }

    /// The declaration context, mutably — for producers that build a
    /// [`FunDecl`] directly (a `define-fun`, which carries parameter
    /// names and a body that [`Self::declare_fun`] does not take).
    pub fn signature_mut(&mut self) -> &mut Signature {
        &mut self.signature
    }

    /// Record one declared sort.
    pub fn declare_sort(&mut self, name: impl Into<String>, arity: u32) {
        self.signature.sorts.push(SortDecl { name: name.into(), arity, builtin: false });
    }

    /// Record a sort the logic supplies rather than one the input declared.
    pub fn declare_builtin_sort(&mut self, name: impl Into<String>, arity: u32) {
        self.signature.sorts.push(SortDecl { name: name.into(), arity, builtin: true });
    }

    /// Record one declared function/constant signature.
    pub fn declare_fun(
        &mut self,
        name: impl Into<String>,
        params: Vec<String>,
        result: impl Into<String>,
        body: Option<String>,
    ) {
        self.signature.funs.push(FunDecl {
            name: name.into(),
            params,
            param_names: Vec::new(),
            result: result.into(),
            body,
        });
    }

    /// Record one datatype declaration.
    pub fn declare_datatype(&mut self, decl: DatatypeDecl) {
        self.signature.datatypes.push(decl);
    }

    /// Record a user-supplied target mapping (constraint (3)(A)).
    pub fn add_mapping(&mut self, m: TargetMapping) {
        self.signature.mappings.push(m);
    }

    /// Set the `direct_required_classical` for a previously added
    /// step. Replaces any existing value. Idempotent across
    /// repeated calls with the same set.
    pub fn set_direct_required_classical(
        &mut self,
        step: StepId,
        set: ClassicalSet,
    ) {
        if let Some(s) = self.steps.get_mut(step.0 as usize) {
            s.direct_required_classical = set;
        }
    }

    /// Set the `transitive_required_classical` for a previously
    /// added step.
    pub fn set_transitive_required_classical(
        &mut self,
        step: StepId,
        set: ClassicalSet,
    ) {
        if let Some(s) = self.steps.get_mut(step.0 as usize) {
            s.transitive_required_classical = set;
        }
    }

    /// Append to a step's `should_import_classical` set.
    pub fn add_should_import_classical(
        &mut self,
        step: StepId,
        fam: ClassicalModuleFamily,
    ) {
        if let Some(s) = self.steps.get_mut(step.0 as usize) {
            s.should_import_classical.insert(fam);
        }
    }

    /// Append an `allow_to_import_classical` marker to a step.
    pub fn add_allow_marker(&mut self, step: StepId, marker: AllowMarker) {
        if let Some(s) = self.steps.get_mut(step.0 as usize) {
            s.allow_to_import_classical.push(marker);
        }
    }

    /// Append a mid-block to the cert-level scope tree. Cert
    /// producers freely introduce or omit blocks per
    /// D1.A-1 = optional.
    pub fn add_mid_block(&mut self, block: MidBlock) {
        self.mid_blocks.push(block);
    }

    /// Append a pattern marker to the cert. Pattern markers
    /// match cert-wide; contribution is additive (D1.A-1.pat.interact
    /// = α).
    pub fn add_pattern_marker(&mut self, marker: PatternMarker) {
        self.pattern_markers.push(marker);
    }
}

impl CertBuilder {
    pub fn new() -> Self { Self::default() }

    pub fn add(&mut self, body: StepBody, result: Sequent) -> StepId {
        self.add_with_loc(body, result, None)
    }

    /// Like [`Self::add`] but attaches a [`SourceLoc`] to the resulting step.
    /// Pass `Some(loc)` when the step originates from a parsed input
    /// position; `None` is equivalent to [`Self::add`].
    pub fn add_with_loc(
        &mut self,
        body: StepBody,
        result: Sequent,
        source_loc: Option<SourceLoc>,
    ) -> StepId {
        let id = StepId(self.steps.len() as u32);
        self.steps.push(Step {
            id,
            body,
            result,
            source_loc,
            direct_required_classical: ClassicalSet::empty(),
            transitive_required_classical: ClassicalSet::empty(),
            should_import_classical: ClassicalSet::empty(),
            allow_to_import_classical: Vec::new(),
        });
        id
    }

    pub fn len(&self) -> usize { self.steps.len() }
    pub fn is_empty(&self) -> bool { self.steps.is_empty() }

    pub fn last_id(&self) -> Option<StepId> {
        self.steps.last().map(|s| s.id)
    }

    /// Record which `Assume` step carries the negated goal.
    ///
    /// Idempotent for the same id; a SECOND, different id is a
    /// producer bug (a refutation has one goal) and is rejected rather
    /// than silently overwriting — overwriting would let the last
    /// writer decide what the certificate claims to prove.
    pub fn set_goal_step(&mut self, step: StepId) -> Result<(), GoalStepError> {
        match self.goal_step {
            Some(prev) if prev != step => Err(GoalStepError::Conflict { prev, new: step }),
            _ => {
                self.goal_step = Some(step);
                Ok(())
            }
        }
    }

    /// The negated-goal step recorded so far, if any.
    #[must_use]
    pub fn goal_step(&self) -> Option<StepId> {
        self.goal_step
    }

    /// Mark an `Assume` step as a lowering convention (see
    /// [`Certificate::conventions`]). Idempotent.
    pub fn mark_convention(&mut self, step: StepId) {
        if !self.conventions.contains(&step) {
            self.conventions.push(step);
        }
    }

    pub fn finalize(self, conclusion: StepId) -> Certificate {
        Certificate {
            signature: Signature::default(),
            steps: self.steps,
            conclusion,
            mid_blocks: self.mid_blocks,
            pattern_markers: self.pattern_markers,
            goal_step: self.goal_step,
            conventions: self.conventions,
        }
    }

    /// Non-consuming snapshot — produces a [`Certificate`] from the
    /// current step list without moving the builder. v0.13 engine
    /// wiring uses this to attach a cert to every `Unsat` verdict
    /// while keeping the builder alive across incremental calls.
    pub fn snapshot(&self, conclusion: StepId) -> Certificate {
        Certificate {
            signature: self.signature.clone(),
            steps: self.steps.clone(),
            conclusion,
            mid_blocks: self.mid_blocks.clone(),
            pattern_markers: self.pattern_markers.clone(),
            goal_step: self.goal_step,
            conventions: self.conventions.clone(),
        }
    }

    /// Mark the current step count as a delta checkpoint. Subsequent
    /// calls to [`Self::steps_since`] return only steps added after this
    /// checkpoint.
    pub fn checkpoint(&self) -> Checkpoint {
        Checkpoint(self.steps.len())
    }

    /// Steps added after `cp`. Used by incremental solving to emit
    /// a delta certificate per `check-sat` rather than re-streaming
    /// the entire proof (sec 30 / Q49).
    pub fn steps_since(&self, cp: Checkpoint) -> &[Step] {
        &self.steps[cp.0.min(self.steps.len())..]
    }

    /// All steps as a slice.
    pub fn steps(&self) -> &[Step] { &self.steps }
}

/// Opaque marker for [`CertBuilder::steps_since`].
#[derive(Copy, Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Checkpoint(pub usize);

impl Checkpoint {
    pub fn start() -> Self { Self(0) }
}

/// A delta-form certificate: a contiguous slice of steps plus the
/// conclusion id within the wider proof. The emitter renders these
/// as `(proof-delta :since <prev-id> ... (conclude ...))` per sec 30.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct CertificateDelta {
    /// Step index where this delta begins.
    pub since: usize,
    pub steps: Vec<Step>,
    pub conclusion: StepId,
}

#[cfg(test)]
mod tests {
    use super::*;
    use adsmt_core::{Kind, Type};

    fn int_() -> Type { Type::const_("Int", Kind::Type) }

    #[test]
    fn builder_assigns_increasing_ids() {
        let mut b = CertBuilder::new();
        let x = Term::var("x", int_());
        let s0 = b.add(
            StepBody::Refl(x.clone()),
            Sequent { hyps: vec![], concl: Term::mk_eq(x.clone(), x.clone()).unwrap() },
        );
        let s1 = b.add(
            StepBody::Refl(x.clone()),
            Sequent { hyps: vec![], concl: Term::mk_eq(x.clone(), x).unwrap() },
        );
        assert_eq!(s0, StepId(0));
        assert_eq!(s1, StepId(1));
        assert_eq!(b.len(), 2);
    }

    #[test]
    fn finalize_records_conclusion() {
        let mut b = CertBuilder::new();
        let x = Term::var("x", int_());
        let s0 = b.add(
            StepBody::Refl(x.clone()),
            Sequent { hyps: vec![], concl: Term::mk_eq(x.clone(), x).unwrap() },
        );
        let cert = b.finalize(s0);
        assert_eq!(cert.conclusion, s0);
        assert!(cert.final_sequent().is_some());
    }

    #[test]
    fn certificate_roundtrips_through_json() {
        let mut b = CertBuilder::new();
        let x = Term::var("x", int_());
        let p = Term::var("p", Type::bool_());
        let _ = b.add(
            StepBody::Refl(x.clone()),
            Sequent { hyps: vec![], concl: Term::mk_eq(x.clone(), x).unwrap() },
        );
        // an abductive (Assumed) step, exercising Term + Option<String>
        let s1 = b.add(
            StepBody::Assumed { formula: p.clone(), explain: Some("hint".into()) },
            Sequent { hyps: vec![], concl: p.clone() },
        );
        let cert = b.finalize(s1);

        let json = serde_json::to_string(&cert).unwrap();
        let back: Certificate = serde_json::from_str(&json).unwrap();

        assert_eq!(back.steps.len(), cert.steps.len());
        assert_eq!(back.conclusion, cert.conclusion);
        assert_eq!(back.final_sequent(), cert.final_sequent());
        assert!(back.is_abductive());
        // re-serialization is byte-identical: the deserialized cert
        // is structurally the same (and Terms re-interned).
        assert_eq!(serde_json::to_string(&back).unwrap(), json);
    }

    #[test]
    fn theory_witness_with_drat_roundtrips() {
        use crate::drat::DratProof;
        use crate::witness::TheoryWitness;
        let mut proof = DratProof::new();
        proof.add(vec![1, -2]);
        proof.add(vec![]);
        let w = TheoryWitness::Drat {
            clauses: vec![vec![1, 2], vec![-1]],
            proof,
            dimacs_bytes: vec![],
            alethe_bytes: vec![],
            lfsc_bytes: vec![],
            coq_bytes: vec![],
            atoms: vec![],
        };
        let json = serde_json::to_string(&w).unwrap();
        let back: TheoryWitness = serde_json::from_str(&json).unwrap();
        assert_eq!(w, back);
    }

    #[test]
    fn checkpoint_and_delta_steps() {
        let mut b = CertBuilder::new();
        let x = Term::var("x", int_());
        let _ = b.add(
            StepBody::Refl(x.clone()),
            Sequent { hyps: vec![], concl: Term::mk_eq(x.clone(), x.clone()).unwrap() },
        );
        let cp = b.checkpoint();
        assert_eq!(b.steps_since(cp).len(), 0);
        let _ = b.add(
            StepBody::Refl(x.clone()),
            Sequent { hyps: vec![], concl: Term::mk_eq(x.clone(), x).unwrap() },
        );
        assert_eq!(b.steps_since(cp).len(), 1);
    }

    #[test]
    fn detects_abductive_certificate() {
        let mut b = CertBuilder::new();
        let p = Term::var("p", Type::bool_());
        let s0 = b.add(
            StepBody::Assumed { formula: p.clone(), explain: Some("missing".into()) },
            Sequent { hyps: vec![p.clone()], concl: p },
        );
        let cert = b.finalize(s0);
        assert!(cert.is_abductive());
        assert_eq!(cert.assumed_steps().count(), 1);
    }

    #[test]
    fn add_records_no_source_loc_by_default() {
        let mut b = CertBuilder::new();
        let x = Term::var("x", int_());
        let s0 = b.add(
            StepBody::Refl(x.clone()),
            Sequent { hyps: vec![], concl: Term::mk_eq(x.clone(), x).unwrap() },
        );
        assert!(b.steps()[s0.0 as usize].source_loc.is_none());
    }

    #[test]
    fn add_with_loc_attaches_source_position() {
        let mut b = CertBuilder::new();
        let x = Term::var("x", int_());
        let loc = SourceLoc::new(42, 7);
        let s0 = b.add_with_loc(
            StepBody::Refl(x.clone()),
            Sequent { hyps: vec![], concl: Term::mk_eq(x.clone(), x).unwrap() },
            Some(loc),
        );
        assert_eq!(b.steps()[s0.0 as usize].source_loc, Some(loc));
    }

    // === mid-block + pattern-marker tests (v0.18 F.5) ===

    #[test]
    fn cert_defaults_have_empty_mid_blocks_and_pattern_markers() {
        let mut b = CertBuilder::new();
        let x = Term::var("x", int_());
        let s0 = b.add(
            StepBody::Refl(x.clone()),
            Sequent { hyps: vec![], concl: Term::mk_eq(x.clone(), x).unwrap() },
        );
        let cert = b.finalize(s0);
        assert!(cert.mid_blocks.is_empty());
        assert!(cert.pattern_markers.is_empty());
    }

    #[test]
    fn step_kind_tag_round_trip() {
        let x = Term::var("x", int_());
        let body = StepBody::Refl(x);
        assert_eq!(StepKindTag::of(&body), StepKindTag::Refl);
    }

    #[test]
    fn step_pattern_kind_matches_refl() {
        let x = Term::var("x", int_());
        let mut b = CertBuilder::new();
        let s0 = b.add(
            StepBody::Refl(x.clone()),
            Sequent { hyps: vec![], concl: Term::mk_eq(x.clone(), x).unwrap() },
        );
        let step = &b.steps()[s0.0 as usize];
        let pattern = StepPattern::Kind(StepKindTag::Refl);
        assert!(pattern.matches(step));
        let other = StepPattern::Kind(StepKindTag::Trans);
        assert!(!other.matches(step));
    }

    #[test]
    fn step_pattern_id_range_matches_bounds() {
        let x = Term::var("x", int_());
        let mut b = CertBuilder::new();
        let s0 = b.add(
            StepBody::Refl(x.clone()),
            Sequent { hyps: vec![], concl: Term::mk_eq(x.clone(), x.clone()).unwrap() },
        );
        let s1 = b.add(
            StepBody::Refl(x.clone()),
            Sequent { hyps: vec![], concl: Term::mk_eq(x.clone(), x).unwrap() },
        );
        let in_range = StepPattern::IdRange(0..=0);
        assert!(in_range.matches(&b.steps()[s0.0 as usize]));
        assert!(!in_range.matches(&b.steps()[s1.0 as usize]));
    }

    #[test]
    fn step_pattern_xor_desugar_matches_exclusive_or() {
        let x = Term::var("x", int_());
        let mut b = CertBuilder::new();
        let s0 = b.add(
            StepBody::Refl(x.clone()),
            Sequent { hyps: vec![], concl: Term::mk_eq(x.clone(), x).unwrap() },
        );
        let step = &b.steps()[s0.0 as usize];
        // Refl XOR Trans — Refl matches, Trans doesn't => XOR true.
        let xor = StepPattern::xor(
            StepPattern::Kind(StepKindTag::Refl),
            StepPattern::Kind(StepKindTag::Trans),
        );
        assert!(xor.matches(step));
        // Refl XOR Refl — both match => XOR false.
        let same = StepPattern::xor(
            StepPattern::Kind(StepKindTag::Refl),
            StepPattern::Kind(StepKindTag::Refl),
        );
        assert!(!same.matches(step));
    }

    #[test]
    fn step_pattern_at_most_one_desugar_correct() {
        let x = Term::var("x", int_());
        let mut b = CertBuilder::new();
        let s0 = b.add(
            StepBody::Refl(x.clone()),
            Sequent { hyps: vec![], concl: Term::mk_eq(x.clone(), x).unwrap() },
        );
        let step = &b.steps()[s0.0 as usize];
        // At most one of {Refl, Trans, Abs} — only Refl matches => true.
        let amo = StepPattern::at_most_one(vec![
            StepPattern::Kind(StepKindTag::Refl),
            StepPattern::Kind(StepKindTag::Trans),
            StepPattern::Kind(StepKindTag::Abs),
        ]);
        assert!(amo.matches(step));
        // At most one of {Refl, Refl} — both match (same predicate)
        // so AtMostOne is false.
        let dup = StepPattern::at_most_one(vec![
            StepPattern::Kind(StepKindTag::Refl),
            StepPattern::Kind(StepKindTag::Refl),
        ]);
        assert!(!dup.matches(step));
    }

    #[test]
    fn step_pattern_exactly_one_equals_xor_at_n_eq_2() {
        let x = Term::var("x", int_());
        let mut b = CertBuilder::new();
        let s0 = b.add(
            StepBody::Refl(x.clone()),
            Sequent { hyps: vec![], concl: Term::mk_eq(x.clone(), x).unwrap() },
        );
        let step = &b.steps()[s0.0 as usize];
        let xor = StepPattern::xor(
            StepPattern::Kind(StepKindTag::Refl),
            StepPattern::Kind(StepKindTag::Trans),
        );
        let exactly = StepPattern::exactly_one(vec![
            StepPattern::Kind(StepKindTag::Refl),
            StepPattern::Kind(StepKindTag::Trans),
        ]);
        assert_eq!(xor.matches(step), exactly.matches(step));
    }

    #[test]
    fn pattern_marker_attaches_to_builder() {
        let x = Term::var("x", int_());
        let mut b = CertBuilder::new();
        let s0 = b.add(
            StepBody::Refl(x.clone()),
            Sequent { hyps: vec![], concl: Term::mk_eq(x.clone(), x).unwrap() },
        );
        let marker = PatternMarker {
            pattern: StepPattern::Kind(StepKindTag::Refl),
            local_markers: ClassicalMarkerSet {
                should: ClassicalSet::from_iter([
                    ClassicalModuleFamily::Propositional,
                ]),
                allow: vec![],
            },
            name: None,
            source_loc: None,
        };
        b.add_pattern_marker(marker);
        let cert = b.finalize(s0);
        assert_eq!(cert.pattern_markers.len(), 1);
    }

    #[test]
    fn mid_block_attaches_to_builder() {
        let x = Term::var("x", int_());
        let mut b = CertBuilder::new();
        let s0 = b.add(
            StepBody::Refl(x.clone()),
            Sequent { hyps: vec![], concl: Term::mk_eq(x.clone(), x).unwrap() },
        );
        let block = MidBlock {
            name: Some("test_block".into()),
            contents: vec![MidBlockItem::Step(s0)],
            local_markers: ClassicalMarkerSet::empty(),
            exported_markers: ClassicalMarkerSet::empty(),
        };
        b.add_mid_block(block);
        let cert = b.finalize(s0);
        assert_eq!(cert.mid_blocks.len(), 1);
        assert_eq!(cert.mid_blocks[0].name.as_deref(), Some("test_block"));
    }

    #[test]
    #[should_panic(expected = "at_most_one requires at least 2")]
    fn at_most_one_panics_on_single_input() {
        let _ = StepPattern::at_most_one(vec![
            StepPattern::Kind(StepKindTag::Refl),
        ]);
    }

    #[test]
    #[should_panic(expected = "exactly_one requires at least 2")]
    fn exactly_one_panics_on_single_input() {
        let _ = StepPattern::exactly_one(vec![
            StepPattern::Kind(StepKindTag::Refl),
        ]);
    }
}
