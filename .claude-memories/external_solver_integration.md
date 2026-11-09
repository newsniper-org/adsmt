---
name: external-solver-integration
description: "Owner decision 2026-10-31 — integrate open-source purpose-specific SMT/SAT solvers ASAP (perf+resources, feature completion, lost-answer recovery); 3 trust tiers incl. hint-only; rIC3 on the list"
metadata:
  node_type: memory
  type: project
  originSessionId: 5ec69da0-44f6-4502-8273-a98a682a7a55
  modified: 2026-10-31T02:43:49.446Z
---

Owner decision (2026-10-31): adsmt integrates open-source purpose-specific SMT/SAT solvers.
- Motivations, all three: overall performance and resource use; feature completion (ASP weak constraints, weighted abduction, …); recovering lost answers.
- Timing: as early as possible (overrides the "discuss, don't build before 1.0" stance of [[cas-integration-proposal]] for this track).
- Scope includes the hint-only tier.
- The owner explicitly added rIC3 (Rust IC3/PDR model checker) to the candidate list.

Trust tiers (my framing, accepted as the brainstorm basis):
1. sat models — the in-process kernel evaluates them; any solver may supply them.
2. unsat with a standard certificate — accepted only via a checker inside adsmt-cert (LRAT/DRAT, VeriPB, Farkas/VIPR, SOS/ideal identities, CHC invariants, AIGER certificates…).
3. hint-only — the external result (core, instances, invariant candidates, premises) is never an answer; adsmt re-proves natively.

**Why:** the no-non-recheckable-trust-source rule still holds; [[oxiz-delegation-opt-in]] showed that trusting a delegate's answer hurts.

**How to apply:**
- Every external call is opt-in.
- The static abstention rules ([[feedback-gate-policy-soundness-only]]) are applied before any external call.
- Record the binary version and md5 in the certificate.
- GPL tools (Yices, Singular) run as a subprocess only.
- The owner installs the tools by hand. Agents must not clone or build external sources; the auto-mode classifier denied that on 2026-10-31.
- Installed as of 2026-10-31: cadical, cryptominisat5, kissat 4.0.4, scip 10.1.0, soplex 8.1.0, vampire, eprover, Singular, abc, drat-trim, lrat-check, z3, cvc5. SoPlex and SCIP are pacman packages.
- SoPlex: GMP exact mode works. `--solvemode=2 --readmode=1` returns exact rational primal and dual values, so they can serve as Farkas certificates. The build reports `mode: debug`.
- SCIP: `exact/enable` plus `certificate/filename` writes a VIPR file.
- VeriPB 3.0.2 (Rust, MIT/Apache-2.0, about 25k lines with its crates) is installed by `cargo install` at ~/.cargo/bin/veripb, which is NOT on the agents' PATH, so call it by full path. Proof v3 lines end with `;`. Tested end to end: the genuine proof is verified and the forged proofs are rejected. `-e` elaborates a proof to its kernel form.
- Note: `pacman -Qi` prints Korean field names under this locale; use `pacman -Qo`.

Owner 2026-11-01: residual problems that r3v (wf/integration) does not fully solve should be patched through these backends. My boundary (stated to the owner): this applies to lost answers (budget/incompleteness, e.g. the 18 HO-probe sats lost to df7380c7, recdef S6 cases) only through T1 kernel-checked models / T2 certificates / T3 hints; a WRONG or forgery must still be fixed in our code, and checks the static abstention rules abstain on stay unknown (the rules run before any external call).
Same day the owner ACCEPTED: recdef S2 deviation (kernel-formed obligations + check_sat_with instead of check_sat_with_macros) and df7380c7 function-equality backstop staying outside ADSMT_RECDEF_MODEL.

Related: [[maxsat-integration-analysis]], [[oxiz-relationship]], [[adsmt-emit-system]].

Owner 2026-11-08: the owner is actively developing their OWN rIC3 fork. They want the experimental SAT-core ideas (CDCL(⊕) LinRes, CSFLOC hybrid; papers in [[sat-solver-papers-2026-11]]) tried in that fork as a delegation backend instead of inside adsmt's engine. Do NOT try to install anything yet (explicit). Not yet read: fork location/state.

rIC3 fork facts (read-only look 2026-11-08, ~/ric3-fork, branch v2/stage0, upstream pin 4d63899, src frozen per its AGENTS.md until the v2 baseline is measured): current work = redesign to remove the Bitwuzla dependency (docs/bv-backend-research.md; cheapest path = bitblast + `dyn Satif`). SAT layer: `logicrs::satif::Satif` trait (CaDiCaL, Kissat, GipSAT; GipSAT is IC3-specific, ~2.4k lines under src/gipsat). The owner says the fork has soundness errors in already-implemented parts and will fix them soon → do not build experiments (LinRes/CSFLOC) on it until that is done. Uses portable-algebraic-aotjit (same crate adsmt uses).
