---
name: oxiz-delegation-opt-in
description: Owner decided 2026-10-11 that OxiZ delegation is OFF by default (opt-in ADSMT_DELEGATE=1); measure/verify the native path as the default
metadata:
  node_type: memory
  type: project
  originSessionId: 5ec69da0-44f6-4502-8273-a98a682a7a55
  modified: 2026-10-11T07:18:53.943Z
---

On 2026-10-11 the owner said "지금부터는 OxiZ 위임을 꺼놓는 걸 기본으로" — OxiZ delegation becomes opt-in (`ADSMT_DELEGATE=1`; `ADSMT_NO_DELEGATION=1` still accepted and wins). Implemented on branch wf/delegate-off (forked from wf/integration 4ba6caf4), to be merged into wf/integration.

**Why:** fix rounds kept finding wrong answers that came through OxiZ (array/string/FP/set false verdicts, delegated lu-kb false unsat), on top of the earlier [[oxiz-relationship]] history.

**How to apply:** default measurements and verifier lenses test the native path; a "delegated" measurement must set ADSMT_DELEGATE=1 (not merely unset ADSMT_NO_DELEGATION). Tell verus-fork in the pending reply ([[verus-fork-integration]]).
