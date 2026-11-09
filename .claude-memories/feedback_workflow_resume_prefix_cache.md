---
name: feedback-workflow-resume-prefix-cache
description: Workflow resumeFromRunId caches by call-order prefix; a pipeline() run resumed after interruption re-runs COMPLETED agents live — write a continuation script from the journal instead
metadata:
  node_type: memory
  type: feedback
  originSessionId: 5ec69da0-44f6-4502-8273-a98a682a7a55
  modified: 2026-10-02T14:47:36.009Z
---

Resuming an interrupted pipeline()-based workflow with `resumeFromRunId` re-ran agents that had already completed (2026-10-02, run wf_496b654d-741): cached agents finish instantly, so the interleaving differs from the original run, the call-order prefix diverges, and every later call goes live. A re-run implementer would have committed a second time on a branch that already carried later iterations. Caught within a minute by reading journal.jsonl; stopped with TaskStop; no damage.

**Why:** the cache key is the longest unchanged prefix of agent() calls in call order, not a per-agent lookup, and parallel stages reorder on replay.

**How to apply:** after an interruption, do not resume a pipeline/parallel workflow. Instead extract each completed agent's result from journal.jsonl (map `started.key → label`, then `result.key → result`) into files, inspect the worktrees for half-done work the killed agents left behind, and write a continuation script that starts each group from its recorded state. Only resume with resumeFromRunId for strictly sequential scripts. Related: [[feedback-subagent-background-early-return]].
