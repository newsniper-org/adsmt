---
name: feedback-delete-dead-caches
description: "Owner rule (2026-10-25): delete caches that are certainly no longer needed immediately — e.g. cargo target dirs of finished workflow roles — without waiting for the disk to fill"
metadata:
  node_type: memory
  type: feedback
  originSessionId: 5ec69da0-44f6-4502-8273-a98a682a7a55
  modified: 2026-10-25T02:46:20.924Z
---

Owner: "\"확실하게 불필요해진\" 캐시파일들은 즉각 삭제하는 게 좋겠어." (2026-10-25)

**Why:** on 2026-10-24 the external SSD (also swap) hit 64 KB free and /home btrfs metadata hit ENOSPC, from ~150 per-role agent target dirs; builds and tests failed mid-round.

**How to apply:**
- When a workflow completes, right after extracting its results, delete the cargo target dirs (dirs holding CACHEDIR.TAG) under that workflow's role scratch dirs (`ad1-wf/<group>-<role>-work/**`, `/dev/shm/<role>*`, stray `~/.cache/<role>-build`).
- Before deleting, check that no running workflow uses them (ps args, /proc cwd/exe).
- Keep:
  - the shared per-branch targets (esc6-target, deloff-target, wt-*/target);
  - ad1-targets, ad1-base, ad1-oxiz-target;
  - the shared buildrev.sh target `r3p-fix2-work/tgt-rev`;
  - all data: corpora, jsonl, bin/ copies, results;
  - anything not from AD1 (ccache, uv, pypoetry, ric3-review, huggingface).
- Record each deletion list in `ad1-owner/deleted_targets_<date>.txt`.
- Workflow prompts tell agents to delete the target dirs they create before reporting.

Related: [[feedback-scratchpad-shared-with-agents]].
