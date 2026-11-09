---
name: feedback-scratchpad-shared-with-agents
description: "The session scratchpad is shared with workflow subagents and got wiped mid-run; keep owner scripts, baselines and verdict files under ~/.cache/ad1-owner/"
metadata:
  node_type: memory
  type: feedback
  originSessionId: 5ec69da0-44f6-4502-8273-a98a682a7a55
  modified: 2026-10-24T10:22:52.225Z
---

During the 2026-10 fix-round workflows, my own measurement scripts (corpus_ab.sh, diffrun.py) and probe directories in the session scratchpad disappeared while subagents were running; the subagents write and clean in the same directory.

**Why:** the scratchpad path is session-scoped, not agent-scoped, and agents are told to clean up after themselves.

**Disk (2026-10-06):** /home is btrfs and ran out of unallocated space (ld Bus error) under parallel agent builds (each target dir 2–8 GB). The user offered `/run/media/ybi/6ee5fba6-c9b3-4c4c-954f-89d39f34b4c7/.cache/` (separate btrfs device, exec allowed, symlinks fine): put workflow CARGO_TARGET_DIRs and agent scratch under `/run/media/ybi/6ee5fba6-c9b3-4c4c-954f-89d39f34b4c7/.cache/ad1-wf/` in new scripts; `~/.cache/ad1-wf` still holds symlinks into it for older paths.

**2026-10-12 (owner request "언제라도 재시작할 수 있도록 캐시를 전부 외장SSD로"):** ad1-owner, ad1-wf, ad1-base, ad1-oxiz-target, ad1-exp3, advphase now physically live under the external `.cache/`; `~/.cache/<name>` are symlinks. AD1/target and the integration worktree's target are symlinks into `.cache/ad1-targets/`. Workflow journals/scripts are copied to `.cache/ad1-session-backup/`. Resume state: `ad1-owner/RESUME.md`.

**2026-10-24:** the external disk filled too (64 KB free; /home btrfs metadata ENOSPC as well) from ~70 per-round agent target dirs (272 GB in targets). Owner approved deleting finished-round targets (list in ad1-owner/deleted_targets_2026-10-24.txt). In new workflow prompts, tell agents to delete the target dirs they created when they finish, and to reuse the shared per-branch target (esc6-target, deloff-target) instead of fresh cleantargets where a clean build isn't required.

**How to apply:** keep anything the owner needs after a workflow (A/B scripts, base binaries, extracted verdict JSON, repro files) under `~/.cache/ad1-owner/` (scripts: corpus_ab.sh, diffrun.py live there now); tell agents to use `/home/ybi/.cache/ad1-wf/<group>-<role>-work` for their scratch and never to delete files they did not create. Related: [[feedback-workflow-resume-prefix-cache]], [[feedback-ab-verify-the-artifact]].
