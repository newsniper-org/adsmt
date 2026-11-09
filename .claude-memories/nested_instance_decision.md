---
name: nested-instance-decision
description: "Owner decision 2026-11-07 — lu-kb nested `instance` semantics = lexical scope + hierarchical namespace (Isabelle sublocale-like; inner dict is a closed function of the outer dict), NOT lu-query's flattening. Parser exists; nothing else is wired."
metadata:
  type: project
---

Owner decision (2026-11-07): nested instances take **lexical scope + hierarchical namespace** (design of .claude-conversations/2026-05-12-smt-solver-design.md Layer 3, Q3), not the flat accumulation lu-query does today.

Meaning: the inner instance is named hierarchically (`Processable.Batchable`), is active only where the outer instance is active, and is encoded as a closed function `Batchable_…_under_Processable : Processable_dict(…) -> Batchable_dict(…)`. The outer HEAD (not only its `where`) is a premise; inner methods can use the outer dict.

**Why:** flattening (lu-query `load_instance`) keeps only the parents' `where` clauses, drops the outer head and methods, and leaves no outer dependency in a proof — unsafe once instances carry laws ([[lawful-type-relation-instances]]).

**How to apply:**
- State of the code (checked 2026-11-07): parser/AST done (`adsmt-parser-lu-kb`, `InstanceMember::NestedInstance`, 2 tests pass); lu-query flattens (no nested test); `adsmt-class` has `Instance.enclosing` but resolve/declare_instance never use it as scope (only the `!eq-sync` marker); no code turns parsed instances into `adsmt_class::Instance`; shim returns Unsupported; `adsmt-ir-lukb` has no instance/relation items.
- To build: parsed InstanceDecl -> Instance lowering with a path in `enclosing`; resolution requires the enclosing instance resolved; dict encoding as a function of the outer dict; cert records the dependency; a nested instance's laws may assume the outer's laws only if the outer's laws were proven; lu-query's flattening is to be DISCARDED COMPLETELY and replaced by new code (owner 2026-11-07): no legacy path kept, no compatibility shim.
- Part of the lu-kb design workflow (start after r3x), together with [[theorem-package-decision]]. Related: [[feedback-type-relation-is-typeclass]].

## 오너 확정 2026-11-09 (문법 구현 착수 시)
- 안쪽 인스턴스는 바깥의 타입 매개변수를 **공유**, 잎 이름은 **사용자가 직접 작성**. 단, 안쪽 인스턴스가 구현하는 type relation이 바깥쪽 인스턴스가 구현하는 type relation 선언의 내부에 선언되어 있어야 하는 것은 **아니다**.
- 하드 키워드 채택(theorem import as relation instance overlap where; `def` 제외). lu-query 평탄화 삭제 후 기본 메서드 끌어올림·HashMap 순서 폴백 삭제, 옛 .kb 파서의 Instance/Relation/Import AST 퇴역.
- 문법은 adsmt-ir-lukb에 LANDED(3db381a5, 로컬), 해소(elab)는 전부 Unsupported — S3~S7 미구현.
