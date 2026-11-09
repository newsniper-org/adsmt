---
name: theorem-package-decision
description: "Owner decision 2026-11-07 — lu-kb theorem packages admit ONLY recheckable `theorem`; `postulate … cite` is NOT allowed (no non-recheckable trust source). adsmt-ir-lukb has no import/theorem/postulate yet."
metadata:
  type: project
---

Owner decision (2026-11-07): of LUKB_SUCCESSOR_SURFACE.md §7's two kinds of trusted proposition, only **`theorem`** (machine-discharged, certificate re-checked by the consumer) is admitted. **`postulate … cite` is dropped**: it would be a non-recheckable trust source ([[feedback-gate-policy-soundness-only]], standing rule).

**Why:** a false postulate makes every later proof vacuous, and a citation cannot be rechecked. A theorem imported by certificate recheck stays inside the "recheckable" rule.

**How to apply:**
- Design `import` of theorem packages as: package = lu-kb module + certificates; the consumer re-checks each cert (`Certificate::recheck`, `Theorem` is not deserializable, so it is rebuilt through the kernel); the BLAKE3-512 digest is integrity/content address only, never a substitute for the recheck.
- Cert faith (`TrustSource::Theory`, not `TheoryVerified`) of an imported theorem must stay visible: MOREFAITH 0 gate.
- No `postulate` item, no `cite`; a statement is importable only with a recheckable cert. The owner's FLT scenario ("someone proved FLT with adsmt, I import it") was just an EXAMPLE of the general feature: import a third party's adsmt-proved theorem into my lu-kb code.
- State of the code (checked 2026-11-07, check_lukb built 2026-10-02): adsmt-ir-lukb has no import/theorem/postulate (items: sort/const/fn/data/axiom/assume/goal); any Nat-typed statement (the §7.2 FLT statement is one example) fails to elaborate because Nat->Int injection does not work for pow(x,n), Nat `+`, Nat `exists` (`expected Int, found Nat`, `Add not available on sort Nat`, `comparison on non-numeric sort Nat`). Fix that first.
- Related: [[external-solver-integration]] (same T2 rule: external proofs enter only via a checker), [[adsmt-emit-system]].

## 2026-11-08 lukb 설계 워크플로 후 오너 결정 (1~3)
- import 방향 이름 = `admit` (crate adsmt-admit; 산출물 "theorem package"; 표면 키워드 `import`).
- `assume`과 `axiom`은 별개 항목으로 유지 (axiom=전역 약속·패키지 불가, assume=목표/정리 국소 전제·내보내기 불가).
- 본문 없는 시그니처/상수의 계약·정제 = 명시적 `NAME.contract` Axiom (권고안).
- 미결정(4~11): Opaque LIA 거부, Nat 양수성 위치, Nat+Nat 소트, 하드 키워드, 중첩 인스턴스 파라미터/조건부, 같은 이름·다른 해시, lu-query 폴백 삭제. 상세 lukb_design_results.json (~/.cache/ad1-owner/).
- 선결: adsmt-cert Drat 바인딩 결함(S2) 없이는 import 출시 금지.
