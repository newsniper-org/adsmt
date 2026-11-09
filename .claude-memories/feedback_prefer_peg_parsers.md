---
name: prefer-peg-parsers
description: "오너 선호 2026-11-09 — 파서는 특별한 경우가 아니면 PEG 방식. lukb 파서를 `peg` 0.8.6(토큰 입력)으로 재작성함"
metadata:
  node_type: memory
  type: feedback
  originSessionId: 5ec69da0-44f6-4502-8273-a98a682a7a55
  modified: 2026-11-09T04:38:01.540Z
---

파서는 특별한 사유가 없으면 **PEG 방식**으로 쓴다 (오너 2026-11-09). `peg` 크레이트는 최신(0.8.6) 사용.

**Why:** 오너 선호. 손으로 쓴 재귀 하강/전위 파서는 전방탐색 규칙이 흩어져 있어 문법 버그의 온상이었다(예: `and` 뒤 `fn` 판별 규칙이 56개 코퍼스 파일을 깨뜨렸던 사건).

**How to apply:**
- `adsmt-ir-lukb/src/parser.rs`가 PEG(토큰 슬라이스 입력). `peg`는 `[T]` 입력에 `T: Copy`를 요구하므로 `Toks<'a>` 래퍼가 `&(Tok, usize)`를 내놓는다. 토큰 규칙은 `quiet!{…} / expected!("`:`")`로 감싸야 오류 메시지가 읽힌다.
- 이전 손파서는 `parser_rd.rs`(cfg(test))로 남겨 차등 오라클로 사용. 새 문법 확장이 공유 문법을 건드리면 코퍼스 차등 테스트로 확인.
- 아직 손파서인 곳: OxiZ 파서(장기 고려 항목, [[oxiz-parser-peg-rewrite-consideration]]), adsmt-parsers/adsmt-parser-lu-kb(레거시, 퇴역 예정).
- 관련: [[nested-instance-decision]] — 안쪽 인스턴스가 구현하는 type relation이 바깥쪽 인스턴스의 type relation 선언 내부에 선언되어 있을 필요는 없다(오너 2026-11-09).
