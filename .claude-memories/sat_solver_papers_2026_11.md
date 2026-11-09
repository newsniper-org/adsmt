---
name: sat-solver-papers-2026-11
description: 오너가 2026-11-08 준 adsmt 내부 자체 SAT solver 개량용 참고 논문 5편(arXiv)
metadata:
  type: reference
---
adsmt 내부 자체 SAT solver 개량에 참고할 논문 (오너 제공, 아직 미독):
- arXiv 2605.09347v1
- arXiv 2605.15002v1
- arXiv 2605.28220v1
- arXiv 2608.24255v1
- arXiv 2501.07457v1

**How to apply:** SAT 코어 개량 작업 시 먼저 읽고 적용 후보를 정리. 읽기 전 구현 착수 금지. 관련: [[oxiz_sat_core_redesign]].

## 오너 지시 2026-11-08
- 먼저 SAT 코어 개량부터 (r3y보다 앞).
- CSFLOC(2608.24255)는 CDCL+CSFLOC 하이브리드의 기본 설계를 제대로 해 둔 뒤에 실험.
- CDCL(⊕)(2605.15002)는 시스템 업스트림 Verus(/usr/bin/verus 0.2026.10.18)로 선검증부터.
- 선검증 1차: ~/.cache/ad1-owner/verus-xor/xor_res.rs — 7 verified/0 errors (par 선형성, 방정식 덧셈 건전성, 선형 분해 Res(⊕) 건전성, 0=1 모순). 미검증: 가우스 전파·충돌분석·DRAT 인증서와의 접합.

## 진행 2026-11-08 (브랜치 heap-based-vsids, 미푸시, main 미병합)
- 계측 결과: 실제 파이프라인에서 CDCL 코어 비중 ~1.3%(lukb 217), 순수 SAT에선 결정 휴리스틱 69%였음. 상세 ~/.cache/ad1-owner/satprof_results_2026-11-08.md.
- 구현: 힙 VSIDS, 예산 max(64*28, 64*절수), in-place 재시작, 학습절→DRAT 증인, 전파 정리+Fx 해시 (커밋 fe0dcbe2, 9cb9ac04, 60e0609a).
- 오너 지시: 재시작·DRAT·전파 순으로 해결 완료; "항목 4"(abductive 어휘 변화 등)는 fix 과정에서 변동 가능하므로 결정 대기.
- 남음: 추적/seed 경로의 옛 방식, 전파의 밀집 인덱스 전환, 논문 트랙(CDCL(⊕) LinRes, CSFLOC 하이브리드)은 후순위.

## 2026-11-08 후속
- main은 heap-based-vsids로 fast-forward 병합(브랜치 보존), origin에 main·heap-based-vsids 둘 다 push 완료(449e80ad). 오너가 명시 지시한 push이며 기본 규칙은 여전히 "푸시 금지".
- adsmt-cert: Drat 증인이 atoms로 바인딩됨(docs/design/DRAT_BINDING.md), LinRes 증인+검사기 추가(생산자 없음, 후보 호스트=오너의 rIC3 포크). 후속 후보: AOT 프렐류드를 가정으로 올려 AOT 인증서 바인딩, 다른 증인 종류의 hyps 바인딩, 와이어 CONTRACT_VERSION 결정.
