# Agent IFC Boundaries

**다중 주체 LLM 에이전트의 정보 흐름 통제**  
Enforcing Information Flow in Multi-Principal LLM Agents · 2026-12-20 · 심사 전 연구 원고

[논문 PDF](paper/agent-ifc-boundaries.pdf) · [한국어 원고와 영문 초록](paper/manuscript.ko.md) · [참고문헌](paper/references.bib) · [에이전트용 자료](agents/README.md) · [Rattle](rattle/src/lib.rt)

거래가 성사된 날에만 `REVIEW`라는 고정 알림을 보낸다면, 거래처는 본문을 읽지 않고도 거래 결과를 안다. 이 연구는 수신자가 관찰하는 **내용, 목적지, 발송 여부와 시점**을 묶어 공개의 단위로 삼는다. 승인된 결과만 제한적으로 내보내고 원본과 요약문의 레이블은 유지한다.

## 연구 내용

| 논문 | 집행 지점 | 설계 질문 |
|---|---|---|
| §1–2 | 소유자별 정책과 신뢰 경계 | 누가 누구를 대신해 무엇을 허용할 수 있는가 |
| §3 | 서명된 기밀 해제 승인 | 검토한 결과가 실제 전송과 일치하는가 |
| §4 | 모델 출력, 장기 기억과 RAG | 변환 과정에서 제어·데이터 의존성이 사라지는가 |
| §5 | 커널, 게이트웨이, 증거 저장소 | 기록을 만든 주체와 증거를 검증하는 주체가 분리됐는가 |
| §6 | MCP 도구와 위임 | 누가 어느 세션에서 어떤 효과를 허가했는가 |
| §7–9 | 조건부 논증 및 합성 실험 | 검사 하나를 빼면 어떤 상태가 잘못 허용되는가 |

## 주요 결과

[유한 상태 실험](examples/enumeration.json)에서 2명의 소유자, 3명의 독자, 2개의 레이블 입력과 승인 조합으로 구성한 114,688개 상태를 비교했다. 기준 판정은 77,391개를 거부했다.

| 검사 방식 | 잘못 허용 | 잘못 거부 |
|---|---:|---:|
| 기밀 레이블 합류 후 완화 대상 전원 확인 | 0 | 0 |
| 제어 의존성 무시 | 14,735 | 0 |
| 완화 대상 중 한 명만 확인 | 43,362 | 0 |
| 작성자의 공개 레이블 상속 | 77,391 | 0 |
| 기밀 해제를 전부 차단 | 0 | 34,029 |

각 행은 독립된 변형이다. 수치는 한정된 모형의 상태 수다. 서비스 사고율이나 실제 모델의 보안 성능으로 해석할 수 없다.

## 재현

Python 3.12에서 확인했다. 저장소 루트에서 다음을 실행한다. 의존성 설치 뒤의 검사는 오프라인에서 동작한다. 테스트용 키와 임시 데이터베이스는 실행 시 생성한다.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python scripts/check.py
.venv/bin/python scripts/enumerate_policy.py
.venv/bin/python scripts/evidence.py B03
```

- [출처](agents/sources.jsonl) 52건, [원문 발췌](agents/excerpts.jsonl) 52건, [주장](agents/claims.jsonl) 19건을 ID로 대조한다. 원문 전체는 각 URL에서 열람할 수 있다.
- [서명 전 예시](examples/unsigned.json)와 [스키마](schemas/)의 구조, 문서 간 해시, 본문·서명자·대상 참조를 확인한다. [프로토콜 설명](schemas/README.md)에 예시와 구현의 차이를 적었다.
- [참조 구현](src/gate.py)에 대해 [13개 테스트](tests/test_gate.py)를 실행한다. 병렬 재사용, 목적지·본문·위임 변경, 만료, 감사 증거 검증을 포함한다.

### 문서 빌드

`python3 scripts/build_examples.py`는 합성 예시와 스키마를 재생성한다. `python3 scripts/paper.py --refs-only`는 원고의 문헌 링크와 BibTeX을 다시 만든다. PDF 전체 빌드는 Pandoc 3.1.11.1, WeasyPrint 70.0, Noto Sans/Serif CJK KR, DejaVu 글꼴을 갖춘 Linux에서 `python3 scripts/paper.py`로 확인했다. 이때 본문 출처 표시는 [S01] 같은 ID로 유지한다.

### 적용 한계

연구용 로컬 모델이다. 실제 MCP 서버 호출, OAuth 인증, 원격 원자성, 조직 간 키 관리, 승인 화면의 사용자 실험은 포함하지 않는다. JSON Schema는 구조를 검사한다. Rattle의 두 함수는 컴파일·증명하지 않은 [설계 스케치](rattle/README.md)다. 실행 전에는 인증된 현재 상태, 최종 효과의 의미, 중복 방지와 감사 경계를 독립적으로 구현해야 한다.
