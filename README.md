# Agent IFC Boundaries

**다중 주체 LLM 에이전트의 정보 흐름 통제**  
공동 관찰을 고려한 공개 계획과 네 가지 집행 경계 · 심사 전 연구 원고 제3판 · 2026-12-20

[한국어 PDF · 55쪽](paper/agent-ifc-boundaries.pdf) · [English PDF · 55 pp.](paper/agent-ifc-boundaries.en.pdf) · [한국어 원고](paper/manuscript.ko.md) · [English Manuscript](paper/manuscript.en.md) · [BibTeX](paper/references.bib) · [에이전트용 자료](agents/README.md) · [Rattle](rattle/src/lib.rt)

동부와 서부 지점이 각자의 출하 시간대만 알려 주는 상황을 가정하자. 시간대가 독립이고 오전과 오후가 같은 확률이라면 한 지점의 답만으로는 두 출하가 겹치는지 알 수 없다. 두 답을 같은 배차 시스템에 저장하면 이 사실을 확정할 수 있다. **승인을 각각 완벽히 집행해도 두 공개가 함께 만드는 추론은 남는다.**

## 공동 관찰 기반 공개 계획 모델

*Release Planning under Joint Observation*은 여러 주체가 각자의 관찰을 합쳐 특정 사실을 추론하는 상황을 다룬다. [Agent Messaging Architecture](https://kairose-master.github.io/agent-messaging-architecture/en/)의 제약 보존, 세션 격리, 소유자 승인, 공동 감사 문제를 연결했다. [위키 대조표](agents/wiki-map.json)는 아홉 장과 참고문헌 56건을 이 논문과 연결한다. 관련 연구와 제안의 구분은 §9.2에 있다.

![공개 계획과 서명된 효과별 실행](figures/joint-architecture.svg)

1. **업무에 필요한 답을 고정한다.** 값을 지운 답은 안전해도 필요한 정보를 복원할 수 없으면 제외한다.
2. **실제 비밀값을 읽기 전에 조합을 검사한다.** 집단마다 보조지식, 이전 공개와 새 관찰을 결합한다. 가능한 관찰 중 하나라도 비밀을 맞힐 확률이 상한을 넘으면 해당 조합을 제외한다.
3. **여러 방의 공개를 함께 예약한다.** 실제로 나온 값 대신 공개할 함수 전체를 같은 이력에 남긴다. 다른 세션이 동시에 요청하면 최신 이력에서 다시 판정한다.
4. **효과를 확정할 때 다시 검사한다.** 예약, 서명된 본문, 수신자, 호출 권한과 최신 세대를 대조한다. 기밀 해제는 해당 공개 한 건에 한정된다.

[계획기와 저장소](src/joint.py) · [서명된 로컬 실행기](src/gate.py) · [영문 설계 계약](agents/model.md) · [입력 예시](examples/joint-profile.json) · [예상 결과](examples/joint-plan.json)

## 제3판에서 추가한 질문

**조직 간 통신이 끊기면 어떤 업무를 독립적으로 처리해도 될까?** 안전한 공통 이력을 고정하고, 각 작업을 한 조직에만 배정하며, 각 조직이 현지에서 유효한 어떤 조합이든 고를 수 있다고 가정한다. 이때 모든 현지 선택의 합집합이 안전할 필요충분조건은 **금지되는 최소 조합이 조직 경계를 가로지르지 않는 것**이다.

이 조건을 이용해 통신 단절 전에 보류할 업무를 선택했다. 이전 예시에서 동부와 서부의 각 통지가 함께 공개될 수 없으므로 분리 운영 중에는 동부 하나를 보류하거나 서부 둘을 보류해야 한다. 일곱 요청 유형이 같은 비중일 때 전자의 총 업무 가치는 24, 후자는 20이다. 매 요청을 중앙에서 함께 선택할 수 있을 때는 33이다.

| 두 프로세스가 서로 충돌하는 두 업무를 요청 | 남은 예약 | 결합해도 안전한가 |
|---|---:|---|
| 파일 하나를 공유 | 1건 | 예 |
| 별도 파일, 사전 제한 없음 | 2건 | 아니요 |
| 별도 파일, 사전 배정 적용 | 1건 | 예 |

이 표는 임시 SQLite 파일에서 실행한 결과다. 별도 파일 실험은 예약 단계에서 멈췄고 실제 메시지를 보내지 않았다. 별도의 종료 실험에서는 같은 서명 요청을 재시도해도 최종 로컬 승인 기록이 한 건만 남았다.

[독립 실행 조건과 재현 절차](agents/partitions.md) · [배정 코드](src/partition.py) · [상태 전이 모델](src/protocol_model.py) · [최단 반례](examples/partition-results.json) · [프로세스 장애 실험](examples/process-results.json)

## 무엇을 검증했는가

| 위치 | 내용 | 결과 |
|---|---|---|
| §1–7 | 승인, 손실 변환, 감사, MCP 위임 | 신뢰 경계와 서명 대상, 집행 불변식, Rattle 스케치 |
| §8 | [두 소유자의 레이블 상태 114,688개](examples/enumeration.json) | 제어 의존성 생략 시 14,735개, 한 소유자만 확인하면 43,362개 오허용 |
| §9–10 | 필수 답을 합쳤을 때 일어나는 충돌 | 필수 답 자체가 상한을 넘으면 답을 보존하는 어떤 표현도 위반을 없애지 못함 |
| §11 | 이력 직렬화와 실제 관찰에 대한 조건부 명제 | 비밀에 따라 달라지는 승인 거절은 가정을 깨뜨릴 수 있음 |
| §12 | [8개 상태에서 개별적으로 안전한 이진 함수 70개](examples/joint-results.json) | 세 항 조합 54,740개 중 모든 두 항 검사를 통과한 9,928개에서 192개가 공동 기준 위반 |
| §13 | 두 조직에 세 함수를 나눈 164,220개 배치 | 직접 검사와 교차 충돌 기준의 불일치 0개, 두 항씩만 보면 위험한 배치 576개를 놓침 |
| §14 | 여섯 전이계의 도달 상태 전체와 로컬 자식 프로세스 실험 | 원장 분리, 이력 반환, 세대 검사 생략, 중복 방지 생략의 최단 반례 |
| §15 | 실제 배포를 위한 후속 과제 | 누락된 관찰자, 분포 변화, 취소와 지연, 조직 간 이력 공유 |

192는 조합론으로도 2 × (4!)² / 3! = 192로 확인했다. 4개 상태의 별도 예시에서는 먼저 가장 큰 한 작업을 고를 때의 가치가 5, 작업을 함께 고를 때는 6이었다. 이 수치는 명시한 합성 모형의 결과다. 실제 서비스의 사고율이나 평균 성능을 추정하지 않는다.

## 재현

Python 3.12에서 확인했다. 아래 명령은 저장소 루트에서 실행한다. 의존성 설치 후에는 네트워크와 서비스 계정이 필요 없다.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python scripts/check.py
.venv/bin/python scripts/plan.py
.venv/bin/python scripts/plan.py --prior-view east-slot
.venv/bin/python scripts/joint_experiment.py
.venv/bin/python scripts/enumerate_policy.py
.venv/bin/python scripts/partition_experiment.py
.venv/bin/python scripts/process_experiment.py
.venv/bin/python scripts/evidence.py P01
```

기본 계획은 서부 두 업무를 선택한다. 이미 동부 시간을 공개한 두 번째 실행에서는 남은 두 업무를 모두 보류한다. 이 명령은 가상 계획만 출력한다. 예약과 서명 소비는 [공동 관찰 테스트](tests/test_joint.py)에서 임시 DB를 사용해 확인할 수 있다.

- 기본 검사는 출처 71건, 짧은 원문 발췌 71건, 주장 34건, 위키 색인, 6개 스키마, 논문의 수치와 합성 실험의 재현성을 확인한다.
- [기존 로컬 검사](tests/test_gate.py) 13개, [공동 관찰 검사](tests/test_joint.py) 13개, [분리 운영 검사](tests/test_partition.py) 14개로 총 40개를 실행한다. 키와 임시 데이터베이스는 테스트 중 생성한다.
- [서명 전 예시](examples/unsigned.json)와 [프로토콜](schemas/README.md)에 전체 설계와 로컬 구현의 차이를 기록했다.

### 문서 빌드

`python3 scripts/build_examples.py`는 기존 다섯 스키마와 관련 예시를 만든다. `python3 scripts/paper.py --refs-only`는 원고의 참고문헌과 BibTeX을 다시 만든다. 전체 PDF는 Pandoc, WeasyPrint, Noto Sans/Serif(CJK KR 포함), DejaVu 글꼴이 설치된 Linux에서 한국어판은 `python3 scripts/paper.py --lang ko`(기본값), 영문 단독판은 `python3 scripts/paper.py --lang en`, 두 판 모두는 `python3 scripts/paper.py --lang all`로 각각 따로 조판한다.

### 적용 한계

제안은 유한한 상태 표, 고정된 분포, 관찰 집단의 열거, 비밀과 독립인 작업 선택을 전제로 한다. 임의의 자연어 요약을 자동으로 안전하다고 인증하지 않는다. 분리 운영 실험은 동일한 정책을 빈 원장에 사전 배정한 경우로 한정했다. 배포용 MCP 서버, 원격 원자성, 조직 간 신뢰 서비스, 사용자 실험은 구현 범위 밖이다. 세 Rattle 함수는 컴파일과 증명을 수행하지 않은 [코드 스케치](rattle/README.md)다.
