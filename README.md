# Agent IFC Boundaries

**다중 주체 LLM 에이전트의 정보 흐름 통제**  
공동 관찰을 고려한 공개 계획과 네 가지 집행 경계 · 심사 전 연구 원고 제2판 · 2026-12-20

[논문 PDF · 35쪽](paper/agent-ifc-boundaries.pdf) · [원고와 영문 초록](paper/manuscript.ko.md) · [BibTeX](paper/references.bib) · [에이전트용 자료](agents/README.md) · [Rattle](rattle/src/lib.rt)

동부와 서부 지점이 각자의 출하 시간대만 알려 주는 상황을 가정하자. 시간대가 독립이고 오전과 오후가 같은 확률이라면 한 지점의 답만으로는 두 출하가 겹치는지 알 수 없다. 두 답을 같은 배차 시스템에 저장하면 이 사실을 확정할 수 있다. **승인을 각각 완벽히 집행해도 두 공개가 함께 만드는 추론은 남는다.**

## 공동 관찰 기반 공개 계획 모델

*Release Planning under Joint Observation*은 여러 주체가 각자의 관찰을 합쳐 특정 사실을 추론하는 상황을 다룬다. [Agent Messaging Architecture](https://kairose-master.github.io/agent-messaging-architecture/en/)의 제약 보존, 세션 격리, 소유자 승인, 공동 감사 문제를 연결했다. [위키 대조표](agents/wiki-map.json)는 아홉 장과 참고문헌 56건을 이 논문과 연결한다. 관련 연구와 제안의 구분은 §9.2에 있다.

![공개 계획과 서명된 효과별 실행](figures/joint-architecture.svg)

1. **업무에 필요한 답을 고정한다.** 값을 지운 답은 안전해도 필요한 정보를 복원할 수 없으면 제외한다.
2. **실제 비밀값을 읽기 전에 조합을 검사한다.** 집단마다 보조지식, 이전 공개와 새 관찰을 결합한다. 가능한 관찰 중 하나라도 비밀을 맞힐 확률이 상한을 넘으면 해당 조합을 제외한다.
3. **여러 방의 공개를 함께 예약한다.** 실제로 나온 값 대신 공개할 함수 전체를 같은 이력에 남긴다. 다른 세션이 동시에 요청하면 최신 이력에서 다시 판정한다.
4. **효과를 확정할 때 다시 검사한다.** 예약, 서명된 본문, 수신자, 호출 권한과 최신 세대를 대조한다. 기밀 해제는 해당 공개 한 건에 한정된다.

[계획기와 저장소](src/joint.py) · [서명된 로컬 실행기](src/gate.py) · [영문 설계 계약](agents/model.md) · [입력 예시](examples/joint-profile.json) · [예상 결과](examples/joint-plan.json)

## 무엇을 검증했는가

| 위치 | 내용 | 결과 |
|---|---|---|
| §1–7 | 승인, 손실 변환, 감사, MCP 위임 | 신뢰 경계와 서명 대상, 집행 불변식, Rattle 스케치 |
| §8 | [두 소유자의 레이블 상태 114,688개](examples/enumeration.json) | 제어 의존성 생략 시 14,735개, 한 소유자만 확인하면 43,362개 오허용 |
| §9–10 | 필수 답을 합쳤을 때 일어나는 충돌 | 필수 답 자체가 상한을 넘으면 답을 보존하는 어떤 표현도 위반을 없애지 못함 |
| §11 | 이력 직렬화와 실제 관찰에 대한 조건부 명제 | 비밀에 따라 달라지는 승인 거절은 가정을 깨뜨릴 수 있음 |
| §12 | [8개 상태에서 개별적으로 안전한 이진 함수 70개](examples/joint-results.json) | 세 항 조합 54,740개 중 모든 두 항 검사를 통과한 9,928개에서 192개가 공동 기준 위반 |
| §13 | 실제 배포를 위한 후속 과제 | 누락된 관찰자, 분포 변화, 취소와 지연, 조직 간 이력 공유 |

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
.venv/bin/python scripts/evidence.py J05
```

기본 계획은 서부 두 업무를 선택한다. 이미 동부 시간을 공개한 두 번째 실행에서는 남은 두 업무를 모두 보류한다. 이 명령은 가상 계획만 출력한다. 예약과 서명 소비는 [공동 관찰 테스트](tests/test_joint.py)에서 임시 DB를 사용해 확인할 수 있다.

- 기본 검사는 출처 65건, 짧은 원문 발췌 65건, 주장 27건, 위키 색인, 6개 스키마, 논문의 수치와 두 실험의 재현성을 확인한다.
- [기존 로컬 검사](tests/test_gate.py) 13개와 [공동 관찰 검사](tests/test_joint.py) 13개를 실행한다. 키와 임시 데이터베이스는 테스트 중 생성한다.
- [서명 전 예시](examples/unsigned.json)와 [프로토콜](schemas/README.md)에 전체 설계와 로컬 구현의 차이를 기록했다.

### 문서 빌드

`python3 scripts/build_examples.py`는 기존 다섯 스키마와 관련 예시를 만든다. `python3 scripts/paper.py --refs-only`는 원고의 참고문헌과 BibTeX을 다시 만든다. 전체 PDF는 Pandoc 3.1.11.1, WeasyPrint 70.0, Noto Sans/Serif CJK KR, DejaVu 글꼴이 설치된 Linux에서 `python3 scripts/paper.py`로 생성했다.

### 적용 한계

제안은 유한한 상태 표, 고정된 분포, 관찰 집단의 열거, 비밀과 독립인 작업 선택을 전제로 한다. 임의의 자연어 요약을 자동으로 안전하다고 인증하지 않는다. 배포용 MCP 서버, 원격 원자성, 조직 간 신뢰 서비스, 사용자 실험은 구현 범위 밖이다. 세 Rattle 함수는 컴파일과 증명을 수행하지 않은 [코드 스케치](rattle/README.md)다.
