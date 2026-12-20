# 다중 주체 LLM 에이전트의 정보 흐름 통제

## 승인한 정보와 실제로 전달된 정보 사이의 네 가지 집행 경계

**Enforcing Information Flow in Multi-Principal LLM Agents**  
Signed release decisions, lossy transformations, external provenance and delegated execution

### 초록

사내 문서를 요약한 에이전트가 거래처에 ‘검토 중’을 뜻하는 여섯 바이트의 영문 상태 코드 REVIEW만 전달했다고 하자. 거래가 성사될 때만 이 알림을 보낸다면, 수신자는 본문을 읽기 전에 이미 거래 결과를 안다. 이 사례에서는 메시지의 내용, 발송 여부, 수신자와 그 관찰 기록까지 보호해야 한다.

본 연구는 분권형 정보 흐름 통제(DIFC)의 소유자별 정책과 권한 위임을 기준으로 인간의 승인, 언어 모델의 변환, 외부 감사 기록, MCP 도구 호출을 분석한다. 기존 연구와 표준에서 확인한 보장 범위를 구분하고, 동일한 관찰을 모든 단계에서 대조하는 프로토콜을 제안한다. 구체적으로 승인자는 변경 불가능한 공개 명세에 서명하고, 실행기는 실제 목적지와 최신 세션 상태를 확인한 뒤 한 번만 승인권을 소비한다. 원본과 파생 객체에는 기존 레이블을 보존한다.

고정된 관찰자에 대한 조건부 안전 명제를 제시하고 로컬 참조 구현으로 검토한다. 16개 동시 요청 중 하나만 승인 소비에 성공했다. 이 결과는 로컬 트랜잭션에 한정된다. 원격 효과의 단일 실행, 사용자의 이해, 추적되지 않은 부채널은 별도 가정으로 남는다.

### Abstract

A constant notification can reveal a secret when its occurrence depends on that secret. We model disclosure as an observer-specific event encompassing content, routing and occurrence. We connect owner-specific authority, conservative generation labels, independent provenance and invocation capabilities through a shared, immutable effect description. The proposed executor checks live state and atomically redeems a single grant. A local implementation tests substitution, replay and audit integrity. These tests establish neither distributed exactly-once execution nor end-to-end noninterference. We identify where stronger results require trusted mediation, narrower release functions or cooperation from the recipient.

**주제어**　정보 흐름 통제 · 기밀 해제 · 권한 위임 · 실행 출처 · MCP · Rattle

**논문 유형**　기술 종합 및 설계 연구　 /　심사 전 연구 원고　 /　2026년 12월 20일

<!-- sheet -->

# 1　연구 질문과 위협 모델

## 1.1　누가 무엇을 관찰하는가

이 논문은 하나의 질문에서 출발한다. 사용자가 확인한 공개 범위를 최종 실행기가 어떤 증거로 다시 판정할 수 있는가. 완전한 중재 원칙과 Flume의 통신 종단별 특권 분리는 모든 외부 효과를 집행 지점에 연결할 근거를 제공한다. [S05] [S06] 최근의 행동 증명서 연구도 행위, 승인 방식, 외부 결과의 연결을 다룬다. [S46] 본고는 이를 소유자별 정책, 발송 여부, 세션 변화에 함께 적용한다.

**연구 방법.** 2026년 12월 20일 기준으로 논문, 기술 명세, 구현 문서, 공개 시연을 목적 표집했다. 각 문헌에서 집행 주체, 신뢰하는 입력, 보장 대상, 제외한 채널을 추출했다. §3~6은 경계별 반례와 설계를 대응시키며 §7~8에서 조건부 명제와 구현을 검토한다. 문헌 검색의 완전성이나 사고 발생률을 추정하는 메타분석은 수행하지 않았다. 출처 번호는 원문으로 연결된다. 사전 공개 논문은 동료 심사 여부와 무관하게 해당 판본에서 확인한 주장만 사용했다.

## 1.2　공통 사례와 공격자

재무팀과 법무팀은 한 거래의 서로 다른 문서를 관리한다. 담당자는 양쪽을 읽을 수 있고, 거래처에는 정해진 시간에 승인된 진행 상태만 알릴 수 있다. 웹에서 들어온 메모에는 신뢰할 수 없는 제안이 섞여 있다. 요약 에이전트는 이 자료를 읽고, 검색 서비스는 파생물을 보관하며, 통지 에이전트는 별도 도구를 호출한다. 이 사례는 합성 예시다.

| 참여자 | 허용하는 능력 | 허용하지 않는 권한 |
|---|---|---|
| 모델·하위 에이전트 | 텍스트 생성, 도구 호출 제안, 병렬 재시도 | 레이블·위임·현재 상태·증거의 직접 발급 |
| 외부 작성자·수신자 | 자료에 영향, 본문·경로·알림 유무 관찰 | 집행기 키 사용, 비공개 로그 조회 |
| 신뢰 기반 | 입력 분류, 세션 격리, 승인 화면, 인가·상태 저장소, 최종 어댑터 | 원격 수신자의 사후 행위까지 통제한다고 가정할 수 없음 |

## 1.3　보호 경계

직접 네트워크, 파일, 하위 프로세스, 모델 제공자, 캐시와 텔레메트리를 포함한 모든 관찰 가능 경로를 열거한다. 중재를 우회하는 자격증명이나 통신 수단이 남으면 이후 명제의 전제가 깨진다. 커널·승인기·키 관리자의 동시 장악, 물리 부채널과 임의의 모델 내부 지식은 보장 밖이다. 실시간 지연까지 보호하려면 패딩과 고정 스케줄이 추가로 필요하다.

<!-- sheet -->

# 2　레이블과 권한의 형식화

## 2.1　고정된 소유자 집합에서의 DLM

Myers와 Liskov의 DLM에서 한 값은 여러 소유자의 독립된 정책을 가질 수 있다. 독자는 정책을 모두 만족해야 한다. 특정 소유자를 대리할 권한이 있을 때 그 소유자의 정책을 완화할 수 있다. [S02] [S03] 본고는 주체 집합 P, 고정 소유자 집합 O, 정책 세대 π를 둔다. 대리 관계를 반영해 실제 독자 집합으로 확장한 뒤 아래 연산을 수행한다. 적용할 정책이 없는 소유자는 독자 집합을 P로 둔다. 단, 출처 레이블 자체가 불명인 상태는 격리한다.

```text
C : O → 2^P                         Readers(C) = ⋂ₒ C(o)
C₁ ⊑ C₂   ⇔   ∀o. C₂(o) ⊆ C₁(o)    (C₁ ⊔ C₂)(o) = C₁(o) ∩ C₂(o)
B(C,D) = { o ∈ O | D ⊈ C(o) }      D = resolved observers
```

기밀성이 높아질수록 허용 독자는 줄어든다. 위 순서는 고정된 소유자별 보수적 비교다. 주체 위계에 따라 소유자 자체를 대체하는 일반 DLM의 모든 안전한 재레이블링을 판정하지 않는다. 동적 위임이나 그룹 변경은 정책 세대를 바꾼다.

## 2.2　하나의 관찰을 구성하는 정보

관찰 명세 E는 최종 본문 b, 표시되는 헤더·제목·첨부 m, 실제 수신자 집합 D, 호출 여부와 허용 시간 구간 q를 포함한다. 실행 경로를 고른 분기 조건이 민감할 수 있다. 수신자별로 보이는 필드가 다르면 관찰자별 투영을 따로 계산하거나 전체 필드의 합류를 사용한다.

```text
C* = C_session ⊔ C_pc ⊔ C_b ⊔ C_m ⊔ C_route ⊔ C_q
U* = ⋃ U_i                    U_i = possible untrusted influences
Flow(C*,D) ⇔ B(C*,D) = ∅
```

기밀성 C와 무결성 위험 U를 분리한다. 공개된 웹 문서는 기밀성이 낮아도 경로 결정권을 갖지 않는다. 발신 결정, 수신자, 계정, 목적에는 별도의 무결성 검사를 둔다. 신뢰할 수 없는 자료를 설명문에 넣을 수 있더라도 그 자료의 지시를 실행할 권한은 주지 않는다. 기밀 해제와 무결성 승격을 독립적으로 다루는 근거는 비가변성(nonmalleability)을 다룬 연구에 있다. [S04]

## 2.3　예시

재무 정책이 {담당자, 재무팀}, 법무 정책이 {담당자, 법무팀}이면 교집합에는 담당자만 남는다. 거래처 추가에는 두 소유자의 권한이 모두 필요하다. 담당자의 열람권이나 발신 계정에 부여한 쓰기 권한 어느 쪽도 그 권한을 함의하지 않는다.

<!-- sheet -->

# 3　인간 승인을 기밀 해제에 결속하기

## 3.1　형식적인 확인이 정책을 무력화하는 경로

“요약 결과를 공유할까요?”라는 질문은 어떤 저장소 버전인지, 공개 링크가 생기는지, 제목에 무엇이 포함되는지 알려 주지 않는다. 검토한 본문을 발송 직전에 다시 생성하거나 승인 결과를 세션 전역의 ‘공개 가능’ 표식으로 저장하면, 다음 에이전트는 원래의 제약을 알지 못한다. 여기서 **레이블 세탁**은 한 번의 승인이나 변환을 구실로 이후 모든 사용에서 제약을 제거하는 현상이다.

장기간에 걸친 보안 경고 연구는 반복된 경고에 대한 주의 감소를 관찰했다. 이를 에이전트의 오승인 확률로 그대로 환산할 수는 없다. [S07] 승인 분기의 구현도 독립적으로 실패한다. Deng 등의 사전 공개 연구는 선택한 n8n 워크플로를 서비스 요청을 가로채는 환경에서 재생했다. 비교 가능한 59개 중 4개에서 거절 뒤에도 보호 대상 효과가 실행됐다. 이 수치는 연구 표본에만 해당한다. [S09]

## 3.2　네 차원을 실행 조건으로 바꾸기

Sabelfeld와 Sands의 분류에서 ‘어디서’는 코드 위치와 보안 수준 사이의 경로를 모두 포함한다. [S01] 다음 표는 그 분류를 실제 집행 프로토콜로 확장한 제안이다.

| 차원 | 승인자에게 보여 줄 사실 | 실행기가 입증할 조건 |
|---|---|---|
| What | 정확한 바이트의 렌더링, 첨부, 발송 자체가 뜻하는 사실 | 승인된 공개 함수 또는 고정 결과, 인수와 관찰 범위의 동일성 |
| Who | 요청자, 대리 에이전트, 완화되는 정책의 소유자 | 서명 주체별 인증과 현재 대리권으로 모든 완화를 충족 |
| Where | 내부에서 외부로 이동하는 경로, 실제 독자와 가시성 | 지정된 코드·게이트·서버·계정·자원과 ACL 세대 일치 |
| When | 유효 기간, 허용 횟수, 선행 조건, 일정 | 신뢰 시계, 정책·세션 세대, 미소비 nonce, 누적 공개 조건 |

## 3.3　허용 규칙

공개 결과에 한해 C′(o) = C*(o) ∪ D로 둔다. 완화 대상은 Δ = B(C*,D)다. 서명자 집합 A에서 각 o ∈ Δ를 현재 정책상 대리할 수 있는 서명자가 적어도 한 명씩 있어야 한다. 각자의 서명에는 자신이 대표하는 소유자도 기록한다. 한 사람이 여러 소유자를 대리할 수 있는지, 두 명 이상의 독립 승인이 필요한지는 조직의 추가 규칙이다. 이 조건을 만족해도 실행 권한과 제어 정보의 무결성은 따로 확인한다.

<!-- sheet -->

# 3.4　서명 대상과 승인 소비

## 불변의 공개 명세

OWASP의 거래 승인 지침은 유의미한 데이터 표시, 거래별 인가, 실행 단계의 검사를 강조한다. [S08] 본고에서는 신뢰하는 어댑터가 별칭 확장과 기본값 적용을 끝낸 후 다음 명세를 만든다. 표기상 묶은 값의 정확한 필드와 타입은 저장소의 JSON Schema에 있다.

```text
E = {v, auth:{tenant,sub,actor,holder,sid}, ctx:{epoch,policy,C,U},
     executor,gate,tool,tool_version,account,operation,resource,purpose,
     args_sha256, payload:{mime,length,sha256}, artifact_root,
     destination:{provider,tenant,resource,readers,visibility,acl_version},
     occurrence, release:{before,after,weakened,rule},
     nonce,iat,nbf,exp,max_uses:1}
d = SHA-256(JCS(E))
A_i = Sign_i({v,kind:"DECLASSIFY",iss,approver,kid,aud:gate,
              represented,effect_hash:d,decision:"ALLOW"})
```

**직접 서명과 간접 결속.** 승인자는 게이트를 대상으로 d와 대표 자격에 서명한다. d에는 TTL과 실제 목적지까지 들어가므로 이후 변경은 새 승인을 요구한다. 완전한 E를 함께 보존한다. 승인 서비스가 대신 서명할 경우 서비스가 확인한 사람의 인증 사건과 명세를 묶고, 사람의 개인키 서명과 구분한다. 키 신뢰 목록에서 발급자, 키, 서명자, 알고리즘을 함께 고정한다.

**정규화.** 원본 페이로드는 실제 내보낼 바이트 그대로 해시한다. 명세는 중복 키를 거부하고 집합 순서, MIME, ID 표현을 먼저 고정한 뒤 JCS를 적용한다. [S10] 최종 수신자, 참조·숨은 참조, 재전송, 가시성, 첨부, 제목과 경로 인수도 고정한다. 승인 화면은 동결된 값만 안전하게 렌더링한다. 해시만 보여 주면 사용자가 내용을 검증할 수 없다. JWS를 사용한다면 보호 헤더의 유형·키·알고리즘을 검사한다. [S11] [S12] 예제는 독립 도메인을 둔 Ed25519 서명을 사용한다. [S13]

**일회성.** 신뢰 시각 t에 대해 iat ≤ nbf ≤ t < exp와 0 < exp − iat ≤ TTLmax를 확인한다. 최소 128비트 난수 nonce를 생성하고 테넌트와 nonce의 조합에 유일성 제약을 둔다. 공유 저장소의 단일 트랜잭션에서 소비 기록, 실행 의도와 감사 증거를 같이 확정한다. 만료만으로 유효 기간 안의 재사용을 차단할 수 없다.

**재발급과 경로 변경.** 같은 승인 절차가 두 개의 서로 다른 nonce를 발급하면 한 건씩 소비해도 이중 발송이 가능하다. 논리적으로 한 번만 허용된 업무에는 업무 ID와 허용 슬롯에도 유일성 조건을 둔다. HTTP 리디렉션이나 그룹 가시성 변경은 새 명세를 요구한다. 동결할 수 없는 동적 링크는 영구적인 공개 범위를 보장하지 못한다.

<!-- sheet -->

# 3.5　승인 피로와 재시도

## 예외를 적게 만들고 결과를 정확하게 보여 주기

| 방식 | 지연과 사용성 | 남는 위험과 운영 조건 |
|---|---|---|
| 무맥락 격리 세션을 기본값으로 사용 | 공개 작업은 질문 없이 처리 가능하다. 자료를 다시 가져오는 비용이 든다. | 이전 대화, KV 캐시, 메모리, 파일, 도구 권한까지 분리한다. 비밀에 따라 새 세션을 여는 분기도 추적한다. |
| 횟수와 시간이 제한된 임대 | 동일 업무의 반복 승인을 줄인다. 발급·회수 시 상태 조회가 필요하다. | 도구·대상·종류·세대·상한을 묶고 원자적으로 차감한다. 광범위한 재사용은 피해 범위를 넓힌다. |
| 정책으로 범위를 제한한 capability | 고정 양식은 호출마다 자동 검사한다. 정책 작성과 검토 비용이 높다. | 위임은 권한 축소만 허용한다. 소유자가 승인한 공개 함수와 동일한 경우에만 자동 기밀 해제한다. |
| 한 건씩 수동 승인 | 예외적 자유문에 적합하다. 검토 대기 시간이 가장 길 수 있다. | 원문과 다른 점, 새 독자, 대리권, 전송 시점을 우선 표시한다. 검토 불가능한 분량이면 분할하거나 보류한다. |

**제안.** 반복 업무에서는 운영자가 허용 가능한 상태값과 수신자, 일정을 미리 명시한다. 후보 선택의 근거까지 검증 가능한 변환만 자동화한다. 분류 결과를 모델이 임의로 고를 수 있다면 선택 자체가 통신 채널이다. 예외 화면에는 지난번과 달라진 독자·가시성·공개 사실을 먼저 보여 주고, 검토자가 정확한 최종 결과를 펼쳐 볼 수 있게 한다. 거절과 시간 초과는 자동 재질문으로 되돌리지 않는다.

## 재시도와 부분 실패

로컬 소비와 원격 실행 사이에는 실패 구간이 있다. 트랜잭션 아웃박스로 발송 의도를 보존하고 수신자가 지원할 때만 동일 작업 ID로 멱등 재시도한다. [S14] [S15] 응답 유실은 UNKNOWN으로 남긴다. 잔여 권한과 수신처 중복 제거 기한을 확인하기 전에는 재발송하지 않는다. 상태 확인이 불가능한 비멱등 작업은 자동 재시도하지 않는다.

## 미해결 문제

피로를 측정할 때는 승인 개수 외에 위험 변경을 발견한 비율, 거절 후 실행, 정당한 승인 뒤 누락, p95 대기 시간을 함께 수집해야 한다. 가설은 변경점 중심 화면이 반복 승인보다 목적지 변경을 더 잘 드러낸다는 것이다. 검증에는 실제 사용자가 참여하는 무작위 비교가 필요하다.

<!-- sheet -->

# 4　손실 변환과 요약의 레이블

## 4.1　겉으로 사라진 정보도 추론에 남는다

비공개 거래 문서가 “계약 체결 시에만 거래처에 통지”라는 정책에 쓰인다고 하자. 모델은 문서 전체를 버린 뒤 모든 경우에 같은 본문 REVIEW를 만든다. 수신자가 약속한 시각에 메시지의 유무를 구분하면 상태가 드러난다. 반대로 항상 발송하되 같은 의미를 완곡하게 풀어 써도 핵심 사실은 남을 수 있다. 두 경로는 각각 제어 의존성과 데이터 의존성을 보여 준다.

기밀 레이블을 출력에 붙이는 지점은 종종 요약 서비스의 저장 API다. 이 API가 작성 서비스의 기본 공개 범위만 보고 새 객체를 만들면 여러 소유자의 정책이 사라진다. 낮은 인가 등급의 서비스가 애초에 평문 입력을 보았다면 이미 호출 단계에서 위반이 발생했다. 추론을 맡는 프로세서·제공자·보관 정책부터 검사한다.

## 4.2　한 비트가 가진 가치

Smith의 일회 추측 취약도 정의에 따라 비밀 X와 관찰 Y에 대해 아래와 같이 둔다. [S17] 비교에 쓰는 사전분포에는 관찰자가 이미 알고 있는 사실을 반영한다.

```text
V(X)   = max_x P(X=x)
V(X|Y) = Σ_y max_x P(X=x, Y=y)
L∞     = log₂(V(X|Y) / V(X))
```

X가 동일 확률의 이진 거래 결과이고 Y가 고정 시각의 전송 유무라면 V(X)=1/2, V(X|Y)=1이다. 따라서 L∞=1비트다. 본문 바이트만 검사하면 이 누출을 보지 못한다. 양쪽 모두 동일한 상수 메시지를 동일 시각에 전달하며 다른 관찰도 같으면 이 예시의 누출은 0이다. 이 계산은 정해진 분포와 관찰 모델에 의존한다. 임의의 자연어 요약이 안전하다는 일반 판정법으로 쓸 수 없다.

## 4.3　공개 함수에 요구할 의미 조건

허용된 공개 함수가 f라면 공개 입력이 같고 f(x)=f(x′)인 두 비밀에 대해 저등급 관찰 분포도 같아야 한다는 목표를 세울 수 있다. 예를 들어 승인된 필드는 ‘일정 변경 필요 여부’ 하나다. 고정 템플릿에 일정을 넣을 때 내부 사건명이나 모델의 추가 설명을 포함하면 같은 f값 사이에서도 구별이 생긴다. 정확한 문자열에 대한 서명은 그 문자열의 허가를 입증한다. 더 좁은 의미 정책 f를 준수했다는 입증에는 별도의 변환 검증이 필요하다.

**누적 관찰.** 각각 허용된 두 메시지도 조합하면 원래 금지된 사실을 드러낼 수 있다. 한 사람이 각기 다른 에이전트를 거쳐 받은 결과를 같은 관찰 이력으로 합쳐야 한다. 따라서 위 식의 Y에는 현재 문장뿐 아니라 같은 수신자가 볼 수 있는 이전 공개와 알림 부재도 포함한다.

<!-- sheet -->

# 4.4　생성 결과에 레이블을 붙이는 위치

## 기존 접근의 보장 범위

| 접근 | 강제하는 경계 | 남는 검증 의무 |
|---|---|---|
| LIO [S16] | 읽기 후 현재 레이블을 올리고 clearance로 상한을 둔다. | 폐쇄형 모델 호출의 입력과 내부 상태를 신뢰 경계 안에서 열거해야 한다. |
| Dual LLM [S18] | 특권 모델과 비신뢰 자료를 읽는 모델을 나눈다. | 격리 모델이 고른 주소·불리언·요약문을 명령으로 해석하면 위험하다. |
| CaMeL [S19] | 제한된 인터프리터가 의존 관계와 capability를 추적한다. STRICT는 분기 조건·반복 대상도 해당 대입에 반영한다. | 인터프리터 밖의 DB·비동기 큐에서 의존 관계를 보존해야 한다. 일부 실행 후 실패의 원자성은 별도 문제다. |
| Fides 논문 [S20] | 대화에서 생성된 호출에 레이블을 붙인다. P-T는 신뢰한 실행 결정을, P-F는 수신자의 열람 자격을 검사한다. | 기본 P-F만으로 전송 여부를 감추지는 않는다. P-T와 P-F의 논리합과 논리곱은 보장이 다르다. |
| FIDES 구현 문서 [S21] | 미들웨어가 콘텐츠·문맥 레이블을 추적하고 도구 실행 전 정책을 검사한다. 설정에 따라 호스트 승인을 요청한다. | 임의 저장소와 승인 UI가 같은 명세를 보존하는지 별도로 확인한다. |

## 제안 규칙

```text
deps = visible_prompt ∪ retrieved ∪ tool_results ∪ memory ∪ cache_state
C(MODEL_GEN) ⊒ C_pc ⊔ C_session ⊔ ⨆{C(x) | x ∈ deps}
U(MODEL_GEN) ⊇ U_pc ∪ U_session ∪ ⋃{U(x) | x ∈ deps}
```

MODEL_GEN은 본고의 사건 이름이다. 출력에는 본문, 도구 이름, 인수, 구조화 결과, 오류와 파생 요약을 포함한다. 입력을 보는 순간 레이블을 갱신하고 출력 토큰을 외부로 스트리밍하기 전에 집행한다. 일부만 읽었다는 모델의 자기 보고나 인용 문서 목록은 의존 집합을 줄일 근거가 되지 않는다. 가장 단순한 구현은 세션이 비밀을 읽은 뒤 문맥을 잘라내더라도 현재 레이블을 낮추지 않는 방식이다.

비밀을 유발한 입력을 제외하고 재계산하면 과도한 제한을 줄일 수 있다. 이때 재계산의 시작 여부와 질문 자체가 비밀에서 왔는지도 확인한다. 이전 프로세스와 격리된 깨끗한 연산에서 검증된 공개 입력만 사용하면 원래의 고등급 객체는 그대로 둔 채 새로운 저등급 결과를 만들 수 있다.

<!-- sheet -->

# 4.5　장기 기억과 검색 경계

## 보관 지점과 재사용 지점을 함께 검사하기

| 경계 | 합성 실패 사례 | 필요한 불변조건 |
|---|---|---|
| 팀 공유 메모리 | ‘거래 불발’이 ‘후속 작업 취소’로 압축되어 모든 동료의 주간 요약에 들어간다. | 기록 시 부모들의 정책을 합류하고 읽을 때 독자와 최신 권한을 확인한다. 압축·중복 제거 후에도 소유자별 제약을 남긴다. |
| RAG와 임베딩 | 본문 ACL만 복사되고 벡터, 제목, 캐시된 검색 건수는 공유된다. 숨은 문서가 공개 결과를 순위 밖으로 밀어낸다. | 승인된 후보에 한해 순위를 매긴다. 공동 인덱스 구조 자체가 관찰을 바꾸면 분할하거나 별도 누출 가정을 둔다. |
| 에이전트 간 메시지 | 저권한 에이전트가 ‘예약 취소’ 한 단어에서 비공개 결정을 추론하고 이를 다시 일정 명령으로 쓴다. | 수신 주체·목적·보관 기간·전달 허용 범위를 묶고, 새 실행 권한은 별도로 요구한다. |
| 파생 저장과 복구 | 작업 재개 시 요약 문자열만 남고 세션 레이블은 초기화된다. | 스냅샷에 인과 관계와 정책 세대를 함께 저장한다. 신뢰하는 상위 기록이 없으면 격리한다. |

임베딩에서 원문과 개인정보가 복구된 실험이 있다. 모든 벡터에서 같은 비율로 재현된다는 뜻은 아니다. [S22] Azure AI Search 문서는 청크마다 원본 권한 메타데이터를 유지하도록 안내한다. [S50] 이는 개별 문서 접근 통제의 근거다. 전역 순위나 캐시 타이밍까지 독립이라는 증거로 확대할 수 없다.

## 파생물의 최소 레코드

```text
Artifact = {v,id,op,parents[],pc,confidentiality,integrity,origin[],
            tenant,policy,content_ref,model_rev}
```

부모 ID는 불변 버전을 가리킨다. 내용과 레이블을 따로 저장할 경우 신뢰 저장소의 트랜잭션이나 인증된 결속으로 바꿔치기를 막는다. 외부 주체가 만든 메타데이터는 검증 전까지 권한의 근거로 사용하지 않는다. 권한 회수 시 파생 캐시를 무효화하고 과거 스냅샷의 재노출도 차단한다.

**비용과 연구 과제.** 범위와 이력을 함께 제한하는 공개 연구 [S23]와 요약 과정에서 출처 권한이 세탁되는 무결성 연구 [S24]는 다른 질문을 다룬다. 반복 공개가 결합해 발생시키는 추론과 과도한 레이블 누적을 동시에 줄이려면, 수신자별 공개 이력의 저장 비용과 공개 함수별 오차를 함께 평가해야 한다.

<!-- sheet -->

# 5　실행 출처를 누가 증언하는가

## 5.1　관찰과 자기 보고의 차이

프롬프트에 영향을 받은 에이전트가 ‘승인된 요약만 발송’이라고 기록해도 실제 어댑터가 별도의 수신자를 추가했을 수 있다. 반대로 모델이 성공을 선언한 순간 원격 서버는 아직 요청도 받지 않았을 수 있다. 에이전트에 수정 권한이 있으면 과거 기록을 바꿀 수 있다. 추가만 가능하더라도 누락하거나 거짓 내용을 덧붙일 수 있다. 서명으로 보존한 자기 보고는 그 진술을 누가 남겼는지만 증명한다.

| 관찰자 | 확인할 수 있는 사실 | 확인하기 어려운 사실 |
|---|---|---|
| 커널·LSM | 파일 버전, 프로세스, 소켓 간 가능한 흐름. CamFlow는 LSM·Netfilter와 객체 버전화를 쓴다. [S25] | 공유 메모리의 정확한 의존, TLS 내부의 수신자, 모델이 실제 사용한 문장 |
| 신뢰 런타임 | 프롬프트 조립, 모델 호출, 파생 객체의 부모. PROV-AGENT는 이를 워크플로에 연결한다. [S26] | 후킹하지 않은 네이티브 코드와 실제 원격 완료 |
| 독립 게이트웨이 | 인증된 요청, 명세 해시, 정책 버전, 어댑터가 보낸 바이트 | 우회 경로, 원격 서버가 실제 보관한 내용 |
| 수신 서비스 | 적용한 효과 ID, 중복 처리 결과, 수신 서버가 서명한 영수증 | 이후 사람의 열람·복사, 영수증 발행자 자체의 부정 |

## 5.2　인과 그래프와 이력 재생

독립된 체크포인트가 있으면 직전 해시로 기록 순서를 검증할 수 있다. 병렬 에이전트의 추적한 의존 관계는 별도 parents 배열이 표현한다. READ와 MODEL_GEN, APPROVE와 INVOKE는 서로 다른 발급자를 가진다. 같은 프로세스가 여러 세션을 처리한다면 런타임은 세션별 인증 ID를 커널 관찰과 연결하고, 귀속 불가능한 이벤트에는 불확실성을 표시한다.

**세 가지 작업을 구분한다.** 당시 정책·권한·입력 버전으로 판정을 다시 계산하는 일, 기록해 둔 모델·도구 출력을 대입해 실행 순서를 재구성하는 일, 특정 단계를 바꾸고 결과의 분포를 추정하는 일이다. Causal Agent Replay는 세 번째 방식의 예다. [S27] 재실행에서 결과가 바뀌어도 역사적 사건의 위변조가 입증되지는 않는다. 실제 도구가 연결되지 않은 격리 환경에서 재생한다.

<!-- sheet -->

# 5.3　감사 기록 자체가 유출되는 경로

## 민감한 증거의 분리

운영자가 보는 추적 화면에 모델 입력과 출력 전체가 복제되면 원래의 독자 정책이 무너진다. OpenTelemetry의 생성형 AI 속성 문서도 메시지에 민감한 정보가 들어갈 수 있다고 경고한다. [S51] 원문 해시만 공개해도 상태가 두 종류뿐이라면 둘의 해시를 계산해 정답을 알아낼 수 있다. 공개 salt는 이 작은 후보 집합을 감추지 못한다.

```text
Z   = encode(E, exact_bytes, approvals, decision, rule_snapshot, receipt?)
tag = HMAC(K_audit, encode("evidence/v1", random_ref, Z))
L_i = {v,stream,seq,prev,event_id,parents[],kind,stage,policy,
       actor_ref,effect_tag:tag,evidence_ref:random_ref,emitter,bucket}
h_i = SHA-256(encode("chain/v1", L_i))       prev = h_(i-1)
V_i = AEAD.Seal(K_record, unique_iv, Z, aad=encode(L_i))
```

**저장.** 위 표기는 길이 구분이 있는 결정적 인코딩을 가정한다. 추가만 허용한 저장소에는 L과 체인만 보낸다. 별도 금고에는 키 버전, IV, 암호문과 래핑된 데이터 키를 둔다. 태그 키와 암호화 키를 분리하고 같은 AEAD 키 아래 IV를 재사용하지 않는다. [S30] [S31] 공개 검증이 필요하면 임의의 긴 비밀 난수와 증거를 함께 해시하고 난수는 금고에 둔다. HMAC 방식에서는 공유 키 보유자가 태그를 만들 수 있으므로 제3자에 대한 부인 방지는 별도 서명과 증인이 담당한다.

**상태.** 승인된 DECLASSIFY와 전송 시도·수신 확인은 개별 사건으로 기록한다. 영수증이 늦게 오면 새 증거를 연결한다. 원문이 없는 거절은 최소 사유만 남긴다. 메타데이터도 민감할 수 있어 스트림을 테넌트별로 격리하고 누가 언제 무엇을 열람했는지 다시 감사한다. 식별자·시각·발생 빈도도 필요하면 가명화, 구간화, 배치 처리한다.

## 독립 검증과 비용

공격자가 전체 체인을 다시 쓸 수 있으면 내부 검증만으로 삭제를 발견하지 못한다. 독립 증인에게 서명한 최신 머리와 길이를 보관하고 누락·분기·체크포인트 지연을 경보한다. CloudTrail의 서명된 다이제스트 연결과 투명성 로그의 포함·일관성 증명은 참고 사례다. [S52] [S29] 키 침해 이전 이력 보호는 별도의 키 관리 문제다. [S28] 동기식 증인은 지연과 가용성 비용을, 비동기는 미확정 구간을 남긴다. 증거 삭제 뒤에도 어떤 감사 질문에 답할 수 있을지가 연구 과제다.

<!-- sheet -->

# 6　MCP 도구와 혼동된 대리인

## 6.1　이름을 고르는 주체와 권한을 쓰는 주체

Hardy의 사례에서 컴파일러는 호출자가 지정한 파일명을 자신의 더 강한 권한으로 해석했다. [S32] 같은 구조가 사용자 계정 전체에 접근하는 에이전트 서버에서 생긴다. 외부 작성자가 제공한 데이터가 대상 자원을 고르고 서버의 상시 자격증명이 그 선택을 실행한다. 입력은 스키마에 맞고 토큰도 유효할 수 있다.

**공개 시연.** Invariant Labs는 2025년 공개 이슈가 에이전트의 작업에 영향을 주어 비공개 저장소의 정보가 공개 PR로 전달된 사례를 시연했다. [S33] 이는 권한을 결합했을 때의 위험을 보여 준다. 현재 모든 버전에서 동일하게 재현된다거나 실제 피해자 수를 뜻하지 않는다.

**별개의 OAuth 사례.** MCP 지침은 고정된 OAuth 클라이언트 ID를 공유하는 프록시에서 기존 동의가 다른 클라이언트의 요청에 재사용되는 문제를 따로 다룬다. 프록시는 상위 인가로 넘어가기 전 클라이언트별 동의를 확인해야 한다. [S36] 이를 해결해도 적법하게 인증된 에이전트가 잘못된 대상에 쓰는 문제는 남는다.

## 6.2　MCP가 정하는 것과 배포자가 정할 것

2026-07-28 명세를 기준으로 인가 기능은 선택 사항이다. HTTP에서 해당 인가 방식을 사용하는 경우 서버는 자신을 위한 토큰인지 확인해야 하며, 다른 대상의 토큰을 수용하거나 그대로 중계해서는 안 된다. stdio에는 별도의 환경 자격증명 지침이 적용된다. [S34] 로컬 배포에서는 세션별로 프로세스를 분리하고 환경에 장기 사용자 키를 두지 않는 구성을 권한다.

도구의 이름과 입력 스키마는 허용되는 표현을 기술한다. 신뢰하지 않는 서버의 annotation은 안전성의 증거가 아니다. 인증된 서버에서 핸들은 이름일 뿐이므로 호출마다 권한을 확인한다. 도구 명세는 서버 측 접근 통제를 요구한다. [S35] 도구 목록에서 위험한 이름을 숨기는 것만으로 직접 호출을 막지 못한다.

**헤더도 관찰자다.** Streamable HTTP에서 x-mcp-header가 지정된 인수는 헤더에도 반영될 수 있다. [S35] 본문만 보호하면 라우터와 프록시 로그가 별도 수신자가 된다. 민감 필드의 미러링을 차단하고 허용 필드도 본문과 일치하는지 확인한다. JSON-RPC 요청 ID와 전송 연결은 애플리케이션 주체나 승인 nonce를 대체하지 못한다.

## 사례에 적용한 배포 선택

검색 도구와 알림 도구를 다른 프로세스로 나눈다. 검색기는 비공개 문서에 접근하지만 외부 알림 자격증명을 갖지 않는다. 알림기는 승인된 결과를 불변 참조로만 받아 한 수신처에 쓰며, 원본 저장소에는 접근할 수 없다. 두 경로를 잇는 중재기가 제어 정보와 본문을 함께 검증한다. 이 분리는 단일 도구의 읽기 전용 모드보다 넓은 작업 흐름을 다룬다.

<!-- sheet -->

# 6.3　호출 단위의 권한 위임

## 검증 주체와 비용 비교

| 메커니즘 | 호출에 묶는 방법 | 한계와 운영 비용 |
|---|---|---|
| Macaroons [S37] | 연쇄 MAC에 도구, 독자, 시간, 세션 세대 등 검증 가능한 제한 조건을 추가한다. | 기본은 소지자 자격증명이다. 신원은 별도 증거로 확인한다. 알 수 없는 제약은 거부한다. |
| Biscuit [S38] | 권한 블록과 추가 제한을 공개키로 검증한다. authorizer가 현재 세션·시각·자원을 사실로 제공한다. | 비신뢰 블록이 주장한 신원을 신뢰하지 않는다. 평가 자원 제한과 폐기 정책이 필요하다. |
| UCAN [S39] [S40] | 위임의 발급자·대상과 호출의 명령·인수를 구분하고 루트에서 호출자까지 축소 관계를 검사한다. | 증명 체인 조회, 키 변경, 회수 전파와 nonce 재사용 검사가 남는다. |
| OAuth [S41] [S42] [S43] [S44] | resource로 서버를 지정하고 세부 인가, 발신자 결속, 백엔드용 토큰 교환을 조합한다. | 일반 scope는 본문이나 거래처를 고정하지 않는다. 인가 서버와 자원 서버가 같은 세부 정책을 이해해야 한다. |
| 상태 저장형 게이트웨이 | 짧은 불투명 핸들을 발급하고 호출자·실행기·명세·현재 상태를 서버 쪽에서 대조한다. | 회수·감사는 쉽지만 조회 지연과 장애 집중이 발생한다. 핸들을 전달받은 주체도 인증한다. |

**선택 기준.** 동일 조직 안에서는 서명된 승인 명세와 상태 저장형 검사를 결합하는 편을 권한다. 세션 오염과 권한 회수는 발급 후에도 바뀌기 때문이다. 서로 다른 조직의 오프라인 검증이 필요하면 공개키 기반 증명에 짧은 유효 기간을 붙일 수 있다. 실시간 폐기를 요구하면 결국 신뢰할 최신 상태 확인이 필요하다.

## 서로 다른 세 대상

OAuth의 audience는 어떤 자원 서버가 토큰을 받을지 가리킨다. 도구 인수는 어느 업무 자원에 쓸지를 정하고, 해당 자원의 ACL은 누가 관찰할지를 정한다. 같은 서버의 같은 POST 경로에서도 세부 호출은 달라질 수 있다. DPoP는 HTTP 메서드와 쿼리·프래그먼트가 빠진 URI 등을 결속하므로 JSON 본문은 별도로 결속해야 한다. [S43] RAR은 요청을 세밀하게 표현한다. 승인된 필드가 실제 grant에 반영됐는지 집행기가 확인해야 한다. [S42]

<!-- sheet -->

# 6.4　최종 실행기의 판정 절차

## 두 권한을 분리한 최소 프로토콜

사람이 어떤 정보의 공개에 동의했더라도 그 사람이 회사 계정으로 도구를 실행할 권한까지 부여할 수 있는지는 별도로 확인한다. 승인자와 권한 발급자를 분리하고 서로 다른 서명 유형과 키 정책을 쓴다.

```text
K = Sign_issuer({v,kind:"INVOKE",iss,aud:executor,
    auth:{tenant,sub,actor,holder,sid},ctx:{epoch,policy,C,U},
    effect_hash:d,approvals:[H(A_i.payload)],jti,exp,max_uses:1})

Permit = CallerBound ∧ DelegationValid ∧ ControlOK ∧ SnapshotCurrent
       ∧ ExactEffect ∧ (Flow(C*,D) ∨ ReleaseOK) ∧ RedeemOnce
```

1. **인증한다.** 전송 계층에서 사용자와 발신 워크로드의 소유 증명을 확인한다. tenant, sub, actor, holder, sid를 대조한다. 별도 세션 서비스가 발행한 sid를 사용한다. 외부 JSON의 자기 선언을 채택하지 않는다.
2. **효과를 다시 산출한다.** 서버에서 도구 버전, 계정, 실제 자원, 별칭의 현재 독자, 가시성, 기본값, 첨부까지 정규화한다. E를 다시 만들고 d를 비교한다. 실제 경로를 확인하기 전에 민감한 인수를 비신뢰 서버로 보내지 않는다. 신뢰한 디렉터리에서 찾은 주소도 잘못된 고객의 것일 수 있으므로 업무 식별자와 대조한다. [S45]
3. **가변 상태를 대조한다.** 신뢰 저장소에서 정책, 세션 세대와 C·U를 읽는다. 호출자의 위임·회수 상태, 발신 경로, 공개 함수, 각 소유자 대리권과 서명을 확인한다. 더 높은 기밀 입력을 읽었거나 대상 그룹이 변하면 이전 권한은 거절한다.
4. **단 한 번 소비한다.** 동일 트랜잭션에서 승인 nonce와 호출 jti를 예약하고 둘을 같은 효과 ID에 귀속시킨다. 정책과 세대의 조건부 갱신이 실패하면 모두 취소한다. 승인 없이 가능한 일반 흐름도 호출 ID의 재사용은 금지한다.
5. **경계를 넘긴다.** 전송 직전에도 보류·만료·폐기를 검사한다. 보호 자원이 지원하면 버전 조건부 쓰기를 사용한다. 가시성을 고정할 수 없는 외부 그룹은 고정 수신자에게 개별 전달하거나 보류한다. 결과·오류에는 입력과 독립 데이터의 레이블을 다시 합류한다.

**열린 문제.** 최종 서버가 신뢰되지 않으면 해당 서버에 평문과 사용자 키가 도달하기 전에 집행해야 한다. 다중 리전의 강한 일관성, 위임 회수 지연, 수신처의 조건부 쓰기 지원을 함께 평가해야 한다.

<!-- sheet -->

# 7　제안과 조건부 안전 명제

## 7.1　공개가 허용된 관찰만 새로 만들기

본고의 제안은 **공개 결과를 원본과 다른 객체로 만들고, 전송 여부도 공개 함수의 출력으로 명시하는 것**이다. 공개된 문장만 새로 저장해도 ‘왜 이 시각에 만들었는가’라는 의존성이 남는다. 그래서 공개 명세 안에 허용된 관찰자를 열거하고, 도구의 효과와 생성·전송의 조건을 함께 넣는다. 파생 객체는 독자 제한과 재사용 범위를 가지며, 원본·세션·모델 기억에는 완화된 레이블을 역전파하지 않는다.

| 동일한 거래에 대한 설계 | 거래처가 보는 관찰 | 판정 |
|---|---|---|
| 성사된 날만 REVIEW 전송 | 알림의 유무가 성사 여부를 노출 | 발생 사실을 허가하지 않았다면 거절 |
| 매일 같은 시각에 승인된 상태값 전송 | 전송 시각은 고정되고, 본문은 허가된 상태값만 노출 | 고정 변환과 독자를 확인한 뒤 허용 |
| 같은 문장을 거래처 전체 채널에도 복사 | 새로운 독자와 보관 정책이 생김 | 이전 승인 무효, 새 정책 판정 필요 |
| 새 세션에서 발송 사실을 교육 자료에 기록 | 사후 사용 목적과 관찰자가 바뀜 | 별도 권한 없이는 차단 |

## 7.2　명제 1 · 소유자 승인 없이 관찰 범위를 넓힐 수 없는 조건

**가정.** 모든 외부 효과는 한 집행 지점을 지나며 입력과 제어 의존성이 빠짐없이 레이블에 반영된다. 승인 UI와 실행기는 같은 의미로 동결된 명세를 해석한다. 키와 해시의 표준 보안 성질, 신뢰된 시계와 최신 정책, 상태 검사와 소비의 선형화 가능성, 실행 시점의 독자 집합 고정을 가정한다.

**명제.** 허용된 각 로컬 공개 확정에 대해 D가 기존 독자 범위에 포함되거나, Δ의 모든 소유자를 대리하는 유효한 승인이 동일한 E에 존재한다. 동일 승인 nonce로 확정되는 로컬 의도는 최대 하나다.

**논증.** 일반 흐름이면 B가 비어 있다. 그렇지 않으면 Permit의 ReleaseOK가 참이므로 Δ의 각 소유자에 대해 해당 E에 결속된 서명과 현재 대리권이 존재한다. 효과의 어떤 필드라도 달라지면 ExactEffect 또는 SnapshotCurrent가 실패한다. 두 경쟁 요청이 모두 확정됐다면 동일한 nonce에 대한 유일성 제약과 모순된다. 이 논증은 규칙과 가정에 대한 안전성 논증이다. 임의의 자연어 공개가 타당하다는 정리나 원격 성공 보장은 아니다.

<!-- sheet -->

# 7.3　검증할 부분을 작게 고르기

## Rattle로 표현한 순수 판정

Anthropic의 Rattle은 AnTT로 계약을 기술하는 연구 프리뷰다. 계약은 런타임 검사가 아니다. 소스에서 MIR로의 변환, 환경 가정과 외부 함수 계약도 검토 대상이다. [S47] [S48] [S49] 아래 스케치는 서명 검증과 네트워크를 제외하고, 이미 신뢰하는 상태를 조합하는 두 함수만 표현한다.

```rust
#[total]
pub fn model_gen(pc: bool, data: bool) -> bool
    ensures { result ≡ (pc || data) }
{
    pc || data
}

#[total]
pub fn eligible(high: bool, approved: bool, control_ok: bool,
                cap_ok: bool, current: bool) -> bool
    ensures { result ≡ ((control_ok && cap_ok && current) &&
                         (not high || approved)) }
{
    control_ok && cap_ok && current && (!high || approved)
}
```

**왜 한 비트로 줄일 수 있는가.** D를 고정하고 b(C)=1 ⇔ B(C,D)≠∅로 놓는다. D가 두 독자 집합의 교집합에 포함되려면 각각에 포함돼야 한다. 그러므로 B(C₁ ⊔ C₂,D)=B(C₁,D)∪B(C₂,D)이고 b는 합류를 논리합으로 보낸다. 이 투영은 ‘승인이 필요한가’를 보존한다. 승인해야 할 소유자의 신원은 보존하지 않으므로 원래의 소유자 집합을 지우면 안 된다.

**입력 해석.** pc에는 세션과 호출 발생 조건을, data에는 가시적인 내용·경로의 의존성을 포함한다. approved는 모든 완화 대상의 서명과 공개 함수 검사가 끝난 결과다. cap_ok는 실행 권한, current는 기한과 세대, control_ok는 명령과 목적지의 무결성을 뜻한다. 어느 값도 모델이 설정하지 않는다.

**검증 범위.** true를 반환하면 원자적 소비를 시도할 수 있다. 자동으로 전송하지 않는다. Rattle 컴파일러와 AnTT 증명 검사를 실행하지 않았다. 저장소는 독립적인 Python 모델로 이 진리표와 프로토콜의 일부를 검사한다. 두 언어 사이의 정형 동치와 실서비스의 안전성은 미검증이다.

<!-- sheet -->

# 8　유한 상태 실험과 실행 검사

## 8.1　어떤 검사를 빼면 오판하는가

입력 데이터와 분기 조건에 각각 하나의 기밀 레이블을 부여했다. 소유자 2명은 각자 독자 3명의 부분집합을 선택하므로 레이블은 8²=64종이다. 두 레이블, 비어 있지 않은 수신자 집합 7개, 소유자 승인 조합 4개를 곱하면 64² × 7 × 4 = 114,688개 상태가 된다. 각 상태를 한 번씩 열거했다. 제어 무결성, 실행 권한과 최신 상태 검사는 모두 참으로 두었다.

**기준 판정.** 각 소유자별로 두 독자 비트 마스크의 교집합이 수신자 전부를 포함하거나 그 소유자의 승인이 있어야 한다. 이 기준을 직접 계산한 뒤 차단 소유자 집합과 불리언 판정을 사용하는 구현과 대조했다. 기준은 37,297개를 허용하고 77,391개를 거부했다. 승인 조합을 적용하기 전 28,672개 상태에서는 §7.3의 집합 항등식도 확인했다.

| 판정 방식 | 오허용 | 오거부 |
|---|---:|---:|
| 합류 후 완화 대상 소유자 전원 검사 | 0 | 0 |
| 분기 조건의 기밀 레이블 생략 | 14,735 | 0 |
| 완화 대상 중 한 소유자의 승인만 요구 | 43,362 | 0 |
| 공개 작성자의 기본 레이블로 덮어쓰기 | 77,391 | 0 |
| 승인이 있어도 모든 제한 관찰 차단 | 0 | 34,029 |

오허용은 기준에서 금지한 상태를 통과시킨 수다. 각 행은 같은 상태 공간에서 따로 계산했으므로 행끼리 합산하면 안 된다. 공개 작성자 정책이 모든 거부 사례를 놓친 것은 해당 변형이 모든 입력을 공개로 취급하도록 정의했기 때문이다. 제안 판정의 일치는 같은 정책을 두 방식으로 계산해 비교한 결과다. 정책 자체가 올바르다는 외부 검증은 아니다.

## 8.2　로컬 실험

Python 3.12, cryptography 50.0.0, SQLite를 사용했다. 두 소유자, 하나의 인증된 수신처, 가상 시계와 일회용 키를 둔 합성 테스트 13개가 통과했다. 동일 nonce를 제시한 16개 스레드 중 한 요청만 소비 기록을 남겼다. 만료 경계에서 거절하면 감사·금고·소비 기록이 함께 롤백됐다. 독립적으로 고정한 최신 체인 머리와 비교할 때 꼬리 삭제를 탐지했다. 오래된 머리만 신뢰하면 같은 삭제를 놓치는 대조 사례도 검사했다.

<!-- sheet -->

# 9　논의와 결론

## 9.1　검증된 범위와 남은 공백

| 경계 | 이번 연구에서 확인한 것 | 배포 전 추가로 필요한 증거 |
|---|---|---|
| 승인 | 페이로드·대상·서명자·기한 대조, 병렬 재사용 방지 | 실제 검토자가 숨은 수신자와 발생 조건을 이해하는지 측정 |
| 모델과 기억 | 고정 독자에서 합류와 제어 의존성의 유한 상태 비교 | 실제 모델 입력의 완전한 포착, 인덱스와 캐시의 비간섭 |
| 감사 | 키 기반 태그, 인증 암호화, 고정된 체인 머리와 대조 | 독립 증인, 금고의 조직적 분리, 누락과 분기 감시, 키 교체 |
| 도구 | 수신처가 고정된 로컬 판정과 권한 검증 | 실제 MCP 인증, 다중 리전 회수, 수신처의 멱등성과 ACL 고정 |

구현은 하나의 로컬 승인 소비를 관찰한다. 문서용 전체 프로토콜과 달리 승인·호출에 공통 nonce를 쓰고, 신뢰된 어댑터가 제공한 인증 상태와 차단 소유자 집합을 입력으로 받는다. 승인 도메인과 호출 도메인에는 별도 키를 쓴다. 감사와 금고 테이블이 같은 데이터베이스에 있으므로 독립적인 저장 관리자까지 가정한 실험은 아니다. 실제 프롬프트 주입 성공률, 사용자 반응 시간과 네트워크 지연은 측정하지 않았다.

## 9.2　연구 우선순위

**첫째, 수신자별 관찰 예산을 검증한다.** 같은 사람에게 전달된 여러 공개 결과를 묶어 특정 사실의 일회 추측 성공률이 얼마나 달라지는지 측정한다. 횟수 제한과 정보량 제한은 별개의 지표다. 집단 간 공모와 외부 지식에 따라 평가를 반복해야 한다.

**둘째, 두 실행을 짝지어 비교한다.** 공개 입력과 허용 함수값은 동일하게 유지하고 비밀만 바꾼다. 수신함뿐 아니라 오류, 빈 검색 결과, 푸시 알림, 접근 가능한 로그까지 비교한다. 확률적 생성에는 여러 번의 재실행과 불확실성 구간이 필요하다.

**셋째, 실패 시점을 이동한다.** 사용자 거절, 병렬 승인, 권한 회수, 발송 직후 응답 손실을 서로 다른 순서로 주입한다. 금지된 효과와 허용했지만 유실된 효과를 따로 센다.

## 9.3　결론

설계 검토에서 가장 먼저 물어야 할 것은 “거래가 다른 결과로 끝났어도 이 사람이 같은 것을 보았을까?”이다. 답이 달라진다면 그 차이가 승인된 공개 범위에 들어 있어야 한다. 이를 실제로 확인하려면 원래 레이블을 보존하고, 검토한 관찰을 고정하고, 마지막으로 권한을 행사하는 곳에서 동일성을 다시 검증해야 한다.

<!-- bibliography -->

# 참고문헌

**[S01]** A. Sabelfeld and D. Sands. Declassification: Dimensions and Principles. J. Computer Security 17(5), 517-548 (2009).

**[S02]** A. C. Myers and B. Liskov. A Decentralized Model for Information Flow Control. SOSP 1997.

**[S03]** A. C. Myers and B. Liskov. Complete, Safe Information Flow with Decentralized Labels. IEEE S&P 1998.

**[S04]** E. Cecchetti, A. C. Myers and O. Arden. Nonmalleable Information Flow Control. CCS 2017.

**[S05]** J. H. Saltzer and M. D. Schroeder. The Protection of Information in Computer Systems. Proc. IEEE 1975.

**[S06]** M. Krohn et al.. Information Flow Control for Standard OS Abstractions. SOSP 2007.

**[S07]** A. Vance et al.. Tuning Out Security Warnings: A Longitudinal Examination of Habituation Through fMRI, Eye Tracking, and Field Experiments. MIS Quarterly 42(2), 355-380 (2018).

**[S08]** OWASP. Transaction Authorization Cheat Sheet. Cheat Sheet Series.

**[S09]** B. Deng et al.. Auditable Authorization for LLM Agents: Empirical Evidence Across Model, Harness, and Workflow Layers. arXiv 2611.19237 (2026).

**[S10]** IETF RFC Editor. JSON Canonicalization Scheme (JCS). RFC 8785.

**[S11]** IETF RFC Editor. JSON Web Signature (JWS). RFC 7515.

**[S12]** IETF RFC Editor. Fully-Specified Algorithms for JSON Object Signing and Encryption (JOSE) and CBOR Object Signing and Encryption (COSE). RFC 9864.

**[S13]** IETF RFC Editor. Edwards-Curve Digital Signature Algorithm (EdDSA). RFC 8032.

**[S14]** Amazon Web Services. Transactional outbox pattern. AWS Prescriptive Guidance.

**[S15]** M. Featonby. Making retries safe with idempotent APIs. Amazon Builders’ Library.

**[S16]** D. Stefan et al.. Flexible Dynamic Information Flow Control in Haskell. Haskell 2011.

**[S17]** G. Smith. On the Foundations of Quantitative Information Flow. FoSSaCS 2009, 288-302.

**[S18]** S. Willison. The Dual LLM pattern for building AI assistants that can resist prompt injection. Design note (2023).

**[S19]** E. Debenedetti et al.. Defeating Prompt Injections by Design. arXiv 2503.18813 (2025).

**[S20]** M. Costa et al.. Securing AI Agents with Information-Flow Control. arXiv 2505.23643 (2025).

**[S21]** Microsoft Agent Framework. Stop prompt injection from hijacking your agent, new security capabilities now released within Agent Framework. 20 May 2026.

**[S22]** J. Morris et al.. Text Embeddings Reveal (Almost) As Much As Text. EMNLP 2023, 12448-12460.

**[S23]** J. Xu et al.. MNC: Scope-Bound Semantic Declassification for Private LLM-Agent Communication. arXiv 2608.01719 (2026).

**[S24]** Y. Louck. Securing LLM-Agent Long-Term Memory Against Poisoning: Non-Malleable, Origin-Bound Authority with Machine-Checked Guarantees. arXiv 2606.24322 (2026).

**[S25]** T. Pasquier et al.. Practical Whole-System Provenance Capture. SoCC 2017.

**[S26]** R. Souza et al.. PROV-AGENT: Unified Provenance for Tracking AI Agent Interactions in Agentic Workflows. IEEE e-Science 2025.

**[S27]** J. Shah. Causal Agent Replay: Counterfactual Attribution for LLM-Agent Failures. arXiv 2606.08275 (2026).

**[S28]** B. Schneier and J. Kelsey. Secure Audit Logs to Support Computer Forensics. ACM TISSEC 1999.

**[S29]** IETF RFC Editor. Certificate Transparency Version 2.0. RFC 9162.

**[S30]** IETF RFC Editor. HMAC: Keyed-Hashing for Message Authentication. RFC 2104.

**[S31]** IETF RFC Editor. An Interface and Algorithms for Authenticated Encryption. RFC 5116.

**[S32]** N. Hardy. The Confused Deputy (or why capabilities might have been invented). ACM SIGOPS Operating Systems Review 22(4), 36-38 (1988).

**[S33]** Invariant Labs. GitHub MCP Exploited: Accessing private repositories via MCP. 26 May 2025.

**[S34]** MCP. Authorization. 2026-07-28.

**[S35]** MCP. Tools. 2026-07-28.

**[S36]** MCP. Security Best Practices. 2026-07-28.

**[S37]** A. Birgisson et al.. Macaroons: Cookies with Contextual Caveats for Decentralized Authorization in the Cloud. NDSS 2014.

**[S38]** Eclipse Biscuit. Biscuit, a bearer token with offline attenuation and decentralized verification. Specifications.

**[S39]** UCAN Working Group. UCAN Delegation. v1.0.0.

**[S40]** UCAN Working Group. UCAN Invocation. v1.0.0.

**[S41]** IETF RFC Editor. Resource Indicators for OAuth 2.0. RFC 8707.

**[S42]** IETF RFC Editor. OAuth 2.0 Rich Authorization Requests. RFC 9396.

**[S43]** IETF RFC Editor. OAuth 2.0 Demonstrating Proof of Possession (DPoP). RFC 9449.

**[S44]** IETF RFC Editor. OAuth 2.0 Token Exchange. RFC 8693.

**[S45]** G. Kim et al.. Sink-Scoped Control and Recovery for LLM Agents under Indirect Prompt Injection. arXiv 2612.15592 (2026).

**[S46]** Z. Wang. Proof-Carrying Agent Actions: Model-Agnostic Runtime Governance for Heterogeneous Agent Systems. arXiv 2606.04104 (2026).

**[S47]** Anthropic. Rattle. Project README.

**[S48]** Anthropic. Rattle language guide. GUIDE.md.

**[S49]** Anthropic. Rattle threat model. THREAT_MODEL.md.

**[S50]** Microsoft Learn. Document-Level Access Control. Azure AI Search / Foundry IQ.

**[S51]** OpenTelemetry. Gen AI. Attribute registry.

**[S52]** Amazon Web Services. Validating CloudTrail log file integrity. CloudTrail User Guide.

[S01]: https://cs-www.cs.yale.edu/homes/dsc5/papers/sabelfeld-sands-jcs07.pdf
[S02]: https://www.cs.cornell.edu/andru/papers/iflow-sosp97/
[S03]: https://www.cs.cornell.edu/andru/papers/sp98/paper.html
[S04]: https://www.cs.cornell.edu/andru/papers/nmifc/
[S05]: https://cgi.cse.unsw.edu.au/~cs9242/current/papers/Saltzer_Schroeder_75.pdf
[S06]: https://css.csail.mit.edu/6.566/2018/readings/flume.pdf
[S07]: https://neurosecurity.net/media/Vance_et_al._2017_MISQ.pdf
[S08]: https://cheatsheetseries.owasp.org/cheatsheets/Transaction_Authorization_Cheat_Sheet.html
[S09]: https://arxiv.org/pdf/2611.19237
[S10]: https://www.rfc-editor.org/rfc/rfc8785.html
[S11]: https://www.rfc-editor.org/rfc/rfc7515.html
[S12]: https://www.rfc-editor.org/rfc/rfc9864.html
[S13]: https://www.rfc-editor.org/rfc/rfc8032.html
[S14]: https://docs.aws.amazon.com/prescriptive-guidance/latest/cloud-design-patterns/transactional-outbox.html
[S15]: https://aws.amazon.com/builders-library/making-retries-safe-with-idempotent-APIs/
[S16]: https://cseweb.ucsd.edu/~dstefan/pubs/stefan%3A2011%3Aflexible.pdf
[S17]: https://cs.au.dk/~askarov/lbs-course/2017/reading/fossacs09.pdf
[S18]: https://simonwillison.net/2023/apr/25/dual-llm-pattern/
[S19]: https://arxiv.org/pdf/2503.18813
[S20]: https://arxiv.org/pdf/2505.23643
[S21]: https://devblogs.microsoft.com/agent-framework/fides/
[S22]: https://aclanthology.org/2023.emnlp-main.765/
[S23]: https://arxiv.org/abs/2608.01719
[S24]: https://arxiv.org/abs/2606.24322
[S25]: https://camflow.org/publications/socc-2017.pdf
[S26]: https://arxiv.org/abs/2508.02866
[S27]: https://arxiv.org/abs/2606.08275
[S28]: https://www.schneier.com/academic/archives/1999/05/secure_audit_logs_to.html
[S29]: https://www.rfc-editor.org/rfc/rfc9162.html
[S30]: https://www.rfc-editor.org/rfc/rfc2104.html
[S31]: https://www.rfc-editor.org/rfc/rfc5116.html
[S32]: https://www.cs.utexas.edu/~witchel/380L/papers/hardy88confused.pdf
[S33]: https://invariantlabs.ai/blog/mcp-github-vulnerability
[S34]: https://modelcontextprotocol.io/specification/2026-07-28/basic/authorization
[S35]: https://modelcontextprotocol.io/specification/2026-07-28/server/tools
[S36]: https://modelcontextprotocol.io/docs/2026-07-28/tutorials/security/security_best_practices
[S37]: https://research.google/pubs/macaroons-cookies-with-contextual-caveats-for-decentralized-authorization-in-the-cloud/
[S38]: https://doc.biscuitsec.org/reference/specifications.html
[S39]: https://github.com/ucan-wg/delegation
[S40]: https://github.com/ucan-wg/invocation/blob/main/README.md
[S41]: https://www.rfc-editor.org/rfc/rfc8707.html
[S42]: https://www.rfc-editor.org/rfc/rfc9396.html
[S43]: https://www.rfc-editor.org/rfc/rfc9449.html
[S44]: https://www.rfc-editor.org/rfc/rfc8693.html
[S45]: https://arxiv.org/abs/2612.15592
[S46]: https://arxiv.org/abs/2606.04104
[S47]: https://github.com/anthropics/rattle/blob/main/README.md
[S48]: https://github.com/anthropics/rattle/blob/main/rattle/docs/GUIDE.md
[S49]: https://github.com/anthropics/rattle/blob/main/rattle/docs/THREAT_MODEL.md
[S50]: https://learn.microsoft.com/en-us/azure/search/search-document-level-access-overview
[S51]: https://opentelemetry.io/docs/specs/semconv/registry/attributes/gen-ai/
[S52]: https://docs.aws.amazon.com/awscloudtrail/latest/userguide/cloudtrail-log-file-validation-intro.html
