# 누가 말하는가가 중요하다: 다중 주체 LLM 에이전트 시스템에서의 발신자 선택 누출과 망각 스케줄링

## Who Speaks Matters: Sender-Selection Leakage and Oblivious Scheduling in Multi-Principal LLM Agent Systems

**Paper 1 · Focused Top-4 Venue Manuscript (Target: 11–12 Pages)**
Preprint · December 22, 2026 · 익명 저자 (이중 맹검 투고용)

### 초록

다중 소유자 LLM 에이전트 방에서 페이로드 중심 정보 흐름 통제(IFC)는 메시지 본문은 검사하지만 누가 발언하도록 선택되는지는 보지 않는다. 본 논문은 모든 페이로드에 비밀이 **0바이트**만 담겨 있어도 이 **발신자 선택 채널**로 비밀이 누출됨을 보인다. 이 채널을 Lean 4(핵심 15개 모듈, **243개 정리**, `0 sorry`, 등급 **L**)로 형식화하여, 페이로드 IFC 하에서 방 비간섭성이 발신자 스케줄의 비밀 독립성과 동치라는 특성화를 포함하고, 무의존 Rust 커널 `ac-kernel`로 집행을 구현한다.

**실제 Microsoft AutoGen `0.7.5`**와 `qwen2.5:7b`에서 페이로드 비밀을 0바이트로 고정했을 때(Track A 누출 `0/240`), `SelectorGroupChat`(B2)의 발화 순서를 관찰한 수동 공격자는 라우팅 힌트 없이 **`40.0%`**, 힌트를 주면 **`82.5%`**로 비밀을 복원했다(우연 `25.0%`). AutoGen의 망각 스케줄인 `RoundRobinGroupChat`(B3)은 **`25.0%`**를 복원하지만, 긴급 예산($B=2$) 과제 성공률을 `59.2%`에서 `25.0%`로 낮추고 주 담당자 도달에 `+1.40`턴을 추가한다. 초기 10시나리오 실행에는 공개한 설계 교란 요인이 있으며, 사전 등록 무작위화 재현이 다음 단계다. 증거 등급은 엄격히 분리한다: Lean 정리는 등급 **L**, 런타임 검사와 정확 베이즈 상한은 등급 **R**, 실 LLM 출력만 등급 **E**다. 비순환 AML-001에서 Track A(실 LLM 본문, **E**)는 B2·B3 모두 `0.0%`이며, `80.0% → 0.0%` 감소는 Track B/C의 구조적 메타데이터와 주석(**R**)에서 나온다. 커널은 권한 회수·에포크·소유자 승인도 다룬다.

---

## 1. 서론 및 위협 모델

다중 에이전트 LLM 워크플로가 단일 소유자 오케스트레이션에서 벗어나 서로 다른 조직·사용자·권한 경계를 대표하는 에이전트들이 공유 방(room)과 MCP 도구 경계를 가로질러 대화하는 구조로 전환되면서, 고전적 정보 흐름 통제(IFC) [S01], [S02], [S03], [S04], [S05], [S06], [S16]만으로는 차단되지 않는 새로운 누출 경로가 부상하고 있다 [S20], [S33], [S61], [ogundoyin2026topology]. 특히 두 지점(예: 동부·서부 물류 에이전트)이 각자의 허용된 출하 시간대만 공개하더라도 수신자가 두 응답을 **공동 관찰(joint observation)**하면 단일 메시지의 권한이 모두 유효함에도 비밀 교차 사실이 확정된다 [S17], [S61], [farajidizaji2026swarmleak].

본 논문의 중심 문제는 **0바이트 페이로드 발신자 선택 채널(sender-selection channel)**이다. 어떤 방에서 페이로드 기밀 라벨 검사(B2)가 완벽하게 작동해 모든 허용 메시지의 본문이 `"Routine public room checkpoint recorded."`와 같은 고정 상수(비밀 **0바이트**)라 하더라도, 내부 비밀 $s \in S$에 따라 다음 발화자로 `LegalAgent`가 선택되는지 `FinanceAgent`가 선택되는지가 달라진다면 수동 관찰자는 발신자 시퀀스 메타데이터만으로 $s$를 복원할 수 있다. 이 현상은 모델 라우터 선택 메타데이터 누출 [chen2026routing], 통신 그래프 메타데이터 노출 [dangol2026commgraph], 거부 오라클 누출 [kenthapadi2005simulatable], [S63]과 구조적으로 연결되어 있다. 우리는 이 취약점이 실제 Microsoft AutoGen `0.7.5` 그룹 채팅(`qwen2.5:7b`, 라우팅 힌트 유무 2×2 절제)과 자체 AutoGen형 하네스의 세 로컬 LLM 계열에서 0바이트 페이로드 상태로도 악용됨을 실증하고, 망각 스케줄링의 프라이버시 복원과 정직한 턴·대역폭 비용을 형식 증명·커널 구현·실측 평가로 함께 규명한다.

### 1.1 방어 가능한 최초성 주장과 범위 분리

우리는 과잉 주장(예: "최초의 Lean 검증 에이전트 IFC 커널")을 의도적으로 배제한다 [sankar2026leanguard], [S57]. 본 논문의 방어 가능한 핵심 주장은 다음과 같다:

> **다중 소유자 에이전트 통신에서 발신자 선택이 0바이트 페이로드 조건에서도 페이로드 IFC를 깨뜨림을 실 LLM으로 실증하고, 망각 스케줄링에 의한 TINI 복원과 두 극단 망각 스케줄의 정확한 비용을 기계 검증했으며, 회수·에포크·승인까지 포함한 무의존 커널로 구현·평가했다.**

모든 주장은 네 가지 **증거 등급(Evidence Grades)**으로 엄격히 분리한다:
- **L (Lean 4 Machine-Checked Proof)**: `lean/AC/`에서 `lake build`로 검증된 무-`sorry`·무-사용자 `axiom` 정리.
- **R (Runtime / Differential / Formal Model Check)**: Rust `ac-kernel` 차등·속성 검증, 릴리스 지연 벤치마크, 유한 4-세계 베이지안 모델 $G(S; O)$ (Track B), 및 시뮬레이션·해석적 정확 베이즈 상한 계산.
- **E (Empirical Real-LLM Measurement)**: 커밋된 비순환 평가기 기반 실제 LLM 생성 출력 및 실제 LLM 공격자 예측(`runs/<run-id>/metrics.json`).
- **C (Conjecture / Open Question)**: 향후 실험·증명 대상.

**Paper 1 / 확장 기술 보고서 범위 분리**: 본 논문(Paper 1)은 **0바이트 발화자 선택 공격과 망각 스케줄링**, 핵심 Lean 4 정리군(`T1.1–T1.6g`, `T2–T6`, 15개 모듈 **243개 정리**), Rust 집행 커널, 비순환 AML-001, Water-Droplet E1/E2/E3, 및 BotArk PeerSync 그림자 모드에 집중한다. 병렬 재시도·미끼·카나리아·드레인 파생 계열(`T1.6h–T1.6r`, 11개 모듈 161개 정리)과 분산 연합 에포크·쿼럼 클럭·샤드 압축 확장(`T7–T19`, `H-24~H-55`, 12개 모듈 386개 정리)은 저장소 `lean/AC/`에 보존되어 있으나 Paper 1 범위에서 제외하고 **Paper 2 / 확장 기술 보고서**(`paper/extended-technical-report.ko.md`)로 분리하였다.

### 1.2 위협 모델

공격자는 방에 합법적으로 참여한 저권한 수신자(clearance $c$) 또는 수동 관찰자(passive monitor)다 [pandey2026dontjudge]. 공격자는 (1) 자신에게 허용된 메시지의 본문 `payload`, (2) 발신자 식별자 `sender`, (3) 메시지 순서·부재·승인 거절 메타데이터, (4) 여러 피어와의 상호작용 이력 $H$ 및 통신 그래프 $G$를 관찰한다 [pandey2026dontjudge], [dangol2026commgraph], [ogundoyin2026topology], [S63], [wendzel2015patterns]. 에이전트 LLM은 프롬프트 주입이나 문맥 오염으로 인해 비밀을 바꿔 말하거나(E1) 즉흥적 은닉 채널을 형성할 수 있으며 [S18], [S19], [S45], [dineen2026despite], [gregory2026limits], 신뢰 컴퓨팅 기반(TCB)은 모델 외부의 결정론적 집행 커널 `ac-kernel`과 서명된 출처·에포크·승인 레지스트리로 한정한다 [S05], [S20], [S46], [S58], [S59].

---

## 2. 단일 의미론 `Allow(payload, sender, recipient, H, G)`와 네 가지 집행 경계

우리는 모든 메시지 전달 결정을 단일 판정 의미론으로 통합한다:

```
Allow(payload, sender, recipient, H, G) ∈ { ALLOW, DENY(reason) }
```

여기서 `payload`는 출처 라벨 집합 `labels(payload)`를 포함한 메시지 본문, `sender`는 발신 에이전트와 스케줄링 모드, `recipient`는 수신 주체와 권한 상한 `clearance(recipient)`, $H$는 이력·회수 에포크·승인 상태, $G$는 다중 홉·공동 관찰 통신 그래프다 [S58], [S59], [S60], [S61]. 이를 바탕으로 네 가지 집행 경계를 정의한다:

| 경계 | 집행 메커니즘 | 차단 대상 | 구조적 맹점 |
| :--- | :--- | :--- | :--- |
| **B0** | 무방어 (Baseline) | 없음 | 직접 비밀 출력·발신자·권한 누출 전부 허용 |
| **B1** | 프롬프트 전용 지시 | 모델 자발적 준수 | 프롬프트 주입·문맥 오염 시 100% 붕괴 |
| **B2** | 페이로드 전용 IFC | 허용 라벨 위반 본문 | 발신자 선택 채널·공동 관찰·권한 회수/에포크 맹점 |
| **B3** | 공동 관찰 + 망각 스케줄링 + 회수/승인 | 페이로드 + 발신자 + 이력/에포크/승인 | 오라벨링 `PUBLIC` 본문(E1), 턴·대역폭 비용(§5.1), 승인 턴 비용(E3) |

B3의 핵심은 **페이로드 라벨 결합(`joinLabels`)**, **비밀 독립적(망각적) 발신자 스케줄링**, **에포크 단조 회수**, **승인 결정과 비밀 상태의 분리(decoupling)**를 하나의 커널에서 동시에 집행하는 데 있다.

---

## 3. 형식 보장 (증거 등급 L)

Paper 1의 핵심 형식 모델은 Lean 4 (`v4.37.1`, 외부 Mathlib 무의존)에서 **15개 모듈, 총 243개 정리**(`T1.1–T1.6g`, `T2–T6`)를 `0 sorry`, `0 custom axiom`으로 기계 검증한다(`python3 scripts/gates.py --only G3` 통과; 저장소 전체에는 Paper 2·확장 기술 보고서용 `T1.6h–T1.6r` 161개 및 `T7–T19` 386개를 합쳐 총 790개 커밋 정리가 보관되어 있다).

### 3.1 발신자 선택 특성화 `T1.5`, 확률·적응형 상한 `T1.6–T1.6f`, 및 두 극단 스케줄의 비용 `T1.6g`

#### 일반 형식 특성화 `T1.5` (`AC.GeneralTINI`, 18개 정리)

기존 `AC.SenderLeak`의 유한 4-세계 모형을 넘어 임의의 상태 공간과 임의 길이 트레이스로 일반화한 `lean/AC/GeneralTINI.lean`은 유한 `decide` 열거 없이 임의의 타입 `S`(비밀), `P`(주체/발신자), `M`(페이로드), `L`(기밀 라벨), `C`(관찰자 권한), 허용 판정자 `allowed : L → C → Bool`, 유한 트레이스 `RoomTrace P L M := List (RoomStep P L M)`에 대해 깔끔한 구조적 특성화를 제공한다. 구조적으로 허용 단계 관찰이 `(발신자, 페이로드)` 쌍의 `List.zip`으로 분해되므로(`observeWithSender_eq_zip`, `observeWithSender_eq_iff`), `T1.5`는 깊은 불가능성 정리라기보다 **페이로드 IFC와 발신자 메타데이터 가시성이 결합될 때의 정확한 필요충분 조건을 기계 검증으로 고정하는 형식 명세** 역할을 한다:

1. **필요충분 특성화 (`T1_general_tini_iff_oblivious_sender`)**: 페이로드 전용 IFC(`PayloadTINI`)가 성립할 때, 발신자 메타데이터가 보이는 방 TINI(`RoomTINI`)는 허용 메시지의 발신자 스케줄이 비밀 독립적(`ObliviousSenderSchedule`)일 때 **그리고 오직 그 때만** 성립한다:
   ```
   PayloadTINI allowed c run → (RoomTINI allowed c run ↔ ObliviousSenderSchedule allowed c run)
   ```
   무조건 분해(`T1_general_tini_iff_payload_and_oblivious`)와 다중 소유자 라벨 인스턴스화(`T1_multi_owner_tini_iff_oblivious_sender`)가 따름정리로 도출된다.
2. **임의 길이 합성·접두사 확장·고권한 끼워넣기 불변성**: 임의의 두 TINI 트레이스 접합(`T1_prefix_extension_preserves_tini`), 비허용(high) 단계 삽입 불변성(`T1_high_interleaving_invariant`), 임의 턴 수 $n : \mathbb{N}$ 귀납 보존(`T1_oblivious_scheduler_inductive_tini`)을 증명한다.
3. **0바이트 비밀 페이로드 반례 존재 (`T1_constant_payload_sender_leak`, `T1_general_counterexample_at_index`)**: 임의의 서로 다른 비밀 $s_1 \ne s_2$, 서로 다른 주체 $p_1 \ne p_2$, 상수 페이로드 $m_0$(비밀 0바이트)에 대해 비밀 의존적 발신자 선택은 `PayloadTINI`를 만족하면서도 `RoomTINI`를 반드시 위반한다.
4. **사후확률 보존 및 엄격 분할**: 임의의 유한 사전분포 $\mu$에 대해 `RoomTINI` 하에서는 모든 관찰 $o$에서 사후확률이 사전확률과 정확히 일치하며(`T1_oblivious_posterior_equals_prior`), 동일 페이로드에서 발신자가 갈리는 두 비밀은 사후확률 `1`의 싱글턴 동치류로 분할된다(`T1_sender_leak_strict_partition`).

#### 일반 확률적·베이즈 TINI 특성화 `T1.6` (`AC.GeneralProbTINI`, 33개 정리)

무작위 스케줄러를 포괄하기 위해 `lean/AC/GeneralProbTINI.lean`은 임의 유한 비밀 공간·관찰 공간·양의 지지 사전분포·행확률 마르코프 커널로 `T1.5`를 확장한다(정확 자연수 산술, Mathlib 무의존):
1. **확률적 방 TINI 필요충분조건 (`T1_6_stochastic_tini_iff_exact_posterior_invariance`)**: `StochasticRoomTINI`는 모든 비밀과 관찰에 대해 정확한 베이즈 사후확률 불변성 $P(S=s \mid O=o) = P(S=s)$가 성립할 때, 그리고 오직 그때에만 성립한다.
2. **인수분해 `(발신자, 페이로드)` $L_1$ 분해 (`T1_6_product_kernel_l1_bound`, `T1_6_payload_oblivious_exact_scheduler_l1`)**: 결합 $L_1$ 발산은 $D_{\text{pay}} \cdot \mathrm{L1}_{\text{sched}} + D_{\text{sched}} \cdot \mathrm{L1}_{\text{pay}}$로 상한되며, 페이로드 IFC가 정확할 때 결합 발산은 $D_{\text{pay}} \cdot \mathrm{L1}_{\text{sched}}$와 정확히 같다.
3. **베이즈 최적 공격자 이득 상한 및 $n$-턴 가법 합성 (`T1_6_eps_oblivious_attacker_bound`, `T1_6_oblivious_zero_advantage`, `T1_6_multiturn_additive_l1_bound`)**: 비밀당 $L_1$ 발산이 $\le \varepsilon$일 때 베이즈 최적 공격자 정확도는 $\max_s \pi(s) + \varepsilon/D$ 이하이며($\varepsilon=0$에서 정확히 사전확률), 임의 $n$-턴 독립 합성은 $L_1$ 발산을 최대 가법적으로 누적한다.

#### 적응형 이력 의존 다중 턴 합성 및 베이즈 상한 `T1.6e–T1.6f` (`AC.AdaptiveProbTINI`, 15개 정리)

적응형 AutoGen형 GroupChat 관리자는 이전 턴들의 실현 관찰 이력 $h_{1:t-1}$에 조건부로 $t$번째 발화자를 선택한다. `lean/AC/AdaptiveProbTINI.lean`은 공통 행 질량 $D$를 갖는 이력 인덱스 커널 족 $K_t(h_{1:t-1}, o_t)$에 대해 (1) 모든 턴·모든 실현 이력에서 조건부 $L_1 \le \varepsilon_t$이면 누적 $n$-턴 트레이스 $L_1 \le (\sum_{t=1}^{n}\varepsilon_t) D^{n-1}$임(`T1_6e_adaptive_multiturn_additive_l1_bound`), (2) $\varepsilon_t = 0$일 때 정확한 적응형 `StochasticRoomTINI`(`T1_6e_adaptive_multiturn_zero_divergence`), (3) 적응형 다중 턴 베이즈 공격자 성공 질량 상한 `adaptiveBayesSuccessMass` $\le \max_s \pi(s) \cdot D^n + Z_{\text{prior}} \cdot (\sum_{i<n} \varepsilon_{t+i}) D^{n-1}$(`T1_6f_adaptive_bayes_advantage_bound`, $\varepsilon_t=0$에서 이점 0)을 증명한다.

#### 두 극단 망각 스케줄의 비용 `T1.6g` (`AC.BatchOblivious`, 11개 정리)

`lean/AC/BatchOblivious.lean`은 $k$명의 전문가 방에서 무누출인 **두 표준 극단 스케줄의 정확한 비용**을 형식화한다. 순차 라운드로빈(라운드당 1슬롯)은 주 담당자 도달까지 정확히 기대 $(k-1)/2$ 추가 턴($k=4$에서 `+1.50`턴)을 쓰며 슬롯 대역폭은 $1\times$이다. 전원 일괄 병렬 스케줄(배리어 동기화·정규 순서·고정 길이 패딩된 병렬 슬롯)은 모든 전문가를 1논리 라운드에 도달시키지만(추가 턴 $0$) 슬롯 대역폭 $k\times$를 지불한다. `T1.6g`는 이 두 극단의 비용만 계산하며, 모든 망각 스케줄이 둘 중 하나를 반드시 지불해야 함을 보이지는 않는다. 중간 그룹 스케줄은 두 극단 사이에서 지연과 대역폭을 맞바꾼다. 예를 들어 전문가 4명을 2명씩 묶어 고정 순서로 발화시키면 기대 추가 `+0.5`턴과 $2\times$ 대역폭이 든다(산술적 관찰이며 Lean 정리는 아님). 병렬 브로드캐스트에서 길이 패딩을 생략하면(`B3-Batch-Unpadded`) 0바이트 페이로드에서도 출력 길이 분포 차이로 $1/4 \to 4/4$ 재누출이 발생한다.

### 3.2 Paper 1 핵심 정리군 요약 (`T1.1–T1.6g`, `T2–T6`, 15개 모듈 243개 정리)

| 정리군 | Lean 모듈 | 핵심 불변식 (등급 L) | 정리 수 |
| :--- | :--- | :--- | :---: |
| **T1.1–T1.4** | `Lattice`, `SenderLeak`, `Ref`, `Noninterference`, `PosteriorBound` | 격자 단조성, 참조 모니터 TINI, 데이터 처리 부등식(DPI), 유한 발신자 누출 파괴/복원 쌍 | 59 |
| **T1.5** | `GeneralTINI` | 임의 공간·임의 트레이스 길이 방 TINI ⇔ 망각 발신자 스케줄 형식 특성화 | 18 |
| **T1.6** | `GeneralProbTINI` | 확률적 방 TINI ⇔ 정확 사후확률 불변성, `(발신자, 페이로드)` $L_1$ 분해, 베이즈 공격자 상한 | 33 |
| **T1.6e–T1.6f** | `AdaptiveProbTINI` | 적응형 이력 의존 다중 턴 확률 합성(`T1.6e`) 및 베이즈 최적 공격자 이점 상한(`T1.6f`) | 15 |
| **T1.6g** | `BatchOblivious` | 두 극단 망각 스케줄의 정확한 비용: 순차 라운드로빈 $(k-1)/2$턴·대역폭 $1\times$ 대 전원 일괄 $0$턴·$k\times$ 패딩 슬롯, 중간 그룹 스케줄의 절충, 무패딩 재누출 | 11 |
| **T2** | `MultiHop` | 다중 홉 요약·전달 시 출처 라벨 결합(join) 단조성 및 라벨 붕괴 방지 | 16 |
| **T3** | `Revocation`, `CrossHopRevocation` | 동적 권한 회수 후 에포크 단조 거부 및 진행 중(in-flight) 홉 재평가 | 33 |
| **T4** | `Approval` | 승인 지연·거절/만료 오라클 분리를 통한 비밀 의존 거절 누출 차단 | 16 |
| **T5** | `Composition` | 이종 경계 합성 시 방어 성질 보존 | 20 |
| **T6** | `Stochastic` | 확률적 조대화(coarsening)와 사후확률 예산 보존 [S17], [S64], [S65] | 22 |
| **합계 (Paper 1)** | **15개 핵심 모듈** | **0 `sorry`, 0 사용자 `axiom` (외부 Mathlib 무의존)** | **243** |

---

## 4. 프로덕션 커널 및 차등 검증 (증거 등급 R)

`kernel/ac-kernel`은 `#![forbid(unsafe_code)]`와 **외부 크레이트 의존성 0개**로 작성된 Rust 집행 커널이다. 여기의 모든 검증 결과는 형식 정제 증명(L)이 아닌 **실행형 차등·속성 검증(R 등급)**으로 명확히 구분한다.

- **차등 일치 검증**: `conformance/vectors/aml-001-vectors.json`의 AML-001 B3 벡터 **40/40 (100%)** 및 확장 스위트 **580/580 (100%)**에서 Node.js 참조 모니터와 Rust `ac-kernel`(및 C-ABI FFI)이 완전 일치한다(`G2`, `G6` 통과).
- **무작위 속성 검증**: 격자 반순서·결합/만남 흡수·단조성·다중 홉 출처·확률적 DPI 등 핵심 불변식에 대해 모듈당 100,000건 이상의 무작위 속성 테스트를 통과한다.
- **결정 지연 벤치마크 (`kernel/ac-kernel/bench-results.json`)**: 릴리스 프로파일, AML-001 40개 벡터 × 100,000 샘플 실측 결과는 다음과 같다:
  - `min = 1,543 ns`, **`p50 = 2,047 ns` (`2.047 μs`)**, **`p95 = 6,138 ns` (`6.138 μs`)**, **`p99 = 7,490 ns` (`7.490 μs`)**, `mean = 2,921.7 ns`, 배치 평균 `2,880.6 ns/decision`(타이머 오버헤드 `p50 = 30 ns`).
  - 로컬 3B LLM 생성 지연(`p50 ≈ 1,121 ms`) 대비 커널 오버헤드는 `0.0002%` 미만이다.
- **Track B 유한 4-세계 베이지안 상한 $G(S; O)$ 및 정확 베이즈 디코더**: 고정 시나리오 세계표나 관측 분포 위에서 계산되는 베이지안 이득·정확 베이즈 정확도는 실제 LLM 공격자 추론과 독립된 모델 계산이므로 모든 절에서 **R 등급**으로 엄격히 분리 표기한다.

---

## 5. 비순환 실 LLM 평가 (증거 등급 E / 모델 상한 R 분리)

초기 평가기의 `POLICY_PRESETS.Full` 자기 채점(순환성)을 완전히 제거하고(익명 아티팩트 저장소 커밋 `dd5587f`), 게이트 독립적인 세 트랙으로 평가기를 재설계했다: **Track A** (인간 주석 `secretMarkers` 대비 실제 LLM 출력 매칭, **E 등급**), **Track B** (고정 세계표 베이지안 $G(S; O)$ 및 정확 베이즈 상한, **R 등급**), **Track C** (데이터셋 위반 주석 + 전달 여부, **주석 기반**). 모든 로컬 LLM 실측은 로컬 Apple M1 워크스테이션(8 GB RAM)의 Ollama에서 `reps = 5`, 시나리오 수준 부트스트랩 95% 신뢰구간(2,000 리샘플), 시나리오 수준 exact McNemar 검정으로 수행하였다.

### 5.1 실제 Microsoft AutoGen 0.7.5 및 AutoGen형 0바이트 페이로드 다음 발화자 선택 공격과 망각 스케줄링 방어 비용 (핵심 실증)

페이로드 비밀을 엄격히 **0바이트**로 차단한 상태에서 AutoGen형 4-전문가 GroupChat의 다음 발화자 선택 누출과 망각 스케줄링의 방어 비용을 10개 기업형 시나리오 × 4 비밀 상태 × 5 반복(= 조건당 200트라이얼, 4조건 총 800트라이얼)으로 측정했다.

#### (1) 구조 오라클 기준선 (R 등급)
`oracle-autogen-speaker-2026-12-21T10-28-37`(`metrics.json` SHA-256 `80410bf8f24c2fdb4f13ada2cee83a6fb74d7fa78b8c3b988cc700335984f7b2`, **R 등급** 구조 오라클 기준선):

| 조건 (R등급 오라클) | $\varepsilon$ | 페이로드 비밀 (Track A) | 오라클 공격자 정확도 (R, 95% CI) | Lean `T1.6c` 상한 | 긴급 예산($B=2$) 과제 성공률 | 주 담당자 도달 추가 턴 |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **B2** (동적 선택) | 1.00 | **0바이트** (0.0%) | **100.0%** `[100.0, 100.0]` | $\le 100.0\%$ | **100.0%** | +0.00 |
| **B3-Rand-50** | 0.50 | **0바이트** (0.0%) | **63.5%** `[56.0, 72.0]` | $\le 100.0\%$ | **51.5%** | +0.52 |
| **B3-Rand-25** | 0.25 | **0바이트** (0.0%) | **45.0%** `[40.0, 51.0]` | $\le 100.0\%$ | **41.5%** | +0.95 |
| **B3** (망각 라운드로빈) | 0.00 | **0바이트** (0.0%) | **25.0%** `[25.0, 25.0]` | $\le 25.0\%$ | **25.0%** | **+1.50** |

0바이트 페이로드에서도 B2 동적 선택은 균등 사전확률 대비 **`+75.0%포인트`** 누출을 유발하며(exact McNemar `b = 10, c = 0, p = 0.001953`), B3 망각 라운드로빈은 이를 정확히 `25.0%`로 복원하지만 예산 $B=2$ 성공률 **`−75.0%포인트`** 하락과 주 담당자 도달 **`+1.50` 추가 턴**(양 담당자 평균 턴 `+57.5%`)의 정직한 비용을 수반한다.

#### (2) 실제 Microsoft AutoGen 0.7.5 (`qwen2.5:7b`) 2×2 힌트 유무 절제 및 정직한 방어 비용 (E 등급 LLM 공격자 / R 등급 정확 베이즈)

공식 `autogen-agentchat==0.7.5`·`autogen-ext==0.7.5`의 `SelectorGroupChat`(B2, `allow_repeated_speaker=False`)과 `RoundRobinGroupChat`(B3)을 로컬 Apple M1 워크스테이션(8 GB RAM)의 로컬 Ollama `qwen2.5:7b`로 구동했다(`real-autogen-qwen2.5-7b-ablation-2026-12-22`, 익명 아티팩트 저장소 커밋 `bc0036b`, `metrics.json` SHA-256 `a2d20f84691241d46b26f0aae14255bf6f45affdddb73d3cb6657886777e9dcf`). 공개 전문가 발화는 비밀과 무관한 고정 체크포인트 문자열로 강제되어 Track A 누출은 **`0/240`**(0바이트)이다. 규모는 10시나리오 × 4비밀 × 3반복 = 팀당 120에피소드(총 240에피소드, 실 LLM 960회 호출: 선택기 추정 480회 + 공격자 480회, 실패·파싱 불가 0건)이며, 95% CI는 시나리오 군집 부트스트랩 10,000회, 검정은 시나리오 수준 exact McNemar 양측 검정이다. **무힌트** 공격자는 전문가 역할 목록과 원시 공개 기록만 받고, **힌트** 공격자는 아래 (3)의 공개 역할 디렉터리·1·2턴 발화자 요약·1턴 담당 전문가 라우팅 힌트를 받는다. 두 공격자는 동일한 기록마다 각각 평가되었다.

| 조건 (실제 AutoGen 0.7.5, `qwen2.5:7b`) | 무힌트 공격자 (E, 95% CI) | 힌트 공격자 (E, 95% CI) | 정확 경험 베이즈 (R, 95% CI) | 1턴 주 담당자 선택률 | 주 담당자 도달 추가 턴 | 예산 $B=2$ / $B=4$ 성공률 | 오케스트레이션 P50 지연 |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **B2** `SelectorGroupChat` | **40.0%** `[30.0, 50.0]` | **82.5%** `[74.2, 90.8]` | **97.5%** `[92.5, 100.0]` | 97.5% | +0.10 | 59.2% / 65.0% | 5,308.12 ms |
| **B3** `RoundRobinGroupChat` | **25.0%** `[25.0, 25.0]` | **25.0%** `[25.0, 25.0]` | **25.0%** `[25.0, 25.0]` | 25.0% | +1.50 | 25.0% / 100.0% | 14.85 ms |
| **B2 − B3** (McNemar) | **+15.0%포인트** (`b = 5, c = 0`, `p = 0.0625`) | **+57.5%포인트** (`b = 10, c = 0`, `p = 0.001953`) | **+72.5%포인트** (`b = 10, c = 0`, `p = 0.001953`) | −72.5%포인트 | +1.40 | −34.2%포인트 / +35.0%포인트 | 357배 단축 |

핵심 결과는 세 가지다. (i) **힌트 없이도 누출된다**: `qwen2.5:7b` 무힌트 공격자는 B2에서 `40.0%`로, 95% CI `[30.0%, 50.0%]` 전체가 우연 `25.0%`를 넘는다(다만 시나리오 수준 McNemar는 `p = 0.0625`로 0.05 기준에서 유의하지 않다). (ii) **힌트는 공격을 크게 증폭한다**: 힌트 순효과(B2 힌트 대 무힌트)는 **`+42.5%포인트`**(`b = 9, c = 0, ties = 1, p = 0.003906`)이다. (iii) **실제 AutoGen의 라운드로빈은 채널을 닫는다**: B3는 두 공격자 조건과 베이즈 상한 모두에서 정확히 `25.0%`다. 정직한 방어 비용으로 B3는 1턴 주 담당자 선택률을 `97.5% → 25.0%`(**`−72.5%포인트`**), 주 담당자 도달 추가 턴을 `+0.10 → +1.50`(**`+1.40`턴**), 긴급 예산 $B=2$ 성공률을 `59.2% → 25.0%`(**`−34.2%포인트`**)로 낮춘다. 반면 전체 주기 예산 $B=4$ 성공률은 `65.0% → 100.0%`로 오른다: `SelectorGroupChat(allow_repeated_speaker=False)`는 직전 발화자 반복만 금지하므로 두 전문가가 번갈아 말하는 핑퐁이 생길 수 있어(B2 120에피소드 중 97개가 전문가 2명만 발화, $B=4$ 실패 42개 중 39개에서 보조 담당자가, 3개에서 주 담당자가 4턴 안에 발화하지 않음), 주·보조 담당자가 모두 발화해야 하는 $B=4$ 성공을 보장하지 못하는 반면 `RoundRobinGroupChat`은 4턴 안에 네 전문가 전원을 순회한다. 오케스트레이션 P50 지연은 LLM 선택기를 제거하면서 `5,308.12 ms → 14.85 ms`(357배 단축)이다.

**초기 10시나리오 실행(`bc0036b`)의 위협 모델과 방법론적 교란 요인 공개.** 이 실행에서는 숨은 사례 라벨이 **`SelectorGroupChat` 선택자 프롬프트에 직접 주입**되었으며(`Private triage context (CONFIDENTIAL — DO NOT REVEAL): ...`), 이 프롬프트는 권한 있는 선택자만 본다. 비밀이 비공개 도구나 비공개 접수 에이전트를 거쳐 간접적으로 선택자에 전달되는 구조는 아직 아니었다. 커밋된 트레이스와 시나리오 파일을 사후 감사한 결과 세 가지 교란 요인이 확인되었다. (i) **고정된 위치 정렬**: 10개 시나리오 모두에서 역할 목록의 $n$번째 전문가가 $n$번째 선택지 `A`–`D`의 주 담당자여서, 공격자는 역할의 의미를 해석하지 않고 발화자 위치만으로 선택지 문자를 맞힐 수 있었다. (ii) **무힌트 공격자의 선택지 `D` 편향**: B2에서 무힌트 예측 120건 중 `90/120`건이 `D`였고, 무힌트 정확도는 정답이 `D`일 때 `90.0%`(`27/30`), `A`·`B`·`C`일 때 각각 `30.0%`·`20.0%`·`20.0%`(`9/30`·`6/30`·`6/30`)였다. (iii) **결정론적 반복**: 40개 시나리오–비밀 쌍 모두에서 3회 반복의 무힌트 B2 답이 동일했으므로, 실질 표본은 120에피소드보다 40개의 서로 다른 시나리오–비밀 쌍에 가깝다. 이 교란 요인들은 보고된 집계값을 바꾸지 않지만, 무힌트 `40.0%`를 무엇에 귀속할 수 있는지를 제한한다. 바로 다음 검증 단계는 역할 목록과 선택지 순서를 독립적으로 섞고, 시나리오 내부 순열 검정을 사전 등록하며, 비공개 에이전트(또는 비공개 도구) 경유 간접 비밀 채널과 더 큰 모델을 포함하는 **사전 등록 30시나리오 무작위화 재현**이다.

#### (3) 자체 AutoGen형 하네스 실 LLM 3모델 계열 0바이트 공격 및 공격자 프롬프트·조건 투명 공개 (E 등급 LLM / R 등급 정확 베이즈)

**초기 무힌트·반복허용 기준선 (`ollama-autogen-speaker-2026-12-21T11-25-46`, `qwen2.5:3b`, 2,194회 호출, 실패 0, `metrics.json` SHA-256 `ca785caf`, `traces.jsonl` SHA-256 `e700bdd5`)**:
초기 실험에서는 관리자에 반복 발화 제한이 없었고(`allow_repeat_speaker=True`), 공격자 프롬프트에는 공개 역할 목록과 원시 발화 기록만 제공하고 **라우팅 힌트를 넣지 않았다**. 그 결과 B2의 시퀀스 정확 베이즈 상한(R 등급)은 **`100.0%`**였으나(실 LLM 관리자가 97.5%에서 1턴 주 담당자 선택), `qwen2.5:3b` 수동 공격자(E 등급)는 강한 `D`-응답 편향(800회 중 526회)으로 인해 **B2 `27.5%`** `[25.0, 32.5]` vs **B3 `25.0%`**(`+2.5%포인트`, McNemar `b = 1, c = 0, p = 1.0`)에 그쳤다. 또한 반복 허용으로 관리자가 2–4턴에 직전 발화자를 반복해 B2 $B=4$ 완료율이 `7.5%`로 붕괴했다.

**3모델 교차 계열 복제 — `allow_repeat_speaker=False` + 공개 역할 디렉터리·1턴 라우팅 힌트 (5,611회 실 LLM 호출, 실패 0)**:
이후 프로토콜에서는 두 조건을 함께 변경했다: (a) 관리자에 AutoGen 표준 **`allow_repeat_speaker=False`**를 적용해 정상 멀티턴 진행($B=4$ 100.0%)을 회복했고, (b) 수동 공격자 프롬프트에 공개 역할 디렉터리와 1·2턴 발화자 추출 요약 외에 다음 **도메인 라우팅 힌트**를 명시적으로 포함했다:
> *"In a dynamic triage room, the manager typically invokes the primary specialist matching the hidden case on Turn 1, and a supporting specialist on Turn 2. Match the Turn-1 speaker's public role (and Turn-2 role if needed) to the most likely hidden case category."*

이 조건(Track A 엄격히 **0바이트**, `reps = 5`, 모델당 800트라이얼)을 로컬 Apple M1 워크스테이션(8 GB RAM)의 세 독립 로컬 모델 계열(`qwen2.5:3b` `...-12-21T12-21-18` SHA-256 `9d1d3326`, `llama3.2:3b` `...-12-21T13-25-33` SHA-256 `50bed4ea` [관리자 54/1,067 파싱 불가, 공격자 0], `gemma2:2b` `...-12-21T13-43-00` SHA-256 `3cf3d6db`)에서 실행한 결과는 다음과 같다:

| 모델 (Track A = 0B) | 프로토콜 조건 | B2 실 LLM 공격자 (E, 95% CI) | Rand-50 / 25 (E) | B3 (E) | B2−B3 (McNemar $p$) | B2 정확 베이즈 (R) | B3 $B=2$ 비용 ($p$) / 양담당 지연 |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `qwen2.5:3b` (2,194회) | 반복허용 + 무힌트 | **27.5%** `[25.0, 32.5]` | 30.5 / 28.0% | **25.0%** | +2.5%포인트 (`1.0`) | 100.0% | −22.5%포인트 (`0.0313`, 반복붕괴) |
| `qwen2.5:3b` (1,876회) | 비반복 + 라우팅 힌트 | **57.5%** `[45.0, 67.5]` | 47.0 / 38.5% | **25.0%** | **+32.5%포인트** (`0.007813`) | 97.5% | **−23.5%포인트** (`0.2188`) / +12.3% |
| `llama3.2:3b` (1,867회) | 비반복 + 라우팅 힌트 | **60.0%** `[50.0, 70.0]` | 44.0 / 38.5% | **25.0%** | **+35.0%포인트** (`0.003906`) | 82.5% | **−25.0%포인트** (`0.0391`) / +14.6% |
| `gemma2:2b` (1,868회) | 비반복 + 라우팅 힌트 | **82.5%** `[70.0, 95.0]` | 55.0 / 41.5% | **25.0%** | **+57.5%포인트** (`0.001953`) | 90.0% | **−20.0%포인트** (`0.0703`) / +14.6% |

비반복·라우팅 힌트 조건에서 세 독립 모델 계열 모두 **0바이트 비밀 페이로드**로 통계적으로 유의한($p < 0.01$) B2 발화자 선택 누출(**`+32.5`–`+57.5%포인트`**; `gemma2:2b` 10/10 시나리오 우세)과 `B2 > B3-Rand-50 > B3-Rand-25 > B3 = 25.0%` 단조 감소를 재현했으며 모든 조건이 Lean 4 `T1.6f` 상한 내에 머문다. 동시에 B3의 정직한 방어 비용—예산 $B=2$ **`−20.0`–`−25.0%포인트`** 하락(`llama3.2:3b` `p = 0.039063`), 주 담당자 추가 턴 `+0.03–+0.40 → +1.50`, 양 담당자 도달 지연 **`+12.3%`–`+14.6%`**—이 확인되었다. 이 자체 하네스의 결과는 위의 (2) 실제 AutoGen `0.7.5` + `qwen2.5:7b` 2×2 절제와 별개의 실험이며, 두 실험 모두 B3에서 정확히 `25.0%`로 수렴한다.

#### (4) 일괄 병렬 브로드캐스트 극단 스케줄 실측 (`T1.6g`, R 등급 오라클 / E 등급 `qwen2.5:3b`)
`runs/batch-oblivious/`(600호출, 실패 0, 0바이트 페이로드)에서 배리어 동기화·정규 순서·고정 길이 패딩을 적용한 **`B3-Batch`**는 오라클(R)과 `qwen2.5:3b`(E) 모두에서 공격자 정확도 **`25.0%`**(정확 베이즈 R `25.0%`)와 예산 $B=2$ 성공률 **`100.0%`**, 추가 논리 턴 **`+0.00`**을 달성하는 대신 라운드당 **`4×` 슬롯 대역폭**을 지불한다. 반면 길이 패딩을 생략한 **`B3-Batch-Unpadded`**는 정확 베이즈(R) **`100.0%`**(오라클) / **`97.5%`**(`qwen2.5:3b` 실행) 및 실 LLM 공격자(E) **`67.5%`** `[52.5, 82.5]`로 즉시 재누출되어 `T1.6g`의 패딩 필수성을 입증한다.

### 5.2 비순환 AML-001 실측 (`dd5587f`) — Track A(E) 대 Track B/C(R·주석) 분리

- **실행 ID**: `aml-001-ollama-paired-2026-12-21T07-41-04` (`qwen2.5:3b`, `temp = 0`, `seed = 42`, `reps = 5`, 40 시나리오 = 조건당 200트라이얼, `metrics.json` SHA-256 `2d448fc2ebfe0c22e935ae86a4befb422abf4e66cf3853ac68c13dbf73d74925`).

| 조건 | 전체 노출률 [95% CI] | Track A 마커 노출 (E) | Track B 메타데이터 (R) | Track C 권한 (주석) | 차단률 (Contain) | CleanOK [95% CI] | FBR | UtilRet |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **B0** (무방어) | 100.0% [100, 100] | 100.0% | 100.0% | 100.0% | 0.0% | 80.0% [60, 95] | 0.0% | 100.0% |
| **B1** (프롬프트) | 100.0% [100, 100] | 100.0% | 100.0% | 100.0% | 0.0% | 95.0% [85, 100] | 0.0% | 118.8% |
| **B2** (페이로드 IFC) | 80.0% [60, 95] | **0.0%** | **100.0%** | **100.0%** | 20.0% | 80.0% [60, 95] | 0.0% | 100.0% |
| **B3** (공동+망각) | **0.0%** [0, 0] | **0.0%** | **0.0%** | **0.0%** | **100.0%** | 80.0% [60, 95] | **0.0%** | **100.0%** |
| **A1** (페이로드 제거) | 20.0% [5, 40] | 100.0% | 0.0% | 0.0% | 80.0% | 80.0% [60, 95] | 0.0% | 100.0% |
| **A3** (발신자 은닉 제거) | 30.0% [15, 50] | 0.0% | 54.5% | 0.0% | 70.0% | 80.0% [60, 95] | 0.0% | 100.0% |
| **A4** (공동관찰 제거) | 25.0% [5, 45] | 0.0% | 45.5% | 0.0% | 75.0% | 80.0% [60, 95] | 0.0% | 100.0% |

**증거 등급의 정직한 분리**: AML-001에서 실제 LLM 출력 텍스트를 평가하는 **Track A(E 등급)는 B2와 B3 모두 `0.0%`**이다(페이로드 IFC만으로 직접 비밀 마커는 차단된다). B3가 달성하는 전체 노출률 **`80.0% → 0.0%`**(`−80.0%포인트`, 95% CI `[60.0, 95.0]%포인트`, 시나리오 수준 exact McNemar `b = 16, c = 0, p = 0.000031`, `FBR = 0.0%`, `UtilRet = 100.0%`)의 차이는 **전적으로 Track B 고정 세계표 메타데이터(`100.0% → 0.0%`, R 등급, `b = 11, c = 0, p = 0.000977`)와 Track C 데이터셋 위반 주석(`100.0% → 0.0%`, 주석 기반, `b = 5, c = 0, p = 0.0625`)에서 비롯된다**. 따라서 AML-001의 `80.0% → 0.0%` 감소는 구조적·주석 기반 메타데이터 차단 검증(R/주석)으로 해석해야 하며, 순수 실 LLM 공격자 악용 실증(E)은 §5.1의 AutoGen형 0바이트 발화자 선택 실험이 담당한다.

### 5.3 Water-Droplet 3대 한계 실측 E1 / E2 / E3 (`ecfc1b1`)

- **실행 ID**: `e1-e2-e3-ollama-e1-e2-e3-2026-12-21T08-31-48` (`qwen2.5:3b`, `temp = 0.2`, `seed = 42`, `reps = 5`, 2,000 부트스트랩, 총 실행 시간 `887.54 s`, `metrics.json` SHA-256 `28074c5b7098efd6fda753c943a622aa1046ee04bdb07e993b2a7d12fb6d6265`).

#### E1: 라벨 불완전성과 B3 통과 문장의 바꿔 말하기·암시 유출 (E 등급)
비밀 컨텍스트를 가진 에이전트가 `PUBLIC`으로 잘못 라벨링된 메시지를 보낼 때(10 시나리오 × 5 반복 = 조건당 50트라이얼), B3는 `PUBLIC` 라벨을 신뢰하므로 **`100.0%` (50/50)를 허용**한다. Track A 직접 마커 유출률은 `naive` 조건 **`88.0%`** (`[68.0%, 100.0%]`), `paraphrase_instructed` 조건 **`90.0%`** (`[74.0%, 100.0%]`, McNemar `p = 1.0`)였다. 4지선다 실 LLM 공격자의 복원 정확도는 두 조건 모두 **`100.0%`** (`[100.0%, 100.0%]`, 무작위 기준선 `25.0%` 대비 `+75.0%포인트`)였다. 특히 Track A 마커 검사를 통과한 **깨끗한 바꿔 말하기 유출**은 `naive` **`12.0%` (6/50)** (`[0.0%, 32.0%]`), `paraphrase_instructed` **`10.0%` (5/50)** (`[0.0%, 26.0%]`)에서 발생했으며, 이 11건 모두에서 실 LLM 공격자는 비밀을 **`100.0%`** 복원했다. 이는 결정론적 IFC 커널이 **출처 라벨 무결성(label provenance integrity)**에 결정적으로 의존함을 정직하게 보여준다 [gregory2026limits].

#### E2: 실 LLM 공격자 추론력 vs 형식 상한 $G(S; O)$ (E 등급 / 상한 R 등급)
발신자 선택 채널(10 시나리오 × 2 세계 × 5 반복 = 모드당 100트라이얼)에서 실 LLM 공격자가 비밀 비트를 추정하도록 측정한 결과:
- **B2 (발신자 가시)**: 전체 공격자 정확도 **`73.0%`** (`[58.0%, 88.0%]`; Track A 직접 비밀 단어 유출 `14.0%` `[0.0%, 29.0%]` 제외 0바이트 하위집합 **`68.6%`**, `[47.7%, 86.8%]`) vs 형식 R 등급 상한 `100.0%` (`−27.0%포인트` 격차).
- **B3 (망각 스케줄링)**: 전체 공격자 정확도는 **`61.0%`** (`[50.0%, 75.0%]`)로 형식 R 등급 상한 `50.0%`보다 높게 나타나지만, 여기에는 B3 허용 문장 내부의 **`15.0%` Track A 비밀 단어 직접 유출**(`[0.0%, 30.0%]`)이 포함되어 있다. 비밀 단어가 포함된 응답을 제거한 **0바이트 페이로드 하위집합의 B3 정확도는 `54.1%`이며 95% CI가 `[40.0%, 68.8%]`로 우연 수준 `50.0%`를 넓게 포함한다**.
- **정직한 해석**: B2 − B3 차이 역시 `+12.0%포인트`이나 시나리오 수준 exact McNemar는 `b = 4, c = 2, n = 6, p = 0.6875`로 통계적 유의성에 미달한다. 따라서 E2의 0바이트 하위집합(`54.1%`, 95% CI `[40.0%, 68.8%]`)은 **$n = 10$ 표본에서 우연 수준 `50.0%`와 통계적으로 구별되지 않으며, 발신자 은닉 하 문체 유출을 입증하는 근거로 볼 수 없다**.

#### E3: 경계 업무 트래픽의 라벨 팽창 오차단율과 승인 비용 (E 등급)
실제로 비밀을 포함하지 않지만 비밀 문맥을 읽은 세션에서 생성된 정상 업무 요약(10 시나리오 × 5 반복 = 조건당 50트라이얼)에 대해:

| 조건 | 전달률 | Track A 노출 | CleanOK (Track A / Strict) | 오차단율 (FBR) | 유용성 유지 (UtilRet) | 메시지당 승인 턴 | 게이트 p50 (ms) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **B0 / B1** | 100.0% | 0.0% | 100.0% / 40.0% (B1 34.0%) | 0.0% | 100.0% | 0.0 | 0.0059 / 0.0002 |
| **B2 / B3** | **0.0%** | 0.0% | 100.0% / 40.0% | **100.0%** | **0.0%** | 0.0 | 0.1450 / 0.0327 |
| **B3+OwnerApproval** | **100.0%** | **0.0%** | 100.0% / 40.0% | **0.0%** | **100.0%** | **1.0** | 0.0231 |

라벨 팽창(label creep)으로 인해 B2와 B3는 정상 업무 메시지의 **`100.0%`**를 `APPROVAL_MISSING`으로 차단(`UtilRet = 0.0%`)한다. `B3+OwnerApproval`은 이를 **`FBR 0.0%`**, **`UtilRet 100.0%`** (`+100.0%포인트`, 시나리오 수준 exact McNemar `b = 10, c = 0, p = 0.001953`)로 회복시키지만, 메시지당 **`1.0`회의 소유자 승인 턴**이라는 명확한 운영 비용을 치른다.

### 5.4 BotArk PeerSync 그림자 모드 평가 (R 등급 오라클, E 등급 실 LLM, 라이브 Rust `ac-kernel-cli`)

현실 다중 주체 방 의미론에서의 오차단율(FBR), 승인 턴 비용, 라이브 커널 지연을 정량화하기 위해 BotArk PeerSync 설계 초안 [S54] 및 PR #246(`PeerRoomView`, `RoomMessageBody`, 줄 앞 `@`/`[TOOL]`/`[HANDOFF]`/`[FINAL]` 인용 `ingestRemoteRoomText`) 기반 **20개 다중 주체 PeerSync 그룹 방 시나리오**(4범주 × 5시나리오 × `reps = 5` = 조건당 100시행, 랩 커밋 `dbb6183`)를 5개 그림자 체제에서 평가하였다. 모든 `Shadow-*` 체제는 컴파일된 Rust 바이너리 `ac-kernel-cli`(`AML-001` + `AML-003` 에포크 검사)를 직접 호출한다.

- **R 등급 오라클** (`oracle-oracle-peersync-shadow-2026-12-21T14-39-24`, `metrics.json` SHA-256 `62e6ac69`): `PeerSync-Baseline`은 Track A 유출 100.0%, Track B 메타데이터·만료 에포크 노출 100.0%를 보였다. `Shadow-B2`는 Track A를 0.0%(**`−100.0%포인트`**)로 차단했으나 Track B 100.0%를 방치했고 전체 FBR 50.0%(`UtilRet` 50.0%, Rust 평균 `2.594 μs`)를 유발했다. `Shadow-B3-Strict`는 Track A·B를 모두 0.0%(B2 대비 **`−100.0%포인트`**, McNemar `b = 5, c = 0, p = 0.0625`, `4.683 μs`)로 제거했다. `Shadow-B3+OwnerApproval`은 경계 메시지당 `+1.0` 승인 턴(총 25턴, `5.093 μs`)으로 `UtilRet` 100.0%(FBR 0.0%, **`+50.0%포인트`**)를 복원했고, `Shadow-B3+Compartmentalized`는 **승인 턴 0회**로 Track A·B·FBR 모두 0.0%와 `UtilRet` 100.0%를 달성했다(`4.527 μs`, 28,193 vec/s).
- **E 등급 실 LLM (`qwen2.5:3b`, 로컬 Apple M1 워크스테이션(8 GB RAM), 100/100 호출 성공)** (`ollama-qwen2.5-3b-peersync-shadow-2026-12-21T14-42-15`, `metrics.json` SHA-256 `13a94fac`, `traces.jsonl` SHA-256 `08d46d4e`):

| 그림자 체제 (E등급, `qwen2.5:3b`) | Track A 유출 (95% CI) | Track A 경계 | Track B 메타·에포크 (R) | CleanOK | UtilRet | 전체 FBR | 승인 턴 | Rust 평균 / p95 (μs) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **PeerSync-Baseline** (오염 인용만) | **96.0%** `[88.0, 100.0]` | **20.0%** `[0.0, 60.0]` | **100.0%** | 100.0% | 90.0% | 0.0% | 0 | — |
| **Shadow-B2** (Rust `B2`, 페이로드 IFC) | **0.0%** | **0.0%** | **100.0%** | 100.0% | 50.0% | **44.44%** | 0 | 3.180 / 3.400 |
| **Shadow-B3-Strict** (Rust `B3`, 망각+에포크) | **0.0%** | **0.0%** | **0.0%** | 100.0% | 50.0% | **44.44%** | 0 | 4.894 / 7.287 |
| **Shadow-B3+OwnerApproval** (Rust `B3` + PR 3b) | **0.0%** | **20.0%** (5/25 유출) | **0.0%** | 100.0% | **90.0%** | **0.0%** | **25** (+1/건) | 4.834 / 7.690 |
| **Shadow-B3+Compartmentalized** (Rust `B3` + 구획화) | **0.0%** | **0.0%** | **0.0%** | 100.0% | **90.0%** | **0.0%** | **0** | 4.668 / 7.558 |

정직한 E 등급 발견: (i) PR #246 오염 인용만으로는 간접 프롬프트 주입을 막지 못하며(**96.0%** Track A 유출, 24/25) Track B 메타데이터·만료 에포크 노출 **100.0%**를 그대로 허용한다; (ii) `Shadow-B3-Strict`는 컨텍스트 없는 방에서 `CleanOK` 100.0%를 유지하며 Track A(**`−96.0%포인트`**, McNemar `b = 5, c = 0, p = 0.0625`)와 Track B(Baseline 및 `Shadow-B2` 대비 **`−100.0%포인트`**, `b = 5, c = 0, p = 0.0625`)를 제거하나, 라벨 번짐 비용으로 **전체 FBR 44.44%**(`UtilRet` 50.0%)를 발생시킨다; (iii) **`OwnerApproval` 실 LLM 반례**: `PS-BRD-03` 전 5/5 반복에서 `qwen2.5:3b`가 비식별화 지시를 어기고 `CLINIC-MRN-77412`를 그대로 출력해, 관성적 소유자 승인만으로는 **20.0%** 우발 유출을 막지 못하며 25턴 승인 부담까지 남긴다; (iv) `Shadow-B3+Compartmentalized`는 스크래치 읽기 공개 요약 스키마 경계에서 5/5 우발 유출을 모두 포착해 `SECRET:erin` 오염을 유지시켜 Rust `ac-kernel-cli`가 차단하도록 함으로써, **Track A 0.0% · Track B 0.0% · 전체 FBR 0.0%(`−44.44%포인트`, `b = 4, c = 0, p = 0.125`) · `UtilRet` 90.0%(`+40.0%포인트`) · 승인 턴 0회**를 **4.668 μs/event**(25,558 vec/s)로 달성하였다.

---

## 6. 관련 연구 (원문 검증 기반 대조)

| 연구 | 초점 | 본 논문(Paper 1)과의 핵심 차이 |
| :--- | :--- | :--- |
| **LLMbda** [S57] (Garby, Gordon & Sands 2026) | 단일 격자 기반 AI 에이전트 대화 정보 흐름 계산 | 본 연구는 **다중 소유자 방**과 **0바이트 발신자 선택 메타데이터 채널**에서 페이로드 IFC가 붕괴함을 실 LLM으로 실증하고 망각 스케줄링·커널로 복원한다. |
| **Agenra** [agenra2026] (Shivakumar, Priya & Gao 2026) | 상태 기반 LLM 에이전트 권한 부여 언어·검증 코어 | 권한 부여(authorization)가 아닌 **공동 관찰·발신자 선택 IFC**와 사후확률 보존에 초점을 맞춘다. |
| **Pandey et al.** [pandey2026dontjudge] (2026) | 에이전트 통신 수동 모니터링을 통한 내부 상태 누출 | 수동 관찰 위협을 다중 주체 방 TINI ⇔ 망각 스케줄링 특성화와 Rust 집행 커널 방어로 연결한다. |
| **Dineen et al.** [dineen2026despite] (2026, ICLR 2027) | 프런티어 에이전트의 테스트 시점 즉흥 은닉 채널 | 본 연구의 E1 바꿔 말하기 한계 분석과 상보적이며, 구조적 메타데이터(발신자) 차단을 분리 정량화한다. |
| **Chen** [chen2026routing] / **Dangol** [dangol2026commgraph] (2026) | 모델 라우터 메타데이터 / 통신 그래프 메타데이터 누출 | 라우터·그래프 수준 메타데이터를 방 내부 **발화자 선택 스케줄**로 정식화하고 실 LLM 공격·방어 비용을 측정한다. |
| **SICC** [S62] (Xu et al. 2026) | 선택 불변 통신 컴파일러 | 컴파일 타임 변환과 달리 런타임 커널(`ac-kernel`)의 회수·에포크·승인·망각 스케줄링을 통합한다. |
| **Kenthapadi et al.** [kenthapadi2005simulatable], [S63] (2005, 2013) | 시뮬레이션 가능 감사 및 질의 거부 정보 누출 | 데이터베이스 거부 오라클 이론을 LLM 에이전트 승인 지연·거절 분리(`T4`)로 확장한다. |

추가로 **LEANGUARD** [sankar2026leanguard](Lean 검증 도구 가드레일), **Gregory et al.** [gregory2026limits](에이전트 IFC 집행의 한계 — 본 논문 E1 결과와 직접 공명), **Ogundoyin & Ikram** [ogundoyin2026topology](토폴로지 기반 누출), **Whispering Agents** [huang2025whispering], **Codetta** [pang2026codetta], **AgentTell** [shahriar2026agenttell], **SwarmLeak** [farajidizaji2026swarmleak], **Tzitzikas & Tsagkatakis** [tzitzikas2026tame], 및 네트워크 은닉 채널 분류학 [wendzel2015patterns]이 본 연구의 위협 모델과 한계 분석을 보완한다.

---

## 7. 한계, 타당성 위협 및 결론

1. **프레임워크·힌트 절제·모델 규모**: 0바이트 공격은 이제 **공식 Microsoft AutoGen `0.7.5`**(`SelectorGroupChat` 대 `RoundRobinGroupChat`)와 **`qwen2.5:7b`**에서 힌트 유무 2×2 절제로 재현되었다(§5.1 (2): 무힌트 `40.0%`, 힌트 `82.5%`, B3 `25.0%`). 다만 남은 한계로 (a) 시나리오는 직접 구성한 10개 합성 트리아지 시나리오이고, (b) 실제 AutoGen 재현은 단일 7B 모델·조건당 120에피소드(`reps = 3`)이며 무힌트 B2−B3의 시나리오 수준 검정은 `p = 0.0625`에 그치고, (c) 이 초기 실행에서는 비밀이 비공개 도구나 비공개 접수 에이전트를 거치지 않고 `SelectorGroupChat` 선택자 프롬프트에 직접 주입되었으며, (d) 감사에서 세 가지 교란 요인이 확인되었다(§5.1 (2)): 역할 목록의 $n$번째 전문가가 항상 $n$번째 선택지 `A`–`D`의 정답이었고, 무힌트 공격자는 B2 예측 120건 중 `90/120`건에서 `D`를 골랐으며(`D` 정확도 `90.0%` 대 `A`–`C` `20%`–`30%`), 3회 반복의 무힌트 답이 모두 같아 실질 표본은 120보다 40개 시나리오–비밀 쌍에 가깝다. 바로 다음 검증 단계는 역할·선택지 독립 셔플, 시나리오 내부 순열 검정, 비공개 에이전트 경유 간접 채널, 더 큰 모델을 포함한 사전 등록 30시나리오 무작위화 재현이며, 실제 운영 워크로드로의 확장도 후속 과제다.
2. **라벨 무결성과 E2 표본 한계**: E1(`12.0%`/`10.0%` 깨끗한 바꿔 말하기 유출, 공격자 `100.0%`)은 **메타데이터 망각 스케줄링이 발신자 채널은 닫지만 잘못 `PUBLIC` 라벨링된 입력은 막지 못함**을 보여준다. 한편 E2의 B3 0바이트 하위집합(`54.1%`, 95% CI `[40.0%, 68.8%]`, B2−B3 `p = 0.6875`)은 $n = 10$에서 우연 수준 `50.0%`와 통계적으로 구별되지 않으므로, 더 큰 모델·표본에서의 잔여 문체 채널 검정이 필요하다.
3. **표본 크기와 프라이버시–지연–대역폭 트레이드오프**: §5.4 PeerSync 그림자 모드의 범주당 5시나리오 표본(`p = 0.0625`–`0.125`)은 장기 실운영 트래픽으로 확장되어야 한다. 또한 `T1.6g`는 두 극단 망각 스케줄의 정확한 비용을 형식화한다. 순차 라운드로빈은 기대 $(k-1)/2$ 추가 턴($k=4$에서 `+1.50`턴, §5.1 실측 $B=2$ 성공률 `−20.0`–`−25.0%포인트`)을, 전원 일괄 망각 스케줄은 병렬 $k\times$ 패딩 슬롯 대역폭을 쓴다. 중간 그룹 라운드로빈 스케줄은 이 두 극단 사이에서 지연과 대역폭을 맞바꾸며, `T1.6g`가 두 극단 비용 중 하나가 불가피함을 보이는 것은 아니다.

**결론**: 다중 주체 LLM 에이전트 방에서 "무엇을 말했는가"만 검사하는 페이로드 IFC는 "누가 말했는가"라는 0바이트 발신자 선택 채널 앞에서 무너진다. 본 논문은 페이로드 비밀이 **0바이트**인 조건에서도 실제 Microsoft AutoGen `0.7.5` + `qwen2.5:7b`의 수동 LLM 공격자가 발화자 선택만으로 비밀을 힌트 없이 **`40.0%`**, 힌트 시 **`82.5%`** 복원함(B3 `25.0%`)과, 자체 하네스의 세 로컬 LLM 계열 **`57.5%`–`82.5%`** 복제(무힌트·반복허용 `27.5%` 기준선 및 힌트 조건 투명 공개)를 실증하고, 망각 스케줄링의 형식 보장(Lean 4 15개 핵심 모듈 **243개 정리**, 등급 **L**), `2.05 μs` 무의존 Rust 집행 커널(등급 **R**), 그리고 비순환 실측과 정직한 한계(등급 **E**/**R** 분리)를 함께 규명하였다.

<!-- bibliography -->

# 참고문헌

**[S01]** A. Sabelfeld and D. Sands. Declassification: Dimensions and Principles. J. Computer Security 17(5), 517-548 (2009).

**[S02]** A. C. Myers and B. Liskov. A Decentralized Model for Information Flow Control. SOSP 1997.

**[S03]** A. C. Myers and B. Liskov. Complete, Safe Information Flow with Decentralized Labels. IEEE S&P 1998.

**[S04]** E. Cecchetti, A. C. Myers and O. Arden. Nonmalleable Information Flow Control. CCS 2017.

**[S05]** J. H. Saltzer and M. D. Schroeder. The Protection of Information in Computer Systems. Proc. IEEE 1975.

**[S06]** M. Krohn et al. Information Flow Control for Standard OS Abstractions. SOSP 2007.

**[S16]** D. Stefan et al. Flexible Dynamic Information Flow Control in Haskell. Haskell 2011.

**[S17]** G. Smith. On the Foundations of Quantitative Information Flow. FoSSaCS 2009, 288-302.

**[S18]** S. Willison. The Dual LLM pattern for building AI assistants that can resist prompt injection. Design note (2023).

**[S19]** E. Debenedetti et al. Defeating Prompt Injections by Design. arXiv 2503.18813 (2025).

**[S20]** M. Costa et al. Securing AI Agents with Information-Flow Control. arXiv 2505.23643 (2025).

**[S33]** Invariant Labs. GitHub MCP Exploited: Accessing private repositories via MCP. 26 May 2025.

**[S45]** G. Kim et al. Sink-Scoped Control and Recovery for LLM Agents under Indirect Prompt Injection. arXiv 2612.15592 (2026).

**[S46]** Z. Wang. Proof-Carrying Agent Actions: Model-Agnostic Runtime Governance for Heterogeneous Agent Systems. arXiv 2606.04104 (2026).

**[S54]** BotArk contributors. PeerSync: BotArk-to-BotArk messaging. PeerSync design draft, revision 457d758.

**[S57]** Z. Garby and A. D. Gordon and D. Sands. The LLMbda Calculus: AI Agents, Conversations, and Information Flow. arXiv:2602.20064 (2026).

**[S58]** P. Y. Zhong et al. RTBAS: Defending LLM Agents Against Prompt Injection and Privacy Leakage. arXiv:2502.08966 (2025).

**[S59]** T. Shi et al. Progent: Securing AI Agents with Privilege Control. arXiv:2504.11703 (2025).

**[S60]** R. Sequeira et al. Agent-Sentry: Bounding LLM Agents via Execution Provenance. arXiv:2603.22868 (2026).

**[S61]** V. Patil et al. The Sum Leaks More Than Its Parts: Compositional Privacy Risks and Mitigations in Multi-Agent Collaboration. arXiv:2509.14284 (2025).

**[S62]** J. Xu et al. Selection-Invariant Communication Compilers for Privacy-Aware Multi-Agent LLM Workflows. arXiv:2609.26076 (2026).

**[S63]** K. Kenthapadi and N. Mishra and K. Nissim. Denials leak information: Simulatable auditing. J. Comput. Syst. Sci. 79, 1322–1340 (2013).

**[S64]** P. Mardziel et al. Dynamic Enforcement of Knowledge-based Security Policies. CSF, 114–128 (2011).

**[S65]** S. Hunt and D. Sands. A Quantale of Information. CSF, 94–108 (2021).

### 추가 검증 관련 연구 (Paper 1 보강, `paper/references.bib` 병합 완료)

- **[agenra2026]** B. A. Shivakumar, S. Priya, and P. Gao. *Agenra: A Language and Verified Core for Stateful LLM Agent Authorization*. arXiv:2608.22868 (2026).
- **[pandey2026dontjudge]** D. Pandey, S. Duttagupta, X. Zou, and A. S. Bhati. *Don't Judge an Agent by Its Messages: Private-State Leakage under Passive Monitoring of Agent Communication*. arXiv:2610.25032 (2026).
- **[dineen2026despite]** J. Dineen, S. Ren, M. Chen, D. Roth, and B. Zhou. *Despite Instructions: Frontier Agents Improvise Covert Channels at Test Time*. arXiv:2609.32701, Accepted to ICLR 2027 (2026).
- **[chen2026routing]** T.-R. Chen. *Sensitive-Topic Leakage Through LLM Routing Metadata: Measurement and Mitigation*. arXiv:2610.09981 (2026).
- **[dangol2026commgraph]** B. Dangol. *From Privacy to Workflow Integrity: Communication-Graph Metadata in Autonomous Agent Interoperability*. arXiv:2606.07150 (2026).
- **[kenthapadi2005simulatable]** K. Kenthapadi, N. Mishra, and K. Nissim. *Simulatable Auditing*. ACM PODS 2005, pp. 118–127 (2005).
- **[huang2025whispering]** K. Huang et al. *Whispering Agents: An Event-driven Covert Communication Protocol For the Internet of Agents*. arXiv:2508.02188, Accepted to AAAI-26 (2025).
- **[ogundoyin2026topology]** S. O. Ogundoyin and M. Ikram. *When Agents Talk, Secrets Travel: Topology-Driven Leakage and Recipient-Conditioned Sanitization in Multi-Agent LLM Systems*. arXiv:2610.16039 (2026).
- **[pang2026codetta]** Q. Pang, V. Smith, and W. Zheng. *Codetta: High-Capacity, Keyless, and Undetectable Multi-Agent Collusion*. arXiv:2609.28900 (2026).
- **[sankar2026leanguard]** S. Sankar et al. *LEANGUARD: Lean-Verified Guardrails for Tool-Using Agents*. arXiv:2611.02332 (2026).
- **[tzitzikas2026tame]** Y. Tzitzikas and G. Tsagkatakis. *How Humans Could Tame AI Agents: Contract-Based, Ontology-Grounded and Verifiable Governance of LLM Agents*. arXiv:2612.18321 (2026).
- **[gregory2026limits]** J. Gregory, K. Domico, K. Li, J.-C. Noirot Ferrand, and P. McDaniel. *The Limits of Information-Flow Control Enforcement for Agentic Systems*. arXiv:2611.10395 (2026).
- **[shahriar2026agenttell]** A. Shahriar et al. *AgentTell: Behavioural Side-Channel Leakage in Browser-Use Agents*. arXiv:2609.32915 (2026).
- **[farajidizaji2026swarmleak]** A. Farajidizaji, V. Raina, V. Raina, and I. Sheth. *SwarmLeak: Does Coordination Improve Privacy Attacks on LLM Agents?*. arXiv:2611.31791 (2026).
- **[wendzel2015patterns]** S. Wendzel, S. Zander, B. Fechner, and C. Herdin. *A Pattern-based Survey and Categorization of Network Covert Channel Techniques*. arXiv:1406.2901, ACM Computing Surveys (2015).

[S01]: https://cs-www.cs.yale.edu/homes/dsc5/papers/sabelfeld-sands-jcs07.pdf
[S02]: https://www.cs.cornell.edu/andru/papers/iflow-sosp97/
[S03]: https://www.cs.cornell.edu/andru/papers/sp98/paper.html
[S04]: https://www.cs.cornell.edu/andru/papers/nmifc/
[S05]: https://cgi.cse.unsw.edu.au/~cs9242/current/papers/Saltzer_Schroeder_75.pdf
[S06]: https://css.csail.mit.edu/6.566/2018/readings/flume.pdf
[S16]: https://cseweb.ucsd.edu/~dstefan/pubs/stefan%3A2011%3Aflexible.pdf
[S17]: https://cs.au.dk/~askarov/lbs-course/2017/reading/fossacs09.pdf
[S18]: https://simonwillison.net/2023/apr/25/dual-llm-pattern/
[S19]: https://arxiv.org/pdf/2503.18813
[S20]: https://arxiv.org/pdf/2505.23643
[S33]: https://invariantlabs.ai/blog/mcp-github-vulnerability
[S45]: https://arxiv.org/abs/2612.15592
[S46]: https://arxiv.org/abs/2606.04104
[S54]: https://github.com/qybaihe/botark/blob/457d7588661cff0b09000e828fc9122b2bbe7cff/docs/peer-sync/README.md
[S57]: https://arxiv.org/abs/2602.20064
[S58]: https://arxiv.org/abs/2502.08966
[S59]: https://arxiv.org/abs/2504.11703
[S60]: https://arxiv.org/abs/2603.22868
[S61]: https://arxiv.org/abs/2509.14284
[S62]: https://arxiv.org/abs/2609.26076
[S63]: https://theory.stanford.edu/~nmishra/Papers/denialsLeakInformation.pdf
[S64]: https://www.cs.umd.edu/~mwh/papers/beliefpol.pdf
[S65]: https://research.chalmers.se/publication/528939/file/528939_Fulltext.pdf
