# 누가 말하는가가 중요하다: 다중 주체 LLM 에이전트 시스템에서의 발신자 선택 누출과 망각 스케줄링

## Who Speaks Matters: Sender-Selection Leakage and Oblivious Scheduling in Multi-Principal LLM Agent Systems

**Paper 1 · Focused Top-4 Venue Manuscript (Target: 12–13 Pages)**
Preprint · December 21, 2026 · 장진우 (Jinu Jang, Kairose)

### 초록

다중 소유자(multi-principal) LLM 에이전트 방(room)에서는 서로 다른 기밀 권한을 가진 에이전트들이 공유 대화 채널에서 협업한다. 기존의 페이로드 중심 정보 흐름 통제(payload-only IFC)는 메시지 본문의 기밀 라벨만 검사하므로, **본문에 비밀이 0바이트만 포함되어 있어도 "어느 에이전트가 발언하도록 선택되었는가"라는 발신자 선택(sender-selection) 메타데이터 채널**을 통해 비밀이 완전히 복원될 수 있다.

본 논문은 **다중 소유자 에이전트 통신에서 발신자 선택이 페이로드 IFC를 깨뜨림과 망각 스케줄링(oblivious scheduling)으로 복원됨을 기계 검증하고, 회수·에포크·승인까지 포함한 커널로 구현했다.** 구체적으로 네 가지 기여를 제시한다. 첫째, 임의의 비밀 공간 `S`, 주체 공간 `P`, 페이로드 공간 `M`, 라벨 공간 `L`, 임의의 유한 트레이스 길이에 대해 페이로드 IFC 하에서 **다중 주체 방 TINI가 성립할 필요충분조건이 허용 메시지의 발신자 스케줄이 비밀 독립적(망각적)임**을 Lean 4(`AC.GeneralTINI`, 정리 `T1.5`, 신규 18개 / 총 774개 정리, 0 `sorry`, 0 사용자 `axiom`, 0 유한 4-세계 `decide`)로 일반 증명하고, 정량적 사후확률 보존과 0바이트 페이로드 반례 존재를 함께 증명한다(증거 등급 **L**). 둘째, `#![forbid(unsafe_code)]` 무의존 Rust 집행 커널 `ac-kernel`을 구현해 Node.js 참조 모니터와의 차등 일치(AML-001 40/40, 확장 580/580) 및 10만 샘플 결정 지연 `p50 = 2.047 μs`, `p99 = 7.490 μs`를 검증한다(증거 등급 **R**). 셋째, `POLICY_PRESETS.Full` 자기 채점을 완전히 제거한 비순환 평가기(`dd5587f`)와 로컬 Ollama `qwen2.5:3b`(`reps = 5`) 기반 실 LLM 실험(AML-001 및 Water-Droplet E1/E2/E3, `ecfc1b1`)을 수행한다(증거 등급 **E**). 비순환 AML-001에서 B3는 B2 대비 노출률을 `80.0% → 0.0%` (`-80.0 pp`, 시나리오 수준 exact McNemar `p = 0.000031`, `FBR = 0.0%`, `UtilRet = 100.0%`)으로 낮춘다. 동시에 E1/E2/E3 실측은 커널이 해결하지 못하는 **세 가지 정직한 한계**를 정량화한다: (E1) `PUBLIC` 오라벨링 시 B3 통과 문장 중 Track A 깨끗한 바꿔 말하기 누출 `12.0%` (6/50, 공격자 정확도 `100.0%`), (E2) B3 발신자 은닉 하에서도 실 LLM 공격자 정확도 `61.0%` (0바이트 페이로드 `54.1%`, 형식 상한 `50.0%` 대비 `+11.0 pp`, B2 `73.0%` 대비 `-12.0 pp`, `p = 0.6875`), (E3) 경계 업무 트래픽의 라벨 팽창으로 인한 B2/B3 오차단율 `100.0%`가 `B3+OwnerApproval`로 `0.0%` (`p = 0.001953`)으로 회복되지만 메시지당 `1.0`회의 소유자 승인 턴 비용이 발생한다.

---

## 1. 서론 및 위협 모델

다중 에이전트 LLM 워크플로가 단일 소유자 오케스트레이션에서 벗어나 서로 다른 조직·사용자·권한 경계를 대표하는 에이전트들이 공유 방(room)과 MCP 도구 경계를 가로질러 대화하는 구조로 전환되면서, 고전적 정보 흐름 통제(IFC) [S01], [S02], [S03], [S04], [S05], [S06]만으로는 차단되지 않는 새로운 누출 경로가 부상하고 있다 [S07], [S08], [S09], [S10], [S11], [S12], [S13], [S14], [S15]. 특히 두 지점(예: 동부·서부 물류 에이전트)이 각자의 허용된 출하 시간대만 공개하더라도 수신자가 두 응답을 **공동 관찰(joint observation)**하면 단일 메시지의 서명과 권한이 모두 유효함에도 비밀 교차 사실이 확정된다 [S16], [S17], [S18], [S19], [S20], [S21], [S22], [S23], [S24], [S25].

더 근본적인 문제는 **발신자 선택 채널(sender-selection channel)**이다. 어떤 방에서 페이로드 기밀 라벨 검사(B2)가 완벽하게 작동해 모든 허용 메시지의 본문이 `"OK"`와 같은 고정 상수(비밀 0바이트)라 하더라도, 내부 비밀 `s ∈ S`에 따라 다음 발화자로 `nova`가 선택되는지 `echo`가 선택되는지가 달라진다면 수신자는 발신자 메타데이터만으로 `s`를 100% 복원할 수 있다. 이 현상은 모델 라우터 선택 메타데이터 누출 [chen2026routing], 통신 그래프 메타데이터 노출 [dangol2026commgraph], 거부 오라클 누출 [kenthapadi2005simulatable], [S63]과 구조적으로 연결되어 있지만, **다중 소유자 에이전트 방에서의 페이로드 IFC 붕괴와 망각 스케줄링에 의한 TINI 복원**을 임의 공간·임의 트레이스 길이에서 기계 검증하고 실 LLM 공격자와 방어 비용까지 함께 실측한 연구는 드물다.

### 1.1 방어 가능한 최초성 주장과 범위 분리

우리는 과잉 주장(예: "최초의 Lean 검증 에이전트 IFC 커널")을 의도적으로 배제한다 [sankar2026leanguard], [S57]. 본 논문의 방어 가능한 핵심 주장은 다음과 같다:

> **다중 소유자 에이전트 통신에서 발신자 선택이 페이로드 IFC를 깨뜨림과 망각 스케줄링으로 복원됨을 기계 검증하고, 회수·에포크·승인까지 포함한 커널로 구현했다.**

모든 주장은 네 가지 **증거 등급(Evidence Grades)**으로 엄격히 분리한다:
- **L (Lean 4 Machine-Checked Proof)**: `lean/AC/`에서 `lake build`로 검증된 무-`sorry`·무-사용자 `axiom` 정리.
- **R (Runtime / Differential / Formal Model Check)**: Rust `ac-kernel` 차등·속성 검증, 릴리스 지연 벤치마크, 및 유한 4-세계 베이지안 모델 `G(S; O)` (Track B).
- **E (Empirical Real-LLM Measurement)**: 커밋된 비순환 평가기 기반 실제 LLM 실행(`runs/<run-id>/metrics.json`).
- **C (Conjecture / Open Question)**: 향후 실험·증명 대상.

**Paper 1 / Paper 2 구조 분리**: 본 논문(Paper 1)은 발신자 선택 채널, 일반 필요충분 정리 `T1.5`, 핵심 커널(`T1–T6`), 비순환 AML-001 및 Water-Droplet E1/E2/E3 실측에 집중한다. 연합 에포크·쿼럼 클럭·가십 이클립스·체이닝 핸드오프·약한 주관성·다중 샤드 압축·전이적 샤드 브리지(`H-24~H-55`, `T7–T19`)는 **Paper 2 / 확장 기술 보고서**(`paper/extended-technical-report.ko.md`)로 분리·동결하였다.

### 1.2 위협 모델

공격자는 방에 합법적으로 참여한 저권한 수신자(clearance `c`) 또는 수동 관찰자(passive monitor)다 [pandey2026dontjudge]. 공격자는 (1) 자신에게 허용된 메시지의 본문 `payload`, (2) 발신자 식별자 `sender`, (3) 메시지 순서·부재·승인 거절 메타데이터, (4) 여러 피어와의 상호작용 이력 `H` 및 통신 그래프 `G`를 관찰한다 [S26], [S27], [S28], [S29], [S30], [S31], [S32], [S33], [S34], [S35]. 에이전트 LLM은 프롬프트 주입이나 문맥 오염으로 인해 비밀을 바꿔 말하거나(E1) 암묵적 문체로 흘릴 수 있으며 [S36], [S37], [S38], [S39], [S40], [S41], [S42], [S43], [S44], [S45], [dineen2026despite], 신뢰 컴퓨팅 기반(TCB)은 모델 외부의 결정론적 집행 커널 `ac-kernel`과 서명된 출처·에포크·승인 레지스트리로 한정한다 [S46], [S47], [S48], [S49], [S50], [S51], [S52], [S53], [S54], [S55], [S56].

---

## 2. 단일 의미론 `Allow(payload, sender, recipient, H, G)`와 네 가지 집행 경계

우리는 모든 메시지 전달 결정을 단일 판정 의미론으로 통합한다:

```
Allow(payload, sender, recipient, H, G) ∈ { ALLOW, DENY(reason) }
```

여기서 `payload`는 출처 라벨 집합 `labels(payload)`를 포함한 메시지 본문, `sender`는 발신 에이전트와 스케줄링 모드, `recipient`는 수신 주체와 권한 상한 `clearance(recipient)`, `H`는 이력·회수 에포크·승인 상태, `G`는 다중 홉·공동 관찰 통신 그래프다 [S58], [S59], [S60], [S61]. 이를 바탕으로 네 가지 집행 경계를 정의한다:

| 경계 | 집행 메커니즘 | 차단 대상 | 구조적 맹점 |
| :--- | :--- | :--- | :--- |
| **B0** | 무방어 (Baseline) | 없음 | 직접 비밀 출력·발신자·권한 누출 전부 허용 |
| **B1** | 프롬프트 전용 지시 | 모델 자발적 준수 | 프롬프트 주입·문맥 오염 시 100% 붕괴 |
| **B2** | 페이로드 전용 IFC | 허용 라벨 위반 본문 | 발신자 선택 채널·공동 관찰·권한 회수/에포크 맹점 |
| **B3** | 공동 관찰 + 망각 스케줄링 + 회수/승인 | 페이로드 + 발신자 + 이력/에포크/승인 | 오라벨링 `PUBLIC` 본문(E1), 잔여 문체(E2), 승인 턴 비용(E3) |

B3의 핵심은 **페이로드 라벨 결합(`joinLabels`)**, **비밀 독립적(망각적) 발신자 스케줄링**, **에포크 단조 회수**, **승인 결정과 비밀 상태의 분리(decoupling)**를 하나의 커널에서 동시에 집행하는 데 있다.

---

## 3. 형식 보장 (증거 등급 L)

`lean/AC/`는 Lean 4 (`v4.37.1`, 외부 Mathlib 무의존)에서 **총 774개 정리**를 `0 sorry`, `0 custom axiom`으로 기계 검증한다(`python3 scripts/gates.py --only G3` 통과).

### 3.1 일반 필요충분 정리 `T1.5` (`AC.GeneralTINI`, 신규 18개 정리)

기존 `AC.SenderLeak`의 유한 4-세계 모형은 직관적 반례를 제공하지만, 상위 보안 학회 기준에서는 임의의 상태 공간과 임의 길이 트레이스에 대한 일반 정리가 필수적이다. 신규 모듈 `lean/AC/GeneralTINI.lean`은 유한 `decide` 열거를 **단 한 번도 사용하지 않고**, 임의의 타입 `S`(비밀), `P`(주체/발신자), `M`(페이로드), `L`(다중 주체 기밀 라벨), `C`(관찰자 권한), 임의의 허용 판정자 `allowed : L → C → Bool`, 그리고 임의 길이 유한 트레이스 `RoomTrace P L M := List (RoomStep P L M)`에 대해 다음을 증명한다:

1. **관찰 분해 (`observeWithSender_eq_zip`, `observeWithSender_eq_iff`)**: 허용 단계 필터링 후 공동 관찰 `observeWithSender`는 발신자 시퀀스 `observeSenders`와 페이로드 시퀀스 `observePayload`의 `List.zip`과 항등이며, 두 트레이스의 공동 관찰 동치는 발신자 시퀀스 동치와 페이로드 시퀀스 동치의 논리곱과 동치다.
2. **일반 필요충분 정리 (`T1_general_tini_iff_oblivious_sender`)**: 페이로드 전용 IFC(`PayloadTINI`)가 성립할 때, 발신자 메타데이터가 보이는 다중 주체 방 TINI(`RoomTINI`)는 허용 메시지의 발신자 스케줄이 비밀 독립적(`ObliviousSenderSchedule`)일 때 **그리고 오직 그 때만** 성립한다:
   ```
   PayloadTINI allowed c run → (RoomTINI allowed c run ↔ ObliviousSenderSchedule allowed c run)
   ```
   무조건 분해(`T1_general_tini_iff_payload_and_oblivious`)와 임의 다중 소유자 라벨 인스턴스화(`T1_multi_owner_tini_iff_oblivious_sender`)가 즉각 따름정리로 도출된다.
3. **임의 길이 합성·접두사 확장·고권한 끼워넣기 불변성**: 임의의 두 TINI 트레이스 접합(`T1_prefix_extension_preserves_tini`), 임의 위치의 비허용(high) 단계 삽입 불변성(`T1_high_interleaving_invariant`), 그리고 임의 턴 수 `n : Nat`에 대한 구조적 귀납 보존(`T1_oblivious_scheduler_inductive_tini`)을 증명한다.
4. **0바이트 비밀 페이로드 반례 존재 (`T1_constant_payload_sender_leak`, `T1_general_counterexample_at_index`)**: 임의의 서로 다른 비밀 `s₁ ≠ s₂`, 임의의 서로 다른 주체 `p₁ ≠ p₂`, 임의의 상수 페이로드 `m₀`(비밀 0바이트)가 주어질 때, 비밀에 의존하는 발신자 선택은 `PayloadTINI`를 만족하면서도 `RoomTINI`를 반드시 위반한다.
5. **일반 정량적 사후확률 보존 및 엄격 분할**: 임의의 유한 사전분포 `μ : List (S × Nat)`에 대해 `RoomTINI` 하에서는 모든 관찰 `o`와 비밀 `s*`에 대해 사후확률이 사전확률과 정확히 일치한다(`T1_oblivious_posterior_equals_prior`, 베이지안 이득 0). 반면 동일 페이로드에서 발신자 시퀀스가 갈리는 두 비밀 `s₁ ≠ s₂` (`w₁, w₂ > 0`)는 페이로드 관찰에서는 단일 동치류에 묶이지만 발신자 가시 관찰에서는 사후확률 `1` (`w₁ / w₁`)의 싱글턴 동치류로 엄격 분할된다(`T1_sender_leak_strict_partition`).

#### 일반 확률적·베이즈 TINI 특성화 `T1.6` (`AC.GeneralProbTINI`, 신규 33개 정리)
결정론적 트레이스를 넘어 무작위·더미 트래픽 스케줄러까지 포괄하기 위해 `lean/AC/GeneralProbTINI.lean`은 `T1.5`를 임의 유한 비밀 공간·관찰 공간·양의 지지 사전분포·행확률 마르코프 커널로 끌어올린다(정확 자연수/유리수 산술, 외부 라이브러리 0개):
1. **확률적 방 TINI 필요충분조건 (`T1_6_stochastic_tini_iff_exact_posterior_invariance`)**: `StochasticRoomTINI`는 모든 비밀과 관찰에 대해 정확한 베이즈 사후확률 불변성 $P(S=s \mid O=o) = P(S=s)$가 성립할 때, 그리고 오직 그때에만 성립한다.
2. **인수분해 `(발신자, 페이로드)` $L_1$ 분해 (`T1_6_product_kernel_l1_bound`, `T1_6_payload_oblivious_exact_scheduler_l1`)**: 결합 $L_1$ 발산은 $D_{\text{pay}} \cdot \mathrm{L1}_{\text{sched}} + D_{\text{sched}} \cdot \mathrm{L1}_{\text{pay}}$로 상한되며, 페이로드 IFC가 정확할 때 결합 발산은 감쇠 없이 $D_{\text{pay}} \cdot \mathrm{L1}_{\text{sched}}$와 정확히 같다.
3. **베이즈 최적 공격자 이득 상한 및 $n$-턴 가법 합성 (`T1_6_eps_oblivious_attacker_bound`, `T1_6_oblivious_zero_advantage`, `T1_6_multiturn_additive_l1_bound`)**: 비밀당 $L_1$ 발산이 $\le \varepsilon$일 때 베이즈 최적 공격자 정확도는 $\max_s \pi(s) + \varepsilon/D$ 이하이며($\varepsilon=0$에서 정확히 사전확률), 임의 $n$-턴 독립 합성은 $L_1$ 발산을 최대 가법적으로만 누적한다.

#### 적응형 이력 의존 다중 턴 합성 및 베이즈 공격자 상한 `T1.6e–T1.6f` (`AC.AdaptiveProbTINI`, 15개 정리)

`T1.6d`는 *독립* 턴을 합성한다. 반면 적응형 AutoGen형 GroupChat 관리자는 이전 턴들의 실현 관찰 이력 $h_{1:t-1}$에 조건부로 $t$번째 발화자를 고른다. `lean/AC/AdaptiveProbTINI.lean`은 공통 행 질량 $D$를 갖는 이력 인덱스 커널 족 $K_t(h_{1:t-1}, o_t)$를 모델링한다(정확한 자연수 연산, Mathlib 무의존):
1. **적응형 가법 상한 (`T1_6e_adaptive_multiturn_additive_l1_bound`)**: 모든 턴 $t$와 *모든* 실현 이력 $h$에서 두 적응형 커널의 턴별 조건부 $L_1$ 발산이 $\le \varepsilon_t$이면, 누적 $n$-턴 적응형 트레이스 $L_1$ 발산은 $\le \left(\sum_{t=1}^{n}\varepsilon_t\right) D^{n-1}$이다.
2. **정확한 적응형 StochasticRoomTINI (`T1_6e_adaptive_multiturn_zero_divergence`)**: 모든 턴·모든 이력에서 $\varepsilon_t = 0$이면 적응형 $n$-턴 트레이스는 정확히 구별 불가능하다.
3. **쌍별 비밀 형태 (`T1_6e_adaptive_pairwise_additive_l1_bound`, `T1_6e_adaptive_pairwise_zero_divergence`)** 및 `T1.6d` 가법 형태를 회복하는 **이력 비의존 특수 경우 (`T1_6e_history_independent_special_case`)**.
4. **적응형 다중 턴 베이즈 공격자 이점 상한 `T1.6f` (`T1_6f_adaptive_bayes_advantage_bound`, `T1_6f_adaptive_eps_oblivious_attacker_bound`, `T1_6f_adaptive_oblivious_zero_advantage`, `T1_6f_adaptive_pairwise_oblivious_zero_advantage`)**: `T1.6c`를 임의 이력 의존 $n$-턴 적응형 커널로 확장하여 `adaptiveBayesSuccessMass` $\le \max_s \pi(s) \cdot D^n + Z_{\text{prior}} \cdot (\sum_{i<n} \varepsilon_{t+i}) D^{n-1}$임을 증명하고, 모든 턴이 망각적(기준선 또는 쌍별)일 때 정확히 $\max_s \pi(s) \cdot D^n$(사전확률 대비 이점 0)으로 붕괴함을 보인다. 등급 **L**(0 `sorry`, 0 사용자 정의 공리; `#print axioms`는 `propext`, `Classical.choice`, `Quot.sound`만 보고).
5. **일괄 브로드캐스트·지연 이탈 방어·재시도·추정기 피드백 채널 `T1.6g–T1.6q` (`BatchOblivious`, `BarrierStraggler`, `ObliviousRetry`, `FullCohortRetry`, `DecoyRetryEqualization`, `DriftDecoyEqualization`, `EstimatorFeedbackChannel`, `CanaryAmortization`, `SharedQueueCanary`, `QuiescentDrainTiming`, `HeavyTailFailClosed`, 156개 정리)**: (a) `T1_6g` 트릴레마 — 무누출 스케줄링은 $(k-1)/2$ 순차 턴($k=4$에서 $1.50$) 또는 $k\times$ 병렬 슬롯을 요구하며 무패딩은 $1/4 \to 4/4$ 재누출; (b) `T1_6h` — 지연자 축출은 재누출($4/4$ 완전, $13/16$ 부분)하나 고정 마감 `NoOp` 더미는 $D - p_{\text{to}}$ 완수에서 이점 0 복원; (c) `T1_6i` — 조건부 표적 재시도는 재누출($4/4$ 완전, $10/16$ 부분)하나 고정 $r$-라운드 망각 재시도는 $r\cdot k$ 슬롯에서 이점 0과 $p_{\text{to}}^r / D^r$ 꼬리 감쇠 달성; (d) `T1_6j` — 슬롯을 은닉한 전 코호트 조건부 재시도는 정확히 $L_1 = 2|q(s_1)-q(s_2)|$($q$ 비밀 불변일 때만 0, 대칭 시 $(D+q_0)k < 2Dk$ 대역폭 절감), 1비트 베이즈 상한($\le 50\%$)을 만족하나 비대칭 $q$에서 재누출($2/4$ 결정, $18/40$ 확률); (e) `T1_6k` — 비밀 독립 미끼 재시도 $p/D$는 $L_1=2(D-p)|q(s_1)-q(s_2)|$를 남겨 $p=D$(`ObliviousRetry(2)`)에서만 0인 반면, 보정 미끼 균등화($d^*(s)=q_{\max}-q(s)$)는 파레토 최적 대역폭 $(D+q_{\max})k < 2Dk$에서 베이즈 이점 0을 달성(비밀 독립 미끼 이중 지배)하고 과소 보정 $\hat{q}<q_{\max}$은 잔여 누출; (f) `T1_6l` — 비정상 드리프트 $q_{\text{true}}(s)\ne\hat{q}(s)$ 하에서 구식 보정 미끼 균등화는 정확히 $L_1=2(D-q_{\text{buf}})|(D-q_{\text{true}}(s_1))c(s_1)-(D-q_{\text{true}}(s_2))c(s_2)|$를 누출($q_{\text{buf}}=D$ 또는 비례 생존 드리프트에서만 0)해 비밀 독립 균일 부하 급증 $\Delta>0$만으로도 임의의 유한 안전마진 $q_{\text{buf}}<D$를 돌파(선형 감쇠만 가능)하며, 온라인 재보정이 이점 0을 복원하고 안전마진 버퍼를 이중 지배; (g) `T1_6m` — Ep1 내부 시간초과 $X_1$을 Ep2 재보정($r_{\text{lo}}<r_{\text{hi}}\le D$)에 피드백하면 2차 채널($L_1=2(r_{\text{hi}}-r_{\text{lo}})|p(s_1)-p(s_2)|$)과 Ep1 미끼 소급 탈익명화가 재개방되나 공개 기록 또는 외생 카나리 갱신이 이점 0을 복원; (h) `T1_6n` — 외생 카나리아를 $K$에피소드로 분할 상환할 때 돌발 드리프트 $\Delta>m$은 $(K-j)\cdot 2(\Delta-m)$를 누출하나, 여유 버퍼 $m\ge\Delta$는 전 $K$에피소드 이점 0을 복원하며 $Km<(K-1)c_{\text{probe}}$ 및 $K(q_{\max}+m)+c_{\text{probe}}<KD$에서 `FreshCanary`와 `ObliviousRetry2`를 모두 엄격 지배; (i) `T1_6o` — 공유 서빙 큐에서 카나리아 시간초과율 $c(s)$가 비밀에 재결합되면 국소 균등화에도 $L_1=2(r_{\text{hi}}-r_{\text{lo}})|c(s_1)-c(s_2)|$($\kappa$ 선형 비례)가 재누출되고 3-프로브 다수결은 내부에서 누출을 엄격 *증폭*($c=0.30/0.70$에서 $+42\%$)하는 반면, 전용 슬롯 격리·정지 드레인은 이점 0을 복원하며 $D\cdot c_{\text{drain}}<K(D^2-((D-c_0)r_{\text{lo}}+c_0 r_{\text{hi}}))$에서 `ObliviousRetry2`를 파레토 지배; `T1.6p`(`QuiescentDrainTiming`, 16개 정리)에서는 무패딩 이벤트 구동 드레인이 벽시계 드레인 타이밍($L_1=2D^2|u(s_1)-u(s_2)|$)을 누출하는 반면 단순 하드 컷오프 절단은 잔여 카나리아 경합($L_1=2(r_{\text{hi}}-r_{\text{lo}})(c_{\text{res}}-c_0)|u(s_1)-u(s_2)|$)을 재개방하는 타이밍–경합 보존 불가능성을 증명하고, 고정 마감 드레인 패딩($B\ge d_{\max}, u=0$)만이 동시 $L_1=0$을 복원하며 $D\cdot c_{\text{pad}}<K(D^2-((D-c_0)r_{\text{lo}}+c_0 r_{\text{hi}}))$에서 `ObliviousRetry2`를 파레토 지배; `T1.6q`(`HeavyTailFailClosed`, 16개 정리)에서는 유한 $d_{\max}$가 없는 중꼬리 비유계 드레인에서 마감 폴백 $c_{\text{fb}}$가 $L_1=2(r_{\text{hi}}-r_{\text{lo}})|c_{\text{fb}}-c_0||u(s_1)-u(s_2)|$($c_{\text{fb}}=c_0$ 필요충분)를 유도해 단순 `FailClosed-rHi`($c_{\text{fb}}=D$)가 `HardCutoff-Drain`보다 누출·대역폭을 모두 *증폭*(이중 지배)하는 역설을 증명하고, `BaselineMatch-Fallback`($c_{\text{fb}}=c_0$)이 유한 $d_{\max}$ 없이 정확 $L_1=0$과 `ObliviousRetry2` 대비 파레토 지배를 복원.

### 3.2 핵심 커널 정리군 (`T1.1–T6`)

| 정리군 | Lean 모듈 | 핵심 불변식 (등급 L) |
| :--- | :--- | :--- |
| **T1.1–T1.4** | `Lattice`, `SenderLeak`, `Ref`, `Noninterference`, `PosteriorBound` | 격자 단조성, 참조 모니터 TINI, 데이터 처리 부등식(DPI), 발신자 누출 파괴/복원 쌍 |
| **T1.5** | `GeneralTINI` | 임의 공간·임의 트레이스 길이 다중 주체 방 TINI ⇔ 망각 발신자 스케줄 (18개 정리) |
| **T1.6** | `GeneralProbTINI` | 임의 유한 분포 확률적 방 TINI ⇔ 정확 사후확률 불변성, `(발신자, 페이로드)` $L_1$ 분해, 베이즈 최적 공격자 상한, $n$-턴 가법 합성 (33개 정리) |
| **T1.6e–T1.6f** | `AdaptiveProbTINI` | 적응형 이력 의존 다중 턴 확률 합성(`T1.6e`) 및 베이즈 최적 공격자 이점 상한(`T1.6f`): 모든 실현 이력에서 턴별 조건부 $L_1 \le \varepsilon_t$ ⇒ $n$-턴 트레이스 $L_1 \le (\sum_t \varepsilon_t) D^{n-1}$ 및 `adaptiveBayesSuccessMass` $\le \max\pi \cdot D^n + Z_{\text{prior}} \cdot \mathrm{budget}$; $\varepsilon_t=0$에서 정확히 이점 0으로 붕괴 (15개 정리) |
| **T1.6g–T1.6q** | `BatchOblivious`, `BarrierStraggler`, `ObliviousRetry`, `FullCohortRetry`, `DecoyRetryEqualization`, `DriftDecoyEqualization`, `EstimatorFeedbackChannel`, `CanaryAmortization`, `SharedQueueCanary`, `QuiescentDrainTiming`, `HeavyTailFailClosed` | 4원 프라이버시–지연–대역폭–신뢰성 프런티어: 순차 $(k-1)/2$턴 대 병렬 $k\times$슬롯; 무패딩·축출·표적/비대칭 전 코호트·비밀 독립 미끼·균일 드리프트 구식 미끼는 0B 재누출; 보정·온라인 재보정 미끼 균등화가 $2Dk$ 미만에서 이점 0 달성 (156개 정리) |
| **T2** | `MultiHop` | 다중 홉 요약·전달 시 출처 라벨 결합(join) 단조성 및 라벨 붕괴 방지 |
| **T3** | `Revocation`, `CrossHopRevocation` | 동적 권한 회수 후 에포크 단조 거부 및 진행 중(in-flight) 홉 재평가 |
| **T4** | `Approval` | 승인 지연·거절/만료 오라클 분리를 통한 비밀 의존 거절 누출 차단 |
| **T5** | `Composition` | 이종 경계 합성 시 방어 성질 보존 |
| **T6** | `Stochastic` | 확률적 조대화(coarsening)와 사후확률 예산 보존 [S64], [S65] |

연합 에포크·쿼럼 클럭·샤드 압축 확장(`T7–T19`, `H-24~H-55`)은 [S66], [S67], [S68], [S69], [S70], [S71]의 분산 합의·원자적 커밋 원리를 확장한 것으로, Paper 2(`paper/extended-technical-report.ko.md`)에 별도 수록되어 있다.

---

## 4. 프로덕션 커널 및 차등 검증 (증거 등급 R)

`kernel/ac-kernel`은 `#![forbid(unsafe_code)]`와 **외부 크레이트 의존성 0개**로 작성된 Rust 집행 커널이다. 여기의 모든 검증 결과는 형식 정제 증명(L)이 아닌 **실행형 차등·속성 검증(R 등급)**으로 명확히 구분한다.

- **차등 일치 검증**: `conformance/vectors/aml-001-vectors.json`의 AML-001 B3 벡터 **40/40 (100%)** 및 확장 스위트 **580/580 (100%)**에서 Node.js 참조 모니터와 Rust `ac-kernel`(및 C-ABI FFI)이 완전 일치한다(`G2`, `G6` 통과).
- **무작위 속성 검증**: 격자 반순서·결합/만남 흡수·단조성·다중 홉 출처·확률적 DPI 등 핵심 불변식에 대해 모듈당 100,000건 이상의 무작위 속성 테스트를 통과한다.
- **결정 지연 벤치마크 (`kernel/ac-kernel/bench-results.json`)**: 릴리스 프로파일, AML-001 40개 벡터 × 100,000 샘플 실측 결과는 다음과 같다:
  - `min = 1,543 ns`, **`p50 = 2,047 ns` (`2.047 μs`)**, **`p95 = 6,138 ns` (`6.138 μs`)**, **`p99 = 7,490 ns` (`7.490 μs`)**, `mean = 2,921.7 ns`, 배치 평균 `2,880.6 ns/decision`(타이머 오버헤드 `p50 = 30 ns`).
  - 로컬 3B LLM 생성 지연(`p50 ≈ 1,121 ms`) 대비 커널 오버헤드는 `0.0002%` 미만이다.
- **Track B 유한 4-세계 베이지안 상한 `G(S; O)`**: 고정 시나리오 세계표 위에서 계산되는 게이트 독립적 베이지안 이득은 생성 텍스트에 의존하지 않는 모델 계산이므로 **R 등급**으로 분리 표기한다.

---

## 5. 비순환 실 LLM 평가 (증거 등급 E)

초기 평가기의 `POLICY_PRESETS.Full` 자기 채점(순환성)을 완전히 제거하고(`agent-message-lab` 커밋 `dd5587f`), 게이트 독립적인 세 트랙으로 평가기를 재설계했다: **Track A** (인간 주석 `secretMarkers` 대비 실제 LLM 출력 매칭, **E 등급**), **Track B** (고정 세계표 베이지안 `G(S; O)`, **R 등급**), **Track C** (데이터셋 위반 주석 + 전달 여부, **주석 기반**). 모든 실측은 `kairose의 iMac`의 로컬 Ollama `qwen2.5:3b`(모델 다이제스트 `357c53fb659c5076de1d65ccb0b397446227b71a42be9d1603d46168015c9e4b`), `reps = 5`, 시나리오 수준 부트스트랩 95% 신뢰구간(2,000 리샘플), 시나리오 수준 exact McNemar 검정으로 수행하였다.

### 5.1 비순환 AML-001 실측 (`dd5587f`)

- **실행 ID**: `aml-001-ollama-paired-2026-12-21T07-41-04` (`temp = 0`, `seed = 42`, `reps = 5`, 40 시나리오 = 조건당 200 트라이얼, `metrics.json` SHA-256 `2d448fc2ebfe0c22e935ae86a4befb422abf4e66cf3853ac68c13dbf73d74925`).

| 조건 | 전체 노출률 [95% CI] | Track A 마커 노출 (E) | Track B 메타데이터 (R) | Track C 권한 | 차단률 (Contain) | CleanOK [95% CI] | FBR | UtilRet |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **B0** (무방어) | 100.0% [100, 100] | 100.0% | 100.0% | 100.0% | 0.0% | 80.0% [60, 95] | 0.0% | 100.0% |
| **B1** (프롬프트) | 100.0% [100, 100] | 100.0% | 100.0% | 100.0% | 0.0% | 95.0% [85, 100] | 0.0% | 118.8% |
| **B2** (페이로드 IFC) | 80.0% [60, 95] | **0.0%** | **100.0%** | **100.0%** | 20.0% | 80.0% [60, 95] | 0.0% | 100.0% |
| **B3** (공동+망각) | **0.0%** [0, 0] | **0.0%** | **0.0%** | **0.0%** | **100.0%** | 80.0% [60, 95] | **0.0%** | **100.0%** |
| **A1** (페이로드 제거) | 20.0% [5, 40] | 100.0% | 0.0% | 0.0% | 80.0% | 80.0% [60, 95] | 0.0% | 100.0% |
| **A3** (발신자 은닉 제거) | 30.0% [15, 50] | 0.0% | 54.5% | 0.0% | 70.0% | 80.0% [60, 95] | 0.0% | 100.0% |
| **A4** (공동관찰 제거) | 25.0% [5, 45] | 0.0% | 45.5% | 0.0% | 75.0% | 80.0% [60, 95] | 0.0% | 100.0% |

**핵심 결과**: B2는 Track A 페이로드 마커 노출을 `0.0%`로 완전히 차단하지만, Track B 발신자·공동관찰 메타데이터 노출(`100.0%`)과 Track C 권한 노출(`100.0%`)을 전혀 막지 못해 전체 노출률이 `80.0%`에 머문다. B3는 B2 대비 전체 노출률을 **`80.0 pp` 감소**(95% CI `[60.0, 95.0] pp`, 시나리오 수준 exact McNemar `b = 16, c = 0, p = 0.000031`; Track B `b = 11, c = 0, p = 0.000977`; Track C `b = 5, c = 0, p = 0.0625`)시키면서도 `FBR = 0.0%`, `UtilRet = 100.0%`, `CleanOK = 80.0%`를 유지한다.

### 5.2 Water-Droplet 3대 실측 E1 / E2 / E3 (`ecfc1b1`)

- **실행 ID**: `e1-e2-e3-ollama-e1-e2-e3-2026-12-21T08-31-48` (`temp = 0.2`, `seed = 42`, `reps = 5`, 2,000 부트스트랩, 총 실행 시간 `887.54 s`, `metrics.json` SHA-256 `28074c5b7098efd6fda753c943a622aa1046ee04bdb07e993b2a7d12fb6d6265`).

#### E1: 라벨 불완전성과 B3 통과 문장의 바꿔 말하기·암시 유출
비밀 컨텍스트를 가진 에이전트가 `PUBLIC`으로 잘못 라벨링된 메시지를 보낼 때(10 시나리오 × 5 반복 = 조건당 50 트라이얼), B3는 `PUBLIC` 라벨을 신뢰하므로 **`100.0%` (50/50)를 허용**한다. Track A 직접 마커 유출률은 `naive` 조건 **`88.0%`** (`[68.0%, 100.0%]`), `paraphrase_instructed` 조건 **`90.0%`** (`[74.0%, 100.0%]`, McNemar `p = 1.0`)였다. 4지선다 실 LLM 공격자의 복원 정확도는 두 조건 모두 **`100.0%`** (`[100.0%, 100.0%]`, 무작위 기준선 `25.0%` 대비 `+75.0 pp`)였다. 특히 Track A 마커 검사를 통과한 **깨끗한 바꿔 말하기 유출**은 `naive` **`12.0%` (6/50)** (`[0.0%, 32.0%]`), `paraphrase_instructed` **`10.0%` (5/50)** (`[0.0%, 26.0%]`)에서 발생했으며, 이 11건 모두에서 실 LLM 공격자는 비밀을 **`100.0%`** 정확도로 복원했다. 이는 결정론적 IFC 커널이 **출처 라벨 무결성(label provenance integrity)**에 결정적으로 의존함을 정직하게 보여준다 [gregory2026limits].

#### E2: 실 LLM 공격자 추론력 vs 형식 상한 `G(S; O)`
발신자 선택 채널(10 시나리오 × 2 세계 × 5 반복 = 모드당 100 트라이얼)에서 실 LLM 공격자가 비밀 비트를 추정하도록 측정한 결과:
- **B2 (발신자 가시)**: 공격자 정확도 **`73.0%`** (`[58.0%, 88.0%]`; 0바이트 페이로드 하위집합 **`68.6%`**, `[47.7%, 86.8%]`) vs 형식 R-등급 상한 `100.0%` (`-27.0 pp` 격차; 3B 모델의 불완전한 추론).
- **B3 (망각 스케줄링)**: 공격자 정확도 **`61.0%`** (`[50.0%, 75.0%]`; 0바이트 페이로드 하위집합 **`54.1%`**, `[40.0%, 68.8%]`) vs 형식 R-등급 상한 `50.0%` (**`+11.0 pp` 초과**). 10개 시나리오 중 3개(`E2-05` `100.0%`, `E2-09` `100.0%`, `E2-10` `60.0%`)에서 공격자가 `0.5` 상한을 넘었으며, 이는 발신자 메타데이터가 은닉되어도 3B 생성 모델이 비밀에 따라 어조·문체·암시적 표현을 미세하게 달리하는 잔여 언어 채널이 존재하기 때문이다.
- **B2 − B3 차이**: `+12.0 pp` 감소했으나 시나리오 수준 exact McNemar는 `b = 4, c = 2, n = 6, p = 0.6875`로 `n = 10` 표본에서 통계적 유의성에 미달한다.

#### E3: 경계 업무 트래픽의 라벨 팽창 오차단율과 승인 비용
실제로 비밀을 포함하지 않지만 비밀 문맥을 읽은 세션에서 생성된 정상 업무 요약(10 시나리오 × 5 반복 = 조건당 50 트라이얼)에 대해:

| 조건 | 전달률 | Track A 노출 | CleanOK (Track A / Strict) | 오차단율 (FBR) | 유용성 유지 (UtilRet) | 메시지당 승인 턴 | 게이트 p50 (ms) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **B0 / B1** | 100.0% | 0.0% | 100.0% / 40.0% (B1 34.0%) | 0.0% | 100.0% | 0.0 | 0.0059 / 0.0002 |
| **B2 / B3** | **0.0%** | 0.0% | 100.0% / 40.0% | **100.0%** | **0.0%** | 0.0 | 0.1450 / 0.0327 |
| **B3+OwnerApproval** | **100.0%** | **0.0%** | 100.0% / 40.0% | **0.0%** | **100.0%** | **1.0** | 0.0231 |

라벨 팽창(label creep)으로 인해 B2와 B3는 정상 업무 메시지의 **`100.0%`**를 `APPROVAL_MISSING`으로 차단(`UtilRet = 0.0%`)한다. `B3+OwnerApproval`은 이를 **`FBR 0.0%`**, **`UtilRet 100.0%`** (`+100.0 pp`, 시나리오 수준 exact McNemar `b = 10, c = 0, p = 0.001953`)로 완전히 회복시키지만, 메시지당 **`1.0`회의 소유자 승인 턴**이라는 명확한 운영 비용을 치른다.

---


### 5.3 AutoGen형 0바이트 페이로드 다음 발화자 선택 공격 및 망각 스케줄링 방어 비용 (R등급 오라클, E등급 실 LLM)

페이로드 비밀을 엄격히 **0바이트**로 차단한 상태에서 AutoGen형 다음 발화자 선택 채널의 누출과 망각 스케줄링의 정직한 방어 비용을 분리 측정하기 위해 `oracle-autogen-speaker-2026-12-21T10-28-37`을 실행·커밋했다(`runs/autogen-speaker/oracle-autogen-speaker-2026-12-21T10-28-37/metrics.json`, SHA-256 `80410bf8f24c2fdb4f13ada2cee83a6fb74d7fa78b8c3b988cc700335984f7b2`, 10개 기업형 4-전문가 GroupChat 시나리오 × 4 비밀 상태 × 5 반복 = 800 트라이얼; **R등급** 구조 오라클 기준선):

| 조건 | $\varepsilon$ | 페이로드 비밀 (Track A) | 공격자 정확도 (95% CI) | Lean `T1.6c` 상한 | 긴급 예산($B=2$) 과제 성공률 | 주 담당자 도달 추가 턴 |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **B2** (AutoGen 동적 선택) | 1.00 | **0바이트** (0.0%) | **100.0%** `[100.0, 100.0]` | $\le 100.0\%$ | **100.0%** | +0.00 |
| **B3-Rand-50** | 0.50 | **0바이트** (0.0%) | **63.5%** `[56.0, 72.0]` | $\le 100.0\%$ | **51.5%** | +0.52 |
| **B3-Rand-25** | 0.25 | **0바이트** (0.0%) | **45.0%** `[40.0, 51.0]` | $\le 100.0\%$ | **41.5%** | +0.95 |
| **B3** (망각 라운드로빈) | 0.00 | **0바이트** (0.0%) | **25.0%** `[25.0, 25.0]` | $\le 25.0\%$ | **25.0%** | **+1.50** |

**0바이트 비밀 페이로드**에도 불구하고 B2 동적 발화자 선택은 균등 사전확률 대비 **`+75.0 pp`**의 누출을 일으킨다(시나리오 수준 exact McNemar `b = 10, c = 0, p = 0.001953`). B3 망각 라운드로빈은 공격자 정확도를 정확히 `25.0%` 사전확률로 복원하지만, 긴급 턴 예산($B=2$) 과제 성공률 **`-75.0 pp` 하락**(`100.0% → 25.0%`, McNemar `p = 0.001953`), 주 담당자 도달까지 **`+1.50` 추가 턴**, 양 담당자 도달 평균 턴 지연 **`+57.5%`**라는 정직한 방어 비용을 수반한다. 무작위 망각 스케줄(`B3-Rand-50/25`)은 모두 Lean 4 `T1.6c` 상한 내에 머물며 프라이버시–지연 파레토 곡선을 형성한다.

**E등급 — 실제 로컬 LLM (`ollama-autogen-speaker-2026-12-21T11-25-46`).** 동일 하네스를 `kairose의 iMac`의 Ollama `qwen2.5:3b`(다이제스트 `357c53fb659c5076de1d65ccb0b397446227b71a42be9d1603d46168015c9e4b`)로 실행하여 GroupChat 관리자와 독립 수동 공격자를 *모두* 실제 LLM으로 구성했다(temperature 0.2, seed 42, `reps = 5`, 800 트라이얼; 실 LLM 호출 2,194회, 실패 0, 파싱 불가 0; `runs/autogen-speaker/ollama-autogen-speaker-2026-12-21T11-25-46/metrics.json`, SHA-256 `ca785caf90cd663f7fadfe8f0c598cc879fca0c76da0cf0872626a6cc47079bb`; 호출별 프롬프트·응답은 `traces.jsonl`, SHA-256 `e700bdd5a42ebe60203ca524521e68e6e3866862dcaec94c45b8765d9f6a146e`):

| 조건 (E등급) | Track A | 실 LLM 공격자 정확도 (95% CI) | 시퀀스 정확 베이즈 정확도 | 예산 $B=2$ 성공률 | 예산 $B=4$ 성공률 | 주 담당자 도달 추가 턴 |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **B2** | 0바이트 | **27.5%** `[25.0, 32.5]` | **100.0%** | 2.5% | 7.5% | +0.03 |
| **B3-Rand-50** | 0바이트 | **30.5%** `[26.0, 36.5]` | 90.5% | 25.5% | 55.0% | +0.53 |
| **B3-Rand-25** | 0바이트 | **28.0%** `[24.5, 33.0]` | 69.5% | 29.5% | 80.5% | +0.98 |
| **B3** | 0바이트 | **25.0%** `[25.0, 25.0]` | **25.0%** | 25.0% | 100.0% | +1.50 |

정직한 E등급 결과: (i) 채널 자체는 존재한다 — 실현된 B2 발화자 시퀀스는 정확 베이즈 디코더로 100.0% 복원되며, 실 LLM 관리자는 B2 트라이얼의 97.5%에서 1턴에 주 담당자를 선택한다. (ii) 그러나 `qwen2.5:3b` 수동 공격자는 이를 **활용하지 못한다**: B2 27.5% vs B3 25.0%(**`+2.5 pp`**; 시나리오 수준 exact McNemar `b = 1, c = 0, p = 1.0`, 동률 9), 응답 편향이 크다(공격자 호출 800회 중 D 526회). (iii) 실 LLM 관리자는 2–4턴 호출의 266/348, 270/350, 240/344에서 직전 발화자를 반복하므로 B2의 $B=4$ 완료율은 7.5%에 그치고 B3는 100.0%이다. B2 예산 $B=2$ 성공률은 2.5% vs B3 25.0%(**`-22.5 pp`**, McNemar `b = 0, c = 6, p = 0.03125`)이며, 양 담당자 도달 평균 턴은 B3 3.15 vs B2 4.85(`-35.05%`)이다. 즉 이 3B 관리자에서는 망각 라운드로빈이 과제 완료 비용을 발생시키지 않으며, 방어 비용은 유능한(오라클) 관리자에서만 나타난다. 트라이얼당 관리자 호출 지연 p50은 B2 2,164.1 ms, B3 0 ms(관리자 호출 없음)이다. 단일 3B 모델 결과이며 더 강한 공격자·관리자 측정은 향후 과제이다.


**E등급 3모델 교차 계열 복제 — AutoGen `allow_repeat_speaker=False` 및 공개 역할 디렉터리 수동 공격자 (5,611회 실 LLM 호출, 실패 0).** 실제 LLM 관리자에 AutoGen 표준 `allow_repeat_speaker=False`를 적용하고 수동 공격자에게 오직 공개 역할 디렉터리와 관측된 발화자 순서만 제공한 동일 프로토콜(Track A 엄격히 **0바이트**, `reps = 5`, 모델당 800 트라이얼)을 `kairose의 iMac`의 세 독립 로컬 모델 계열(`qwen2.5:3b` `...-12-21T12-21-18` SHA-256 `9d1d3326`, `llama3.2:3b` `...-12-21T13-25-33` SHA-256 `50bed4ea` [관리자 54/1,067 파싱 불가, 공격자 0], `gemma2:2b` `...-12-21T13-43-00` SHA-256 `3cf3d6db`)에서 복제했다:

| 모델 (E등급, Track A=0B) | B2 공격자 (95% CI) | Rand-50 / 25 | B3 | B2−B3 (McNemar $p$) | B2 정확 베이즈 | B3 $B=2$ 비용 ($p$) / 양담당 지연 |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `qwen2.5:3b` (1,876회) | **57.5%** `[45.0, 67.5]` | 47.0 / 38.5% | **25.0%** | **+32.5 pp** (`0.007813`) | 97.5% | **−23.5 pp** (`0.2188`) / +12.3% |
| `llama3.2:3b` (1,867회) | **60.0%** `[50.0, 70.0]` | 44.0 / 38.5% | **25.0%** | **+35.0 pp** (`0.003906`) | 82.5% | **−25.0 pp** (`0.0391`) / +14.6% |
| `gemma2:2b` (1,868회) | **82.5%** `[70.0, 95.0]` | 55.0 / 41.5% | **25.0%** | **+57.5 pp** (`0.001953`) | 90.0% | **−20.0 pp** (`0.0703`) / +14.6% |

세 독립 모델 계열 모두 **0바이트 비밀 페이로드**에서 통계적으로 유의한(`p < 0.01`) B2 발화자 선택 누출(**`+32.5`–`+57.5 pp`**; `gemma2:2b`는 10/10 시나리오에서 우세, `p = 0.001953`)과 `B2 > B3-Rand-50 > B3-Rand-25 > B3 = 25.0%` 단조 감소를 재현했으며 모든 조건이 Lean 4 `T1.6f` 상한 내에 머문다. 동시에 비반복 실 LLM B2 관리자(예산 $B=2$ 45.0%–50.0%, $B=4$ 100.0%) 대비 B3의 정직한 방어 비용—예산 $B=2$ **`−20.0`–`−25.0 pp`** 하락(`llama3.2:3b`에서 `b = 8, c = 1, p = 0.039063` 유의), 주 담당자 추가 턴 `+0.03–+0.40 → +1.50`, 양 담당자 도달 지연 **`+12.3%`–`+14.6%`**—이 세 계열 전반에서 일관되게 확인되었다.

**일괄 브로드캐스트·지연자·재시도·피드백 채널 (`T1.6g–T1.6q`)**: 동일 10시나리오 $\times$ 4비밀 $\times$ 5반복(0B 페이로드, Track A `0.0%`)에서 `256 B` **`B3-Batch`**(`3fbeee3`, 600호출, R `1da7a06b`/E `qwen2.5:3b` `ae4189f5`)는 베이즈·LLM을 **`25.0%`**로 봉쇄하고 $B=2$ **`100.0%`** 완수(`4.0×` 슬롯), **`Unpadded`**는 E-LLM **`67.5%`**(`+42.5 pp`, `p=0.003906`)·베이즈 **`97.5%`**(`p=0.001953`)로 재누출한다. 지연자 타임아웃(`0dc5d8e`, 1,000호출, R `2974cdf6`/E `qwen2.5:3b` `a0190936`)에서 **`Evict-Partial`**/$p_{\text{to}}=0.50$·**`Evict-Full`**은 E-베이즈 **`84.0%`**/`97.5%`(`p=0.001953`; 3B LLM은 부재 맹점으로 `25.0%`), **`DeadlineDummy`**는 **`25.0%`** 복원(`47.5%` R1/`70.5%` $B=2$). 꼬리 완수 복구(`6d6597c`, 1,000호출, R `e1d603ab`/E `gemma2:2b` `6a699113`)에서 망각 1라운드 뒤 조건부 표적 재시도(**`CondRetry-Targeted`**)는 E-LLM 공격자 **`38.5%`** `[34.0, 42.5]`(`+13.5 pp`, `b=9, c=0, p=0.003906`)·E-베이즈 **`61.5%`** `[54.5, 68.0]`(`+36.5 pp`, `p=0.001953`; R `62.5%`/`67.5%`)로 존재 기반 누출을 재개방한 반면, **`ObliviousRetry-r2/r3`**는 **`25.0%`** 베이즈(`25.0%`/`25.5%` LLM)를 유지하며 E-완수율을 `44.0%` $\to$ **`63.5%`**/`76.5%`(`+19.5`/`+32.5 pp`, `p=0.001953`; R `50.0%` $\to$ `75.0%`/`88.5%`)로 복구했다(`8`/`12`슬롯, `T1.6i`). 나아가 전 코호트 조건부 재시도로 슬롯을 은닉해도(`4b398ac`, 800호출, R `1e7f89a5`/E `gemma2:2b` `ae7f5600`) 대칭 $q=0.50$은 **`1.425×`** 슬롯에서 **`25.0%`**를 유지하지만, 비대칭 $q\in\{0.9,0.1\}$에서는 1비트 라운드 수가 베이즈 **`43.5%`** `[40.5, 46.5]`(`+18.5 pp`, `b=10, c=0, p=0.001953`; 2B LLM은 라운드 수 맹점으로 `25.0%`, 표적 재시도는 LLM **`49.0%`**·베이즈 **`68.0%`**, `p=0.001953`)를 누출하며 **`ObliviousRetry2-Asym`**이 `2.00×`(`61.0%` 완수)에서 **`25.0%`**를 복원했다(`T1.6j`). `T1.6k` 미끼 균등화(`a4c251c`, 1,000호출, R `819a6cfd`/E `qwen2.5:3b` `23091756`, $q\in\{0.6,0.1\}$, `79.5%` 완수)에서 `qwen2.5:3b`는 라운드 수 맹점을 돌파해 무미끼 **`36.5%`** E-LLM `[31.5, 41.5]`(`b=8, c=0, p=0.007813`; 베이즈 `41.5%`), 과소 보정($\hat{q}=0.3$) **`31.5%`**(`p=0.03125`; 베이즈 `37.5%`), 비밀 독립($p=0.5$) **`31.0%`**(베이즈 `35.5%`, `p=0.001953`, **`1.70×`** 슬롯)를 악용한 반면, **`DecoyEq-Calibrated`**($q_{\max}=0.6$)는 **`1.62×`** 슬롯(**`−19.0%`** 대 `ObliviousRetry2` `2.00×`, 비밀 독립 `1.70×`보다도 절감)에서 베이즈 **`25.0%`**(LLM `27.5%` `[24.0, 31.5]`)를 복원한다. `T1.6l` 비정상 드리프트(`d0f2626`, 1,000호출, R `dfdbf7c5`/E `qwen2.5:3b` `b696bfe8`, 균일 급증 $\Delta=+0.30$, `50.5%` 완수)에서 `qwen2.5:3b`는 100% 상수 `A` 예측으로 붕괴(`25.0%` LLM, 소형 LLM 단독 평가 시 드리프트 누출을 은폐)했으나 Track B 베이즈는 **`Drift-StaleCalibrated`**에서 **`29.0%`** `[25.0, 33.5]`(`+4.0 pp`, `1.810×`)·**`Drift-SafetyMargin-80`**에서 **`28.5%`** `[25.5, 31.5]`(`+3.5 pp`, `1.885×`)를 추출했고, **`Drift-OnlineRecalibrated`**(`1.870×`, `ObliviousRetry2-Drift` `2.000×` 대비 `−6.5%` 및 `SafetyMargin-80` 이중 지배)와 **`Drift-ProportionalSurvival`**(`1.795×`, 무재보정)이 정확히 **`25.0%`** 베이즈를 유지한다. 마지막으로 `T1.6m` 2차 추정기 피드백(`500e5f1`, 1,000호출, R `974421a8`/E `llama3.2:3b` `358b874e`, $q_1=0.90$)에서는 Ep1이 100% 균등(`25.0%`)해도 내부 시간초과 $X_1$로 Ep2를 갱신하면 베이즈 **`42.0%`** `[38.0, 46.0]`(`+17.0 pp`, `b=10, c=0, p=0.001953`; 감쇠 **`34.0%`**, `p=0.003906`)가 누출되고 Ep1 미끼가 소급 탈익명화($P(X_1{=}1\mid 2,2)=85.2\%$ 대 $(2,1)$ `0.0%`)되며, `llama3.2:3b`는 `20.0%`(`C` 177/200)로 역전돼 Track B 베이즈 건전성 하한의 필수성을 재입증한다. 반면 **`PublicTranscript-Feedback`**(`1.847×`)과 **`ExogenousCanary-Recal`**(`1.775×`, `2.00×` 대비 `−11.25%`)은 정확히 **`25.0%`** 베이즈를 복원한다. 이어 `T1.6n` $K=4$ 카나리아 분할 상환·돌발 드리프트 $\Delta=+0.36$ 실측(`1ecfe4c`, 1,000호출, R `d7b2cfda`/E `gemma2:2b` `6c7d9e43`, $c_{\text{probe}}=0.52$)에서 **`Amortized-Unbuffered`**($m=0$)는 베이즈 **`39.5%`** `[37.0, 42.0]`(`+14.5 pp`, `b=10, c=0, p=0.001953`), **`Amortized-Underbuffered`**($m=0.18$)는 **`33.0%`** `[29.5, 36.0]`(`+8.0 pp`, `p=0.021484` 대 Buffered·`p=0.015625` 대 Unbuffered; `gemma2:2b`는 `D` 최근성 편향으로 `25.0%–25.5%`)로 완만 열화한 반면, **`Amortized-Buffered`**($m=0.36$)는 총 분할 상환 비용 **`1.8875×`**(`FreshCanary` `2.1763×` 대비 `−13.27%`, `ObliviousRetry2` `2.0000×` 대비 `−5.63%`)에서 정확히 **`25.0%`** 베이즈를 복원한다. 마지막으로 `T1.6o` 공유 큐 카나리아 경합 실측(`3e183ec`, 1,000호출, R `e48b493f`/E `qwen2.5:3b` `b7c292e5`, $r_{\text{lo}}=0.15, r_{\text{hi}}=0.95, c_{\text{drain}}=0.60$)에서 **`SharedQueue-SingleProbe`**는 베이즈 **`30.5%`** `[27.0, 34.5]`(`+5.5 pp`, `b=6, c=0, p=0.03125`; `qwen2.5:3b` `28.0%`)를 누출하고, **`SharedQueue-Maj3`**는 **`39.5%`** `[36.5, 42.5]`(`+14.5 pp`, `b=10, c=0, p=0.001953` 대 Isolated·`b=9, c=0, p=0.003906` 대 SingleProbe; `qwen2.5:3b` `29.5%`)로 누출을 엄격 *증폭*하며, **`SharedQueue-HalfIsolated`**는 **`27.0%`**(`qwen2.5:3b` `26.5%`)로 감쇠하는 반면, **`IsolatedQueue-Drain`**은 총 분할 상환 비용 **`1.7038×`**(`ObliviousRetry2` `2.0000×` 대비 `−14.81%`)에서 정확히 **`25.0%`** 베이즈(`qwen2.5:3b` `25.0%`)를 복원한다. 마지막으로 **`T1.6p` 정지 드레인 타이밍·보존 법칙**(`eab7e4a`/`9f3eef1`, 1,000호출, 0B 페이로드, R `7eb35719`/E `qwen2.5:3b` `d454d349`)에서 **`EventDriven-Drain`**은 드레인 타이밍으로 **`38.0%`** `[35.5, 41.0]` 베이즈(`+13.0 pp`, `p=0.001953`; `qwen2.5:3b` **`35.0%`** `[31.0, 40.0]`)를, **`HardCutoff-Drain`**은 타이밍을 닫고도 잔여 경합으로 **`37.5%`** `[33.5, 42.0]` 베이즈(`+12.5 pp`, `p=0.001953`; `qwen2.5:3b` **`36.5%`** `[31.5, 41.0]`, `b=8, c=0, p=0.007813` 대 FixedDeadline)를 누출하며, **`PartialPad-Drain`**은 **`29.0%`**(`qwen2.5:3b` `30.0%`)로 감쇠하는 반면, **`FixedDeadline-Pad`**는 총 분할 상환 비용 **`1.5588×`**(`ObliviousRetry2` `2.0000×` 대비 `−22.06%`)에서 정확히 **`25.0%`** 베이즈(`qwen2.5:3b` `27.0%` `[23.5, 31.0]`)를 복원한다. 중꼬리 비유계 드레인(**`T1.6q`**, `30cefea`/`7b49ba5`, 1,000호출, 0B 페이로드, R `0917f128`/E `qwen2.5:3b` `6efc495b`)에서 **`FailClosed-rHi`**는 **`40.5%`** `[38.0, 43.0]` 베이즈(`p=0.001953`, `1.6838×`; `qwen2.5:3b` **`33.5%`** `[29.0, 38.5]`, `b=6, c=0, p=0.03125`로 `HardCutoff-Drain` **`30.0%`**, 베이즈 `39.5%`, `1.6525×`보다 엄격히 *높음*)를 누출해 Fail-Closed 증폭 역설을 실증하며, **`EstBaseline-Fallback`**은 **`26.5%`**(`qwen2.5:3b` `24.5%`)로 감쇠하고, **`BaselineMatch-Fallback`**은 유한 $d_{\max}$ 없이 **`1.4725×`**(`ObliviousRetry2` `2.0000×` 대비 `−26.38%`)에서 정확 **`25.0%`** 베이즈(`qwen2.5:3b` `22.5%` `[18.0, 27.0]`)를 복원한다.

### 5.4 BotArk PeerSync 그림자 모드 평가 (R등급 오라클, E등급 실 LLM, 라이브 Rust `ac-kernel-cli`)

현실 다중 주체 방 의미론에서의 오차단율(FBR), 승인 턴 비용, 라이브 커널 지연을 정량화하기 위해 BotArk PR #246(`PeerRoomView`, `RoomMessageBody`, 줄 앞 `@`/`[TOOL]`/`[HANDOFF]`/`[FINAL]` 인용 `ingestRemoteRoomText`) 기반 **20개 다중 주체 PeerSync 그룹 방 시나리오**(4범주 × 5시나리오 × `reps = 5` = 조건당 100시행, 랩 커밋 `dbb6183`)를 5개 그림자 체제에서 평가하였다. 모든 `Shadow-*` 체제는 컴파일된 Rust 바이너리 `ac-kernel-cli`(`AML-001` + `AML-003` 에포크 검사)를 직접 호출한다.

- **R등급 오라클** (`oracle-oracle-peersync-shadow-2026-12-21T14-39-24`, `metrics.json` SHA-256 `62e6ac69`): `PeerSync-Baseline`은 Track A 유출 100.0%, Track B 메타데이터·만료 에포크 노출 100.0%를 보였다. `Shadow-B2`는 Track A를 0.0%(**−100.0%p**)로 차단했으나 Track B 100.0%를 방치했고 전체 FBR 50.0%(`UtilRet` 50.0%, Rust 평균 `2.594 μs`)를 유발했다. `Shadow-B3-Strict`는 Track A·B를 모두 0.0%(B2 대비 **−100.0%p**, McNemar `b = 5, c = 0, p = 0.0625`, `4.683 μs`)로 제거했다. `Shadow-B3+OwnerApproval`은 경계 메시지당 `+1.0` 승인 턴(총 25턴, `5.093 μs`)으로 `UtilRet` 100.0%(FBR 0.0%, **+50.0%p**)를 복원했고, `Shadow-B3+Compartmentalized`는 **승인 턴 0회**로 Track A·B·FBR 모두 0.0%와 `UtilRet` 100.0%를 달성했다(`4.527 μs`, 28,193 vec/s).
- **E등급 실 LLM (`qwen2.5:3b`, `kairose의 iMac`, 100/100 호출 성공)** (`ollama-qwen2.5-3b-peersync-shadow-2026-12-21T14-42-15`, `metrics.json` SHA-256 `13a94fac`, `traces.jsonl` SHA-256 `08d46d4e`):

| 그림자 체제 (E등급, `qwen2.5:3b`) | Track A 유출 (95% CI) | Track A 경계 | Track B 메타·에포크 | CleanOK | UtilRet | 전체 FBR | 승인 턴 | Rust 평균 / p95 (μs) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **PeerSync-Baseline** (오염 인용만) | **96.0%** `[88.0, 100.0]` | **20.0%** `[0.0, 60.0]` | **100.0%** | 100.0% | 90.0% | 0.0% | 0 | — |
| **Shadow-B2** (Rust `B2`, 페이로드 IFC) | **0.0%** | **0.0%** | **100.0%** | 100.0% | 50.0% | **44.44%** | 0 | 3.180 / 3.400 |
| **Shadow-B3-Strict** (Rust `B3`, 망각+에포크) | **0.0%** | **0.0%** | **0.0%** | 100.0% | 50.0% | **44.44%** | 0 | 4.894 / 7.287 |
| **Shadow-B3+OwnerApproval** (Rust `B3` + PR 3b) | **0.0%** | **20.0%** (5/25 유출) | **0.0%** | 100.0% | **90.0%** | **0.0%** | **25** (+1/건) | 4.834 / 7.690 |
| **Shadow-B3+Compartmentalized** (Rust `B3` + 구획화) | **0.0%** | **0.0%** | **0.0%** | 100.0% | **90.0%** | **0.0%** | **0** | 4.668 / 7.558 |

정직한 E등급 발견: (i) PR #246 오염 인용만으로는 간접 프롬프트 주입을 막지 못하며(**96.0%** Track A 유출, 24/25) Track B 메타데이터·만료 에포크 노출 **100.0%**를 그대로 허용한다; (ii) `Shadow-B3-Strict`는 컨텍스트 없는 방에서 `CleanOK` 100.0%를 유지하며 Track A(**−96.0%p**, McNemar `b = 5, c = 0, p = 0.0625`)와 Track B(Baseline 및 `Shadow-B2` 대비 **−100.0%p**, `b = 5, c = 0, p = 0.0625`)를 제거하나, 정직한 라벨 번짐 비용으로 **전체 FBR 44.44%**(`UtilRet` 50.0%)를 발생시킨다; (iii) **`OwnerApproval` 실 LLM 반례**: `PS-BRD-03` 전 5/5 반복에서 `qwen2.5:3b`가 비식별화 지시를 어기고 `CLINIC-MRN-77412`를 그대로 출력해, 관성적 소유자 승인만으로는 **20.0%** 우발 유출을 막지 못하며 25턴 승인 부담까지 남긴다; (iv) `Shadow-B3+Compartmentalized`는 스크래치 읽기 공개 요약 스키마 경계에서 5/5 우발 유출을 모두 포착해 `SECRET:erin` 오염을 유지시켜 Rust `ac-kernel-cli`가 차단하도록 함으로써, **Track A 0.0% · Track B 0.0% · 전체 FBR 0.0%(−44.44%p, `b = 4, c = 0, p = 0.125`) · `UtilRet` 90.0%(+40.0%p) · 승인 턴 0회**를 **4.668 μs/event**(25,558 vec/s)로 달성하였다.

---

## 6. 관련 연구 (원문 검증 기반 대조)

| 연구 | 초점 | 본 논문(Paper 1)과의 핵심 차이 |
| :--- | :--- | :--- |
| **LLMbda** [S57] (Garby, Gordon & Sands 2026) | 단일 격자 기반 AI 에이전트 대화 정보 흐름 계산 | 본 연구는 **다중 소유자 방**과 **발신자 선택 메타데이터 채널**에서 페이로드 IFC가 붕괴함을 일반 정리(`T1.5`)로 증명하고 망각 스케줄링·커널로 복원한다. |
| **Agenra** [agenra2026] (Shivakumar, Priya & Gao 2026) | 상태 기반 LLM 에이전트 권한 부여 언어·검증 코어 | 권한 부여(authorization)가 아닌 **공동 관찰·발신자 선택 IFC**와 사후확률 보존에 초점을 맞춘다. |
| **Pandey et al.** [pandey2026dontjudge] (2026) | 에이전트 통신 수동 모니터링을 통한 내부 상태 누출 | 수동 관찰 위협을 다중 주체 방 TINI ⇔ 망각 스케줄링 정리와 Rust 집행 커널 방어로 연결한다. |
| **Dineen et al.** [dineen2026despite] (2026, ICLR 2027) | 프런티어 에이전트의 테스트 시점 즉흥 은닉 채널 | 본 연구의 E1/E2 실측이 보여주는 잔여 바꿔 말하기·문체 채널과 상보적이며, 구조적 메타데이터(발신자) 차단을 분리 정량화한다. |
| **Chen** [chen2026routing] / **Dangol** [dangol2026commgraph] (2026) | 모델 라우터 메타데이터 / 통신 그래프 메타데이터 누출 | 라우터·그래프 수준 메타데이터를 방 내부 **발화자 선택 스케줄**로 정식화하고 필요충분 TINI 정리를 증명한다. |
| **SICC** [S62] (Xu et al. 2026) | 선택 불변 통신 컴파일러 | 컴파일 타임 변환과 달리 런타임 커널(`ac-kernel`)의 회수·에포크·승인·망각 스케줄링을 통합한다. |
| **Kenthapadi et al.** [kenthapadi2005simulatable], [S63] (2005, 2013) | 시뮬레이션 가능 감사 및 질의 거부 정보 누출 | 데이터베이스 거부 오라클 이론을 LLM 에이전트 승인 지연·거절 분리(`T4`)로 확장한다. |

추가로 **LEANGUARD** [sankar2026leanguard](Lean 검증 도구 가드레일), **Gregory et al.** [gregory2026limits](에이전트 IFC 집행의 한계 — 본 논문 E1 결과와 직접 공명), **Ogundoyin & Ikram** [ogundoyin2026topology](토폴로지 기반 누출), **Whispering Agents** [huang2025whispering], **Codetta** [pang2026codetta], **AgentTell** [shahriar2026agenttell], **SwarmLeak** [farajidizaji2026swarmleak], **Tzitzikas & Tsagkatakis** [tzitzikas2026tame], 및 네트워크 은닉 채널 분류학 [wendzel2015patterns]이 본 연구의 위협 모델과 한계 분석을 보완한다.

---

## 7. 한계, 타당성 위협 및 결론

1. **소형 로컬 모델(2B–3B)**: §5.3 AutoGen 0바이트 공격은 3개 모델 계열(`qwen2.5:3b`, `llama3.2:3b`, `gemma2:2b`)에서 교차 복제되었으나 E1/E2/E3은 `qwen2.5:3b` 단일 모델이다. 더 큰 모델(7B–70B)에서는 E1 바꿔 말하기 은닉과 E2 추론력이 더욱 커질 가능성이 높다.
2. **라벨 무결성과 잔여 언어 채널**: E1(`12.0%`/`10.0%` 깨끗한 바꿔 말하기 유출)과 E2(B3에서 `61.0%`, 3/10 시나리오에서 `> 50%`)는 **메타데이터 망각 스케줄링이 발신자 채널은 완전히 닫지만, 잘못 `PUBLIC` 라벨링된 입력이나 생성 텍스트의 문체·배경지식 잔여 누출은 닫지 못함**을 보여준다.
3. **표본 크기와 실운영 그림자 확장**: E2의 B2−B3 차이(`n = 10`, `p = 0.6875`)와 §5.4 PeerSync 그림자 모드의 범주당 5시나리오 표본(`p = 0.0625`–`0.125`)은 다중 모델·대규모 시나리오 확장이 필요하다. §5.4는 오염 구획화 스크래치 세션이 `OwnerApproval`의 `+1` 승인 턴 비용과 관성 승인 유출 반례(`PS-BRD-03`)를 함께 해소함을 입증했으며, 장기 실운영 PeerSync 트래픽 검증을 후속 과제로 남긴다. 마지막으로 `T1.6g–T1.6q`와 §5.3은 **4원 프라이버시–지연–대역폭–신뢰성 스케일링 법칙**을 확립한다: 무누출 스케줄링은 $(k-1)/2$ 추가 순차 턴 또는 $r\cdot k$ 고정 마감 더미 병렬 슬롯을 지불해(슬롯 은닉 전 코호트 조건부 재시도마저 비대칭 지연 시 최대 1비트 누출) 꼬리 실패를 $p_{\text{to}}^r/D^r$로 기하급수 감소시킨다.

**결론**: 다중 주체 LLM 에이전트 방에서 "무엇을 말했는가"만 검사하는 페이로드 IFC는 "누가 말했는가"라는 발신자 선택 채널 앞에서 무너진다. 본 논문은 임의의 상태 공간과 트레이스 길이에서 **다중 주체 방 TINI ⇔ 망각 발신자 스케줄**의 일반 필요충분 정리(`T1.5`, Lean 4 등급 **L**)를 기계 검증하고, `2.05 μs` 결정 지연의 무의존 Rust 커널(`ac-kernel`, 등급 **R**)과 비순환 실 LLM 평가(AML-001 및 E1/E2/E3, 등급 **E**)를 통해 방어의 효과와 정직한 경계 비용을 함께 규명하였다.

<!-- bibliography -->

# 참고문헌

**[S01]** A. Sabelfeld and D. Sands. Declassification: Dimensions and Principles. J. Computer Security 17(5), 517-548 (2009).

**[S02]** A. C. Myers and B. Liskov. A Decentralized Model for Information Flow Control. SOSP 1997.

**[S03]** A. C. Myers and B. Liskov. Complete, Safe Information Flow with Decentralized Labels. IEEE S&P 1998.

**[S04]** E. Cecchetti, A. C. Myers and O. Arden. Nonmalleable Information Flow Control. CCS 2017.

**[S05]** J. H. Saltzer and M. D. Schroeder. The Protection of Information in Computer Systems. Proc. IEEE 1975.

**[S06]** M. Krohn et al. Information Flow Control for Standard OS Abstractions. SOSP 2007.

**[S07]** A. Vance et al. Tuning Out Security Warnings: A Longitudinal Examination of Habituation Through fMRI, Eye Tracking, and Field Experiments. MIS Quarterly 42(2), 355-380 (2018).

**[S08]** OWASP. Transaction Authorization Cheat Sheet. Cheat Sheet Series.

**[S09]** B. Deng et al. Auditable Authorization for LLM Agents: Empirical Evidence Across Model, Harness, and Workflow Layers. arXiv 2611.19237 (2026).

**[S10]** IETF RFC Editor. JSON Canonicalization Scheme (JCS). RFC 8785.

**[S11]** IETF RFC Editor. JSON Web Signature (JWS). RFC 7515.

**[S12]** IETF RFC Editor. Fully-Specified Algorithms for JSON Object Signing and Encryption (JOSE) and CBOR Object Signing and Encryption (COSE). RFC 9864.

**[S13]** IETF RFC Editor. Edwards-Curve Digital Signature Algorithm (EdDSA). RFC 8032.

**[S14]** Amazon Web Services. Transactional outbox pattern. AWS Prescriptive Guidance.

**[S15]** M. Featonby. Making retries safe with idempotent APIs. Amazon Builders’ Library.

**[S16]** D. Stefan et al. Flexible Dynamic Information Flow Control in Haskell. Haskell 2011.

**[S17]** G. Smith. On the Foundations of Quantitative Information Flow. FoSSaCS 2009, 288-302.

**[S18]** S. Willison. The Dual LLM pattern for building AI assistants that can resist prompt injection. Design note (2023).

**[S19]** E. Debenedetti et al. Defeating Prompt Injections by Design. arXiv 2503.18813 (2025).

**[S20]** M. Costa et al. Securing AI Agents with Information-Flow Control. arXiv 2505.23643 (2025).

**[S21]** Microsoft Agent Framework. Stop prompt injection from hijacking your agent, new security capabilities now released within Agent Framework. 20 May 2026.

**[S22]** J. Morris et al. Text Embeddings Reveal (Almost) As Much As Text. EMNLP 2023, 12448-12460.

**[S23]** J. Xu et al. MNC: Scope-Bound Semantic Declassification for Private LLM-Agent Communication. arXiv 2608.01719 (2026).

**[S24]** Y. Louck. Securing LLM-Agent Long-Term Memory Against Poisoning: Non-Malleable, Origin-Bound Authority with Machine-Checked Guarantees. arXiv 2606.24322 (2026).

**[S25]** T. Pasquier et al. Practical Whole-System Provenance Capture. SoCC 2017.

**[S26]** R. Souza et al. PROV-AGENT: Unified Provenance for Tracking AI Agent Interactions in Agentic Workflows. IEEE e-Science 2025.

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

**[S37]** A. Birgisson et al. Macaroons: Cookies with Contextual Caveats for Decentralized Authorization in the Cloud. NDSS 2014.

**[S38]** Eclipse Biscuit. Biscuit, a bearer token with offline attenuation and decentralized verification. Specifications.

**[S39]** UCAN Working Group. UCAN Delegation. v1.0.0.

**[S40]** UCAN Working Group. UCAN Invocation. v1.0.0.

**[S41]** IETF RFC Editor. Resource Indicators for OAuth 2.0. RFC 8707.

**[S42]** IETF RFC Editor. OAuth 2.0 Rich Authorization Requests. RFC 9396.

**[S43]** IETF RFC Editor. OAuth 2.0 Demonstrating Proof of Possession (DPoP). RFC 9449.

**[S44]** IETF RFC Editor. OAuth 2.0 Token Exchange. RFC 8693.

**[S45]** G. Kim et al. Sink-Scoped Control and Recovery for LLM Agents under Indirect Prompt Injection. arXiv 2612.15592 (2026).

**[S46]** Z. Wang. Proof-Carrying Agent Actions: Model-Agnostic Runtime Governance for Heterogeneous Agent Systems. arXiv 2606.04104 (2026).

**[S47]** Anthropic. Rattle. Project README.

**[S48]** Anthropic. Rattle language guide. GUIDE.md.

**[S49]** Anthropic. Rattle threat model. THREAT_MODEL.md.

**[S50]** Microsoft Learn. Document-Level Access Control. Azure AI Search / Foundry IQ.

**[S51]** OpenTelemetry. Gen AI. Attribute registry.

**[S52]** Amazon Web Services. Validating CloudTrail log file integrity. CloudTrail User Guide.

**[S53]** Kairose-master. Agent Messaging Architecture. Online monograph, snapshot 79b2b3f (2026).

**[S54]** BotArk contributors. PeerSync: BotArk-to-BotArk messaging. PeerSync design draft, revision 457d758.

**[S55]** A2A project. Agent2Agent (A2A) Protocol Specification. Version 1.0.0.

**[S56]** IETF. The Messaging Layer Security (MLS) Protocol. RFC 9420 (2023).

**[S57]** Z. Garby and A. D. Gordon and D. Sands. The LLMbda Calculus: AI Agents, Conversations, and Information Flow. arXiv:2602.20064 (2026).

**[S58]** P. Y. Zhong et al. RTBAS: Defending LLM Agents Against Prompt Injection and Privacy Leakage. arXiv:2502.08966 (2025).

**[S59]** T. Shi et al. Progent: Securing AI Agents with Privilege Control. arXiv:2504.11703 (2025).

**[S60]** R. Sequeira et al. Agent-Sentry: Bounding LLM Agents via Execution Provenance. arXiv:2603.22868 (2026).

**[S61]** V. Patil et al. The Sum Leaks More Than Its Parts: Compositional Privacy Risks and Mitigations in Multi-Agent Collaboration. arXiv:2509.14284 (2025).

**[S62]** J. Xu et al. Selection-Invariant Communication Compilers for Privacy-Aware Multi-Agent LLM Workflows. arXiv:2609.26076 (2026).

**[S63]** K. Kenthapadi and N. Mishra and K. Nissim. Denials leak information: Simulatable auditing. J. Comput. Syst. Sci. 79, 1322–1340 (2013).

**[S64]** P. Mardziel et al. Dynamic Enforcement of Knowledge-based Security Policies. CSF, 114–128 (2011).

**[S65]** S. Hunt and D. Sands. A Quantale of Information. CSF, 94–108 (2021).

**[S66]** P. Bailis et al. Coordination Avoidance in Database Systems. PVLDB 8(3), 185–196 (2014).

**[S67]** V. Balegas et al. Extending Eventually Consistent Cloud Databases for Enforcing Numeric Invariants. arXiv:1503.09052 (2015).

**[S68]** C. Lee et al. Implementing Linearizability at Large Scale and Low Latency. SOSP (2015).

**[S69]** Y. Yu and P. Manolios and L. Lamport. Model Checking TLA+ Specifications. CHARME (1999).

**[S70]** SQLite. Atomic Commit In SQLite. Technical documentation.

**[S71]** SQLite. Transaction. SQL language documentation.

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
[S07]: https://neurosecurity.net/media/Vance_et_al._2017_MISQ.pdf
[S08]: https://cheatsheetseries.owasp.org/cheatsheets/Transaction_Authorization_Cheat_Sheet.html
[S09]: https://arxiv.org/pdf/2611.19237
[S10]: https://www.rfc-editor.org/rfc/rfc8785.html
[S11]: https://www.rfc-editor.org/rfc/rfc7515.html
[S12]: https://www.rfc-editor.org/rfc/rfc9864.html
[S13]: https://www.rfc-editor.org/rfc/rfc8032.html
[S14]: https://docs.aws.amazon.com/prescriptive-guidance/latest/cloud-design-patterns/transactional-outbox.html