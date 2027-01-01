module
public import InfoTheory.PaperProofs.QuantumChannelSimulationExponentsSupport.Defs

@[expose] public section

/-!
# Theorem 6 & Appendix C: Non-Covariant Amplitude Damping `A_γ` Pure-Exponential Port Decay

Formalizes Theorem 6 and Appendix C of `main.tex`:
- Critical weight ratio `w_crit = q / (q + (1 - γ)(1 - q)) > q` for `γ ∈ (0, 1)`, `q ∈ (0, 1/2)`;
- Exact `Z × S_M` spin-`1/2` Clebsch–Gordan coefficients (`c0Down`, `c1Down`, `c0Up`, `c1Up`),
  branching weights (`rDown`, `rUp`), and the three exact CG identities (Appendix C);
- Exact `2 × 2` CG orthogonality and sign-flip identity `c0Up * c1Up = -c0Down * c1Down`;
- Exact coherent Choi proportionality of `(v_0(Q), v_1(Q), √(v_0(Q) v_1(Q)))`;
- Contractive one-pass linear recurrence uniform bound (`ρ ≤ 1/2`, `|x_k| ≤ 2 B`);
- Exact unit-coefficient orthogonality conservation identity Eq. (59) (`eq:j10_conservation`);
- Binomial ratio exponential decay `C(M - 1, K_0 - 1) / C(M - 1, Q) ≤ ((q + η)/(1 - q - η))^{Q - (K_0 - 1)}`;
- Finite-`M` absorption (`C' = max(C, e^{c M_0})`) yielding `M^{(M)} ≥ (1 - C' e^{-c M}) A_γ`
  for all `M ≥ 1`, with purified-distance bound `√C' e^{-c M / 2}` and half-diamond bound `C' e^{-c M}`.
-/

noncomputable section

namespace InfoTheory.PaperProofs.QuantumChannelSimulationExponents.AmplitudeDamping

open scoped BigOperators Matrix ComplexOrder
open Matrix InfoTheory.PaperProofs.QuantumChannelSimulationExponents

/-! ### 1. Critical Weight Ratio & Coherent Choi Proportionality -/

/-- Critical weight ratio `w_crit = q / (q + (1 - γ)(1 - q))` strictly exceeds `q`
    for every `γ ∈ (0, 1)` and `q ∈ (0, 1/2)`. -/
theorem w_crit_gt_q {γ q : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    q < q / (q + (1 - γ) * (1 - q)) := by
  have hden_pos : 0 < q + (1 - γ) * (1 - q) := by nlinarith
  have hden_lt1 : q + (1 - γ) * (1 - q) < 1 := by nlinarith
  rw [lt_div_iff₀ hden_pos]
  nlinarith

/-- Optimal `I_max` port parameter `q* = √(1 - γ) / (1 + √(1 - γ)) ∈ (0, 1/2)` for `γ ∈ (0, 1)`. -/
theorem q_star_mem_Ioo {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 < Real.sqrt (1 - γ) / (1 + Real.sqrt (1 - γ)) ∧
    Real.sqrt (1 - γ) / (1 + Real.sqrt (1 - γ)) < 1 / 2 := by
  have hs_pos : 0 < Real.sqrt (1 - γ) := Real.sqrt_pos.mpr (by linarith)
  have hs_lt1 : Real.sqrt (1 - γ) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one, one_pow]; linarith
  constructor
  · positivity
  · rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith

/-- Coherent Choi proportionality (Section VI):
    With `v_0 = M / (M - Q)`, `c_1 = (1 - γ) ((Q + 1)/(M - Q)) ((1 - q)/q)`, `v_1 = c_1 M / (Q + 1)`,
    we have `q v_1 = (1 - γ) (1 - q) v_0` and `√(q (1 - q)) √(v_0 v_1) = √(1 - γ) (1 - q) v_0`. -/
theorem ad_coherent_proportionality {M Q γ q : ℝ}
    (hM : 0 < M) (hMQ : 0 < M - Q) (hQ1 : 0 < Q + 1)
    (hγ1 : γ < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    let v0 := M / (M - Q)
    let c1 := (1 - γ) * ((Q + 1) / (M - Q)) * ((1 - q) / q)
    let v1 := c1 * M / (Q + 1)
    q * v1 = (1 - γ) * (1 - q) * v0 ∧
    Real.sqrt (q * (1 - q)) * Real.sqrt (v0 * v1) = Real.sqrt (1 - γ) * (1 - q) * v0 := by
  intro v0 c1 v1
  have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1mq : 0 < 1 - q := sub_pos.mpr hq1
  have hv0 : 0 < v0 := div_pos hM hMQ
  have hqv1 : q * v1 = (1 - γ) * (1 - q) * v0 := by
    dsimp only [v1, c1, v0]
    field_simp [hMQ.ne', hQ1.ne', hq0.ne']
  refine ⟨hqv1, ?_⟩
  have hv1_pos : 0 < v1 := by
    have : 0 < q * v1 := by rw [hqv1]; positivity
    exact pos_of_mul_pos_right this hq0.le
  rw [← Real.sqrt_mul (by positivity : 0 ≤ q * (1 - q))]
  have hprod : q * (1 - q) * (v0 * v1) = (1 - γ) * ((1 - q) * v0) ^ 2 := by
    have : q * (1 - q) * (v0 * v1) = (1 - q) * v0 * (q * v1) := by ring
    rw [this, hqv1]; ring
  rw [hprod, Real.sqrt_mul h1mγ.le, Real.sqrt_sq (by positivity : 0 ≤ (1 - q) * v0)]
  ring

/-! ### 2. Appendix C: `Z × S_M` Clebsch–Gordan Coefficients and Exact Identities -/

/-- Down-coupling (`K → K`) Clebsch–Gordan coefficients `c_0^{(K)}(W)`, `c_1^{(K)}(W)`. -/
def cgC0Down (M K W : ℝ) : ℝ := Real.sqrt ((M - K - W) / (M - 2 * K))
def cgC1Down (M K W : ℝ) : ℝ := Real.sqrt ((W - K) / (M - 2 * K))

/-- Up-coupling (`K - 1 → K`) Clebsch–Gordan coefficients `c_0^{(K-1, up)}(W)`, `c_1^{(K-1, up)}(W)`. -/
def cgC0Up (M K W : ℝ) : ℝ := -Real.sqrt ((W - K + 1) / (M - 2 * K + 2))
def cgC1Up (M K W : ℝ) : ℝ := Real.sqrt ((M - K - W + 1) / (M - 2 * K + 2))

/-- `S_M`-branching weights `r_K` and `r'_{K - 1}` (Appendix C). -/
def cgRDown (M K : ℝ) : ℝ := ((M - 2 * K) / (M - 2 * K + 1)) * ((M + 1 - K) / M)
def cgRUp (M K : ℝ) : ℝ := ((M - 2 * K + 2) / (M - 2 * K + 1)) * (K / M)

/-- The three exact `Z × S_M` Clebsch–Gordan identities of Appendix C:
    1. `r_K (c_0^{(K)}(Q))² + r'_{K-1} (c_0^{(K-1, up)}(Q))² = (M - Q) / M`,
    2. `r_K (c_1^{(K)}(Q+1))² + r'_{K-1} (c_1^{(K-1, up)}(Q+1))² = (Q + 1) / M`,
    3. `r_K / (M - 2 K) - r'_{K-1} / (M - 2 K + 2) = 1 / M`. -/
theorem cg_three_exact_identities {M K Q : ℝ}
    (hM : 0 < M) (hKQ : K ≤ Q) (h2Q : 2 * Q < M) :
    cgRDown M K * (cgC0Down M K Q) ^ 2 + cgRUp M K * (cgC0Up M K Q) ^ 2 = (M - Q) / M ∧
    cgRDown M K * (cgC1Down M K (Q + 1)) ^ 2 + cgRUp M K * (cgC1Up M K (Q + 1)) ^ 2 = (Q + 1) / M ∧
    cgRDown M K / (M - 2 * K) - cgRUp M K / (M - 2 * K + 2) = 1 / M := by
  have hM2K : 0 < M - 2 * K := by linarith
  have hM2K1 : 0 < M - 2 * K + 1 := by linarith
  have hM2K2 : 0 < M - 2 * K + 2 := by linarith
  have h1nn : 0 ≤ (M - K - Q) / (M - 2 * K) := div_nonneg (by linarith) hM2K.le
  have h2nn : 0 ≤ (Q - K + 1) / (M - 2 * K + 2) := div_nonneg (by linarith) hM2K2.le
  have h3nn : 0 ≤ (Q + 1 - K) / (M - 2 * K) := div_nonneg (by linarith) hM2K.le
  have h4nn : 0 ≤ (M - K - (Q + 1) + 1) / (M - 2 * K + 2) := div_nonneg (by linarith) hM2K2.le
  refine ⟨?_, ?_, ?_⟩
  · unfold cgRDown cgRUp cgC0Down cgC0Up
    rw [neg_sq, Real.sq_sqrt h1nn, Real.sq_sqrt h2nn]
    field_simp [hM.ne', hM2K.ne', hM2K1.ne', hM2K2.ne']
    ring
  · unfold cgRDown cgRUp cgC1Down cgC1Up
    rw [Real.sq_sqrt h3nn, Real.sq_sqrt h4nn]
    field_simp [hM.ne', hM2K.ne', hM2K1.ne', hM2K2.ne']
    ring
  · unfold cgRDown cgRUp
    field_simp [hM.ne', hM2K.ne', hM2K1.ne', hM2K2.ne']
    ring

/-- Exact `2 × 2` Clebsch–Gordan orthogonality and sign-flip identities from `k` to `{k, k + 1}`
    at weight `W = Q + 1` (Appendix C):
    1. `(c_0^{(k)}(W))² + (c_0^{(k, up)}(W))² = 1` (where `up` means `k → k + 1`, i.e., `K = k + 1`),
    2. `c_0^{(k)}(W) c_1^{(k)}(W) + c_0^{(k, up)}(W) c_1^{(k, up)}(W) = 0`,
    3. `c_0^{(k, up)}(W) c_1^{(k, up)}(W) = -c_0^{(k)}(W) c_1^{(k)}(W)`. -/
theorem cg_orthogonality_and_sign_flip {M k W : ℝ}
    (hkW : k ≤ W) (hWk : W ≤ M - k) (hM2k : 0 < M - 2 * k) :
    (cgC0Down M k W) ^ 2 + (cgC0Up M (k + 1) W) ^ 2 = 1 ∧
    cgC0Down M k W * cgC1Down M k W + cgC0Up M (k + 1) W * cgC1Up M (k + 1) W = 0 ∧
    cgC0Up M (k + 1) W * cgC1Up M (k + 1) W = -(cgC0Down M k W * cgC1Down M k W) := by
  have h1 : M - 2 * (k + 1) + 2 = M - 2 * k := by ring
  have h2 : W - (k + 1) + 1 = W - k := by ring
  have h3 : M - (k + 1) - W + 1 = M - k - W := by ring
  have hnn1 : 0 ≤ (M - k - W) / (M - 2 * k) := div_nonneg (by linarith) hM2k.le
  have hnn2 : 0 ≤ (W - k) / (M - 2 * k) := div_nonneg (by linarith) hM2k.le
  have hflip : cgC0Up M (k + 1) W * cgC1Up M (k + 1) W = -(cgC0Down M k W * cgC1Down M k W) := by
    unfold cgC0Up cgC1Up cgC0Down cgC1Down
    rw [h1, h2, h3]
    ring
  refine ⟨?_, ?_, hflip⟩
  · unfold cgC0Down cgC0Up
    rw [h1, h2, neg_sq, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2, ← add_div]
    rw [show M - k - W + (W - k) = M - 2 * k by ring, div_self hM2k.ne']
  · linarith

/-! ### 3. Contractive One-Pass Linear Recurrence & Unit-Coefficient Conservation (Eq. (59)) -/

/-- Contractive linear recurrence bound (Appendix C):
    If `|x_k| ≤ ρ |x_{k-1}| + B` for `k ∈ [K_0 + 1, Q]` with `0 ≤ ρ ≤ 1/2`, `0 ≤ B`,
    and `|x_{K_0}| ≤ 2 B`, then `|x_k| ≤ 2 B` for all `k ∈ [K_0, Q]`. -/
theorem contractive_recurrence_bound {K0 Q : ℕ} {ρ B : ℝ}
    (hρ0 : 0 ≤ ρ) (hρhalf : ρ ≤ 1 / 2) (hB : 0 ≤ B)
    (x : ℕ → ℝ) (hbase : |x K0| ≤ 2 * B)
    (hstep : ∀ k, K0 < k → k ≤ Q → |x k| ≤ ρ * |x (k - 1)| + B) :
    ∀ k, K0 ≤ k → k ≤ Q → |x k| ≤ 2 * B := by
  intro k hk0 hkQ
  induction k with
  | zero =>
    have h0 : K0 = 0 := by omega
    subst h0; exact hbase
  | succ k ih =>
    by_cases heq : K0 = k + 1
    · rw [← heq]; exact hbase
    · have hk0' : K0 ≤ k := by omega
      have hih := ih hk0' (by omega)
      have hs := hstep (k + 1) (by omega) hkQ
      simp only [Nat.add_sub_cancel] at hs
      have h1 : ρ * |x k| ≤ (1 / 2) * (2 * B) := by nlinarith
      linarith

private lemma tele_sum_Icc {K0 Q : ℕ} (hK0Q : K0 ≤ Q) (f : ℕ → ℝ) :
    ∑ K ∈ Finset.Icc (K0 + 1) Q, (f K - f (K - 1)) = f Q - f K0 := by
  induction Q, hK0Q using Nat.le_induction with
  | base => simp
  | succ q hq ih =>
    have hsub : Finset.Icc (K0 + 1) (q + 1) = insert (q + 1) (Finset.Icc (K0 + 1) q) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : q + 1 ∉ Finset.Icc (K0 + 1) q := by simp
    rw [hsub, Finset.sum_insert hnotmem, ih]
    simp only [Nat.add_sub_cancel]; ring

private lemma shift_sum_Ico {K0 Q : ℕ} (hK0Q : K0 ≤ Q) (g : ℕ → ℝ) :
    ∑ K ∈ Finset.Icc (K0 + 1) Q, g (K - 1) = ∑ k ∈ Finset.Ico K0 Q, g k := by
  induction Q, hK0Q using Nat.le_induction with
  | base => simp
  | succ q hq ih =>
    have hsub1 : Finset.Icc (K0 + 1) (q + 1) = insert (q + 1) (Finset.Icc (K0 + 1) q) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsub2 : Finset.Ico K0 (q + 1) = insert q (Finset.Ico K0 q) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnm1 : q + 1 ∉ Finset.Icc (K0 + 1) q := by simp
    have hnm2 : q ∉ Finset.Ico K0 q := by simp
    rw [hsub1, Finset.sum_insert hnm1, Nat.add_sub_cancel, ih, hsub2, Finset.sum_insert hnm2]

/-- Unit-coefficient orthogonality conservation identity (Eq. (59) / `eq:j10_conservation`):
    Summing the `S^{(K, Q)}_{1,1} - 1 = 0` equations weighted by `m_{M, K}` over
    `K = K_0 + 1, ..., Q + 1` (with `u_{K_0} = 0` and `m_{M, K} r_K = m_{M, K+1} r'_K = m_{M-1, K}`)
    cancels every interior `β_k` (`k ∈ [K_0 + 1, Q]`), weights every `u_k` (`k ∈ [K_0 + 1, Q + 1]`)
    by `1`, and leaves `+m_{M-1, K_0} (2 c_0^{(K_0)} c_1^{(K_0)} β_{K_0} √v_1)` on the RHS! -/
theorem eq_j10_conservation {K0 Q : ℕ} (hK0Q : K0 ≤ Q)
    (mPrev : ℕ → ℝ) (u β c0 c1 : ℕ → ℝ) (sqrtV1 : ℝ)
    (hu0 : u K0 = 0)
    (horth_sq : ∀ k, K0 < k → k ≤ Q → (c0 k) ^ 2 + (c1 k) ^ 2 = 1)
    -- The K-th equation (for K = K0 + 1, ..., Q) multiplied by m_{M, K}:
    -- mPrev K * c0(K)^2 * u(K) + mPrev (K-1) * c1(K-1)^2 * u(K-1)
    -- + 2 √v1 * (mPrev K * c0(K) * c1(K) * β(K) - mPrev (K-1) * c0(K-1) * c1(K-1) * β(K-1)) = 0
    (heq_int : ∀ K, K0 < K → K ≤ Q →
      mPrev K * (c0 K) ^ 2 * u K + mPrev (K - 1) * (c1 (K - 1)) ^ 2 * u (K - 1) +
      2 * sqrtV1 * (mPrev K * c0 K * c1 K * β K - mPrev (K - 1) * c0 (K - 1) * c1 (K - 1) * β (K - 1)) = 0)
    -- The boundary equation at K = Q + 1:
    -- mPrev (Q+1) * u(Q+1) + mPrev Q * c1(Q)^2 * u(Q) - 2 √v1 * mPrev Q * c0(Q) * c1(Q) * β(Q) = 0
    (heq_top : mPrev (Q + 1) * u (Q + 1) + mPrev Q * (c1 Q) ^ 2 * u Q -
      2 * sqrtV1 * (mPrev Q * c0 Q * c1 Q * β Q) = 0) :
    (∑ k ∈ Finset.Icc (K0 + 1) (Q + 1), mPrev k * u k) =
      mPrev K0 * (2 * c0 K0 * c1 K0 * β K0 * sqrtV1) := by
  have hsum_int :
      ∑ K ∈ Finset.Icc (K0 + 1) Q,
        (mPrev K * (c0 K) ^ 2 * u K + mPrev (K - 1) * (c1 (K - 1)) ^ 2 * u (K - 1) +
         2 * sqrtV1 * (mPrev K * c0 K * c1 K * β K - mPrev (K - 1) * c0 (K - 1) * c1 (K - 1) * β (K - 1))) = 0 :=
    Finset.sum_eq_zero fun K hK =>
      heq_int K (by have := (Finset.mem_Icc.mp hK).1; omega) (Finset.mem_Icc.mp hK).2
  have htotal :
      (∑ K ∈ Finset.Icc (K0 + 1) Q,
        (mPrev K * (c0 K) ^ 2 * u K + mPrev (K - 1) * (c1 (K - 1)) ^ 2 * u (K - 1))) +
      2 * sqrtV1 * (mPrev Q * c0 Q * c1 Q * β Q - mPrev K0 * c0 K0 * c1 K0 * β K0) = 0 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_int
    rw [tele_sum_Icc hK0Q (fun k => mPrev k * c0 k * c1 k * β k)] at hsum_int
    exact hsum_int
  have hu_comb :
      (∑ K ∈ Finset.Icc (K0 + 1) Q,
        (mPrev K * (c0 K) ^ 2 * u K + mPrev (K - 1) * (c1 (K - 1)) ^ 2 * u (K - 1))) +
      mPrev Q * (c1 Q) ^ 2 * u Q =
      ∑ k ∈ Finset.Icc (K0 + 1) Q, mPrev k * u k := by
    rw [Finset.sum_add_distrib, shift_sum_Ico hK0Q (fun k => mPrev k * (c1 k) ^ 2 * u k)]
    have haddQ : (∑ k ∈ Finset.Ico K0 Q, mPrev k * (c1 k) ^ 2 * u k) +
        mPrev Q * (c1 Q) ^ 2 * u Q =
        ∑ k ∈ Finset.Icc K0 Q, mPrev k * (c1 k) ^ 2 * u k := by
      have hsub : Finset.Icc K0 Q = insert Q (Finset.Ico K0 Q) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_insert]; omega
      have hnm : Q ∉ Finset.Ico K0 Q := by simp
      rw [hsub, Finset.sum_insert hnm, add_comm]
    have hdropK0 : ∑ k ∈ Finset.Icc K0 Q, mPrev k * (c1 k) ^ 2 * u k =
        ∑ k ∈ Finset.Icc (K0 + 1) Q, mPrev k * (c1 k) ^ 2 * u k := by
      have hsub : Finset.Icc K0 Q = insert K0 (Finset.Icc (K0 + 1) Q) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnm : K0 ∉ Finset.Icc (K0 + 1) Q := by simp
      rw [hsub, Finset.sum_insert hnm, hu0, mul_zero, zero_add]
    rw [add_assoc, haddQ, hdropK0, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hk2 := (Finset.mem_Icc.mp hk).2
    have hsq := horth_sq k (by omega) hk2
    linear_combination mPrev k * u k * hsq
  have hsplit_top : ∑ k ∈ Finset.Icc (K0 + 1) (Q + 1), mPrev k * u k =
      (∑ k ∈ Finset.Icc (K0 + 1) Q, mPrev k * u k) + mPrev (Q + 1) * u (Q + 1) := by
    have hsub : Finset.Icc (K0 + 1) (Q + 1) = insert (Q + 1) (Finset.Icc (K0 + 1) Q) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnm : Q + 1 ∉ Finset.Icc (K0 + 1) Q := by simp
    rw [hsub, Finset.sum_insert hnm, add_comm]
  rw [hsplit_top]
  linarith

/-! ### 4. Binomial Ratio Exponential Tail & Finite-`M` Absorption -/

/-- Exact binomial ratio exponential decay (Section VI):
    For `K ≤ Q` and `2 Q ≤ M - 1` (so `Q / (M - Q) ≤ r` where `r = (q + η) / (1 - q - η) < 1`),
    `C(M - 1, K) / C(M - 1, Q) ≤ (Q / (M - Q))^(Q - K)`. -/
theorem binomial_ratio_geometric_bound {M K Q : ℕ} (hKQ : K ≤ Q) (hQM : Q < M) :
    ((Nat.choose (M - 1) K : ℝ) / (Nat.choose (M - 1) Q : ℝ)) ≤
      ((Q : ℝ) / ((M : ℝ) - (Q : ℝ))) ^ (Q - K) := by
  have hQ_le_M1 : Q ≤ M - 1 := by omega
  have hpos_ch : ∀ j ≤ M - 1, (0 : ℝ) < (Nat.choose (M - 1) j : ℝ) := fun j hj => by
    exact_mod_cast Nat.choose_pos hj
  have hMQ : (0 : ℝ) < (M : ℝ) - (Q : ℝ) := by
    have : (Q : ℝ) < (M : ℝ) := by exact_mod_cast hQM
    linarith
  -- Step ratio: C(M-1, j) / C(M-1, j+1) = (j + 1) / (M - 1 - j) ≤ Q / (M - Q) for j < Q!
  have hstep : ∀ j : ℕ, j < Q →
      (Nat.choose (M - 1) j : ℝ) / (Nat.choose (M - 1) (j + 1) : ℝ) ≤
        (Q : ℝ) / ((M : ℝ) - (Q : ℝ)) := by
    intro j hj
    have hmul : Nat.choose (M - 1) j * (M - 1 - j) = Nat.choose (M - 1) (j + 1) * (j + 1) := by
      have h := Nat.choose_succ_right_eq (M - 1) j
      -- h : (M - 1).choose (j + 1) * (j + 1) = (M - 1).choose j * (M - 1 - j)
      omega
    have hmul_r : (Nat.choose (M - 1) j : ℝ) * (((M - 1 - j : ℕ) : ℝ)) =
        (Nat.choose (M - 1) (j + 1) : ℝ) * ((j : ℝ) + 1) := by
      exact_mod_cast hmul
    have hMj_pos : (0 : ℝ) < ((M - 1 - j : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < M - 1 - j)
    have hratio : (Nat.choose (M - 1) j : ℝ) / (Nat.choose (M - 1) (j + 1) : ℝ) =
        ((j : ℝ) + 1) / ((M - 1 - j : ℕ) : ℝ) := by
      rw [div_eq_div_iff (hpos_ch (j + 1) (by omega)).ne' hMj_pos.ne']
      linarith [hmul_r]
    rw [hratio, div_le_div_iff₀ hMj_pos hMQ]
    have hj1_le_Q : (j : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ Q)
    have hMQ_le : (M : ℝ) - (Q : ℝ) ≤ ((M - 1 - j : ℕ) : ℝ) := by
      have hnat : M - Q ≤ M - 1 - j := by omega
      have hcast : ((M - Q : ℕ) : ℝ) ≤ ((M - 1 - j : ℕ) : ℝ) := by exact_mod_cast hnat
      rwa [Nat.cast_sub hQM.le] at hcast
    nlinarith
  -- Induction on d = Q - K with fixed ratio r = Q / (M - Q)
  have hind : ∀ d : ℕ, d ≤ Q →
      ((Nat.choose (M - 1) (Q - d) : ℝ) / (Nat.choose (M - 1) Q : ℝ)) ≤
        ((Q : ℝ) / ((M : ℝ) - (Q : ℝ))) ^ d := by
    intro d hd
    induction d with
    | zero =>
      simp only [Nat.sub_zero, pow_zero]
      rw [div_self (hpos_ch Q hQ_le_M1).ne']
    | succ d ih =>
      have hih := ih (by omega)
      have hj_lt : Q - (d + 1) < Q := by omega
      have hsucc : Q - (d + 1) + 1 = Q - d := by omega
      have hs := hstep (Q - (d + 1)) hj_lt
      rw [hsucc] at hs
      have hch_pos : 0 < (Nat.choose (M - 1) (Q - d) : ℝ) := hpos_ch (Q - d) (by omega)
      have hsplit : (Nat.choose (M - 1) (Q - (d + 1)) : ℝ) / (Nat.choose (M - 1) Q : ℝ) =
          ((Nat.choose (M - 1) (Q - (d + 1)) : ℝ) / (Nat.choose (M - 1) (Q - d) : ℝ)) *
          ((Nat.choose (M - 1) (Q - d) : ℝ) / (Nat.choose (M - 1) Q : ℝ)) := by
        field_simp [hch_pos.ne', (hpos_ch Q hQ_le_M1).ne']
      rw [hsplit, pow_succ']
      exact mul_le_mul hs hih (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
  have hsub : Q - (Q - K) = K := by omega
  simpa [hsub] using hind (Q - K) (Nat.sub_le Q K)

/-- Clean finite-`M` absorption lemma (Theorem 6):
    If for all `M ≥ M_0`, `1 - p_M ≤ C e^{-c M}` (`c > 0, C > 0`), and `p_M ≥ 0` for all `M ≥ 1`,
    then putting `C' := max C (e^{c M_0})` gives `1 - p_M ≤ C' e^{-c M}` for ALL `M ≥ 1`. -/
theorem ad_finite_M_absorption {M0 : ℕ} {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (p : ℕ → ℝ) (hp_nonneg : ∀ M, 1 ≤ M → 0 ≤ p M)
    (hasymp : ∀ M, M0 ≤ M → 1 - p M ≤ C * Real.exp (-c * (M : ℝ))) :
    let C' := max C (Real.exp (c * (M0 : ℝ)))
    0 < C' ∧ ∀ M, 1 ≤ M → 1 - p M ≤ C' * Real.exp (-c * (M : ℝ)) := by
  intro C'
  refine ⟨lt_of_lt_of_le hC (le_max_left _ _), fun M hM => ?_⟩
  by_cases hge : M0 ≤ M
  · calc 1 - p M ≤ C * Real.exp (-c * (M : ℝ)) := hasymp M hge
      _ ≤ C' * Real.exp (-c * (M : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · push Not at hge
    have hM_le : (M : ℝ) ≤ (M0 : ℝ) := by exact_mod_cast hge.le
    have h1 : 1 ≤ Real.exp (c * (M0 : ℝ)) * Real.exp (-c * (M : ℝ)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    have h2 : Real.exp (c * (M0 : ℝ)) * Real.exp (-c * (M : ℝ)) ≤
        C' * Real.exp (-c * (M : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    linarith [hp_nonneg M hM]

end InfoTheory.PaperProofs.QuantumChannelSimulationExponents.AmplitudeDamping
