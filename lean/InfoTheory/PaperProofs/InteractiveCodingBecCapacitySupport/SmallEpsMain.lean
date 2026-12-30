import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.SmallEpsBobDropAvg
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.SmallEpsAch

open Filter Set
open scoped BigOperators Classical Topology

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

/-! ### Theorem 3 (`thm:small-eps-converse`) and Corollary 1 (`cor:small-eps-scaling`) -/

/-- **Yao's principle:** any private-coin simulation succeeding on `treeProtocol T` with error `≤ δ`
contains a deterministic `OrderedStrategy` with average tree error `≤ δ`. -/
theorem agreesAt_exists_orderedStrategy {T N : ℕ} {ε δ : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (h : AgreesAt ε hε hε' T N δ) :
    ∃ strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N,
      avgTreeError strat ε hε hε' ≤ δ := by
  obtain ⟨s, hs⟩ := h
  -- Average `avgTreeError (s.fixed a b)` over `(a, b) ~ s.aliceLaw × s.bobLaw`:
  have havg_eq :
      ∑ a : Fin s.aliceTapes, ∑ b : Fin s.bobTapes,
        s.aliceLaw.pmf a * s.bobLaw.pmf b * avgTreeError (s.fixed a b) ε hε hε' =
      distExpect (treeLaw T) (fun xy => s.error ε hε hε' (treeProtocol T) xy.1 xy.2) := by
    unfold avgTreeError
    simp_rw [distExpect_jointLaw_eq_maskExpect hε hε']
    have hrhs : distExpect (treeLaw T) (fun xy => s.error ε hε hε' (treeProtocol T) xy.1 xy.2) =
        ∑ xy : TreeInput T 0 × TreeInput T 1, (treeLaw T).pmf xy *
          ∑ a : Fin s.aliceTapes, ∑ b : Fin s.bobTapes, s.aliceLaw.pmf a * s.bobLaw.pmf b *
            maskExpect ε hε hε' (fun e =>
              if (s.fixed a b).outputs xy.1 xy.2 e =
                 ((treeProtocol T).transcript xy.1 xy.2, (treeProtocol T).transcript xy.1 xy.2)
              then (0 : ℝ) else 1) := by
      unfold distExpect PrivateSimulation.error; rfl
    rw [hrhs]
    trans (∑ a : Fin s.aliceTapes, ∑ b : Fin s.bobTapes, ∑ xy : TreeInput T 0 × TreeInput T 1,
        (treeLaw T).pmf xy * (s.aliceLaw.pmf a * s.bobLaw.pmf b *
          maskExpect ε hε hε' (fun e =>
            if (s.fixed a b).outputs xy.1 xy.2 e =
               ((treeProtocol T).transcript xy.1 xy.2, (treeProtocol T).transcript xy.1 xy.2)
            then (0 : ℝ) else 1)))
    · apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      unfold distExpect maskExpect
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro xy _
      apply Finset.sum_congr rfl; intro e _; ring
    · rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext b; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro xy _
      rw [Finset.sum_comm, Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
      rw [Finset.mul_sum]
  have havg_le :
      ∑ a : Fin s.aliceTapes, ∑ b : Fin s.bobTapes,
        s.aliceLaw.pmf a * s.bobLaw.pmf b * avgTreeError (s.fixed a b) ε hε hε' ≤ δ := by
    rw [havg_eq]
    exact (distExpect_mono (treeLaw T) (fun xy => hs xy.1 xy.2)).trans (distExpect_const _ δ).le
  by_contra hno; push Not at hno
  have hgt : δ < ∑ a : Fin s.aliceTapes, ∑ b : Fin s.bobTapes,
      s.aliceLaw.pmf a * s.bobLaw.pmf b * avgTreeError (s.fixed a b) ε hε hε' := by
    have hsum1 : ∑ a : Fin s.aliceTapes, ∑ b : Fin s.bobTapes, s.aliceLaw.pmf a * s.bobLaw.pmf b = 1 := by
      simp_rw [← Finset.mul_sum, s.bobLaw.sum_one, mul_one, s.aliceLaw.sum_one]
    have hpos_ex : ∃ a : Fin s.aliceTapes, ∃ b : Fin s.bobTapes, 0 < s.aliceLaw.pmf a * s.bobLaw.pmf b := by
      by_contra hall; push Not at hall
      have h0 : ∑ a : Fin s.aliceTapes, ∑ b : Fin s.bobTapes, s.aliceLaw.pmf a * s.bobLaw.pmf b ≤ 0 :=
        Finset.sum_nonpos fun a _ => Finset.sum_nonpos fun b _ => hall a b
      linarith
    obtain ⟨a0, b0, hpos0⟩ := hpos_ex
    calc δ = ∑ a : Fin s.aliceTapes, ∑ b : Fin s.bobTapes, s.aliceLaw.pmf a * s.bobLaw.pmf b * δ := by
            simp_rw [← Finset.sum_mul, hsum1, one_mul]
      _ < ∑ a : Fin s.aliceTapes, ∑ b : Fin s.bobTapes,
            s.aliceLaw.pmf a * s.bobLaw.pmf b * avgTreeError (s.fixed a b) ε hε hε' := by
            apply Finset.sum_lt_sum
            · intro a _; apply Finset.sum_le_sum; intro b _
              exact mul_le_mul_of_nonneg_left (hno (s.fixed a b)).le (mul_nonneg (s.aliceLaw.nonneg a) (s.bobLaw.nonneg b))
            · refine ⟨a0, Finset.mem_univ _, Finset.sum_lt_sum ?_ ⟨b0, Finset.mem_univ _, ?_⟩⟩
              · intro b _
                exact mul_le_mul_of_nonneg_left (hno (s.fixed a0 b)).le (mul_nonneg (s.aliceLaw.nonneg a0) (s.bobLaw.nonneg b))
              · exact mul_lt_mul_of_pos_left (hno (s.fixed a0 b0)) hpos0
  linarith

/-- Elementary bound: `binaryEntropy 0.0025 ≤ 0.03`. -/
private theorem binaryEntropy_0025_le : binaryEntropy (0.0025 : ℝ) ≤ 0.03 := by
  unfold binaryEntropy negPLogP log2
  have h1 : ¬ ((0.0025 : ℝ) ≤ 0) := by norm_num
  have h2 : ¬ ((1 - 0.0025 : ℝ) ≤ 0) := by norm_num
  rw [ite_eq_right h1, ite_eq_right h2]
  have hlog2_ge : (0.69 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  -- `-logb 2 0.0025 = logb 2 400 ≤ 9` (since `400 ≤ 2^9 = 512`):
  have h400 : Real.logb 2 (400 : ℝ) ≤ 9 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]; norm_num
  have hterm1 : -((0.0025 : ℝ) * (Real.log 0.0025 / Real.log 2)) ≤ 0.0225 := by
    rw [← Real.logb]
    have heq : Real.logb 2 (0.0025 : ℝ) = -Real.logb 2 400 := by
      rw [show (0.0025 : ℝ) = (400 : ℝ)⁻¹ by norm_num, Real.logb_inv]
    rw [heq]; linarith
  -- `-(0.9975 * logb 2 0.9975) = 0.9975 * log(1/0.9975) / log 2 ≤ 0.9975 * (1/0.9975 - 1) / 0.69 = 0.0025 / 0.69 ≤ 0.005`:
  have hterm2 : -((1 - (0.0025 : ℝ)) * (Real.log (1 - 0.0025) / Real.log 2)) ≤ 0.005 := by
    rw [← Real.logb]
    have heq : -Real.logb 2 (1 - (0.0025 : ℝ)) = Real.log (1 / (1 - (0.0025 : ℝ))) / Real.log 2 := by
      conv_lhs => rw [Real.logb, show (1 - (0.0025 : ℝ)) = (1 / (1 - (0.0025 : ℝ)))⁻¹ by norm_num, Real.log_inv]
      ring
    have hlog_le : Real.log (1 / (1 - (0.0025 : ℝ))) ≤ 1 / (1 - (0.0025 : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdiv : Real.log (1 / (1 - (0.0025 : ℝ))) / Real.log 2 ≤ (1 / (1 - (0.0025 : ℝ)) - 1) / 0.69 := by
      calc Real.log (1 / (1 - (0.0025 : ℝ))) / Real.log 2
          ≤ (1 / (1 - (0.0025 : ℝ)) - 1) / Real.log 2 := div_le_div_of_nonneg_right hlog_le hlog2_pos.le
        _ ≤ (1 / (1 - (0.0025 : ℝ)) - 1) / 0.69 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog2_ge
    nlinarith [heq, hdiv]
  linarith

/-- Elementary bound: `binaryEntropy 0.20 ≤ 0.734`. -/
private theorem binaryEntropy_020_le' : binaryEntropy (0.20 : ℝ) ≤ 0.734 := by
  unfold binaryEntropy negPLogP log2
  have h1 : ¬ ((0.20 : ℝ) ≤ 0) := by norm_num
  have h2 : ¬ ((1 - 0.20 : ℝ) ≤ 0) := by norm_num
  rw [ite_eq_right h1, ite_eq_right h2, ← Real.logb, ← Real.logb]
  have h5 : Real.logb 2 (5 : ℝ) ≤ 7 / 3 := by
    have hpow : (5 : ℝ) ^ (3 : ℕ) ≤ (2 : ℝ) ^ (7 : ℕ) := by norm_num
    have hlog : (3 : ℝ) * Real.logb 2 5 ≤ 7 := by
      rw [show (3 : ℝ) * Real.logb 2 5 = Real.logb 2 ((5 : ℝ) ^ (3 : ℕ)) by rw [Real.logb_pow]; norm_num,
          show (7 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (7 : ℕ)) by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num]
      exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow
    linarith
  have h54 : Real.logb 2 (5 / 4 : ℝ) ≤ 1 / 3 := by
    rw [Real.logb_div (by norm_num) (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
        Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; linarith
  have heq1 : Real.logb 2 (0.20 : ℝ) = -Real.logb 2 5 := by
    rw [show (0.20 : ℝ) = (5 : ℝ)⁻¹ by norm_num, Real.logb_inv]
  have heq2 : Real.logb 2 (1 - (0.20 : ℝ)) = -Real.logb 2 (5 / 4) := by
    rw [show (1 - (0.20 : ℝ)) = (5 / 4 : ℝ)⁻¹ by norm_num, Real.logb_inv]
  rw [heq1, heq2]; linarith

/-- Elementary bound: for `M ≥ 100`, `Real.logb 2 (1.01 * M) ≤ 0.1 * M`. -/
private theorem logb_two_101_le {M : ℝ} (hM : 100 ≤ M) : Real.logb 2 (1.01 * M) ≤ 0.1 * M := by
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith)]
  -- `2^(0.1 * M) = exp(x) ≥ 1 + x + x^2/2 + x^3/6 + x^4/24` where `x = 0.1 * M * log 2 ≥ 0.069 * M ≥ 6.9`!
  set x : ℝ := 0.1 * M * Real.log 2
  have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hx : 0.069 * M ≤ x := by dsimp only [x]; nlinarith
  have hexp : (2 : ℝ) ^ (0.1 * M) = Real.exp x := by
    dsimp only [x]; rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf
  rw [hexp]
  have hpoly : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
    have h := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ x) 5
    simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
  have hx0 : 0 ≤ x := by linarith
  have hx2 : (0.069 * M) ^ 2 ≤ x ^ 2 := by nlinarith
  have hx3 : (0.069 * M) ^ 3 ≤ x ^ 3 := by
    calc (0.069 * M) ^ 3 = (0.069 * M) ^ 2 * (0.069 * M) := by ring
      _ ≤ x ^ 2 * x := mul_le_mul hx2 hx (by linarith) (by positivity)
      _ = x ^ 3 := by ring
  have hx4 : (0.069 * M) ^ 4 ≤ x ^ 4 := by
    calc (0.069 * M) ^ 4 = (0.069 * M) ^ 3 * (0.069 * M) := by ring
      _ ≤ x ^ 3 * x := mul_le_mul hx3 hx (by linarith) (by positivity)
      _ = x ^ 4 := by ring
  have hM2 : 100 * M ≤ M ^ 2 := by nlinarith
  have hM3 : 10000 * M ≤ M ^ 3 := by nlinarith
  have hM4 : 1000000 * M ≤ M ^ 4 := by nlinarith
  nlinarith

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 2000 in
/-- **Theorem 3 (`thm:small-eps-converse`):**
There exists an absolute constant `ε₀ > 0` such that for all `ε ∈ (0, ε₀)` (with `ε ≤ 1`),
`privateCapacity ε ≤ 1 - ε - 5e-4 * ε * log₂(1 / ε)`. -/
theorem small_eps_non_feedback_converse :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, (hε0 : 0 < ε) → (hε_le1 : ε ≤ 1) → ε < ε₀ →
      privateCapacity ε hε0.le hε_le1 ≤ 1 - ε - (5e-4 : ℝ) * ε * Real.logb 2 (1 / ε) := by
  have h2_4 : (10 : ℝ) < (2 : ℝ) ^ (4 : ℕ) := by norm_num
  have h2_4_100 : (2 : ℝ) ^ (4 : ℕ) ≤ (2 : ℝ) ^ (100 : ℕ) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  have h2_100_ge : (10 : ℝ) < (2 : ℝ) ^ (100 : ℕ) := lt_of_lt_of_le h2_4 h2_4_100
  have hε0_lt_10 : ((2 : ℝ) ^ (100 : ℕ))⁻¹ < 1 / 10 := by
    rw [one_div]; exact inv_strictAnti₀ (by norm_num) h2_100_ge
  refine ⟨((2 : ℝ) ^ (100 : ℕ))⁻¹, by positivity, ?_⟩
  intro ε hε0 hε_le1 hε1
  have hε_small : ε < ((2 : ℝ) ^ (100 : ℕ))⁻¹ := hε1
  have hε10 : ε < 1 / 10 := lt_trans hε_small hε0_lt_10
  have hε_lt1 : ε < 1 := by linarith
  set c0 : ℝ := 5e-4
  set M : ℝ := Real.logb 2 (1 / ε)
  have hM_ge : 100 ≤ M := by
    dsimp only [M]
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    have hpow : (2 : ℝ) ^ (100 : ℝ) = (2 : ℝ) ^ (100 : ℕ) := Real.rpow_natCast 2 100
    rw [hpow, one_div]
    have hinv := (inv_lt_inv₀ (by positivity) hε0).mpr hε_small
    rw [inv_inv] at hinv; exact hinv.le
  -- `ε * M ≤ 3 * √ε ≤ 3 * 2^(-50) < 10^(-14)`:
  have hMε_le : ε * M ≤ (1e-14 : ℝ) := by
    have h1 : ε * M ≤ 3 * Real.sqrt ε := by
      have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
      have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have hl1 : Real.log (1 / Real.sqrt ε) ≤ 1 / Real.sqrt ε := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt ε)]
      have hl2 : Real.log (1 / ε) = 2 * Real.log (1 / Real.sqrt ε) := by
        rw [show 1 / ε = (1 / Real.sqrt ε) ^ (2 : ℕ) by rw [div_pow, one_pow, Real.sq_sqrt hε0.le]]
        rw [Real.log_pow]; norm_num
      have hl3 : M ≤ 2 / (0.69 * Real.sqrt ε) := by
        dsimp only [M]; rw [Real.logb, hl2]
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        calc 2 * Real.log (1 / Real.sqrt ε) / Real.log 2
            ≤ 2 * (1 / Real.sqrt ε) / Real.log 2 := div_le_div_of_nonneg_right (by linarith) hlog2_pos.le
          _ ≤ 2 * (1 / Real.sqrt ε) / 0.69 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hlog2
          _ = 2 / (0.69 * Real.sqrt ε) := by ring
      calc ε * M ≤ ε * (2 / (0.69 * Real.sqrt ε)) := mul_le_mul_of_nonneg_left hl3 hε0.le
        _ = (2 / 0.69) * Real.sqrt ε := by
            have hsq := Real.mul_self_sqrt hε0.le
            field_simp [hsq_pos.ne']
            nlinarith
        _ ≤ 3 * Real.sqrt ε := by nlinarith
    have hsq_le : Real.sqrt ε ≤ ((2 : ℝ) ^ (50 : ℕ))⁻¹ := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      calc ε ≤ ((2 : ℝ) ^ (100 : ℕ))⁻¹ := hε_small.le
        _ = (((2 : ℝ) ^ (50 : ℕ))⁻¹) ^ 2 := by rw [inv_pow, ← pow_mul]
    have h2_50 : (3 : ℝ) * ((2 : ℝ) ^ (50 : ℕ))⁻¹ ≤ 1e-14 := by norm_num
    linarith
  have hMε_pos : 0 < ε * M := mul_pos hε0 (by linarith)
  have hM2ε : M ^ 2 * ε ≤ 1e-10 := by
    have hq4 : 0 < Real.sqrt (Real.sqrt ε) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hε0)
    have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hl : Real.log (1 / Real.sqrt (Real.sqrt ε)) ≤ 1 / Real.sqrt (Real.sqrt ε) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt (Real.sqrt ε))]
    have hpow4 : 1 / ε = (1 / Real.sqrt (Real.sqrt ε)) ^ (4 : ℕ) := by
      rw [div_pow, one_pow]
      have : Real.sqrt (Real.sqrt ε) ^ (4 : ℕ) = ε := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg ε), Real.sq_sqrt hε0.le]
      rw [this]
    have hl4 : Real.log (1 / ε) = 4 * Real.log (1 / Real.sqrt (Real.sqrt ε)) := by
      rw [hpow4, Real.log_pow]; norm_num
    have hM6 : M ≤ 6 / Real.sqrt (Real.sqrt ε) := by
      dsimp only [M]; rw [Real.logb, hl4]
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      calc 4 * Real.log (1 / Real.sqrt (Real.sqrt ε)) / Real.log 2
          ≤ 4 * (1 / Real.sqrt (Real.sqrt ε)) / Real.log 2 := div_le_div_of_nonneg_right (by linarith) hlog2_pos.le
        _ ≤ 4 * (1 / Real.sqrt (Real.sqrt ε)) / 0.69 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hlog2
        _ = (4 / 0.69) / Real.sqrt (Real.sqrt ε) := by ring
        _ ≤ 6 / Real.sqrt (Real.sqrt ε) := div_le_div_of_nonneg_right (by norm_num) hq4.le
    have hM2 : M ^ 2 ≤ 36 / Real.sqrt ε := by
      have hsq_le_sq : M ^ 2 ≤ (6 / Real.sqrt (Real.sqrt ε)) ^ 2 :=
        sq_le_sq' (by linarith [hM_ge, show (0 : ℝ) < 6 / Real.sqrt (Real.sqrt ε) by positivity]) hM6
      calc M ^ 2 ≤ (6 / Real.sqrt (Real.sqrt ε)) ^ 2 := hsq_le_sq
        _ = 36 / Real.sqrt ε := by rw [div_pow, Real.sq_sqrt (Real.sqrt_nonneg ε)]; norm_num
    have hsq_le : Real.sqrt ε ≤ ((2 : ℝ) ^ (50 : ℕ))⁻¹ := by
      rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      calc ε ≤ ((2 : ℝ) ^ (100 : ℕ))⁻¹ := hε_small.le
        _ = (((2 : ℝ) ^ (50 : ℕ))⁻¹) ^ 2 := by rw [inv_pow, ← pow_mul]
    calc M ^ 2 * ε ≤ (36 / Real.sqrt ε) * ε := mul_le_mul_of_nonneg_right hM2 hε0.le
      _ = 36 * Real.sqrt ε := by
          have hsq := Real.mul_self_sqrt hε0.le
          field_simp [(Real.sqrt_pos.mpr hε0).ne']
          nlinarith
      _ ≤ 36 * ((2 : ℝ) ^ (50 : ℕ))⁻¹ := by linarith
      _ ≤ 1e-10 := by norm_num
  -- To prove `privateCapacity ε ≤ 1 - ε - c0 * ε * M`, use `csSup_le`:
  unfold privateCapacity
  apply csSup_le (Set.insert_nonempty 0 _)
  intro R hR
  rcases hR with rfl | hach
  · dsimp only [c0]; linarith
  -- Suppose for contradiction that `1 - ε - c0 * ε * M < R`!
  by_contra hgt; push Not at hgt
  have hR_pos : 0 < R := hach.1.1
  have hR_le1 : R ≤ 1 := hach.1.2
  -- Fix `L = 2 * ⌈M⌉₊`:
  set L : ℕ := 2 * Nat.ceil M
  have hLeven : Even L := ⟨Nat.ceil M, by dsimp only [L]; ring⟩
  have hL_ge200 : 200 ≤ L := by
    have hceil : 100 ≤ Nat.ceil M := by exact_mod_cast le_trans hM_ge (Nat.le_ceil M)
    dsimp only [L]; omega
  have hL_ge2 : 2 ≤ L := by omega
  have hL_lo : 2 * M ≤ (L : ℝ) := by
    dsimp only [L]; push_cast; linarith [Nat.le_ceil M]
  have hL_hi : (L : ℝ) ≤ 2.02 * M := by
    have hlt : (Nat.ceil M : ℝ) < M + 1 := Nat.ceil_lt_add_one (by linarith)
    dsimp only [L]; push_cast; linarith
  have hL_half : ((L / 2 : ℕ) : ℝ) = (L : ℝ) / 2 := by
    dsimp only [L]; rw [Nat.mul_div_right _ (by norm_num)]; push_cast; ring
  have h2Lε : 2 * (L : ℝ) * ε < 1e-10 := by nlinarith
  have h2Lε_lt1 : 2 * (L : ℝ) * ε < 1 := by linarith
  -- Choose `δ > 0` tiny (`δ ≤ 1e-6 * ε * M` and `binaryEntropy δ ≤ 1e-6 * ε * M` and `δ ≤ 1/2`):
  -- Even simpler: since `h(δ) → 0` as `δ → 0+`, pick `δ = min (1 / 2) ((1e-6 * ε * M) ^ 2 / 10)`?
  -- Wait: for `0 < δ ≤ 1/2`, `binaryEntropy δ ≤ 2 * √δ` (or `binaryEntropy δ = -δ log_2 δ - (1-δ) log_2(1-δ) ≤ 3 * √δ + 2 * δ ≤ 5 * √δ`!).
  set δ : ℝ := (1e-8 * ε * M) ^ 2
  have hδ0 : 0 < δ := by positivity
  have hδ_le_half : δ ≤ 1 / 2 := by dsimp only [δ]; nlinarith
  have hδ_tiny : δ ≤ 1e-8 * ε * M := by dsimp only [δ]; nlinarith
  have hbinδ_tiny : binaryEntropy δ ≤ 1e-7 * ε * M := by
    unfold binaryEntropy negPLogP log2
    rw [ite_eq_right (not_le.mpr hδ0), ite_eq_right (not_le.mpr (by linarith : (0 : ℝ) < 1 - δ)), ← Real.logb, ← Real.logb]
    have ht1 : -(δ * Real.logb 2 δ) ≤ 3 * Real.sqrt δ := by
      have heq : Real.logb 2 δ = -Real.logb 2 (1 / δ) := by
        rw [one_div, Real.logb_inv, neg_neg]
      rw [show -(δ * Real.logb 2 δ) = δ * Real.logb 2 (1 / δ) by rw [heq]; ring]
      have hsq_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
      have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have hl1 : Real.log (1 / Real.sqrt δ) ≤ 1 / Real.sqrt δ := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt δ)]
      have hl2 : Real.log (1 / δ) = 2 * Real.log (1 / Real.sqrt δ) := by
        rw [show 1 / δ = (1 / Real.sqrt δ) ^ (2 : ℕ) by rw [div_pow, one_pow, Real.sq_sqrt hδ0.le]]
        rw [Real.log_pow]; norm_num
      have hl3 : Real.logb 2 (1 / δ) ≤ 2 / (0.69 * Real.sqrt δ) := by
        rw [Real.logb, hl2]
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        calc 2 * Real.log (1 / Real.sqrt δ) / Real.log 2
            ≤ 2 * (1 / Real.sqrt δ) / Real.log 2 := div_le_div_of_nonneg_right (by linarith) hlog2_pos.le
          _ ≤ 2 * (1 / Real.sqrt δ) / 0.69 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hlog2
          _ = 2 / (0.69 * Real.sqrt δ) := by ring
      calc δ * Real.logb 2 (1 / δ) ≤ δ * (2 / (0.69 * Real.sqrt δ)) := mul_le_mul_of_nonneg_left hl3 hδ0.le
        _ = (2 / 0.69) * Real.sqrt δ := by
            have hsq := Real.mul_self_sqrt hδ0.le
            field_simp [hsq_pos.ne']
            nlinarith
        _ ≤ 3 * Real.sqrt δ := by nlinarith
    have ht2 : -((1 - δ) * Real.logb 2 (1 - δ)) ≤ 2 * δ := by
      have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have h1d_pos : 0 < 1 - δ := by linarith
      have heq : -Real.logb 2 (1 - δ) = Real.log (1 / (1 - δ)) / Real.log 2 := by
        conv_lhs => rw [Real.logb, show (1 - δ) = (1 / (1 - δ))⁻¹ by field_simp [h1d_pos.ne'], Real.log_inv]
        ring
      have hlog_le : Real.log (1 / (1 - δ)) ≤ 1 / (1 - δ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos one_pos h1d_pos)
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hdiv : Real.log (1 / (1 - δ)) / Real.log 2 ≤ (1 / (1 - δ) - 1) / 0.69 := by
        calc Real.log (1 / (1 - δ)) / Real.log 2
            ≤ (1 / (1 - δ) - 1) / Real.log 2 := div_le_div_of_nonneg_right hlog_le hlog2_pos.le
          _ ≤ (1 / (1 - δ) - 1) / 0.69 := div_le_div_of_nonneg_left (by
              have : 1 ≤ 1 / (1 - δ) := one_le_div h1d_pos |>.mpr (by linarith); linarith) (by norm_num) hlog2
      have hmul : (1 - δ) * (1 / (1 - δ) - 1) = δ := by field_simp [h1d_pos.ne']; ring
      have hmul2 : (1 - δ) * ((1 / (1 - δ) - 1) / 0.69) = δ / 0.69 := by rw [← mul_div_assoc, hmul]
      have hstep : (1 - δ) * (-Real.logb 2 (1 - δ)) ≤ (1 - δ) * ((1 / (1 - δ) - 1) / 0.69) :=
        mul_le_mul_of_nonneg_left (by linarith [heq, hdiv]) h1d_pos.le
      rw [hmul2] at hstep
      have hdiv2 : δ / 0.69 ≤ 2 * δ := by rw [div_le_iff₀ (by norm_num)]; linarith only [hδ0]
      have hneg : -((1 - δ) * Real.logb 2 (1 - δ)) = (1 - δ) * (-Real.logb 2 (1 - δ)) := by ring
      linarith only [hneg, hstep, hdiv2]
    have hsq : Real.sqrt δ = 1e-8 * ε * M := Real.sqrt_sq (by positivity)
    linarith
  -- From `PrivateAchievable ε R`, pick a huge even `T`!
  obtain ⟨T₀, hT₀⟩ := hach.2 δ hδ0
  set T : ℕ := 2 * (max T₀ (Nat.ceil (1e10 * (L : ℝ) / (ε * M)) + 1000))
  have hTev : Even T := ⟨max T₀ (Nat.ceil (1e10 * (L : ℝ) / (ε * M)) + 1000), by dsimp only [T]; ring⟩
  have hT_ge : T ≥ T₀ := by dsimp only [T]; omega
  have hT_huge : 1e10 * (L : ℝ) / (ε * M) ≤ (T : ℝ) := by
    have h1 : Nat.ceil (1e10 * (L : ℝ) / (ε * M)) ≤ T := by dsimp only [T]; omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  obtain ⟨N, hN_le, hAg⟩ := hT₀ T hT_ge
  obtain ⟨strat, herr⟩ := agreesAt_exists_orderedStrategy hε0.le hε_le1 hAg
  -- Lower bound on `N`: `N ≥ T`? Wait: `global_entropy_and_offpath_budgets` gives `Δ ≥ 0`, so `N * (1 - ε) ≥ T - 2*δ*T - 2*h(δ)`!
  set ρ : ℝ := c0 * ε * M
  have hρ0 : 0 ≤ ρ := by positivity
  have hT_ge_1000 : (1000 : ℝ) ≤ (T : ℝ) := by
    exact_mod_cast (show 1000 ≤ T by dsimp only [T]; omega)
  have hΔ_nn_all : 0 ≤ (N : ℝ) * (1 - ε) - (T : ℝ) + 4 * δ * (T : ℝ) + 4 * binaryEntropy δ := by
    have hbud0 := global_entropy_and_offpath_budgets hε0.le hε_le1 hTev strat herr hδ_le_half
    have hcard_ab : (aliceSlots strat.schedule).card + (bobSlots strat.schedule).card = N := by
      have hun : aliceSlots strat.schedule ∪ bobSlots strat.schedule = Finset.univ := by
        ext t; simp only [Finset.mem_union, Finset.mem_univ, iff_true, aliceSlots, bobSlots, Finset.mem_filter, true_and]
        cases strat.schedule t <;> simp
      have hdisj : Disjoint (aliceSlots strat.schedule) (bobSlots strat.schedule) := by
        rw [Finset.disjoint_left]; intro t h1 h2
        simp only [aliceSlots, bobSlots, Finset.mem_filter] at h1 h2
        have h1' := h1.2; have h2' := h2.2
        rw [h1'] at h2'; exact absurd h2' (by decide)
      rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]
    have hcard_r : ((aliceSlots strat.schedule).card : ℝ) + ((bobSlots strat.schedule).card : ℝ) = (N : ℝ) := by
      exact_mod_cast hcard_ab
    have hmul : ((aliceSlots strat.schedule).card : ℝ) * (1 - ε) +
        ((bobSlots strat.schedule).card : ℝ) * (1 - ε) = (N : ℝ) * (1 - ε) := by
      rw [← add_mul, hcard_r]
    have hsum := add_le_add hbud0.2.2.1 hbud0.2.2.2
    linarith [hmul, hsum]
  have hN_pos_real : 0 < (N : ℝ) := by
    nlinarith [hT_ge_1000, hΔ_nn_all, hε10, hδ_tiny, hbinδ_tiny, hMε_le]
  have hN_ge_T : (T : ℝ) * 0.99 ≤ (N : ℝ) := by
    nlinarith [hT_ge_1000, hΔ_nn_all, hε10, hδ_tiny, hbinδ_tiny, hMε_le]
  have hN_le_2T : (N : ℝ) ≤ 2 * (T : ℝ) := by
    have hR_ge : (1 / 2 : ℝ) ≤ R := by dsimp only [ρ, c0] at hgt; linarith [hgt, hε10, hMε_le]
    have : (T : ℝ) / R ≤ 2 * (T : ℝ) := by rw [div_le_iff₀ hR_pos]; nlinarith
    linarith
  have hN_ge_2L : 2 * L ≤ N := by
    have h1 : (2 * L : ℝ) ≤ (N : ℝ) := by
      have : (L : ℝ) ≤ (T : ℝ) * 1e-10 * (ε * M) := by
        rw [div_le_iff₀ hMε_pos] at hT_huge; linarith
      nlinarith [hN_ge_T, hMε_le]
    exact_mod_cast h1
  -- Rate shortfall: `(N : ℝ) * (1 - ε) - (T : ℝ) ≤ ρ * (N : ℝ)`!
  have hρ_bound : (N : ℝ) * (1 - ε) - (T : ℝ) ≤ ρ * (N : ℝ) := by
    have hT_ge_NR : (N : ℝ) * R ≤ (T : ℝ) := (le_div_iff₀ hR_pos).mp hN_le
    nlinarith [hgt, hT_ge_NR]
  -- Budgets from Lemma 3 (`global_entropy_and_offpath_budgets`):
  set Δ : ℝ := (N : ℝ) * (1 - ε) - (T : ℝ) + 2 * δ * (T : ℝ) + 2 * binaryEntropy δ
  have hbud := global_entropy_and_offpath_budgets hε0.le hε_le1 hTev strat herr hδ_le_half
  have hΔ_le : Δ ≤ (ρ + 1e-5 * ε * M) * (N : ℝ) := by
    have h1 : 2 * δ * (T : ℝ) ≤ 1e-6 * ε * M * (N : ℝ) := by nlinarith [hδ_tiny, hN_ge_T]
    have h2 : 2 * binaryEntropy δ ≤ 1e-6 * ε * M * (N : ℝ) := by nlinarith [hbinδ_tiny, hN_ge_T, hT_huge, hL_lo]
    have hεMN : 0 ≤ ε * M * (N : ℝ) := mul_nonneg hMε_pos.le hN_pos_real.le
    dsimp only [Δ]; linarith [h1, h2, hρ_bound, hεMN]
  -- Schedule rigidity from Lemma 4 (`schedule_rigidity`):
  have hrig := schedule_rigidity hε0.le hε10 strat herr hδ_le_half hρ0 hρ_bound
  have hsame_le : (sameSpeakerAdj strat.schedule : ℝ) ≤ 41 * ρ * (N : ℝ) := by
    have hbin17 : (0.5 : ℝ) ≤ binaryEntropy 0.1786 := by
      -- Since `binaryEntropy` is strictly increasing on `[0, 1/2]` and `binaryEntropy (1/8) = ...`,
      -- actually `binaryEntropy (1/8) = (1/8)*3 + (7/8)*log_2(8/7) ≥ 3/8 + 0 = 0.375`!
      -- Use `0.1786 > 0.125`: wait `(8/7)` has `log_2(8/7) ≥ 0.19`, `3/8 + 7/8 * 0.19 = 0.541 > 0.5`!
      have hmono : binaryEntropy (1 / 8 : ℝ) ≤ binaryEntropy 0.1786 :=
        binaryEntropy_strictMonoOn.monotoneOn ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
      have h18 : (0.5 : ℝ) ≤ binaryEntropy (1 / 8 : ℝ) := by
        unfold binaryEntropy negPLogP log2
        rw [ite_eq_right (by norm_num : ¬ ((1 / 8 : ℝ) ≤ 0)), ite_eq_right (by norm_num : ¬ ((1 - 1 / 8 : ℝ) ≤ 0)), ← Real.logb, ← Real.logb]
        have h3 : Real.logb 2 (1 / 8 : ℝ) = -3 := by
          rw [show (1 / 8 : ℝ) = ((2 : ℝ) ^ (3 : ℕ))⁻¹ by norm_num, Real.logb_inv, Real.logb_pow,
              Real.logb_self_eq_one (by norm_num)]; norm_num
        have h78 : Real.logb 2 (1 - 1 / 8 : ℝ) ≤ -(1 / 6 : ℝ) := by
          rw [show (1 - 1 / 8 : ℝ) = (8 / 7 : ℝ)⁻¹ by norm_num, Real.logb_inv, neg_le_neg_iff]
          have hpow : (2 : ℝ) ^ (1 : ℕ) ≤ (8 / 7 : ℝ) ^ (6 : ℕ) := by norm_num
          have hlog : 1 ≤ (6 : ℝ) * Real.logb 2 (8 / 7) := by
            rw [show (6 : ℝ) * Real.logb 2 (8 / 7) = Real.logb 2 ((8 / 7 : ℝ) ^ (6 : ℕ)) by rw [Real.logb_pow]; norm_num,
                show (1 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (1 : ℕ)) by simp [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]]
            exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow
          linarith
        rw [h3]; nlinarith
      linarith
    have hcoeff : 80 * (1 + 1 / binaryEntropy 0.1786) ≤ 240 := by
      have : 1 / binaryEntropy 0.1786 ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    have hterm : 80 * (1 + 1 / binaryEntropy 0.1786) * (binaryEntropy δ + δ * (T : ℝ)) + 2 ≤ ρ * (N : ℝ) := by
      have h1 : binaryEntropy δ + δ * (T : ℝ) ≤ 1e-6 * ε * M * (N : ℝ) := by
        nlinarith [hδ_tiny, hbinδ_tiny, hN_ge_T, hT_huge, hL_lo]
      have h2 : (2 : ℝ) ≤ 1e-6 * ε * M * (N : ℝ) := by
        have : 1e10 * (L : ℝ) ≤ (T : ℝ) * (ε * M) := (div_le_iff₀ hMε_pos).mp hT_huge
        nlinarith [hN_ge_T, hL_lo]
      have hprod : 80 * (1 + 1 / binaryEntropy 0.1786) * (binaryEntropy δ + δ * (T : ℝ)) ≤
          240 * (1e-6 * ε * M * (N : ℝ)) := by
        apply mul_le_mul hcoeff h1 (add_nonneg (binaryEntropy_nonneg hδ0.le (by linarith)) (by positivity)) (by norm_num)
      have hεMN : 0 ≤ ε * M * (N : ℝ) := mul_nonneg hMε_pos.le hN_pos_real.le
      dsimp only [ρ, c0]; linarith [hprod, h2, hεMN]
    linarith
  -- Step 1: Choose optimal half-block shift `off ∈ {0, L}` from `exists_offset_world0_bob_drop_ge`!
  obtain ⟨off, hoff, hW0_drop⟩ := exists_offset_world0_bob_drop_ge hε0.le hε_le1 hTev strat herr hδ_le_half L hLeven hL_ge2 hN_ge_2L
  set K : ℕ := (N - off) / (2 * L)
  have hK : off + 2 * L * K ≤ N := by
    dsimp only [K]
    have h1 : 2 * L * ((N - off) / (2 * L)) ≤ N - off := Nat.mul_div_le (N - off) (2 * L)
    rcases hoff with rfl | rfl
    · simp only [Nat.sub_zero, zero_add] at h1 ⊢; exact h1
    · omega
  set R' := goodBlocksSafe strat.schedule off L K hK
  -- Lower bound on `K` and `|R'|`:
  have hK_lo : (N : ℝ) / (2 * (L : ℝ)) - 2 ≤ (K : ℝ) := by
    have h1 : N - off < 2 * L * (K + 1) := by
      have := Nat.lt_mul_div_succ (N - off) (show 0 < 2 * L by omega); omega
    have h2 : off ≤ L := by rcases hoff with rfl | rfl <;> omega
    have h3_nat : N ≤ 2 * L * (K + 1) + L := by omega
    have h3 : (N : ℝ) ≤ 2 * (L : ℝ) * ((K : ℝ) + 1) + (L : ℝ) := by exact_mod_cast h3_nat
    have hsub : (N : ℝ) / (2 * (L : ℝ)) ≤ (K : ℝ) + 2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (L : ℝ))]; nlinarith
    linarith
  have hK_hi : (K : ℝ) ≤ (N : ℝ) / (2 * (L : ℝ)) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (L : ℝ))]
    have : (2 * L * K : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 * L * K ≤ N by omega)
    linarith
  have hR'_ge : (K : ℝ) - (sameSpeakerAdj strat.schedule : ℝ) - 2 ≤ (R'.card : ℝ) := by
    have h1 := goodBlocks_card_ge strat.schedule off L K (by omega) hK
    have h2 := goodBlocksSafe_card_ge strat.schedule off L K hLeven hL_ge2 hK
    linarith
  have hR'_lo : 0.99 * ((N : ℝ) / (2 * (L : ℝ))) ≤ (R'.card : ℝ) := by
    have hsame_tiny : (sameSpeakerAdj strat.schedule : ℝ) ≤ 1e-6 * ((N : ℝ) / (2 * (L : ℝ))) := by
      have h1 : (sameSpeakerAdj strat.schedule : ℝ) * (2 * (L : ℝ)) ≤ 41 * ρ * (N : ℝ) * (2 * (L : ℝ)) :=
        mul_le_mul_of_nonneg_right hsame_le (by positivity)
      have h2 : 41 * ρ * (2 * (L : ℝ)) ≤ 1e-6 := by
        have hM2L : ε * M * (L : ℝ) ≤ 2.02 * (M ^ 2 * ε) := by
          have : ε * M * (L : ℝ) ≤ ε * M * (2.02 * M) := mul_le_mul_of_nonneg_left hL_hi hMε_pos.le
          linarith [show ε * M * (2.02 * M) = 2.02 * (M ^ 2 * ε) by ring]
        dsimp only [ρ, c0]; linarith [hM2L, hM2ε]
      rw [mul_div_assoc', le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (L : ℝ))]
      have hmul := mul_le_mul_of_nonneg_right h2 hN_pos_real.le
      linarith only [h1, hmul, show 41 * ρ * (N : ℝ) * (2 * (L : ℝ)) = 41 * ρ * (2 * (L : ℝ)) * (N : ℝ) by ring]
    have h4_tiny : (4 : ℝ) ≤ 0.005 * ((N : ℝ) / (2 * (L : ℝ))) := by
      have h1 : 1e10 * (L : ℝ) ≤ (T : ℝ) * (ε * M) := (div_le_iff₀ hMε_pos).mp hT_huge
      have h2 : (T : ℝ) * (ε * M) ≤ (T : ℝ) * 1e-14 := mul_le_mul_of_nonneg_left hMε_le (by positivity)
      have h3 : 1e10 * (L : ℝ) ≤ (1e-14 / 0.99) * (N : ℝ) := by linarith only [h1, h2, hN_ge_T]
      have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
      rw [mul_div_assoc', le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (L : ℝ))]
      linarith only [h3, hL_pos]
    linarith only [hK_lo, hR'_ge, hsame_tiny, h4_tiny]
  have hK'_pos : 0 < R'.card := by
    have : (0 : ℝ) < (R'.card : ℝ) := by
      have : 0 < 0.99 * ((N : ℝ) / (2 * (L : ℝ))) := by positivity
      linarith
    exact_mod_cast this
  -- Step 2: Bound `bar_ζ` via Lemma 5 (`disjoint_block_coupling`)!
  set pL : ℝ := 1 - (1 - ε) ^ (L / 2)
  have hpL_le : pL ≤ ((L / 2 : ℕ) : ℝ) * ε := by
    dsimp only [pL]; linarith [one_sub_mul_le_pow hε0.le hε_le1 (L / 2)]
  have hpL_le_e : pL ≤ 1 / Real.exp 1 := by
    have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h13 : (1 / 3 : ℝ) ≤ 1 / Real.exp 1 := one_div_le_one_div_of_le (Real.exp_pos 1) he
    have hpL_half : pL ≤ ((L : ℝ) / 2) * ε := by rw [← hL_half]; exact hpL_le
    linarith only [hpL_half, h2Lε, h13]
  have hpL_ge : 0.999 * M * ε ≤ pL := by
    have h1 : 1 - ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
    have h2 : (1 - ε) ^ (L / 2) ≤ Real.exp (-(((L / 2 : ℕ) : ℝ) * ε)) := by
      calc (1 - ε) ^ (L / 2) ≤ (Real.exp (-ε)) ^ (L / 2) := pow_le_pow_left₀ (by linarith) h1 _
        _ = Real.exp (-(((L / 2 : ℕ) : ℝ) * ε)) := by rw [← Real.exp_nat_mul]; ring_nf
    have h3 : 1 + ((L / 2 : ℕ) : ℝ) * ε ≤ Real.exp (((L / 2 : ℕ) : ℝ) * ε) := by
      linarith [Real.add_one_le_exp (((L / 2 : ℕ) : ℝ) * ε)]
    have h4 : Real.exp (-(((L / 2 : ℕ) : ℝ) * ε)) ≤ 1 / (1 + ((L / 2 : ℕ) : ℝ) * ε) := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) h3
    have h5 : ((L / 2 : ℕ) : ℝ) * ε / (1 + ((L / 2 : ℕ) : ℝ) * ε) ≤ pL := by
      dsimp only [pL]
      have : 1 - 1 / (1 + ((L / 2 : ℕ) : ℝ) * ε) = ((L / 2 : ℕ) : ℝ) * ε / (1 + ((L / 2 : ℕ) : ℝ) * ε) := by
        field_simp [(by positivity : (0 : ℝ) < 1 + ((L / 2 : ℕ) : ℝ) * ε).ne']; ring
      linarith
    have h6 : 0.999 * M * ε ≤ ((L / 2 : ℕ) : ℝ) * ε / (1 + ((L / 2 : ℕ) : ℝ) * ε) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + ((L / 2 : ℕ) : ℝ) * ε)]
      have hL2ε : ((L / 2 : ℕ) : ℝ) * ε ≤ 1e-10 := by rw [hL_half]; linarith only [h2Lε]
      have hMε_le_L2ε : M * ε ≤ ((L / 2 : ℕ) : ℝ) * ε := by
        rw [hL_half]; exact mul_le_mul_of_nonneg_right (by linarith only [hL_lo]) hε0.le
      have hmul : 0.999 * M * ε * (1 + ((L / 2 : ℕ) : ℝ) * ε) ≤ 0.999 * M * ε * (1 + 1e-10) :=
        mul_le_mul_of_nonneg_left (by linarith only [hL2ε]) (by positivity)
      linarith only [hmul, hMε_le_L2ε, hMε_pos]
    linarith only [h5, h6]
  have hpL_pos : 0 < pL := by linarith only [hpL_ge, hMε_pos]
  have hlogpL_ge : 0.9 * M ≤ Real.logb 2 (1 / pL) := by
    have h1 : (1 / ε) / (1.01 * M) ≤ 1 / pL := by
      rw [div_le_div_iff₀ (by positivity) hpL_pos]
      have hpL_ub : pL ≤ 1.01 * M * ε := by
        have h1 := mul_le_mul_of_nonneg_right hL_hi hε0.le
        have h2 : pL ≤ ((L : ℝ) / 2) * ε := by rw [← hL_half]; exact hpL_le
        linarith only [h1, h2]
      have hmul := mul_le_mul_of_nonneg_left hpL_ub (by positivity : (0 : ℝ) ≤ 1 / ε)
      have heq : 1 / ε * (1.01 * M * ε) = 1.01 * M := by field_simp [hε0.ne']
      linarith only [hmul, heq]
    have h2 : M - Real.logb 2 (1.01 * M) ≤ Real.logb 2 (1 / pL) := by
      calc M - Real.logb 2 (1.01 * M)
          = Real.logb 2 ((1 / ε) / (1.01 * M)) := by rw [Real.logb_div (by positivity) (by positivity)]
        _ ≤ Real.logb 2 (1 / pL) := Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
    linarith [logb_two_101_le hM_ge]
  have hdisj := disjoint_block_coupling hε0 hε_lt1 strat off L K hLeven hL_ge2 hK h2Lε_lt1 hpL_le_e
    (le_trans (le_add_of_nonneg_right (Bridge.condEntropy_nonneg _)) hbud.1)
  set bar_ζ : ℝ := (1 / (R'.card : ℝ)) * ∑ r ∈ R', blockZeta strat off L K hK r hε0.le hε_le1
  have hbz_nn : ∀ r : Fin K, 0 ≤ blockZeta strat off L K hK r hε0.le hε_le1 := fun r => by
    unfold blockZeta
    exact mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ => (distExpect_const _ 0).symm.le.trans (distExpect_mono _ fun _ => by split_ifs <;> norm_num))
  have hbar_ζ_nn : 0 ≤ bar_ζ :=
    mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) (Finset.sum_nonneg fun r _ => hbz_nn r)
  have hbar_ζ_le : bar_ζ ≤ 0.0025 := by
    have hsum_R'_le : ∑ r ∈ R', blockZeta strat off L K hK r hε0.le hε_le1 ≤
        ∑ r ∈ goodBlocks strat.schedule off L K hK, blockZeta strat off L K hK r hε0.le hε_le1 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro r hr; exact (Finset.mem_filter.mp hr).1
      · intro r _ _; exact hbz_nn r
    have hdenom1 : 0.88 * M ^ 2 * ε ≤ pL * Real.logb 2 (1 / pL) * (1 - 2 * (L : ℝ) * ε) := by
      have hM_pos : 0 < M := by linarith only [hM_ge]
      have h1 : 0.8991 * M ^ 2 * ε ≤ pL * Real.logb 2 (1 / pL) := by
        have hmul := mul_le_mul hpL_ge hlogpL_ge (by positivity) hpL_pos.le
        linarith only [hmul, show 0.999 * M * ε * (0.9 * M) = 0.8991 * M ^ 2 * ε by ring]
      have hM2ε_nn : 0 ≤ M ^ 2 * ε := by positivity
      have hmul2 := mul_le_mul h1 (show (1 - 1e-10 : ℝ) ≤ 1 - 2 * (L : ℝ) * ε by linarith only [h2Lε])
        (by norm_num) (by linarith only [h1, hM2ε_nn])
      linarith only [hmul2, hM2ε_nn]
    have hdenom2 : (0.9 : ℝ) ≤ (1 - pL) * (1 - 2 * (L : ℝ) * ε) := by
      have hpL_small : pL ≤ 1e-10 := by
        have hpL_half : pL ≤ ((L : ℝ) / 2) * ε := by rw [← hL_half]; exact hpL_le
        linarith only [hpL_half, h2Lε]
      have hmul := mul_le_mul (show (1 - 1e-10 : ℝ) ≤ 1 - pL by linarith only [hpL_small])
        (show (1 - 1e-10 : ℝ) ≤ 1 - 2 * (L : ℝ) * ε by linarith only [h2Lε])
        (by norm_num) (by linarith only [hpL_small])
      linarith only [hmul]
    have hΔ_nn : 0 ≤ Δ := by
      have hnn := Bridge.condEntropy_nonneg ((jointLaw T N ε hε0.le hε_le1).map fun xye =>
        (heardAlice strat xye, (xye.1.1, (treeProtocol T).transcript xye.1.1 xye.1.2, erasuresOn (bobSlots strat.schedule) xye.2)))
      linarith [hbud.1, Bridge.condEntropy_nonneg ((jointLaw T N ε hε0.le hε_le1).map fun xye =>
        (heardBob strat xye, (xye.1.2, (treeProtocol T).transcript xye.1.1 xye.1.2, erasuresOn (aliceSlots strat.schedule) xye.2)))]
    have hterm1 : Δ / (pL * Real.logb 2 (1 / pL) * (1 - 2 * (L : ℝ) * ε)) ≤ Δ / (0.88 * M ^ 2 * ε) :=
      div_le_div_of_nonneg_left hΔ_nn (by positivity) hdenom1
    have hterm2 : Δ / ((1 - pL) * (1 - 2 * (L : ℝ) * ε)) ≤ Δ / 0.9 :=
      div_le_div_of_nonneg_left hΔ_nn (by norm_num) hdenom2
    have hsum_ub : ∑ r ∈ R', blockZeta strat off L K hK r hε0.le hε_le1 ≤
        Δ / (0.88 * M ^ 2 * ε) + Δ / 0.9 := le_trans (le_trans hsum_R'_le hdisj) (add_le_add hterm1 hterm2)
    have hR'_pos_r : (0 : ℝ) < (R'.card : ℝ) := by exact_mod_cast hK'_pos
    dsimp only [bar_ζ]
    rw [one_div_mul_eq_div, div_le_iff₀ hR'_pos_r]
    -- Show `Δ / (0.88 * M^2 * ε) + Δ / 0.9 ≤ 0.0025 * (0.99 * N / (2 * L))`:
    have h1 : Δ / (0.88 * M ^ 2 * ε) ≤ (0.00051 / 0.88) * ((N : ℝ) / M) := by
      rw [div_le_iff₀ (by positivity)]
      have hΔ_r : Δ ≤ 0.00051 * ε * M * (N : ℝ) := by dsimp only [ρ, c0] at hΔ_le; linarith
      calc Δ ≤ 0.00051 * ε * M * (N : ℝ) := hΔ_r
        _ = (0.00051 / 0.88) * ((N : ℝ) / M) * (0.88 * M ^ 2 * ε) := by field_simp [(by linarith : M ≠ 0)]
    have h2 : Δ / 0.9 ≤ 0.00001 * ((N : ℝ) / M) := by
      have hΔ_r : Δ ≤ 0.00051 * ε * M * (N : ℝ) := by dsimp only [ρ, c0] at hΔ_le; linarith
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 0.9)]
      have hsub : 0.00051 * ε * M * (N : ℝ) ≤ 0.9 * (0.00001 * ((N : ℝ) / M)) := by
        rw [show 0.9 * (0.00001 * ((N : ℝ) / M)) = (0.9 * 0.00001 * (N : ℝ)) / M by ring,
            le_div_iff₀ (by linarith only [hM_ge] : 0 < M)]
        have hM2N : 0.00051 * ε * M * (N : ℝ) * M = 0.00051 * (M ^ 2 * ε) * (N : ℝ) := by ring
        rw [hM2N]
        have := mul_le_mul_of_nonneg_right hM2ε hN_pos_real.le
        linarith only [this, hN_pos_real]
      linarith
    have h3 : ((0.00051 / 0.88) + 0.00001) * ((N : ℝ) / M) ≤ 0.0025 * (0.99 * ((N : ℝ) / (2 * (L : ℝ)))) := by
      have hNM_pos : 0 < (N : ℝ) / M := by positivity
      have hL_frac : (N : ℝ) / (4.04 * M) ≤ (N : ℝ) / (2 * (L : ℝ)) :=
        div_le_div_of_nonneg_left hN_pos_real.le (by positivity) (by linarith only [hL_hi])
      have h404 : (N : ℝ) / (4.04 * M) = (1 / 4.04) * ((N : ℝ) / M) := by ring
      linarith only [hL_frac, h404, hNM_pos]
    linarith only [hsum_ub, h1, h2, h3, hR'_lo]
  have hbin_ζ_le : binaryEntropy bar_ζ ≤ 0.03 :=
    (binaryEntropy_strictMonoOn.monotoneOn ⟨hbar_ζ_nn, by linarith⟩ ⟨by norm_num, by norm_num⟩ hbar_ζ_le).trans binaryEntropy_0025_le
  -- Step 3: Lower bound the minority sum term via Lemma 7 (`lemma7_avg_world1_mi`) + Step 2 (`world1_minority_sum_lower`)!
  have hcard_shb : ∀ r ∈ R', (secondHalfBob strat.schedule off L r.val).card = L / 2 := fun r hr =>
    secondHalfBob_card strat.schedule off L K hLeven hL_ge2 hK (Finset.mem_filter.mp hr).1
  have hcard_fha : ∀ r ∈ R', (firstHalfAlice strat.schedule off L r.val).card = L / 2 := fun r hr =>
    firstHalfAlice_card strat.schedule off L K hLeven hL_ge2 hK (Finset.mem_filter.mp hr).1
  have henum_bob : ∀ r ∈ R', ∃ f : Fin (L / 2) ≃ {t : Fin N // t ∈ secondHalfBob strat.schedule off L r.val}, True :=
    fun r hr => ⟨(Fintype.equivFinOfCardEq (by simp [Fintype.card_coe, hcard_shb r hr])).symm, trivial⟩
  let tBobAt : Fin K → Fin (L / 2) → Fin N := fun r j =>
    if hr : r ∈ R' then ((henum_bob r hr).choose j).1 else ⟨0, by omega⟩
  have hmin_sum_ge :
      (R'.card : ℝ) * ((L / 2 : ℕ) : ℝ) * ((L / 2 : ℕ) : ℝ) * 0.076 ≤
      ∑ r ∈ R', ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
        ∑ tBob ∈ secondHalfBob strat.schedule off L r.val,
          maskExpect ε hε0.le hε_le1 (fun e =>
            distExpect (treeLaw T) (fun xy =>
              min (aliceMinoritySumBefore strat (maskW1 off L r.val e tStar) tStar tBob.val xy) 1)) := by
    have hper_j : ∀ j : Fin (L / 2),
        (R'.card : ℝ) * ((L / 2 : ℕ) : ℝ) * 0.076 ≤
        ∑ r ∈ R', ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
          maskExpect ε hε0.le hε_le1 (fun e =>
            distExpect (treeLaw T) (fun xy =>
              min (aliceMinoritySumBefore strat (maskW1 off L r.val e tStar) tStar (tBobAt r j).val xy) 1)) := by
      intro j
      have htBob_in : ∀ r ∈ R', inSecondHalf off L r.val (tBobAt r j) := fun r hr => by
        dsimp only [tBobAt]; rw [dite_eq_left hr]
        exact (Finset.mem_filter.mp ((henum_bob r hr).choose j).2).2.1
      have hL7 := lemma7_avg_world1_mi hε0 hε_lt1 hTev hLeven hL_ge2 hK strat herr hδ_le_half (fun r => tBobAt r j) htBob_in hK'_pos
      obtain ⟨bar_p, hbp0, hbp1, hbp_mi, hbp_min⟩ :=
        world1_minority_sum_lower hε0 hε_lt1 hTev off L K hLeven hL_ge2 hK strat (fun r => tBobAt r j) htBob_in hK'_pos
      -- Show `0.93 ≤ binaryEntropy bar_p + bar_p`:
      have herr_L7 : (2 / ((R'.card : ℝ) * (L : ℝ) * (1 - ε) ^ (2 * L))) *
          ((L : ℝ) + ((L + 1 : ℕ) : ℝ) * Δ / (1 - ε) + Δ / eta0) ≤ 0.005 := by
        have hpow_ge : (0.99 : ℝ) ≤ (1 - ε) ^ (2 * L) := by
          have hpow1 := one_sub_mul_le_pow hε0.le hε_le1 (2 * L)
          push_cast at hpow1
          linarith only [hpow1, h2Lε]
        have hRL_ge : 0.49 * (N : ℝ) ≤ (R'.card : ℝ) * (L : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_right hR'_lo (by positivity : (0 : ℝ) ≤ (L : ℝ))
          have heq : 0.99 * ((N : ℝ) / (2 * (L : ℝ))) * (L : ℝ) = 0.495 * (N : ℝ) := by
            field_simp [(by positivity : (0 : ℝ) < (L : ℝ)).ne']; ring
          linarith only [hmul, heq, hN_pos_real]
        have hden_ge : 0.48 * (N : ℝ) ≤ (R'.card : ℝ) * (L : ℝ) * (1 - ε) ^ (2 * L) := by
          have hmul := mul_le_mul hRL_ge hpow_ge (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          linarith only [hmul, hN_pos_real]
        have hnum_le : (L : ℝ) + ((L + 1 : ℕ) : ℝ) * Δ / (1 - ε) + Δ / eta0 ≤ 0.001 * (N : ℝ) := by
          have h1 : (L : ℝ) ≤ 0.0001 * (N : ℝ) := by
            have ha : 1e10 * (L : ℝ) ≤ (T : ℝ) * (ε * M) := (div_le_iff₀ hMε_pos).mp hT_huge
            have hb : (T : ℝ) * (ε * M) ≤ (T : ℝ) * 1e-14 := mul_le_mul_of_nonneg_left hMε_le (by positivity)
            linarith only [ha, hb, hN_ge_T]
          have h2 : ((L + 1 : ℕ) : ℝ) * Δ / (1 - ε) ≤ 0.0001 * (N : ℝ) := by
            rw [div_le_iff₀ (by linarith only [hε10])]
            have hΔ_r : Δ ≤ 0.00051 * ε * M * (N : ℝ) := by dsimp only [ρ, c0] at hΔ_le; linarith only [hΔ_le]
            have hL1 : ((L + 1 : ℕ) : ℝ) * (ε * M) ≤ 1e-6 := by
              push_cast
              have hmul : ((L : ℝ) + 1) * (ε * M) ≤ (2.02 * M + 1) * (ε * M) :=
                mul_le_mul_of_nonneg_right (by linarith only [hL_hi]) hMε_pos.le
              linarith only [hmul, show (2.02 * M + 1) * (ε * M) = 2.02 * (M ^ 2 * ε) + ε * M by ring, hM2ε, hMε_le]
            have hmul1 := mul_le_mul_of_nonneg_left hΔ_r (by positivity : (0 : ℝ) ≤ ((L + 1 : ℕ) : ℝ))
            have hmul2 := mul_le_mul_of_nonneg_right hL1 hN_pos_real.le
            have h1e : 0.9 * (0.0001 * (N : ℝ)) ≤ 0.0001 * (N : ℝ) * (1 - ε) := by
              have := mul_le_mul_of_nonneg_left (by linarith only [hε10] : (0.9 : ℝ) ≤ 1 - ε)
                (mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.0001) hN_pos_real.le)
              linarith only [this]
            linarith only [hmul1, hmul2, h1e, hN_pos_real,
              show ((L + 1 : ℕ) : ℝ) * (0.00051 * ε * M * (N : ℝ)) = 0.00051 * (((L + 1 : ℕ) : ℝ) * (ε * M) * (N : ℝ)) by ring]
          have h3 : Δ / eta0 ≤ 0.0001 * (N : ℝ) := by
            have hΔ_r : Δ ≤ 0.00051 * ε * M * (N : ℝ) := by dsimp only [ρ, c0] at hΔ_le; linarith only [hΔ_le]
            unfold eta0; rw [div_le_iff₀ (by norm_num)]
            have hmul := mul_le_mul_of_nonneg_right hMε_le hN_pos_real.le
            linarith only [hΔ_r, hmul, hN_pos_real]
          linarith only [h1, h2, h3]
        have hdiv : 2 / ((R'.card : ℝ) * (L : ℝ) * (1 - ε) ^ (2 * L)) ≤ 2 / (0.48 * (N : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge
        have hnum_nn : 0 ≤ (L : ℝ) + ((L + 1 : ℕ) : ℝ) * Δ / (1 - ε) + Δ / eta0 := by
          have hΔ_nn : 0 ≤ Δ := by
            have hnn := Bridge.condEntropy_nonneg ((jointLaw T N ε hε0.le hε_le1).map fun xye =>
              (heardAlice strat xye, (xye.1.1, (treeProtocol T).transcript xye.1.1 xye.1.2, erasuresOn (bobSlots strat.schedule) xye.2)))
            linarith [hbud.1, Bridge.condEntropy_nonneg ((jointLaw T N ε hε0.le hε_le1).map fun xye =>
              (heardBob strat xye, (xye.1.2, (treeProtocol T).transcript xye.1.1 xye.1.2, erasuresOn (aliceSlots strat.schedule) xye.2)))]
          unfold eta0; positivity
        calc (2 / ((R'.card : ℝ) * (L : ℝ) * (1 - ε) ^ (2 * L))) * _
            ≤ (2 / (0.48 * (N : ℝ))) * (0.001 * (N : ℝ)) := mul_le_mul hdiv hnum_le hnum_nn (by positivity)
          _ = 0.002 / 0.48 := by field_simp [hN_pos_real.ne']; norm_num
          _ ≤ 0.005 := by norm_num
      have hbp_ge_I1 : 0.93 ≤ binaryEntropy bar_p + bar_p := by
        dsimp only at hL7
        have hI1 := le_trans hL7 hbp_mi
        linarith only [hI1, hbin_ζ_le, hbar_ζ_le, herr_L7]
      have hbp_ge : 0.19 ≤ bar_p := by
        by_contra hlt; push Not at hlt
        have hbin_le : binaryEntropy bar_p ≤ binaryEntropy 0.20 :=
          binaryEntropy_strictMonoOn.monotoneOn ⟨hbp0, by linarith only [hlt]⟩ ⟨by norm_num, by norm_num⟩ (by linarith only [hlt])
        linarith only [hbin_le, binaryEntropy_020_le', hbp_ge_I1, hlt]
      -- Multiply `hbp_min` by `R'.card * (L / 2)`:
      have hR'_pos_r : (0 : ℝ) < (R'.card : ℝ) := by exact_mod_cast hK'_pos
      have hL_pos_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
      have hmul := mul_le_mul_of_nonneg_left (le_trans (by linarith only [hbp_ge] : (0.076 : ℝ) ≤ 2 / 5 * bar_p) hbp_min)
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) : (0 : ℝ) ≤ (R'.card : ℝ) * ((L / 2 : ℕ) : ℝ))
      have hrhs_eq : (R'.card : ℝ) * ((L / 2 : ℕ) : ℝ) *
          ((1 / (R'.card : ℝ)) * ∑ r ∈ R', (2 / (L : ℝ)) * ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
            maskExpect ε hε0.le hε_le1 (fun e => distExpect (treeLaw T) (fun xy =>
              min (aliceMinoritySumBefore strat (maskW1 off L r.val e tStar) tStar (tBobAt r j).val xy) 1))) =
          ∑ r ∈ R', ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
            maskExpect ε hε0.le hε_le1 (fun e => distExpect (treeLaw T) (fun xy =>
              min (aliceMinoritySumBefore strat (maskW1 off L r.val e tStar) tStar (tBobAt r j).val xy) 1)) := by
        have hcancelR : (R'.card : ℝ) * ((L : ℝ) / 2) * (1 / (R'.card : ℝ)) = (L : ℝ) / 2 := by
          rw [mul_right_comm, mul_one_div_cancel hR'_pos_r.ne', one_mul]
        have hcancelL : ((L : ℝ) / 2) * (2 / (L : ℝ)) = 1 := by
          rw [div_mul_div_comm, mul_comm (L : ℝ) 2, div_self (mul_ne_zero two_ne_zero hL_pos_r.ne')]
        rw [hL_half, ← mul_assoc, hcancelR, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r _
        rw [← mul_assoc, hcancelL, one_mul]
      rw [hrhs_eq] at hmul; exact hmul
    -- Sum `hper_j` over `j : Fin (L / 2)`!
    have hrew : (∑ r ∈ R', ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
          ∑ tBob ∈ secondHalfBob strat.schedule off L r.val,
            maskExpect ε hε0.le hε_le1 (fun e => distExpect (treeLaw T) (fun xy =>
              min (aliceMinoritySumBefore strat (maskW1 off L r.val e tStar) tStar tBob.val xy) 1))) =
        ∑ j : Fin (L / 2), ∑ r ∈ R', ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
          maskExpect ε hε0.le hε_le1 (fun e => distExpect (treeLaw T) (fun xy =>
            min (aliceMinoritySumBefore strat (maskW1 off L r.val e tStar) tStar (tBobAt r j).val xy) 1)) := by
      trans (∑ r ∈ R', ∑ j : Fin (L / 2), ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
          maskExpect ε hε0.le hε_le1 (fun e => distExpect (treeLaw T) (fun xy =>
            min (aliceMinoritySumBefore strat (maskW1 off L r.val e tStar) tStar (tBobAt r j).val xy) 1)))
      · apply Finset.sum_congr rfl; intro r hr
        rw [Finset.sum_comm]
        set eqv := (henum_bob r hr).choose
        rw [← Finset.sum_attach (secondHalfBob strat.schedule off L r.val)]
        refine (Equiv.sum_comp eqv (fun x : {t : Fin N // t ∈ secondHalfBob strat.schedule off L r.val} =>
          ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
            maskExpect ε hε0.le hε_le1 (fun e => distExpect (treeLaw T) (fun xy =>
              min (aliceMinoritySumBefore strat (maskW1 off L r.val e tStar) tStar x.1.val xy) 1)))).symm.trans ?_
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro tStar _
        have htb : tBobAt r j = (eqv j).1 := by dsimp only [tBobAt, eqv]; exact dite_eq_left hr
        simp only [htb]
      · rw [Finset.sum_comm]
    rw [hrew]
    calc (R'.card : ℝ) * ((L / 2 : ℕ) : ℝ) * ((L / 2 : ℕ) : ℝ) * 0.076
        = ∑ _j : Fin (L / 2), ((R'.card : ℝ) * ((L / 2 : ℕ) : ℝ) * 0.076) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun j _ => hper_j j
  -- Step 4: Lower bound the World-1 Bob entropy drop sum via `world1_bob_drop_lower` + `hW0_drop`!
  have hW1_drop_ge :
      (R'.card : ℝ) * ((L / 2 : ℕ) : ℝ) * ((L / 2 : ℕ) : ℝ) * 0.96 ≤
      ∑ r ∈ R', ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
        ∑ tBob ∈ secondHalfBob strat.schedule off L r.val,
          maskExpect ε hε0.le hε_le1 (fun e =>
            distExpect (treeLaw T) (fun xy =>
              bobNewEntropyDrop strat (maskW1 off L r.val e tStar) tStar tBob.val xy)) := by
    have hdrop1 := world1_bob_drop_lower hε0 hε_lt1 hTev strat off L K hLeven hL_ge2 hK hK'_pos
    -- Match `bar_ζ` in `world1_bob_drop_lower` with our `bar_ζ`:
    have hbar_match : (1 / (R'.card : ℝ)) * ∑ r ∈ R', (2 / (L : ℝ)) *
          ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
            distExpect (jointLaw T N ε hε0.le hε_le1) (fun xye => if blockAgreeEvent hK strat r tStar xye then (0 : ℝ) else 1) =
        bar_ζ := by
      dsimp only [bar_ζ]
      apply congrArg ((1 / (R'.card : ℝ)) * ·)
      apply Finset.sum_congr rfl; intro r hr
      unfold blockZeta; rw [hcard_fha r hr, hL_half, show (1 : ℝ) / ((L : ℝ) / 2) = 2 / (L : ℝ) by ring]
      apply congrArg ((2 / (L : ℝ)) * ·)
      apply Finset.sum_congr rfl; intro tStar _
      apply congrArg (distExpect (jointLaw T N ε hε0.le hε_le1))
      funext xye; unfold blockAgreeEvent
      by_cases h : heardAliceBlock strat off L K hK r (xye.1, maskW1 off L r.val xye.2 tStar) =
                   heardAliceBlock strat off L K hK r (xye.1, maskW0 off L r.val xye.2)
      · rw [ite_eq_left h, ite_eq_right (not_not.mpr h)]
      · rw [ite_eq_right h, ite_eq_left h]
    have hdrop1' : ((L / 2 : ℕ) : ℝ) *
        ((∑ r ∈ R', maskExpect ε hε0.le hε_le1 (fun e => distExpect (treeLaw T) (fun xy =>
            ∑ k : Fin T, if k.val % 2 = 1 then
              bitCondEntropy (strat.noiseless (maskW0 off L r.val e)) k (blockStart off L r.val + L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
                (transcriptBefore (strat.noiseless (maskW0 off L r.val e)) (blockStart off L r.val + L) xy) -
              bitCondEntropy (strat.noiseless (maskW0 off L r.val e)) k (blockStart off L r.val + 2 * L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
                (transcriptBefore (strat.noiseless (maskW0 off L r.val e)) (blockStart off L r.val + 2 * L) xy)
            else 0))) -
          (1 / (1 - ε) ^ (2 * L)) * (theta0 * ((T : ℝ) / 2)) -
          2 * (R'.card : ℝ) * (binaryEntropy bar_ζ + bar_ζ * ((L / 2 : ℕ) : ℝ))) ≤
        ∑ r ∈ R', ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
          ∑ tBob ∈ secondHalfBob strat.schedule off L r.val,
            maskExpect ε hε0.le hε_le1 (fun e => distExpect (treeLaw T) (fun xy =>
              bobNewEntropyDrop strat (maskW1 off L r.val e tStar) tStar tBob.val xy)) := by
      rw [← hbar_match]; exact hdrop1
    -- Combine `hW0_drop` and `hdrop1`, checking each error term against `0.04 * R'.card * (L / 2)`:
    have hRL2 : (R'.card : ℝ) * ((L / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 4 := by
      have h1 : (R'.card : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast (Finset.card_le_univ R').trans_eq (Fintype.card_fin K)
      rw [hL_half]
      have hmul := mul_le_mul_of_nonneg_right (le_trans h1 hK_hi) (by positivity : (0 : ℝ) ≤ (L : ℝ) / 2)
      have heq : (N : ℝ) / (2 * (L : ℝ)) * ((L : ℝ) / 2) = (N : ℝ) / 4 := by
        field_simp [(by positivity : (0 : ℝ) < (L : ℝ)).ne']; ring
      linarith only [hmul, heq]
    have hRL2_lo : 0.24 * (N : ℝ) ≤ (R'.card : ℝ) * ((L / 2 : ℕ) : ℝ) := by
      rw [hL_half]
      have hmul := mul_le_mul_of_nonneg_right hR'_lo (by positivity : (0 : ℝ) ≤ (L : ℝ) / 2)
      have heq : 0.99 * ((N : ℝ) / (2 * (L : ℝ))) * ((L : ℝ) / 2) = 0.2475 * (N : ℝ) := by
        field_simp [(by positivity : (0 : ℝ) < (L : ℝ)).ne']; ring
      linarith only [hmul, heq, hN_pos_real]
    -- Show: `W0_drop - (1 / (1 - ε)^(2L)) * (theta0 * T / 2) - 2 * R'.card * (h(bar_ζ) + bar_ζ * (L / 2)) ≥ 0.96 * R'.card * (L / 2)`!
    have hW0_lo : 0.248 * (N : ℝ) ≤
        (1 / 2 : ℝ) * ((T : ℝ) / 2 - (binaryEntropy δ + δ * (T : ℝ)) - 3 * (L : ℝ)) -
          (L : ℝ) * ((K : ℝ) - (R'.card : ℝ)) -
          (R'.card : ℝ) * (1 - (1 - ε) ^ (2 * L)) * ((L / 2 : ℕ) : ℝ) := by
      have hT_ge_N : 0.999 * (N : ℝ) ≤ (T : ℝ) := by
        have hT_ge_NR : (N : ℝ) * R ≤ (T : ℝ) := (le_div_iff₀ hR_pos).mp hN_le
        have hε_tiny : ε ≤ 1e-16 := by
          have := mul_le_mul_of_nonneg_left hM_ge hε0.le
          linarith only [this, hMε_le]
        have hR_ge : 0.999 ≤ R := by dsimp only [ρ, c0] at hgt; linarith only [hgt, hε_tiny, hMε_le]
        have hmul := mul_le_mul_of_nonneg_left hR_ge hN_pos_real.le
        linarith only [hT_ge_NR, hmul]
      have h3L : 3 * (L : ℝ) ≤ 1e-4 * (N : ℝ) := by
        have h1 : 1e10 * (L : ℝ) ≤ (T : ℝ) * (ε * M) := (div_le_iff₀ hMε_pos).mp hT_huge
        have h2 : (T : ℝ) * (ε * M) ≤ (T : ℝ) * 1e-14 := mul_le_mul_of_nonneg_left hMε_le (by positivity)
        linarith only [h1, h2, hN_ge_T]
      have hbd : binaryEntropy δ + δ * (T : ℝ) ≤ 1e-4 * (N : ℝ) := by
        have h1 : δ * (T : ℝ) ≤ 1e-8 * (ε * M) * (T : ℝ) := mul_le_mul_of_nonneg_right (by linarith only [hδ_tiny]) (by positivity)
        have h2 : (ε * M) * (T : ℝ) ≤ 1e-14 * (T : ℝ) := mul_le_mul_of_nonneg_right hMε_le (by positivity)
        linarith only [h1, h2, hbinδ_tiny, hMε_le, hN_ge_T, hT_ge_1000]
      have hbad : (L : ℝ) * ((K : ℝ) - (R'.card : ℝ)) ≤ 1e-4 * (N : ℝ) := by
        have h1 : (K : ℝ) - (R'.card : ℝ) ≤ (sameSpeakerAdj strat.schedule : ℝ) + 2 := by linarith only [hR'_ge]
        have h2 : (L : ℝ) * (sameSpeakerAdj strat.schedule : ℝ) ≤ 1e-5 * (N : ℝ) := by
          have hmul1 : (L : ℝ) * (sameSpeakerAdj strat.schedule : ℝ) ≤ (L : ℝ) * (41 * ρ * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hsame_le (by positivity)
          have hM2L : ε * M * (L : ℝ) ≤ 2.02 * (M ^ 2 * ε) := by
            have := mul_le_mul_of_nonneg_left hL_hi hMε_pos.le
            linarith only [this, show ε * M * (2.02 * M) = 2.02 * (M ^ 2 * ε) by ring]
          have hcoeff2 : (L : ℝ) * (41 * ρ) ≤ 1e-5 := by
            dsimp only [ρ, c0]; linarith only [show (L : ℝ) * (41 * (5e-4 * ε * M)) = 41 * 5e-4 * (ε * M * (L : ℝ)) by ring, hM2L, hM2ε]
          have hmul2 := mul_le_mul_of_nonneg_right hcoeff2 hN_pos_real.le
          linarith only [hmul1, hmul2, show (L : ℝ) * (41 * ρ * (N : ℝ)) = (L : ℝ) * (41 * ρ) * (N : ℝ) by ring]
        have hmul3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (L : ℝ))
        linarith only [hmul3, h2, h3L]
      have hfail : (R'.card : ℝ) * (1 - (1 - ε) ^ (2 * L)) * ((L / 2 : ℕ) : ℝ) ≤ 1e-4 * (N : ℝ) := by
        have h1 : 1 - (1 - ε) ^ (2 * L) ≤ 2 * (L : ℝ) * ε := by
          have hpow1 := one_sub_mul_le_pow hε0.le hε_le1 (2 * L)
          push_cast at hpow1; linarith only [hpow1]
        have hmul := mul_le_mul_of_nonneg_left (le_trans h1 h2Lε.le)
          (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) : (0 : ℝ) ≤ (R'.card : ℝ) * ((L / 2 : ℕ) : ℝ))
        linarith only [hmul, hRL2, show (R'.card : ℝ) * (1 - (1 - ε) ^ (2 * L)) * ((L / 2 : ℕ) : ℝ) = (R'.card : ℝ) * ((L / 2 : ℕ) : ℝ) * (1 - (1 - ε) ^ (2 * L)) by ring]
      linarith only [hT_ge_N, h3L, hbd, hbad, hfail]
    have hold_ub : (1 / (1 - ε) ^ (2 * L)) * (theta0 * ((T : ℝ) / 2)) ≤ 0.0055 * (N : ℝ) := by
      have hpow_ge : (0.99 : ℝ) ≤ (1 - ε) ^ (2 * L) := by
        have hpow1 := one_sub_mul_le_pow hε0.le hε_le1 (2 * L)
        push_cast at hpow1; linarith only [hpow1, h2Lε]
      have h1 : 1 / (1 - ε) ^ (2 * L) ≤ 1 / 0.99 := one_div_le_one_div_of_le (by norm_num) hpow_ge
      have hT_le_N : (T : ℝ) ≤ 1.011 * (N : ℝ) := by linarith only [hN_ge_T]
      unfold theta0
      have hmul := mul_le_mul h1 (show (0.01 : ℝ) * ((T : ℝ) / 2) ≤ 0.01 * (1.011 * (N : ℝ) / 2) by linarith only [hT_le_N])
        (by positivity) (by norm_num)
      linarith only [hmul, hN_pos_real]
    have htr_ub : 2 * (R'.card : ℝ) * (binaryEntropy bar_ζ + bar_ζ * ((L / 2 : ℕ) : ℝ)) ≤ 0.002 * (N : ℝ) := by
      have h1 : binaryEntropy bar_ζ ≤ 0.0003 * ((L / 2 : ℕ) : ℝ) := by
        rw [hL_half]; linarith only [hbin_ζ_le, hL_lo, hM_ge]
      have h2 : binaryEntropy bar_ζ + bar_ζ * ((L / 2 : ℕ) : ℝ) ≤ 0.0028 * ((L / 2 : ℕ) : ℝ) := by
        have := mul_le_mul_of_nonneg_right hbar_ζ_le (by positivity : (0 : ℝ) ≤ ((L / 2 : ℕ) : ℝ))
        linarith only [h1, this]
      have hmul := mul_le_mul_of_nonneg_left h2
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg _) : (0 : ℝ) ≤ 2 * (R'.card : ℝ))
      linarith only [hmul, hRL2, show 2 * (R'.card : ℝ) * (0.0028 * ((L / 2 : ℕ) : ℝ)) = 0.0056 * ((R'.card : ℝ) * ((L / 2 : ℕ) : ℝ)) by ring]
    have hinner : (R'.card : ℝ) * ((L / 2 : ℕ) : ℝ) * 0.96 ≤
        (∑ r ∈ R', maskExpect ε hε0.le hε_le1 (fun e => distExpect (treeLaw T) (fun xy =>
          ∑ k : Fin T, if k.val % 2 = 1 then
            bitCondEntropy (strat.noiseless (maskW0 off L r.val e)) k (blockStart off L r.val + L)
              ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
              (transcriptBefore (strat.noiseless (maskW0 off L r.val e)) (blockStart off L r.val + L) xy) -
            bitCondEntropy (strat.noiseless (maskW0 off L r.val e)) k (blockStart off L r.val + 2 * L)
              ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
              (transcriptBefore (strat.noiseless (maskW0 off L r.val e)) (blockStart off L r.val + 2 * L) xy)
          else 0))) -
        (1 / (1 - ε) ^ (2 * L)) * (theta0 * ((T : ℝ) / 2)) -
        2 * (R'.card : ℝ) * (binaryEntropy bar_ζ + bar_ζ * ((L / 2 : ℕ) : ℝ)) := by
      -- `0.96 * R'.card * (L/2) ≤ 0.96 * 0.25 * N = 0.24 * N`, while RHS ≥ `(0.248 - 0.0055 - 0.002) * N = 0.2405 * N`!
      have hW0_ge : 0.248 * (N : ℝ) ≤
          ∑ r ∈ R', maskExpect ε hε0.le hε_le1 (fun e => distExpect (treeLaw T) (fun xy =>
            ∑ k : Fin T, if k.val % 2 = 1 then
              bitCondEntropy (strat.noiseless (maskW0 off L r.val e)) k (blockStart off L r.val + L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
                (transcriptBefore (strat.noiseless (maskW0 off L r.val e)) (blockStart off L r.val + L) xy) -
              bitCondEntropy (strat.noiseless (maskW0 off L r.val e)) k (blockStart off L r.val + 2 * L)
                ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
                (transcriptBefore (strat.noiseless (maskW0 off L r.val e)) (blockStart off L r.val + 2 * L) xy)
            else 0)) := le_trans hW0_lo hW0_drop
      linarith only [hW0_ge, hold_ub, htr_ub, hRL2]
    have hmul := mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg _ : (0 : ℝ) ≤ ((L / 2 : ℕ) : ℝ))
    have hmul_eq : (R'.card : ℝ) * ((L / 2 : ℕ) : ℝ) * ((L / 2 : ℕ) : ℝ) * 0.96 =
        ((L / 2 : ℕ) : ℝ) * ((R'.card : ℝ) * ((L / 2 : ℕ) : ℝ) * 0.96) := by ring
    rw [hmul_eq]; exact le_trans hmul hdrop1'
  -- Step 5: Plug Steps 3 & 4 into `bob_waste_good_blocks_lower` (eq. (509)) and derive a contradiction with `E[W_B] ≤ Δ`!
  have hWB_lo := bob_waste_good_blocks_lower hε0.le hε_le1 strat off L K hL_ge2 hK
  have hWB_hi : maskExpect ε hε0.le hε_le1 (fun e => offPathWasteB (strat.noiseless e)) ≤ Δ := by
    calc maskExpect ε hε0.le hε_le1 (fun e => offPathWasteB (strat.noiseless e))
        ≤ maskExpect ε hε0.le hε_le1 (fun e => offPathWasteA (strat.noiseless e) + offPathWasteB (strat.noiseless e)) :=
          maskExpect_mono fun e => le_add_of_nonneg_left (by
            unfold offPathWasteA
            exact Finset.sum_nonneg fun m _ =>
              (distExpect_const _ 0).symm.le.trans (distExpect_mono _ fun xy =>
                subtreeDeficitX_nonneg (strat.noiseless e) m.1 _ N _ _))
      _ ≤ Δ := hbud.2.1
  have hsum_ones : (∑ r ∈ R', ∑ _tStar ∈ firstHalfAlice strat.schedule off L r.val,
        ∑ _tBob ∈ secondHalfBob strat.schedule off L r.val, (1 : ℝ)) =
      (R'.card : ℝ) * ((L / 2 : ℕ) : ℝ) * ((L / 2 : ℕ) : ℝ) := by
    have h1 : ∀ r ∈ R', ∑ _tStar ∈ firstHalfAlice strat.schedule off L r.val,
        ∑ _tBob ∈ secondHalfBob strat.schedule off L r.val, (1 : ℝ) =
        ((L / 2 : ℕ) : ℝ) * ((L / 2 : ℕ) : ℝ) := by
      intro r hr; simp [hcard_fha r hr, hcard_shb r hr]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; ring
  have hdiff_ge : (R'.card : ℝ) * ((L / 2 : ℕ) : ℝ) * ((L / 2 : ℕ) : ℝ) * 0.036 ≤
      ∑ r ∈ R', ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
        ∑ tBob ∈ secondHalfBob strat.schedule off L r.val,
          (maskExpect ε hε0.le hε_le1 (fun e => distExpect (treeLaw T) (fun xy =>
            min (aliceMinoritySumBefore strat (maskW1 off L r.val e tStar) tStar tBob.val xy) 1)) -
          (1 - maskExpect ε hε0.le hε_le1 (fun e => distExpect (treeLaw T) (fun xy =>
            bobNewEntropyDrop strat (maskW1 off L r.val e tStar) tStar tBob.val xy)))) := by
    have hrearr : (∑ r ∈ R', ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
          ∑ tBob ∈ secondHalfBob strat.schedule off L r.val,
            (maskExpect ε hε0.le hε_le1 (fun e => distExpect (treeLaw T) (fun xy =>
              min (aliceMinoritySumBefore strat (maskW1 off L r.val e tStar) tStar tBob.val xy) 1)) -
            (1 - maskExpect ε hε0.le hε_le1 (fun e => distExpect (treeLaw T) (fun xy =>
              bobNewEntropyDrop strat (maskW1 off L r.val e tStar) tStar tBob.val xy))))) =
        (∑ r ∈ R', ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
          ∑ tBob ∈ secondHalfBob strat.schedule off L r.val,
            maskExpect ε hε0.le hε_le1 (fun e => distExpect (treeLaw T) (fun xy =>
              min (aliceMinoritySumBefore strat (maskW1 off L r.val e tStar) tStar tBob.val xy) 1))) -
        (∑ r ∈ R', ∑ _tStar ∈ firstHalfAlice strat.schedule off L r.val,
          ∑ _tBob ∈ secondHalfBob strat.schedule off L r.val, (1 : ℝ)) +
        (∑ r ∈ R', ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
          ∑ tBob ∈ secondHalfBob strat.schedule off L r.val,
            maskExpect ε hε0.le hε_le1 (fun e => distExpect (treeLaw T) (fun xy =>
              bobNewEntropyDrop strat (maskW1 off L r.val e tStar) tStar tBob.val xy))) := by
      let A := fun (r : Fin K) (tStar tBob : Fin N) =>
        maskExpect ε hε0.le hε_le1 (fun e => distExpect (treeLaw T) (fun xy =>
          min (aliceMinoritySumBefore strat (maskW1 off L r.val e tStar) tStar tBob.val xy) 1))
      let B := fun (r : Fin K) (tStar tBob : Fin N) =>
        maskExpect ε hε0.le hε_le1 (fun e => distExpect (treeLaw T) (fun xy =>
          bobNewEntropyDrop strat (maskW1 off L r.val e tStar) tStar tBob.val xy))
      change (∑ r ∈ R', ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
          ∑ tBob ∈ secondHalfBob strat.schedule off L r.val, (A r tStar tBob - (1 - B r tStar tBob))) =
        (∑ r ∈ R', ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
          ∑ tBob ∈ secondHalfBob strat.schedule off L r.val, A r tStar tBob) -
        (∑ r ∈ R', ∑ _tStar ∈ firstHalfAlice strat.schedule off L r.val,
          ∑ _tBob ∈ secondHalfBob strat.schedule off L r.val, (1 : ℝ)) +
        (∑ r ∈ R', ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
          ∑ tBob ∈ secondHalfBob strat.schedule off L r.val, B r tStar tBob)
      have hpt : ∀ r tStar tBob, A r tStar tBob - (1 - B r tStar tBob) = A r tStar tBob - 1 + B r tStar tBob :=
        fun _ _ _ => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hrearr, hsum_ones]; linarith [hmin_sum_ge, hW1_drop_ge]
  have hpow_ge : (0.99 : ℝ) ≤ (1 - ε) ^ (2 * L - 1) := by
    have h1 := one_sub_mul_le_pow hε0.le hε_le1 (2 * L - 1)
    have h2 : ((2 * L - 1 : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (show 2 * L - 1 ≤ 2 * L by omega)
    have h3 : ((2 * L - 1 : ℕ) : ℝ) * ε ≤ 2 * (L : ℝ) * ε := mul_le_mul_of_nonneg_right h2 hε0.le
    linarith only [h1, h3, h2Lε]
  have hfinal_lo : 0.008 * ε * M * (N : ℝ) ≤
      ε * (1 - ε) ^ (2 * L - 1) * ((R'.card : ℝ) * ((L / 2 : ℕ) : ℝ) * ((L / 2 : ℕ) : ℝ) * 0.036) := by
    have hRL2_lo : 0.24 * (N : ℝ) ≤ (R'.card : ℝ) * ((L / 2 : ℕ) : ℝ) := by
      rw [hL_half]
      have hmul := mul_le_mul_of_nonneg_right hR'_lo (by positivity : (0 : ℝ) ≤ (L : ℝ) / 2)
      have heq : 0.99 * ((N : ℝ) / (2 * (L : ℝ))) * ((L : ℝ) / 2) = 0.2475 * (N : ℝ) := by
        field_simp [(by positivity : (0 : ℝ) < (L : ℝ)).ne']; ring
      linarith only [hmul, heq, hN_pos_real]
    have hL2_lo : M ≤ ((L / 2 : ℕ) : ℝ) := by rw [hL_half]; linarith only [hL_lo]
    have h1 : 0.24 * (N : ℝ) * M ≤ (R'.card : ℝ) * ((L / 2 : ℕ) : ℝ) * ((L / 2 : ℕ) : ℝ) :=
      mul_le_mul hRL2_lo hL2_lo (by linarith only [hM_ge]) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have h2 := mul_le_mul hpow_ge (mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 0.036))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hN_pos_real.le) (by linarith only [hM_ge])) (by norm_num))
      (pow_nonneg (by linarith only [hε_le1]) _)
    have h3 := mul_le_mul_of_nonneg_left h2 hε0.le
    have hεMN : 0 ≤ ε * M * (N : ℝ) := mul_nonneg hMε_pos.le hN_pos_real.le
    linarith only [h3, hεMN, show ε * (0.99 * (0.24 * (N : ℝ) * M * 0.036)) = 0.0085536 * (ε * M * (N : ℝ)) by ring,
      show ε * (1 - ε) ^ (2 * L - 1) * ((R'.card : ℝ) * ((L / 2 : ℕ) : ℝ) * ((L / 2 : ℕ) : ℝ) * 0.036) =
        ε * ((1 - ε) ^ (2 * L - 1) * ((R'.card : ℝ) * ((L / 2 : ℕ) : ℝ) * ((L / 2 : ℕ) : ℝ) * 0.036)) by ring]
  have hcontra : 0.008 * ε * M * (N : ℝ) ≤ Δ := by
    have hmul := mul_le_mul_of_nonneg_left hdiff_ge (by positivity : (0 : ℝ) ≤ ε * (1 - ε) ^ (2 * L - 1))
    linarith only [hfinal_lo, hmul, hWB_lo, hWB_hi]
  -- Contradiction: `0.008 * ε * M * N ≤ Δ ≤ 0.00051 * ε * M * N`!
  dsimp only [ρ, c0] at hΔ_le
  have hεMN_pos : 0 < ε * M * (N : ℝ) := mul_pos hMε_pos hN_pos_real
  linarith only [hcontra, hΔ_le, hεMN_pos]

/-- **Corollary 1 (`cor:small-eps-scaling`):**
Exact small-`ε` scaling of non-feedback interactive coding capacity over `BEC(ε)`:
there exists `ε₀ > 0` such that for all `ε ∈ (0, ε₀)` (with `ε ≤ 1`),
`5e-4 * ε * log₂(1 / ε) ≤ 1 - privateCapacity ε ≤ 24 * ε * log₂(1 / ε)`. -/
theorem small_eps_exact_scaling :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, (hε0 : 0 < ε) → (hε_le1 : ε ≤ 1) → ε < ε₀ →
      (5e-4 : ℝ) * ε * Real.logb 2 (1 / ε) ≤ 1 - privateCapacity ε hε0.le hε_le1 ∧
      1 - privateCapacity ε hε0.le hε_le1 ≤ 24 * ε * Real.logb 2 (1 / ε) := by
  obtain ⟨ε_conv, hε_conv_pos, hconv⟩ := small_eps_non_feedback_converse
  refine ⟨min ε_conv ((2 : ℝ) ^ (-12 : ℤ)), lt_min hε_conv_pos (by positivity), ?_⟩
  intro ε hε0 hε_le1 hε1
  have h1 : ε < ε_conv := lt_of_lt_of_le hε1 (min_le_left _ _)
  have h2 : ε < (2 : ℝ) ^ (-12 : ℤ) := lt_of_lt_of_le hε1 (min_le_right _ _)
  have hup := hconv ε hε0 hε_le1 h1
  have hlo := small_eps_achievability hε0 h2
  constructor
  · linarith
  · linarith

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
