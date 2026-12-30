import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.HighSnrAchievability
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.HighSnrUniqueness

/-! High-SNR matching converse, sharp capacity deficit equivalent, and optimal margin expansions. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Asymptotics Filter Matrix MeasureTheory ProbabilityTheory Real Set
open InfoTheory.PaperProofs.OpticalIntensityPeakPlateau (normalCdf normalCdf_pos normalPdf normalPdf_formula)
open scoped Topology BigOperators

variable {n r : ℕ}

/-- Elementary scalar inequality `e^{-d} + a d ≥ a (1 - log a)`. -/
theorem exp_neg_add_mul_ge {a : ℝ} (ha : 0 < a) (d : ℝ) :
    a * (1 - log a) ≤ exp (-d) + a * d := by
  have h1 : -(d + log a) + 1 ≤ exp (-(d + log a)) := add_one_le_exp _
  have h2 : exp (-(d + log a)) = exp (-d) * a⁻¹ := by
    rw [neg_add, exp_add, exp_neg, exp_neg, exp_log ha]
  rw [h2] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 ha.le
  rw [mul_left_comm, mul_inv_cancel₀ ha.ne', mul_one] at h3
  linarith

/-- Quantitative gap in `e^{-d} + a d ≥ a (1 - log a)` away from `d = -log a`. -/
theorem exp_neg_add_mul_gap {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ δ > 0, ∀ d : ℝ, ε ≤ |d + log a| →
      a * (1 - log a) + δ ≤ exp (-d) + a * d := by
  have hpos1 : 0 < exp ε - 1 - ε := by
    have h := add_one_lt_exp hε.ne'
    linarith
  have hpos2 : 0 < exp (-ε) - 1 + ε := by
    have h := add_one_lt_exp (neg_ne_zero.mpr hε.ne')
    linarith
  let δ₀ : ℝ := min (exp ε - 1 - ε) (exp (-ε) - 1 + ε)
  have hδ₀ : 0 < δ₀ := lt_min hpos1 hpos2
  refine ⟨a * δ₀, mul_pos ha hδ₀, ?_⟩
  intro d hd
  let u := -(d + log a)
  have hu_abs : ε ≤ |u| := by simpa only [u, abs_neg] using hd
  have hgap_u : δ₀ ≤ exp u - 1 - u := by
    rcases le_or_gt 0 u with hu0 | hu0
    · have hge : ε ≤ u := by rwa [abs_of_nonneg hu0] at hu_abs
      have hmono : exp ε - 1 - ε ≤ exp u - 1 - u := by
        have h := add_one_le_exp (u - ε)
        have hexp : exp u = exp ε * exp (u - ε) := by rw [← exp_add]; ring_nf
        have he1 : 1 ≤ exp ε := one_le_exp hε.le
        nlinarith [exp_pos ε, exp_pos (u - ε)]
      exact (min_le_left _ _).trans hmono
    · have hle : u ≤ -ε := by
        rw [abs_of_neg hu0] at hu_abs; linarith
      have hmono : exp (-ε) - 1 + ε ≤ exp u - 1 - u := by
        have he1 : exp (-ε) ≤ 1 := exp_le_one_iff.mpr (by linarith)
        have hdiff : 0 ≤ -ε - u := by linarith
        have hmul : exp (-ε) * (-ε - u) ≤ 1 * (-ε - u) := mul_le_mul_of_nonneg_right he1 hdiff
        have hconv : exp (-ε) - exp u ≤ (-ε - u) * exp (-ε) := by
          have h' := add_one_le_exp (u - (-ε))
          have hexp' : exp u = exp (-ε) * exp (u - (-ε)) := by rw [← exp_add]; ring_nf
          nlinarith [exp_pos (-ε)]
        linarith
      exact (min_le_right _ _).trans hmono
  have hexp_u : exp u = exp (-d) * a⁻¹ := by
    dsimp only [u]; rw [neg_add, exp_add, exp_neg, exp_neg, exp_log ha]
  rw [hexp_u] at hgap_u
  have hmul := mul_le_mul_of_nonneg_left hgap_u ha.le
  rw [mul_sub, mul_sub, mul_left_comm, mul_inv_cancel₀ ha.ne', mul_one] at hmul
  dsimp only [u] at hmul
  linarith

/-- Uniform convergence of `g(t + d/t) / g(t) → e^{-d}` on any compact interval `[-M, M]`. -/
theorem gaussianConditionalEntropy_shift_uniform_on_Icc {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ d ∈ Icc (-M) M,
      |gaussianConditionalEntropy (t + d / t) / gaussianConditionalEntropy t - exp (-d)| ≤ ε := by
  have huc : UniformContinuousOn (fun x : ℝ => exp (-x)) (Icc (-M) M) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (by fun_prop)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_unif⟩ := huc (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * M / δ)
  let m : ℕ := N + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let grid : Fin (m + 1) → ℝ := fun k => -M + (k : ℝ) * (2 * M / (m : ℝ))
  have hgrid_mem (k : Fin (m + 1)) : grid k ∈ Icc (-M) M := by
    constructor
    · dsimp only [grid]
      have : 0 ≤ (k : ℝ) * (2 * M / (m : ℝ)) := by positivity
      linarith
    · dsimp only [grid]
      have hk : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.isLt
      have h1 : (k : ℝ) * (2 * M / (m : ℝ)) ≤ (m : ℝ) * (2 * M / (m : ℝ)) :=
        mul_le_mul_of_nonneg_right hk (by positivity)
      rw [mul_div_cancel₀ _ hm_pos.ne'] at h1
      linarith
  have hstep_lt : 2 * M / (m : ℝ) < δ := by
    have hm_gt : 2 * M / δ < (m : ℝ) := hN.trans (by exact_mod_cast Nat.lt_succ_self N)
    rw [div_lt_iff₀ hm_pos]
    rw [div_lt_iff₀ hδ] at hm_gt
    rwa [mul_comm δ]
  have hgrid_ev : ∀ᶠ t : ℝ in atTop, ∀ k : Fin (m + 1),
      |gaussianConditionalEntropy (t + grid k / t) / gaussianConditionalEntropy t -
        exp (-grid k)| < ε / 2 := by
    rw [eventually_all]
    intro k
    have h := (Metric.tendsto_nhds.mp (gaussianConditionalEntropy_inverse_margin_shift_tendsto (grid k)))
      (ε / 2) (half_pos hε)
    filter_upwards [h] with t ht
    simpa only [Real.dist_eq] using ht
  have hpos_ev : ∀ᶠ t : ℝ in atTop, 0 ≤ t + (-M) / t := by
    have hdiv : Tendsto (fun t : ℝ => (-M) / t) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_atTop_zero.const_mul (-M)
    exact (tendsto_id.atTop_add hdiv).eventually (eventually_ge_atTop 0)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hgrid_ev, hpos_ev] with t ht hgt hp0
  intro d hd
  have hg_pos := gaussianConditionalEntropy_pos t
  by_cases hM0 : M = 0
  · have hd0 : d = 0 := by linarith [hd.1, hd.2]
    subst hd0
    have h0 := hgt ⟨0, Nat.zero_lt_succ m⟩
    have h0' : |gaussianConditionalEntropy t / gaussianConditionalEntropy t - exp 0| < ε / 2 := by
      simpa [grid, hM0] using h0
    simpa using h0'.le.trans (by linarith)
  · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
    let idx : ℕ := min N (Nat.floor ((d + M) / (2 * M / (m : ℝ))))
    have hidx_lt : idx < m := lt_of_le_of_lt (min_le_left _ _) (Nat.lt_succ_self N)
    let k₀ : Fin (m + 1) := ⟨idx, Nat.lt_succ_of_lt hidx_lt⟩
    let k₁ : Fin (m + 1) := ⟨idx + 1, Nat.succ_lt_succ hidx_lt⟩
    have hstep_pos : 0 < 2 * M / (m : ℝ) := by positivity
    have hq_nonneg : 0 ≤ (d + M) / (2 * M / (m : ℝ)) := div_nonneg (by linarith [hd.1]) hstep_pos.le
    have hle_k0 : grid k₀ ≤ d := by
      dsimp only [grid, k₀, idx]
      have hfl : (min N (Nat.floor ((d + M) / (2 * M / (m : ℝ)))) : ℝ) ≤
          (d + M) / (2 * M / (m : ℝ)) := by
        have h1 : (min N (Nat.floor ((d + M) / (2 * M / (m : ℝ)))) : ℝ) ≤
            (Nat.floor ((d + M) / (2 * M / (m : ℝ))) : ℝ) := by exact_mod_cast min_le_right _ _
        exact h1.trans (Nat.floor_le hq_nonneg)
      have hmul := mul_le_mul_of_nonneg_right hfl hstep_pos.le
      rw [div_mul_cancel₀ _ hstep_pos.ne'] at hmul
      rw [Nat.cast_min]
      linarith
    have hle_k1 : d ≤ grid k₁ := by
      dsimp only [grid, k₁, idx]
      by_cases hcase : Nat.floor ((d + M) / (2 * M / (m : ℝ))) ≤ N
      · rw [min_eq_right hcase]
        have hlt := Nat.lt_floor_add_one ((d + M) / (2 * M / (m : ℝ)))
        have hcast : ((Nat.floor ((d + M) / (2 * M / (m : ℝ))) + 1 : ℕ) : ℝ) =
            (Nat.floor ((d + M) / (2 * M / (m : ℝ))) : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        have hmul := mul_le_mul_of_nonneg_right hlt.le hstep_pos.le
        rw [div_mul_cancel₀ _ hstep_pos.ne'] at hmul
        linarith
      · rw [min_eq_left (le_of_not_ge hcase)]
        have hcast : ((N + 1 : ℕ) : ℝ) = (m : ℝ) := rfl
        rw [hcast, mul_div_cancel₀ _ hm_pos.ne']
        linarith [hd.2]
    have hdist0 : dist d (grid k₀) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle_k0)]
      have hdiff : grid k₁ - grid k₀ = 2 * M / (m : ℝ) := by
        dsimp only [grid, k₀, k₁]; push_cast; ring
      linarith
    have hdist1 : dist d (grid k₁) < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle_k1)]
      have hdiff : grid k₁ - grid k₀ = 2 * M / (m : ℝ) := by
        dsimp only [grid, k₀, k₁]; push_cast; ring
      linarith
    have hexp0 : |exp (-d) - exp (-grid k₀)| < ε / 2 := by
      simpa only [Real.dist_eq] using hδ_unif d hd (grid k₀) (hgrid_mem k₀) hdist0
    have hexp1 : |exp (-d) - exp (-grid k₁)| < ε / 2 := by
      simpa only [Real.dist_eq] using hδ_unif d hd (grid k₁) (hgrid_mem k₁) hdist1
    have hnn0 : 0 ≤ t + grid k₀ / t := by
      have : (-M) / t ≤ grid k₀ / t := div_le_div_of_nonneg_right (hgrid_mem k₀).1 ht.le
      linarith
    have hle1 : t + grid k₀ / t ≤ t + d / t := by gcongr
    have hle2 : t + d / t ≤ t + grid k₁ / t := by gcongr
    have hmono1 := antitoneOn_gaussianConditionalEntropy hnn0 (hnn0.trans hle1) hle1
    have hmono2 := antitoneOn_gaussianConditionalEntropy (hnn0.trans hle1) (hnn0.trans (hle1.trans hle2)) hle2
    have hd1 := div_le_div_of_nonneg_right hmono1 hg_pos.le
    have hd2 := div_le_div_of_nonneg_right hmono2 hg_pos.le
    have hg0 := abs_lt.mp (hgt k₀)
    have hg1 := abs_lt.mp (hgt k₁)
    have he0 := abs_lt.mp hexp0
    have he1 := abs_lt.mp hexp1
    rw [abs_le]
    constructor <;> linarith

/-- Rapid decay: `t^2 * √(g(t)) → 0` as `t → ∞`. -/
theorem tendsto_sq_mul_sqrt_gaussianConditionalEntropy :
    Tendsto (fun t : ℝ => t ^ 2 * sqrt (gaussianConditionalEntropy t)) atTop (𝓝 0) := by
  have hequiv := gaussianConditionalEntropy_isEquivalent_pdf_mul
  have hne : ∀ᶠ t : ℝ in atTop, t * normalPdf t / 2 ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (div_pos (mul_pos ht (InfoTheory.PaperProofs.OpticalIntensityPeakPlateau.normalPdf_pos t))
      (by norm_num)).ne'
  have hratio := (isEquivalent_iff_tendsto_one hne).mp hequiv
  have hle_pdf : ∀ᶠ t : ℝ in atTop, gaussianConditionalEntropy t ≤ t * normalPdf t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_order.1 hratio).2 2 (by norm_num)] with t ht hr
    have hpos : 0 < t * normalPdf t / 2 :=
      div_pos (mul_pos ht (InfoTheory.PaperProofs.OpticalIntensityPeakPlateau.normalPdf_pos t)) (by norm_num)
    have := (div_lt_iff₀ hpos).mp hr
    linarith
  have hinv_lim : Tendsto (fun t : ℝ => 64 * t⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul (64 : ℝ)
  refine squeeze_zero' ?_ ?_ hinv_lim
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
    exact mul_nonneg (sq_nonneg t) (sqrt_nonneg _)
  · filter_upwards [eventually_ge_atTop (1 : ℝ), hle_pdf] with t ht hpdf
    have htpos : 0 < t := by linarith
    have hpdf_le : normalPdf t ≤ exp (-(1 / 2) * t ^ 2) := by
      rw [normalPdf_formula]
      have hpi : (1 : ℝ) ≤ sqrt (2 * π) := by
        rw [← sqrt_one]; exact sqrt_le_sqrt (by linarith [pi_gt_three])
      have hinv : (sqrt (2 * π))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi
      nlinarith [exp_pos (-(1 / 2) * t ^ 2)]
    have hexp_lb : (t ^ 2 / 8) ^ 4 ≤ exp (t ^ 2 / 2) := by
      have h1 : t ^ 2 / 8 ≤ exp (t ^ 2 / 8) := by linarith [add_one_le_exp (t ^ 2 / 8)]
      have h2 := pow_le_pow_left₀ (by positivity) h1 4
      rwa [← exp_nat_mul, show (4 : ℕ) * (t ^ 2 / 8) = t ^ 2 / 2 by push_cast; ring] at h2
    have hexp_ub : exp (-(1 / 2) * t ^ 2) ≤ 4096 / t ^ 8 := by
      rw [show -(1 / 2) * t ^ 2 = -(t ^ 2 / 2) by ring, exp_neg]
      rw [inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (by positivity)]
      calc 1 * t ^ 8 = 4096 * (t ^ 2 / 8) ^ 4 := by ring
        _ ≤ 4096 * exp (t ^ 2 / 2) := mul_le_mul_of_nonneg_left hexp_lb (by norm_num)
    have hg_ub : gaussianConditionalEntropy t ≤ 4096 / t ^ 7 := by
      calc gaussianConditionalEntropy t ≤ t * normalPdf t := hpdf
        _ ≤ t * (4096 / t ^ 8) := mul_le_mul_of_nonneg_left (hpdf_le.trans hexp_ub) htpos.le
        _ = 4096 / t ^ 7 := by field_simp [htpos.ne']
    have hsq_le : gaussianConditionalEntropy t ≤ (64 / t ^ 3) ^ 2 := by
      refine hg_ub.trans ?_
      rw [div_pow, show (64 : ℝ) ^ 2 = 4096 by norm_num, ← pow_mul]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ ht (by decide : 6 ≤ 7))
    have hsqrt_le : sqrt (gaussianConditionalEntropy t) ≤ 64 / t ^ 3 := by
      calc sqrt (gaussianConditionalEntropy t) ≤ sqrt ((64 / t ^ 3) ^ 2) := sqrt_le_sqrt hsq_le
        _ = 64 / t ^ 3 := sqrt_sq (by positivity)
    calc t ^ 2 * sqrt (gaussianConditionalEntropy t) ≤ t ^ 2 * (64 / t ^ 3) :=
          mul_le_mul_of_nonneg_left hsqrt_le (sq_nonneg t)
      _ = 64 * t⁻¹ := by field_simp [htpos.ne']

/-- Positive-definiteness coercivity of `receiveMarginPower H y`. -/
theorem receiveMarginPower_coercive (H : Matrix (Fin r) (Fin n) ℝ) (hr : 0 < r)
    (hH : Function.Surjective H.mulVec) :
    ∃ m > 0, ∀ (y : Fin r → Bool) (v : Fin r → ℝ),
      m * (∑ i : Fin r, v i ^ 2) ≤ receiveMarginPower H y v := by
  let S : Set (Fin r → ℝ) := {v | (∑ i : Fin r, v i ^ 2) = 1}
  have hS_ne : S.Nonempty := by
    refine ⟨Pi.single ⟨0, hr⟩ 1, ?_⟩
    simp [S, Pi.single_apply]
  have hS_compact : IsCompact S := by
    have hclosed : IsClosed S := isClosed_eq (by fun_prop) continuous_const
    have hsub : S ⊆ {v : Fin r → ℝ | inputPower v ≤ 1} := fun v hv => le_of_eq hv
    exact (isCompact_power_sublevel (n := r) 1).of_isClosed_subset hclosed hsub
  have hcont (y : Fin r → Bool) : Continuous (receiveMarginPower H y) := by
    unfold receiveMarginPower inputPower signedReceiveMargins
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hex (y : Fin r → Bool) : ∃ m > 0, ∀ v ∈ S, m ≤ receiveMarginPower H y v := by
    obtain ⟨v₀, hv₀, hv₀min⟩ := hS_compact.exists_isMinOn hS_ne (hcont y).continuousOn
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      have h1 : (∑ i : Fin r, v₀ i ^ 2) = 1 := hv₀
      simp [h0] at h1
    exact ⟨receiveMarginPower H y v₀, receiveMarginPower_pos_of_ne_zero H hH y hv₀_ne,
      fun v hv => hv₀min hv⟩
  choose my hmy_pos hmy_le using hex
  obtain ⟨y₀, _, hy₀_min⟩ := Finset.exists_min_image Finset.univ my Finset.univ_nonempty
  refine ⟨my y₀, hmy_pos y₀, ?_⟩
  intro y v
  by_cases hv : v = 0
  · subst hv
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero]
    exact receiveMarginPower_nonneg H y 0
  · let s := sqrt (∑ i : Fin r, v i ^ 2)
    have hsum_pos : 0 < ∑ i : Fin r, v i ^ 2 := inputPower_pos_of_nonzero hv
    have hs_pos : 0 < s := sqrt_pos.mpr hsum_pos
    have hs_sq : s ^ 2 = ∑ i : Fin r, v i ^ 2 := sq_sqrt hsum_pos.le
    let u : Fin r → ℝ := s⁻¹ • v
    have hu_mem : u ∈ S := by
      change (∑ i : Fin r, (s⁻¹ * v i) ^ 2) = 1
      simp_rw [mul_pow, ← Finset.mul_sum, ← hs_sq]
      field_simp [hs_pos.ne']
    have hv_eq : v = s • u := by
      funext i
      simp only [u, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
    have hpow : receiveMarginPower H y v = s ^ 2 * receiveMarginPower H y u := by
      conv_lhs => rw [hv_eq]
      exact receiveMarginPower_smul H y s u
    rw [hpow, hs_sq]
    have hm_le : my y₀ ≤ receiveMarginPower H y u := (hy₀_min y (Finset.mem_univ y)).trans (hmy_le y u hu_mem)
    nlinarith [hsum_pos]

private theorem prod_one_sub_ge_one_sub_sum' {ι : Type*} (s : Finset ι) (q : ι → ℝ)
    (hq0 : ∀ i ∈ s, 0 ≤ q i) (hq1 : ∀ i ∈ s, q i ≤ 1) :
    1 - ∑ i ∈ s, q i ≤ ∏ i ∈ s, (1 - q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hih := ih (fun i hi => hq0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hq1 i (Finset.mem_insert_of_mem hi))
    have ha0 := hq0 a (Finset.mem_insert_self a s)
    have ha1 := hq1 a (Finset.mem_insert_self a s)
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, q i :=
      Finset.sum_nonneg fun i hi => hq0 i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- Quantitative weight convergence and uniform average-power replacement for high-SNR optimizers. -/
theorem highSnr_weights_and_avg_power (H : Matrix (Fin r) (Fin n) ℝ) (hr : 0 < r)
    (hH : Function.Surjective H.mulVec)
    (tStar : ℝ → (Fin r → Bool) → (Fin r → ℝ))
    (wStar : ℝ → (Fin r → Bool) → ℝ)
    (hOpt : ∀ᶠ P : ℝ in atTop, 0 < P ∧
      ∃ μ : ProbabilityMeasure (Fin n → ℝ),
        μ ∈ powerFeasible n P ∧
        gaussianMimoInformation (H : Fin r → Fin n → ℝ) μ = gaussianMimoCapacity H P ∧
        (∀ y i, (3/2 : ℝ) < tStar P y i) ∧
        (∀ y, 0 < wStar P y) ∧
        (∑ y, wStar P y = 1) ∧
        let x := fun y => receiveInverseGram H *ᵥ signedReceiveMargins y (tStar P y)
        ∀ (hw : ∀ y, 0 ≤ wStar P y) (hsum : ∑ y, wStar P y = 1),
          μ = atomicInput x (wStar P) hw hsum) :
    let K := highSnrK H hH
    (∀ y, Tendsto (fun P => wStar P y) atTop (𝓝 (uniformSignMass r))) ∧
    Tendsto (fun P => uniformSignMass r * ∑ y : Fin r → Bool, receiveMarginPower H y (tStar P y) - P)
      atTop (𝓝 0) ∧
    (∀ᶠ P in atTop, ∀ (μ : ProbabilityMeasure (Fin n → ℝ)),
      μ ∈ powerFeasible n P →
      gaussianMimoInformation (H : Fin r → Fin n → ℝ) μ = gaussianMimoCapacity H P →
      ∀ y, |gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) μ y - wStar P y| ≤
        (highSnrC H hH * K + 1) * gaussianConditionalEntropy (sqrt (P / K))) := by
  classical
  let K := highSnrK H hH
  let c := highSnrC H hH
  let B_ach : ℝ := c * K + 1
  have hK : 0 < K := highSnrK_pos H hr hH
  have hc : 0 < c := highSnrC_pos H hH
  have hB_ach_pos : 0 < B_ach := by positivity
  have hN_pos : 0 < uniformSignMass r := by unfold uniformSignMass; positivity
  have hT_atTop : Tendsto (fun P : ℝ => P / K) atTop atTop :=
    (tendsto_div_const_atTop_of_pos hK).mpr tendsto_id
  have ht0_atTop : Tendsto (fun P : ℝ => sqrt (P / K)) atTop atTop := tendsto_sqrt_atTop.comp hT_atTop
  have hach1 := gaussianMimo_highSnr_achievability H hr hH zero_lt_one
  have hg0_lim : Tendsto (fun P => gaussianConditionalEntropy (sqrt (P / K))) atTop (𝓝 0) := by
    have hq : Tendsto (fun t : ℝ => normalCdf (-t)) atTop (𝓝 0) := by
      have h1 : Tendsto gaussianPlus atTop (𝓝 1) := tendsto_cdf_atTop (gaussianReal 0 1)
      simp_rw [← gaussianPlus_eq_normalCdf, gaussianPlus_neg]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    have hb : Tendsto (fun t : ℝ => binEntropy (normalCdf (-t))) atTop (𝓝 0) := by
      have h := (binEntropy_continuous.continuousAt (x := (0 : ℝ))).tendsto.comp hq
      rw [binEntropy_zero] at h; exact h
    exact hb.comp ht0_atTop
  have hmarg_unif : ∀ᶠ P in atTop, ∀ y i,
      normalCdf (-(tStar P y i)) ≤ gaussianConditionalEntropy (tStar P y i) := by
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp normalCdf_neg_le_gaussianConditionalEntropy_eventually
    have hloc := gaussianMimo_highSnr_support_margins (H : Fin r → Fin n → ℝ) hr hH (le_max_left 0 M₀)
    filter_upwards [hOpt, hloc] with P ⟨hP, optμ, hfeas, hC, ht32, hwpos, hwsum, hatom⟩ ⟨_, hmarg⟩
    obtain ⟨price, hp₀, hp⟩ := gaussianMimoCapacity_has_supergradient (H : Fin r → Fin n → ℝ) hP
    intro y i
    let x := fun y => receiveInverseGram H *ᵥ signedReceiveMargins y (tStar P y)
    have hμ_eq := hatom (fun y => (hwpos y).le) hwsum
    have hx_supp : x y ∈ optμ.toMeasure.support := by
      rw [hμ_eq, Measure.mem_support_iff_forall]
      intro U hU
      have h1 : ENNReal.ofReal (wStar P y) ≤
          (atomicInput x (wStar P) (fun y => (hwpos y).le) hwsum).toMeasure {x y} := by
        unfold atomicInput
        change (∑ z : Fin r → Bool, ENNReal.ofReal (wStar P z) • Measure.dirac (x z)) {x y} ≥ _
        rw [← Measure.sum_fintype, Measure.sum_apply _ (measurableSet_singleton _), tsum_fintype]
        have hle := Finset.single_le_sum (f := fun z : Fin r → Bool =>
            (ENNReal.ofReal (wStar P z) • Measure.dirac (x z)) {x y})
          (fun _ _ => bot_le) (Finset.mem_univ y)
        simpa [Measure.dirac_apply' _ (measurableSet_singleton _)] using hle
      exact ((ENNReal.ofReal_pos.mpr (hwpos y)).trans_le h1).trans_le
        (measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hU)))
    have hgt := hmarg optμ hfeas hC price hp₀ hp (x y) hx_supp i
    have hrow : |rowReadout (H i) (x y)| = tStar P y i := by
      have h1 : rowReadout (H i) (x y) = outputSign (y i) * tStar P y i := by
        change (H *ᵥ x y) i = signedReceiveMargins y (tStar P y) i
        rw [receiveInverseGram_rightInverse H hH]
      rw [h1, abs_mul, abs_of_pos (show 0 < tStar P y i by linarith [ht32 y i])]
      cases y i <;> simp [outputSign]
    rw [hrow] at hgt
    exact hM₀ (tStar P y i) ((le_max_right 0 M₀).trans hgt.le)
  have hν_sub_w_ev : ∀ᶠ P in atTop,
      (∀ (μ : ProbabilityMeasure (Fin n → ℝ)),
        μ ∈ powerFeasible n P →
        gaussianMimoInformation (H : Fin r → Fin n → ℝ) μ = gaussianMimoCapacity H P →
        ∀ y, |gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) μ y - wStar P y| ≤
          B_ach * gaussianConditionalEntropy (sqrt (P / K))) ∧
      (∀ y, |wStar P y - uniformSignMass r| ≤
        sqrt (2 * B_ach * gaussianConditionalEntropy (sqrt (P / K))) +
          B_ach * gaussianConditionalEntropy (sqrt (P / K))) := by
    filter_upwards [hOpt, hach1, hmarg_unif] with P ⟨hP, optμ, hfeas, hC, ht32, hwpos, hwsum, hatom⟩ hach htail
    have hg0_pos := gaussianConditionalEntropy_pos (sqrt (P / K))
    have hΔ_le : (r : ℝ) * log 2 - gaussianMimoCapacity (H : Fin r → Fin n → ℝ) P ≤
        B_ach * gaussianConditionalEntropy (sqrt (P / K)) := (div_le_iff₀ hg0_pos).mp hach
    let x := fun y => receiveInverseGram H *ᵥ signedReceiveMargins y (tStar P y)
    have hμ_eq := hatom (fun y => (hwpos y).le) hwsum
    have hcond_eq : (∫ v, conditionalSignEntropy (H : Fin r → Fin n → ℝ) v ∂optμ.toMeasure) =
        ∑ z : Fin r → Bool, wStar P z * ∑ i : Fin r, gaussianConditionalEntropy (tStar P z i) := by
      rw [hμ_eq, atomicInput_integral]
      refine Finset.sum_congr rfl fun z _ => ?_
      congr 1
      rw [conditionalSignEntropy_eq_sum (H : Fin r → Fin n → ℝ) (x z)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hrow : rowReadout (H i) (x z) = outputSign (z i) * tStar P z i := by
        change (H *ᵥ x z) i = signedReceiveMargins z (tStar P z) i
        rw [receiveInverseGram_rightInverse H hH]
      rw [hrow, ← gaussianConditionalEntropy_abs]
      have habs : |outputSign (z i) * tStar P z i| = tStar P z i := by
        rw [abs_mul, abs_of_pos (show 0 < tStar P z i by linarith [ht32 z i])]
        cases z i <;> simp [outputSign]
      rw [habs]
    have hcond_le_Δ : ∑ z : Fin r → Bool, wStar P z * ∑ i : Fin r, gaussianConditionalEntropy (tStar P z i) ≤
        (r : ℝ) * log 2 - gaussianMimoCapacity (H : Fin r → Fin n → ℝ) P := by
      rw [← hcond_eq, ← hC]
      unfold gaussianMimoInformation
      linarith [gaussianMimoOutputEntropy_le_uniform (H : Fin r → Fin n → ℝ) optμ]
    have h1subW (z : Fin r → Bool) :
        1 - gaussianMimoMass (H : Fin r → Fin n → ℝ) (x z) z ≤
          ∑ i : Fin r, gaussianConditionalEntropy (tStar P z i) := by
      have hmass : gaussianMimoMass (H : Fin r → Fin n → ℝ) (x z) z =
          ∏ i : Fin r, (1 - normalCdf (-(tStar P z i))) := by
        unfold gaussianMimoMass
        refine Finset.prod_congr rfl fun i _ => ?_
        have hrow : rowReadout (H i) (x z) = outputSign (z i) * tStar P z i := by
          change (H *ᵥ x z) i = signedReceiveMargins z (tStar P z) i
          rw [receiveInverseGram_rightInverse H hH]
        rw [hrow]
        have hcomp : normalCdf (tStar P z i) = 1 - normalCdf (-(tStar P z i)) := by
          have := gaussianPlus_neg (tStar P z i)
          simp only [gaussianPlus_eq_normalCdf] at this; linarith
        cases z i <;> simp [outputSign, gaussianPlus_eq_normalCdf, hcomp]
      rw [hmass]
      have hprod := prod_one_sub_ge_one_sub_sum' Finset.univ (fun i => normalCdf (-(tStar P z i)))
        (fun i _ => (normalCdf_pos _).le)
        (fun i _ => by
          have := gaussianPlus_neg (tStar P z i)
          simp only [gaussianPlus_eq_normalCdf] at this; linarith [normalCdf_pos (tStar P z i)])
      have hsum : ∑ i : Fin r, normalCdf (-(tStar P z i)) ≤
          ∑ i : Fin r, gaussianConditionalEntropy (tStar P z i) :=
        Finset.sum_le_sum fun i _ => htail z i
      linarith
    have hνw (y : Fin r → Bool) :
        |gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) optμ y - wStar P y| ≤
          B_ach * gaussianConditionalEntropy (sqrt (P / K)) := by
      have hν_eq : gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) optμ y =
          ∑ z : Fin r → Bool, wStar P z * gaussianMimoMass (H : Fin r → Fin n → ℝ) (x z) y := by
        rw [hμ_eq]; unfold gaussianMimoOutputMass; exact atomicInput_integral _ _ _ _ _
      have hsplit : gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) optμ y - wStar P y =
          wStar P y * (gaussianMimoMass (H : Fin r → Fin n → ℝ) (x y) y - 1) +
          ∑ z ∈ Finset.univ.erase y, wStar P z * gaussianMimoMass (H : Fin r → Fin n → ℝ) (x z) y := by
        rw [hν_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y)]; ring
      rw [hsplit]
      have h1 : |wStar P y * (gaussianMimoMass (H : Fin r → Fin n → ℝ) (x y) y - 1)| ≤
          wStar P y * (1 - gaussianMimoMass (H : Fin r → Fin n → ℝ) (x y) y) := by
        have hle1 : gaussianMimoMass (H : Fin r → Fin n → ℝ) (x y) y ≤ 1 := by
          rw [← gaussianMimoMass_sum (H : Fin r → Fin n → ℝ) (x y)]
          exact Finset.single_le_sum
            (fun u _ => (gaussianMimoMass_pos (H : Fin r → Fin n → ℝ) (x y) u).le) (Finset.mem_univ y)
        rw [abs_mul, abs_of_pos (hwpos y), abs_of_nonpos (sub_nonpos.mpr hle1)]; linarith
      have h2 : |∑ z ∈ Finset.univ.erase y, wStar P z * gaussianMimoMass (H : Fin r → Fin n → ℝ) (x z) y| ≤
          ∑ z ∈ Finset.univ.erase y, wStar P z * (1 - gaussianMimoMass (H : Fin r → Fin n → ℝ) (x z) z) := by
        rw [abs_of_nonneg (Finset.sum_nonneg fun z _ =>
          mul_nonneg (hwpos z).le (gaussianMimoMass_pos (H : Fin r → Fin n → ℝ) (x z) y).le)]
        refine Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left ?_ (hwpos z).le
        have hzy : z ≠ y := Finset.ne_of_mem_erase hz
        have hpair : gaussianMimoMass (H : Fin r → Fin n → ℝ) (x z) y +
            gaussianMimoMass (H : Fin r → Fin n → ℝ) (x z) z ≤ 1 := by
          rw [← gaussianMimoMass_sum (H : Fin r → Fin n → ℝ) (x z)]
          have h := Finset.sum_le_sum_of_subset_of_nonneg
            (show ({y, z} : Finset (Fin r → Bool)) ⊆ Finset.univ from Finset.subset_univ _)
            (fun u _ _ => (gaussianMimoMass_pos (H : Fin r → Fin n → ℝ) (x z) u).le)
          rwa [Finset.sum_pair hzy.symm] at h
        linarith
      have hsum_all := Finset.add_sum_erase Finset.univ
        (fun z : Fin r → Bool => wStar P z * (1 - gaussianMimoMass (H : Fin r → Fin n → ℝ) (x z) z))
        (Finset.mem_univ y)
      calc
        _ ≤ |wStar P y * (gaussianMimoMass (H : Fin r → Fin n → ℝ) (x y) y - 1)| +
            |∑ z ∈ Finset.univ.erase y, wStar P z * gaussianMimoMass (H : Fin r → Fin n → ℝ) (x z) y| :=
          abs_add_le _ _
        _ ≤ ∑ z : Fin r → Bool, wStar P z * (1 - gaussianMimoMass (H : Fin r → Fin n → ℝ) (x z) z) := by
          linarith [h1, h2, hsum_all]
        _ ≤ ∑ z : Fin r → Bool, wStar P z * ∑ i : Fin r, gaussianConditionalEntropy (tStar P z i) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h1subW z) (hwpos z).le
        _ ≤ B_ach * gaussianConditionalEntropy (sqrt (P / K)) := hcond_le_Δ.trans hΔ_le
    refine ⟨fun μ hμ hCμ y => ?_, fun y => ?_⟩
    · have hout := congrFun (gaussianMimoOutput_unique (H : Fin r → Fin n → ℝ) hP.le hμ hfeas hCμ hC) y
      rw [hout]; exact hνw y
    · have hν_sub_U : |gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) optμ y - uniformSignMass r| ≤
          sqrt (2 * B_ach * gaussianConditionalEntropy (sqrt (P / K))) := by
        have hsq := gaussianMimoOutputMass_sub_uniform_sq_le (H : Fin r → Fin n → ℝ) optμ y
        have hdef := gaussianSignOutputDeficit_le_gap (H : Fin r → Fin n → ℝ) optμ
        rw [hC] at hdef
        have hle : (gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) optμ y - uniformSignMass r) ^ 2 ≤
            2 * B_ach * gaussianConditionalEntropy (sqrt (P / K)) := by
          unfold uniformSignMass; linarith
        calc |gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) optμ y - uniformSignMass r|
            = sqrt ((gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) optμ y - uniformSignMass r) ^ 2) :=
              (sqrt_sq_eq_abs _).symm
          _ ≤ sqrt (2 * B_ach * gaussianConditionalEntropy (sqrt (P / K))) := sqrt_le_sqrt hle
      have htri : |wStar P y - uniformSignMass r| ≤
          |gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) optμ y - uniformSignMass r| +
            |gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) optμ y - wStar P y| := by
        have : wStar P y - uniformSignMass r =
            (gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) optμ y - uniformSignMass r) -
            (gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) optμ y - wStar P y) := by ring
        rw [this]; exact abs_sub _ _
      linarith [hνw y]
  let C_w : ℝ := sqrt (2 * B_ach) + B_ach
  have hCw_pos : 0 < C_w := by positivity
  have hw_bound : ∀ᶠ P in atTop, ∀ y,
      |wStar P y - uniformSignMass r| ≤ C_w * sqrt (gaussianConditionalEntropy (sqrt (P / K))) := by
    filter_upwards [hν_sub_w_ev, (tendsto_order.1 hg0_lim).2 1 zero_lt_one] with P hP hg1 y
    have hg0 : 0 ≤ gaussianConditionalEntropy (sqrt (P / K)) := gaussianConditionalEntropy_nonneg _
    have hsq : gaussianConditionalEntropy (sqrt (P / K)) ≤ sqrt (gaussianConditionalEntropy (sqrt (P / K))) := by
      have h1 : sqrt (gaussianConditionalEntropy (sqrt (P / K))) ≤ 1 := by
        rw [← sqrt_one]; exact sqrt_le_sqrt hg1.le
      have h2 := sq_sqrt hg0
      nlinarith [sqrt_nonneg (gaussianConditionalEntropy (sqrt (P / K)))]
    have hmul_sqrt : sqrt (2 * B_ach * gaussianConditionalEntropy (sqrt (P / K))) =
        sqrt (2 * B_ach) * sqrt (gaussianConditionalEntropy (sqrt (P / K))) :=
      sqrt_mul (by positivity) _
    dsimp only [C_w]
    linarith [hP.2 y, hmul_sqrt, mul_le_mul_of_nonneg_left hsq hB_ach_pos.le]
  have hw_lim (y : Fin r → Bool) : Tendsto (fun P => wStar P y) atTop (𝓝 (uniformSignMass r)) := by
    have hsqrt_lim : Tendsto (fun P => C_w * sqrt (gaussianConditionalEntropy (sqrt (P / K)))) atTop (𝓝 0) := by
      have hs : Tendsto (fun P => sqrt (gaussianConditionalEntropy (sqrt (P / K)))) atTop (𝓝 0) := by
        have h := (continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.comp hg0_lim
        rw [sqrt_zero] at h; exact h
      simpa only [mul_zero] using hs.const_mul C_w
    rw [← tendsto_sub_nhds_zero_iff]
    exact squeeze_zero_norm' (by filter_upwards [hw_bound] with P hP; simpa [Real.norm_eq_abs] using hP y)
      hsqrt_lim
  have havg_pow_lim : Tendsto (fun P =>
      uniformSignMass r * ∑ y : Fin r → Bool, receiveMarginPower H y (tStar P y) - P) atTop (𝓝 0) := by
    have hTsqrt_lim : Tendsto (fun P => (2 * (2 : ℝ) ^ r * K * C_w) *
        ((sqrt (P / K)) ^ 2 * sqrt (gaussianConditionalEntropy (sqrt (P / K))))) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        (tendsto_sq_mul_sqrt_gaussianConditionalEntropy.comp ht0_atTop).const_mul _
    have hw_half : ∀ᶠ P in atTop, ∀ y, uniformSignMass r / 2 ≤ wStar P y := by
      rw [eventually_all]; intro y
      filter_upwards [(tendsto_order.1 (hw_lim y)).1 (uniformSignMass r / 2) (half_lt_self hN_pos)] with P hP
      exact hP.le
    refine squeeze_zero_norm' ?_ hTsqrt_lim
    filter_upwards [hOpt, hw_bound, hw_half] with P ⟨hP, optμ, hfeas, hC, _, hwpos, hwsum, hatom⟩ hwb hwh
    obtain ⟨price, _, hp⟩ := gaussianMimoCapacity_has_supergradient (H : Fin r → Fin n → ℝ) hP
    have hprice_pos := gaussianMimoCapacity_fullRowRank_price_pos (H : Fin r → Fin n → ℝ) hr hH hP.le hp
    have hfull := (gaussianMimo_positivePrice_minPower (H : Fin r → Fin n → ℝ) hP.le hprice_pos hp hfeas hC).1
    have hμ_eq := hatom (fun y => (hwpos y).le) hwsum
    have hpow_eq : ∑ y : Fin r → Bool, wStar P y * receiveMarginPower H y (tStar P y) = P := by
      rw [hμ_eq, atomicInput_integral] at hfull; exact hfull
    have hsum_py_le : ∑ y : Fin r → Bool, receiveMarginPower H y (tStar P y) ≤ 2 * (2 : ℝ) ^ r * P := by
      have h1 : (uniformSignMass r / 2) * ∑ y : Fin r → Bool, receiveMarginPower H y (tStar P y) ≤ P := by
        calc (uniformSignMass r / 2) * ∑ y : Fin r → Bool, receiveMarginPower H y (tStar P y)
            = ∑ y : Fin r → Bool, (uniformSignMass r / 2) * receiveMarginPower H y (tStar P y) :=
              Finset.mul_sum _ _ _
          _ ≤ ∑ y : Fin r → Bool, wStar P y * receiveMarginPower H y (tStar P y) :=
              Finset.sum_le_sum fun y _ =>
                mul_le_mul_of_nonneg_right (hwh y) (receiveMarginPower_nonneg H y _)
          _ = P := hpow_eq
      have h3 : (uniformSignMass r / 2)⁻¹ = 2 * (2 : ℝ) ^ r := by
        unfold uniformSignMass; field_simp [pow_ne_zero r (by norm_num : (2 : ℝ) ≠ 0)]
      have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * (2 : ℝ) ^ r by positivity)
      rw [← h3, ← mul_assoc, inv_mul_cancel₀ (half_pos hN_pos).ne', one_mul] at h4
      rwa [h3] at h4
    have hdiff : uniformSignMass r * ∑ y : Fin r → Bool, receiveMarginPower H y (tStar P y) - P =
        ∑ y : Fin r → Bool, (uniformSignMass r - wStar P y) * receiveMarginPower H y (tStar P y) := by
      calc uniformSignMass r * ∑ y : Fin r → Bool, receiveMarginPower H y (tStar P y) - P
          = uniformSignMass r * ∑ y : Fin r → Bool, receiveMarginPower H y (tStar P y) -
              ∑ y : Fin r → Bool, wStar P y * receiveMarginPower H y (tStar P y) := by rw [hpow_eq]
        _ = ∑ y : Fin r → Bool, (uniformSignMass r - wStar P y) * receiveMarginPower H y (tStar P y) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun y _ => by ring
    rw [Real.norm_eq_abs, hdiff]
    have hP_eq : P = K * sqrt (P / K) ^ 2 := by
      rw [sq_sqrt (div_pos hP hK).le, mul_div_cancel₀ P hK.ne']
    calc
      |∑ y : Fin r → Bool, (uniformSignMass r - wStar P y) * receiveMarginPower H y (tStar P y)|
        ≤ ∑ y : Fin r → Bool, |uniformSignMass r - wStar P y| * receiveMarginPower H y (tStar P y) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun y _ => ?_)
          rw [abs_mul, abs_of_nonneg (receiveMarginPower_nonneg H y _)]
      _ ≤ ∑ y : Fin r → Bool,
            (C_w * sqrt (gaussianConditionalEntropy (sqrt (P / K)))) * receiveMarginPower H y (tStar P y) := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [abs_sub_comm]
          exact mul_le_mul_of_nonneg_right (hwb y) (receiveMarginPower_nonneg H y _)
      _ = (C_w * sqrt (gaussianConditionalEntropy (sqrt (P / K)))) *
            ∑ y : Fin r → Bool, receiveMarginPower H y (tStar P y) := (Finset.mul_sum _ _ _).symm
      _ ≤ (C_w * sqrt (gaussianConditionalEntropy (sqrt (P / K)))) * (2 * (2 : ℝ) ^ r * P) :=
          mul_le_mul_of_nonneg_left hsum_py_le (by positivity)
      _ = (C_w * sqrt (gaussianConditionalEntropy (sqrt (P / K)))) *
            (2 * (2 : ℝ) ^ r * (K * sqrt (P / K) ^ 2)) := by
          congr 1; congr 1
      _ = (2 * (2 : ℝ) ^ r * K * C_w) *
            (sqrt (P / K) ^ 2 * sqrt (gaussianConditionalEntropy (sqrt (P / K)))) := by
          ring
  exact ⟨hw_lim, havg_pow_lim, by filter_upwards [hν_sub_w_ev] with P hP; exact hP.1⟩

set_option maxHeartbeats 400000 in
/-- Theorem 4 (Step 3, Converse + Margin Limits): Sharp capacity deficit equivalent,
margin convergence `t_y^* - √(P/K) z_y → 0`, and active margin shift limits
`√(P/K) (t_{y,i}^* - √(P/K)) → -log(c μ_{y,i})`. -/
theorem gaussianMimo_highSnr_converse_and_margins (H : Matrix (Fin r) (Fin n) ℝ) (hr : 0 < r)
    (hH : Function.Surjective H.mulVec)
    (tStar : ℝ → (Fin r → Bool) → (Fin r → ℝ))
    (wStar : ℝ → (Fin r → Bool) → ℝ)
    (hOpt : ∀ᶠ P : ℝ in atTop, 0 < P ∧
      ∃ μ : ProbabilityMeasure (Fin n → ℝ),
        μ ∈ powerFeasible n P ∧
        gaussianMimoInformation (H : Fin r → Fin n → ℝ) μ = gaussianMimoCapacity H P ∧
        (∀ y i, (3/2 : ℝ) < tStar P y i) ∧
        (∀ y, 0 < wStar P y) ∧
        (∑ y, wStar P y = 1) ∧
        let x := fun y => receiveInverseGram H *ᵥ signedReceiveMargins y (tStar P y)
        ∀ (hw : ∀ y, 0 ≤ wStar P y) (hsum : ∑ y, wStar P y = 1),
          μ = atomicInput x (wStar P) hw hsum) :
    let K := highSnrK H hH
    let c := highSnrC H hH
    let z := highSnrUnitMargin H hH
    let μ := highSnrMultiplier H hH
    Tendsto (fun P => ((r : ℝ) * log 2 - gaussianMimoCapacity (H : Fin r → Fin n → ℝ) P) /
        gaussianConditionalEntropy (sqrt (P / K))) atTop (𝓝 (c * K)) ∧
    (∀ y i, Tendsto (fun P => tStar P y i - sqrt (P / K) * z y i) atTop (𝓝 0)) ∧
    (∀ y i, 0 < μ y i →
      Tendsto (fun P => sqrt (P / K) * (tStar P y i - sqrt (P / K))) atTop (𝓝 (-log (c * μ y i)))) := by
  classical
  let K := highSnrK H hH
  let c := highSnrC H hH
  let z := highSnrUnitMargin H hH
  let μ := highSnrMultiplier H hH
  have hK : 0 < K := highSnrK_pos H hr hH
  have hc : 0 < c := highSnrC_pos H hH
  have hN_pos : 0 < uniformSignMass r := by unfold uniformSignMass; positivity
  have hT_atTop : Tendsto (fun P : ℝ => P / K) atTop atTop :=
    (tendsto_div_const_atTop_of_pos hK).mpr tendsto_id
  have ht0_atTop : Tendsto (fun P : ℝ => sqrt (P / K)) atTop atTop := tendsto_sqrt_atTop.comp hT_atTop
  obtain ⟨hw_lim, havg_pow_lim, _⟩ := highSnr_weights_and_avg_power H hr hH tStar wStar hOpt
  -- Exact power identity for v_y(P) = tStar P y - √(P/K) • z y and d_y(P) = √(P/K) • v_y(P)
  let v : ℝ → (Fin r → Bool) → (Fin r → ℝ) := fun P y => tStar P y - sqrt (P / K) • z y
  let d : ℝ → (Fin r → Bool) → (Fin r → ℝ) := fun P y => sqrt (P / K) • v P y
  have hpow_id (P : ℝ) (hP : 0 < P) :
      2 * (uniformSignMass r * ∑ y : Fin r → Bool, (μ y ⬝ᵥ d P y)) +
        uniformSignMass r * ∑ y : Fin r → Bool, receiveMarginPower H y (v P y) =
      uniformSignMass r * ∑ y : Fin r → Bool, receiveMarginPower H y (tStar P y) - P := by
    have hTpos : 0 < P / K := div_pos hP hK
    have ht0_sq : sqrt (P / K) ^ 2 = P / K := sq_sqrt hTpos.le
    have hterm (y : Fin r → Bool) :
        receiveMarginPower H y (tStar P y) =
          (P / K) * highSnrOrthantPower H hH y + 2 * (μ y ⬝ᵥ d P y) + receiveMarginPower H y (v P y) := by
      have hsplit : tStar P y = sqrt (P / K) • z y + v P y := by
        dsimp only [v]; abel
      conv_lhs => rw [hsplit]
      rw [receiveMarginPower_add H hH, receiveMarginPower_smul, receiveMarginMultiplier_smul,
        ht0_sq, smul_dotProduct, smul_eq_mul]
      dsimp only [d, dotProduct]
      simp_rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      have hdot : ∑ i : Fin r, 2 * (sqrt (P / K) * (receiveMarginMultiplier H y (z y) i * v P y i)) =
          ∑ i : Fin r, 2 * (μ y i * (sqrt (P / K) * v P y i)) :=
        Finset.sum_congr rfl fun i _ => by dsimp only [μ, highSnrMultiplier]; ring
      rw [hdot]
      rfl
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hPK : uniformSignMass r * ((P / K) * ∑ y : Fin r → Bool, highSnrOrthantPower H hH y) = P := by
      calc uniformSignMass r * ((P / K) * ∑ y : Fin r → Bool, highSnrOrthantPower H hH y)
          = (P / K) * K := by unfold K highSnrK; ring
        _ = P := div_mul_cancel₀ P hK.ne'
    rw [mul_add, mul_add, hPK]
    ring
  -- Uniform compact box [-M_act, M_act] for all active shifts d(P, y, i) (0 < μ y i)
  let B_ach : ℝ := c * K + 1
  have hB_ach_pos : 0 < B_ach := by positivity
  let M_lo : ℝ := max 1 (log (4 * (2 : ℝ) ^ r * B_ach + 2))
  have hM_lo_pos : 0 < M_lo := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hd_lower : ∀ᶠ P in atTop, ∀ y i, 0 < μ y i → -M_lo ≤ d P y i := by
    have hshift := (gaussianConditionalEntropy_inverse_margin_shift_tendsto (-M_lo)).comp ht0_atTop
    have hexp_gt : 2 * (2 : ℝ) ^ r * B_ach + 1 < exp (- -M_lo) := by
      rw [neg_neg]
      have h1 : log (4 * (2 : ℝ) ^ r * B_ach + 2) ≤ M_lo := le_max_right _ _
      calc 2 * (2 : ℝ) ^ r * B_ach + 1 < 4 * (2 : ℝ) ^ r * B_ach + 2 := by
            linarith [mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) r) hB_ach_pos]
        _ = exp (log (4 * (2 : ℝ) ^ r * B_ach + 2)) := (exp_log (by positivity)).symm
        _ ≤ exp M_lo := exp_le_exp.mpr h1
    have hshift_gt := (tendsto_order.1 hshift).1 (2 * (2 : ℝ) ^ r * B_ach + 1) hexp_gt
    have hw_half : ∀ᶠ P in atTop, ∀ y, uniformSignMass r / 2 ≤ wStar P y := by
      rw [eventually_all]; intro y
      filter_upwards [(tendsto_order.1 (hw_lim y)).1 (uniformSignMass r / 2) (half_lt_self hN_pos)] with P hP
      exact hP.le
    filter_upwards [hOpt, gaussianMimo_highSnr_achievability H hr hH zero_lt_one, hw_half, hshift_gt] with
      P ⟨hP, optμ, hfeas, hC, ht32, hwpos, hwsum, hatom⟩ hach hwh hsh
    have hg0_pos := gaussianConditionalEntropy_pos (sqrt (P / K))
    have ht0_pos : 0 < sqrt (P / K) := sqrt_pos.mpr (div_pos hP hK)
    have hΔ_le : (r : ℝ) * log 2 - gaussianMimoCapacity (H : Fin r → Fin n → ℝ) P ≤
        B_ach * gaussianConditionalEntropy (sqrt (P / K)) := (div_le_iff₀ hg0_pos).mp hach
    let x := fun y => receiveInverseGram H *ᵥ signedReceiveMargins y (tStar P y)
    have hμ_eq := hatom (fun y => (hwpos y).le) hwsum
    intro y i hμpos
    have hzi : z y i = 1 := by
      have := (mul_eq_zero.mp (highSnrMultiplier_slack H hH y i)).resolve_left hμpos.ne'
      linarith
    have hterm_le : wStar P y * gaussianConditionalEntropy (tStar P y i) ≤
        B_ach * gaussianConditionalEntropy (sqrt (P / K)) := by
      have hcond_eq : (∫ u, conditionalSignEntropy (H : Fin r → Fin n → ℝ) u ∂optμ.toMeasure) =
          ∑ y' : Fin r → Bool, wStar P y' * ∑ j : Fin r, gaussianConditionalEntropy (tStar P y' j) := by
        rw [hμ_eq, atomicInput_integral]
        refine Finset.sum_congr rfl fun y' _ => ?_
        congr 1
        rw [conditionalSignEntropy_eq_sum (H : Fin r → Fin n → ℝ) (x y')]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hrow : rowReadout (H j) (x y') = outputSign (y' j) * tStar P y' j := by
          change (H *ᵥ x y') j = signedReceiveMargins y' (tStar P y') j
          rw [receiveInverseGram_rightInverse H hH]
        rw [hrow, ← gaussianConditionalEntropy_abs]
        have habs : |outputSign (y' j) * tStar P y' j| = tStar P y' j := by
          rw [abs_mul, abs_of_pos (show 0 < tStar P y' j by linarith [ht32 y' j])]
          cases y' j <;> simp [outputSign]
        rw [habs]
      have h1 : gaussianConditionalEntropy (tStar P y i) ≤
          ∑ j : Fin r, gaussianConditionalEntropy (tStar P y j) :=
        Finset.single_le_sum (fun _ _ => gaussianConditionalEntropy_nonneg _) (Finset.mem_univ i)
      have h2 : wStar P y * ∑ j : Fin r, gaussianConditionalEntropy (tStar P y j) ≤
          ∑ y' : Fin r → Bool, wStar P y' * ∑ j : Fin r, gaussianConditionalEntropy (tStar P y' j) :=
        Finset.single_le_sum (fun y' _ => mul_nonneg (hwpos y').le
          (Finset.sum_nonneg fun _ _ => gaussianConditionalEntropy_nonneg _)) (Finset.mem_univ y)
      have h3 : (∫ u, conditionalSignEntropy (H : Fin r → Fin n → ℝ) u ∂optμ.toMeasure) ≤
          (r : ℝ) * log 2 - gaussianMimoCapacity (H : Fin r → Fin n → ℝ) P := by
        rw [← hC]; unfold gaussianMimoInformation
        linarith [gaussianMimoOutputEntropy_le_uniform (H : Fin r → Fin n → ℝ) optμ]
      calc wStar P y * gaussianConditionalEntropy (tStar P y i)
          ≤ wStar P y * ∑ j : Fin r, gaussianConditionalEntropy (tStar P y j) :=
            mul_le_mul_of_nonneg_left h1 (hwpos y).le
        _ ≤ _ := h2.trans (hcond_eq ▸ h3.trans hΔ_le)
    have hratio_le : gaussianConditionalEntropy (tStar P y i) / gaussianConditionalEntropy (sqrt (P / K)) ≤
        2 * (2 : ℝ) ^ r * B_ach := by
      have h1 : (uniformSignMass r / 2) * gaussianConditionalEntropy (tStar P y i) ≤
          B_ach * gaussianConditionalEntropy (sqrt (P / K)) :=
        (mul_le_mul_of_nonneg_right (hwh y) (gaussianConditionalEntropy_nonneg _)).trans hterm_le
      rw [div_le_iff₀ hg0_pos]
      have h3 : (uniformSignMass r / 2)⁻¹ = 2 * (2 : ℝ) ^ r := by
        unfold uniformSignMass; field_simp [pow_ne_zero r (by norm_num : (2 : ℝ) ≠ 0)]
      have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * (2 : ℝ) ^ r by positivity)
      rw [← h3, ← mul_assoc, inv_mul_cancel₀ (half_pos hN_pos).ne', one_mul] at h4
      rw [h3] at h4
      linarith
    by_contra hlt
    push Not at hlt
    have ht_le : tStar P y i ≤ sqrt (P / K) + (-M_lo) / sqrt (P / K) := by
      have hd_eq : d P y i = sqrt (P / K) * (tStar P y i - sqrt (P / K)) := by
        simp [d, v, hzi]
      rw [hd_eq] at hlt
      have hdiv := (div_lt_div_iff_of_pos_right ht0_pos).mpr hlt
      rw [mul_div_cancel_left₀ _ ht0_pos.ne'] at hdiv
      linarith
    have hnn : 0 ≤ tStar P y i := by linarith [ht32 y i]
    have hmono := antitoneOn_gaussianConditionalEntropy hnn (hnn.trans ht_le) ht_le
    have hdiv_ge := div_le_div_of_nonneg_right hmono hg0_pos.le
    change 2 * (2 : ℝ) ^ r * B_ach + 1 <
      gaussianConditionalEntropy (sqrt (P / K) + (-M_lo) / sqrt (P / K)) /
        gaussianConditionalEntropy (sqrt (P / K)) at hsh
    linarith
  -- Upper bound on active shifts d(P, y, i) from the power identity
  let μ_min : ℝ := if h : ∃ p : (Fin r → Bool) × Fin r, 0 < μ p.1 p.2 then
    (Finset.univ.filter (fun p : (Fin r → Bool) × Fin r => 0 < μ p.1 p.2)).inf'
      (by obtain ⟨p, hp⟩ := h; exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩)
      (fun p => μ p.1 p.2)
    else 1
  have hμ_min_pos : 0 < μ_min := by
    dsimp only [μ_min]
    split_ifs with h
    · rw [Finset.lt_inf'_iff]
      intro p hp
      exact (Finset.mem_filter.mp hp).2
    · exact one_pos
  have hμ_min_le (y : Fin r → Bool) (i : Fin r) (hpos : 0 < μ y i) : μ_min ≤ μ y i := by
    have hex : ∃ p : (Fin r → Bool) × Fin r, 0 < μ p.1 p.2 := ⟨(y, i), hpos⟩
    simp only [μ_min, hex, ↓reduceDIte]
    exact Finset.inf'_le (f := fun p : (Fin r → Bool) × Fin r => μ p.1 p.2)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (y, i), hpos⟩)
  let M_hi : ℝ := (1 + 2 * K * M_lo) / (2 * uniformSignMass r * μ_min)
  let M_act : ℝ := max M_lo M_hi
  have hM_act_nonneg : 0 ≤ M_act := hM_lo_pos.le.trans (le_max_left _ _)
  have hd_box : ∀ᶠ P in atTop, ∀ y i, 0 < μ y i → d P y i ∈ Icc (-M_act) M_act := by
    have hpow_le1 : ∀ᶠ P in atTop,
        uniformSignMass r * ∑ y : Fin r → Bool, receiveMarginPower H y (tStar P y) - P ≤ 1 := by
      filter_upwards [(tendsto_order.1 havg_pow_lim).2 1 zero_lt_one] with P hP; exact hP.le
    filter_upwards [eventually_gt_atTop (0 : ℝ), hd_lower, hpow_le1] with P hP hlo hp1 y i hμpos
    refine ⟨by linarith [hlo y i hμpos, le_max_left M_lo M_hi], ?_⟩
    have hid := hpow_id P hP
    have hpow_v_nn : 0 ≤ uniformSignMass r * ∑ y' : Fin r → Bool, receiveMarginPower H y' (v P y') :=
      mul_nonneg hN_pos.le (Finset.sum_nonneg fun y' _ => receiveMarginPower_nonneg H y' _)
    have hsum_le : 2 * (uniformSignMass r * ∑ y' : Fin r → Bool, (μ y' ⬝ᵥ d P y')) ≤ 1 := by linarith
    -- Split out (y, i) from the double sum; all other terms ≥ -μ y' j * M_lo
    have hterm_ge (y' : Fin r → Bool) (j : Fin r) : -μ y' j * M_lo ≤ μ y' j * d P y' j := by
      by_cases hj : 0 < μ y' j
      · nlinarith [hlo y' j hj]
      · have h0 : μ y' j = 0 := le_antisymm (le_of_not_gt hj) (highSnrMultiplier_nonneg H hH y' j)
        simp [h0]
    have hdiff_ge : μ y i * d P y i + (-K * M_lo / uniformSignMass r) ≤
        ∑ y' : Fin r → Bool, (μ y' ⬝ᵥ d P y') := by
      have hK_eq : ∑ y' : Fin r → Bool, ∑ j : Fin r, μ y' j = K / uniformSignMass r := by
        unfold K highSnrK
        rw [mul_div_cancel_left₀ _ hN_pos.ne']
        exact Finset.sum_congr rfl fun y' _ => (highSnrOrthantPower_eq_sum_multipliers H hH y').symm
      have hsub : μ y i * d P y i - (-μ y i * M_lo) ≤
          (∑ y' : Fin r → Bool, ∑ j : Fin r, μ y' j * d P y' j) -
          (∑ y' : Fin r → Bool, ∑ j : Fin r, (-μ y' j * M_lo)) := by
        rw [← Finset.sum_sub_distrib]
        have h1 : μ y i * d P y i - (-μ y i * M_lo) ≤
            (∑ j : Fin r, μ y j * d P y j) - (∑ j : Fin r, (-μ y j * M_lo)) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.single_le_sum (f := fun j => μ y j * d P y j - (-μ y j * M_lo))
            (fun j _ => by linarith [hterm_ge y j]) (Finset.mem_univ i)
        have h2 : (∑ j : Fin r, μ y j * d P y j) - (∑ j : Fin r, (-μ y j * M_lo)) ≤
            ∑ y' : Fin r → Bool, ((∑ j : Fin r, μ y' j * d P y' j) - ∑ j : Fin r, (-μ y' j * M_lo)) :=
          Finset.single_le_sum
            (f := fun y' => (∑ j : Fin r, μ y' j * d P y' j) - ∑ j : Fin r, (-μ y' j * M_lo))
            (fun y' _ => by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_nonneg fun j _ => by linarith [hterm_ge y' j]) (Finset.mem_univ y)
        exact h1.trans h2
      have hneg_sum : ∑ y' : Fin r → Bool, ∑ j : Fin r, (-μ y' j * M_lo) = -K * M_lo / uniformSignMass r := by
        simp_rw [neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul, hK_eq]; ring
      have hμ_nn : 0 ≤ μ y i * M_lo := mul_nonneg hμpos.le hM_lo_pos.le
      rw [hneg_sum] at hsub
      change μ y i * d P y i + (-K * M_lo / uniformSignMass r) ≤
        ∑ y' : Fin r → Bool, ∑ j : Fin r, μ y' j * d P y' j
      linarith
    have hmul_le : 2 * uniformSignMass r * μ y i * d P y i ≤ 1 + 2 * K * M_lo := by
      have h1 := mul_le_mul_of_nonneg_left hdiff_ge (by positivity : 0 ≤ 2 * uniformSignMass r)
      have h2 : 2 * uniformSignMass r * (-K * M_lo / uniformSignMass r) = -(2 * K * M_lo) := by
        field_simp [hN_pos.ne']
      linarith
    have hd_le_hi : d P y i ≤ M_hi := by
      dsimp only [M_hi]
      rw [le_div_iff₀ (by positivity)]
      have hμge := hμ_min_le y i hμpos
      have h1 : 2 * uniformSignMass r * μ_min ≤ 2 * uniformSignMass r * μ y i := by nlinarith
      by_cases hd0 : 0 ≤ d P y i
      · nlinarith
      · have : 0 ≤ 1 + 2 * K * M_lo := by positivity
        nlinarith [mul_pos (by positivity : 0 < 2 * uniformSignMass r) hμ_min_pos]
    exact hd_le_hi.trans (le_max_right M_lo M_hi)
  -- Master converse inequality: for any η > 0, eventually
  -- c * K + (c/2) * avgPow(v) + excess(d) ≤ Δ(P)/g0 + η ≤ c * K + 2 * η
  -- where excess(d) = uniformSignMass r * ∑_{y,i: μ>0} (e^{-d} + c μ d - c μ (1 - log(c μ))) ≥ 0!
  let excess : ℝ → ℝ := fun P =>
    uniformSignMass r * ∑ y : Fin r → Bool, ∑ i : Fin r,
      if 0 < μ y i then exp (-d P y i) + c * μ y i * d P y i - c * μ y i * (1 - log (c * μ y i)) else 0
  have hexcess_nonneg (P : ℝ) : 0 ≤ excess P := by
    refine mul_nonneg hN_pos.le (Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun i _ => ?_)
    split_ifs with hpos
    · linarith [exp_neg_add_mul_ge (mul_pos hc hpos) (d P y i)]
    · exact le_rfl
  have hmaster : ∀ η > 0, ∀ᶠ P in atTop,
      c * K + (c / 2) * (uniformSignMass r * ∑ y : Fin r → Bool, receiveMarginPower H y (v P y)) +
        excess P ≤
      ((r : ℝ) * log 2 - gaussianMimoCapacity (H : Fin r → Fin n → ℝ) P) /
        gaussianConditionalEntropy (sqrt (P / K)) + η := by
    intro η hη
    -- Choose small ε₁ > 0 so the weight error and uniform shift error contribute ≤ η
    let C_exp : ℝ := 1 + (r : ℝ) * exp M_act
    have hC_exp_pos : 0 < C_exp := by positivity
    let ε₁ : ℝ := min (1 / 2) (η / (3 * C_exp + 3 * (r : ℝ) + 3 * c + 1))
    have hε₁ : 0 < ε₁ := lt_min (by norm_num) (by positivity)
    have hunif := ht0_atTop.eventually (gaussianConditionalEntropy_shift_uniform_on_Icc hM_act_nonneg hε₁)
    have hw_near : ∀ᶠ P in atTop, ∀ y, (1 - ε₁) * uniformSignMass r ≤ wStar P y := by
      rw [eventually_all]; intro y
      filter_upwards [(tendsto_order.1 (hw_lim y)).1 ((1 - ε₁) * uniformSignMass r)
        (by nlinarith [hε₁, hN_pos])] with P hP
      exact hP.le
    have hpow_err : ∀ᶠ P in atTop,
        |uniformSignMass r * ∑ y : Fin r → Bool, receiveMarginPower H y (tStar P y) - P| ≤ ε₁ := by
      filter_upwards [(Metric.tendsto_nhds.mp havg_pow_lim) ε₁ hε₁] with P hP
      simpa only [Real.dist_eq, sub_zero] using hP.le
    filter_upwards [hOpt, hd_box, hunif, hw_near, hpow_err] with
      P ⟨hP, optμ, hfeas, hC, ht32, hwpos, hwsum, hatom⟩ hbox hsh hwn hpe
    have hg0_pos := gaussianConditionalEntropy_pos (sqrt (P / K))
    have ht0_pos : 0 < sqrt (P / K) := sqrt_pos.mpr (div_pos hP hK)
    let x := fun y => receiveInverseGram H *ᵥ signedReceiveMargins y (tStar P y)
    have hμ_eq := hatom (fun y => (hwpos y).le) hwsum
    -- Step A: Δ(P)/g0 ≥ ∑_y wStar P y * ∑_{i : μ>0} g(tStar P y i) / g0
    have hΔ_ge : ∑ y : Fin r → Bool, wStar P y * ∑ i : Fin r,
        (if 0 < μ y i then gaussianConditionalEntropy (tStar P y i) /
          gaussianConditionalEntropy (sqrt (P / K)) else 0) ≤
        ((r : ℝ) * log 2 - gaussianMimoCapacity (H : Fin r → Fin n → ℝ) P) /
          gaussianConditionalEntropy (sqrt (P / K)) := by
      have hcond_eq : (∫ u, conditionalSignEntropy (H : Fin r → Fin n → ℝ) u ∂optμ.toMeasure) =
          ∑ y : Fin r → Bool, wStar P y * ∑ i : Fin r, gaussianConditionalEntropy (tStar P y i) := by
        rw [hμ_eq, atomicInput_integral]
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        rw [conditionalSignEntropy_eq_sum (H : Fin r → Fin n → ℝ) (x y)]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hrow : rowReadout (H i) (x y) = outputSign (y i) * tStar P y i := by
          change (H *ᵥ x y) i = signedReceiveMargins y (tStar P y) i
          rw [receiveInverseGram_rightInverse H hH]
        rw [hrow, ← gaussianConditionalEntropy_abs]
        have habs : |outputSign (y i) * tStar P y i| = tStar P y i := by
          rw [abs_mul, abs_of_pos (show 0 < tStar P y i by linarith [ht32 y i])]
          cases y i <;> simp [outputSign]
        rw [habs]
      have h3 : (∫ u, conditionalSignEntropy (H : Fin r → Fin n → ℝ) u ∂optμ.toMeasure) ≤
          (r : ℝ) * log 2 - gaussianMimoCapacity (H : Fin r → Fin n → ℝ) P := by
        rw [← hC]; unfold gaussianMimoInformation
        linarith [gaussianMimoOutputEntropy_le_uniform (H : Fin r → Fin n → ℝ) optμ]
      rw [le_div_iff₀ hg0_pos, Finset.sum_mul]
      refine (Finset.sum_le_sum fun y _ => ?_).trans (hcond_eq ▸ h3)
      rw [mul_assoc, Finset.sum_mul]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (hwpos y).le
      split_ifs
      · rw [div_mul_cancel₀ _ hg0_pos.ne']
      · rw [zero_mul]; exact gaussianConditionalEntropy_nonneg _
    -- Step B: Replace wStar by (1 - ε₁) * uniformSignMass r and g/g0 by exp(-d) - ε₁
    have hstepB : (1 - ε₁) * (uniformSignMass r * ∑ y : Fin r → Bool, ∑ i : Fin r,
        if 0 < μ y i then exp (-d P y i) else 0) - (r : ℝ) * ε₁ ≤
        ∑ y : Fin r → Bool, wStar P y * ∑ i : Fin r,
          (if 0 < μ y i then gaussianConditionalEntropy (tStar P y i) /
            gaussianConditionalEntropy (sqrt (P / K)) else 0) := by
      have hinner (y : Fin r → Bool) (i : Fin r) (hpos : 0 < μ y i) :
          exp (-d P y i) - ε₁ ≤
            gaussianConditionalEntropy (tStar P y i) / gaussianConditionalEntropy (sqrt (P / K)) := by
        have hzi : z y i = 1 := by
          have := (mul_eq_zero.mp (highSnrMultiplier_slack H hH y i)).resolve_left hpos.ne'
          linarith
        have ht_eq : tStar P y i = sqrt (P / K) + d P y i / sqrt (P / K) := by
          simp only [d, v, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hzi, mul_one]
          field_simp [ht0_pos.ne']; ring
        rw [ht_eq]
        have h := hsh (d P y i) (hbox y i hpos)
        linarith [(abs_le.mp h).1]
      have h1 : ∑ y : Fin r → Bool, (1 - ε₁) * uniformSignMass r * ∑ i : Fin r,
            (if 0 < μ y i then exp (-d P y i) - ε₁ else 0) ≤
          ∑ y : Fin r → Bool, wStar P y * ∑ i : Fin r,
            (if 0 < μ y i then gaussianConditionalEntropy (tStar P y i) /
              gaussianConditionalEntropy (sqrt (P / K)) else 0) := by
        refine Finset.sum_le_sum fun y _ => ?_
        have hsum_nn : 0 ≤ ∑ i : Fin r, (if 0 < μ y i then gaussianConditionalEntropy (tStar P y i) /
            gaussianConditionalEntropy (sqrt (P / K)) else 0) :=
          Finset.sum_nonneg fun i _ => by
            split_ifs
            · exact div_nonneg (gaussianConditionalEntropy_nonneg _) hg0_pos.le
            · exact le_rfl
        calc (1 - ε₁) * uniformSignMass r * ∑ i : Fin r, (if 0 < μ y i then exp (-d P y i) - ε₁ else 0)
            ≤ (1 - ε₁) * uniformSignMass r * ∑ i : Fin r,
                (if 0 < μ y i then gaussianConditionalEntropy (tStar P y i) /
                  gaussianConditionalEntropy (sqrt (P / K)) else 0) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
                (mul_nonneg (by have h12 : ε₁ ≤ 1/2 := min_le_left _ _; linarith) hN_pos.le)
              split_ifs with hpos
              · exact hinner y i hpos
              · exact le_rfl
          _ ≤ wStar P y * ∑ i : Fin r,
                (if 0 < μ y i then gaussianConditionalEntropy (tStar P y i) /
                  gaussianConditionalEntropy (sqrt (P / K)) else 0) :=
              mul_le_mul_of_nonneg_right (hwn y) hsum_nn
      have hsplit : ∑ y : Fin r → Bool, (1 - ε₁) * uniformSignMass r *
            ∑ i : Fin r, (if 0 < μ y i then exp (-d P y i) - ε₁ else 0) =
          (1 - ε₁) * (uniformSignMass r * ∑ y : Fin r → Bool, ∑ i : Fin r,
            if 0 < μ y i then exp (-d P y i) else 0) -
          (1 - ε₁) * (uniformSignMass r * ∑ y : Fin r → Bool, ∑ i : Fin r,
            if 0 < μ y i then ε₁ else 0) := by
        have hite (y : Fin r → Bool) (i : Fin r) :
            (if 0 < μ y i then exp (-d P y i) - ε₁ else 0) =
              (if 0 < μ y i then exp (-d P y i) else 0) - (if 0 < μ y i then ε₁ else 0) := by
          split_ifs <;> ring
        simp_rw [hite, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_assoc]
      have hrem : (1 - ε₁) * (uniformSignMass r * ∑ y : Fin r → Bool, ∑ i : Fin r,
          if 0 < μ y i then ε₁ else 0) ≤ (r : ℝ) * ε₁ := by
        have hle_r : uniformSignMass r * ∑ y : Fin r → Bool, ∑ i : Fin r,
            (if 0 < μ y i then ε₁ else 0) ≤ (r : ℝ) * ε₁ := by
          calc uniformSignMass r * ∑ y : Fin r → Bool, ∑ i : Fin r, (if 0 < μ y i then ε₁ else 0)
              ≤ uniformSignMass r * ∑ _y : Fin r → Bool, ∑ _i : Fin r, ε₁ :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
                  Finset.sum_le_sum fun i _ => by split_ifs <;> linarith) hN_pos.le
            _ = (r : ℝ) * ε₁ := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                  Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, uniformSignMass]
                field_simp [pow_ne_zero r (by norm_num : (2 : ℝ) ≠ 0)]
        have h1m : 1 - ε₁ ≤ 1 := by linarith
        have h1m0 : 0 ≤ 1 - ε₁ := by have : ε₁ ≤ 1/2 := min_le_left _ _; linarith
        have hrε : 0 ≤ (r : ℝ) * ε₁ := by positivity
        nlinarith
      linarith [h1, hsplit, hrem]
    -- Step C: Exact algebraic identity for uniformSignMass r * ∑_{y,i: μ>0} exp(-d)
    have hstepC : uniformSignMass r * ∑ y : Fin r → Bool, ∑ i : Fin r,
          (if 0 < μ y i then exp (-d P y i) else 0) =
        c * K + (c / 2) * (uniformSignMass r * ∑ y : Fin r → Bool, receiveMarginPower H y (v P y)) +
          excess P - (c / 2) * (uniformSignMass r * ∑ y : Fin r → Bool, receiveMarginPower H y (tStar P y) - P) := by
      have hid := hpow_id P hP
      -- Note: uniformSignMass r * ∑_{y,i: μ>0} c * μ y i * (1 - log(c * μ y i)) = c * K!
      have hcK_id : uniformSignMass r * ∑ y : Fin r → Bool, ∑ i : Fin r,
          (if 0 < μ y i then c * μ y i * (1 - log (c * μ y i)) else 0) = c * K := by
        have hterm (y : Fin r → Bool) (i : Fin r) :
            (if 0 < μ y i then c * μ y i * (1 - log (c * μ y i)) else 0) =
              c * (μ y i - μ y i * log c - μ y i * log (μ y i)) := by
          split_ifs with hpos
          · rw [log_mul hc.ne' hpos.ne']; ring
          · have h0 : μ y i = 0 := le_antisymm (le_of_not_gt hpos) (highSnrMultiplier_nonneg H hH y i)
            simp [h0]
        simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]
        have hsumK : uniformSignMass r * ∑ y : Fin r → Bool, ∑ i : Fin r, μ y i = K := by
          unfold K highSnrK; congr 1
          exact Finset.sum_congr rfl fun y _ => (highSnrOrthantPower_eq_sum_multipliers H hH y).symm
        have hlogc : log c = -K⁻¹ * (uniformSignMass r * ∑ y : Fin r → Bool, ∑ i : Fin r,
            μ y i * log (μ y i)) := log_exp _
        have h1 : uniformSignMass r * (c * ((∑ y : Fin r → Bool, ∑ i : Fin r, μ y i) -
            (∑ y : Fin r → Bool, ∑ i : Fin r, μ y i) * log c -
            ∑ y : Fin r → Bool, ∑ i : Fin r, μ y i * log (μ y i))) =
            c * (K - K * log c - uniformSignMass r * ∑ y : Fin r → Bool, ∑ i : Fin r,
              μ y i * log (μ y i)) := by
          have hlogmul : uniformSignMass r * ((∑ y : Fin r → Bool, ∑ i : Fin r, μ y i) * log c) = K * log c := by
            rw [← mul_assoc, hsumK]
          calc uniformSignMass r * (c * ((∑ y : Fin r → Bool, ∑ i : Fin r, μ y i) -
                (∑ y : Fin r → Bool, ∑ i : Fin r, μ y i) * log c -
                ∑ y : Fin r → Bool, ∑ i : Fin r, μ y i * log (μ y i)))
              = c * (uniformSignMass r * (∑ y : Fin r → Bool, ∑ i : Fin r, μ y i) -
                  uniformSignMass r * ((∑ y : Fin r → Bool, ∑ i : Fin r, μ y i) * log c) -
                  uniformSignMass r * ∑ y : Fin r → Bool, ∑ i : Fin r, μ y i * log (μ y i)) := by ring
            _ = _ := by rw [hsumK, hlogmul]
        rw [h1, hlogc]
        field_simp [hK.ne']
        ring
      have hdot_id : uniformSignMass r * ∑ y : Fin r → Bool, ∑ i : Fin r,
          (if 0 < μ y i then c * μ y i * d P y i else 0) =
          c * (uniformSignMass r * ∑ y : Fin r → Bool, (μ y ⬝ᵥ d P y)) := by
        have hterm (y : Fin r → Bool) (i : Fin r) :
            (if 0 < μ y i then c * μ y i * d P y i else 0) = c * (μ y i * d P y i) := by
          split_ifs with hpos
          · ring
          · have h0 : μ y i = 0 := le_antisymm (le_of_not_gt hpos) (highSnrMultiplier_nonneg H hH y i)
            simp [h0]
        simp_rw [hterm, ← Finset.mul_sum]; unfold dotProduct; ring
      have hex_eq : excess P =
          (uniformSignMass r * ∑ y : Fin r → Bool, ∑ i : Fin r,
            if 0 < μ y i then exp (-d P y i) else 0) +
          (uniformSignMass r * ∑ y : Fin r → Bool, ∑ i : Fin r,
            if 0 < μ y i then c * μ y i * d P y i else 0) -
          (uniformSignMass r * ∑ y : Fin r → Bool, ∑ i : Fin r,
            if 0 < μ y i then c * μ y i * (1 - log (c * μ y i)) else 0) := by
        dsimp only [excess]
        have hite (y : Fin r → Bool) (i : Fin r) :
            (if 0 < μ y i then exp (-d P y i) + c * μ y i * d P y i - c * μ y i * (1 - log (c * μ y i)) else 0) =
              (if 0 < μ y i then exp (-d P y i) else 0) +
              (if 0 < μ y i then c * μ y i * d P y i else 0) -
              (if 0 < μ y i then c * μ y i * (1 - log (c * μ y i)) else 0) := by
          split_ifs <;> ring
        simp_rw [hite, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        ring
      rw [hex_eq, hcK_id, hdot_id]
      nlinarith [hid]
    -- Step D: Bound the ε₁ * (avg sum exp(-d)) term by ε₁ * C_exp
    have hexp_sum_le : uniformSignMass r * ∑ y : Fin r → Bool, ∑ i : Fin r,
        (if 0 < μ y i then exp (-d P y i) else 0) ≤ C_exp := by
      calc uniformSignMass r * ∑ y : Fin r → Bool, ∑ i : Fin r, (if 0 < μ y i then exp (-d P y i) else 0)
          ≤ uniformSignMass r * ∑ _y : Fin r → Bool, ∑ _i : Fin r, exp M_act := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
              Finset.sum_le_sum fun i _ => ?_) hN_pos.le
            split_ifs with hpos
            · exact exp_le_exp.mpr (by linarith [(hbox y i hpos).1])
            · exact (exp_pos _).le
        _ = (r : ℝ) * exp M_act := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, uniformSignMass]
            field_simp [pow_ne_zero r (by norm_num : (2 : ℝ) ≠ 0)]
        _ ≤ C_exp := by dsimp [C_exp]; linarith
    have hε_bound : ε₁ * C_exp + (r : ℝ) * ε₁ + (c / 2) * ε₁ ≤ η := by
      have h1 : ε₁ ≤ η / (3 * C_exp + 3 * (r : ℝ) + 3 * c + 1) := min_le_right _ _
      have hden : 0 < 3 * C_exp + 3 * (r : ℝ) + 3 * c + 1 := by positivity
      have h2 := (le_div_iff₀ hden).mp h1
      nlinarith [hε₁, hC_exp_pos, hc]
    have hpow_abs := (abs_le.mp hpe).2
    nlinarith [hΔ_ge, hstepB, hstepC, hexp_sum_le, hε_bound, hpow_abs, hc, hε₁]
  -- Deduce all 3 conclusions from hmaster + achievability!
  refine ⟨?_, ?_, ?_⟩
  · -- 1. Δ(P) / g0 → c * K
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [gaussianMimo_highSnr_achievability H hr hH (half_pos hε),
      hmaster (ε / 2) (half_pos hε)] with P hach hm
    have hvp : 0 ≤ (c / 2) * (uniformSignMass r * ∑ y : Fin r → Bool, receiveMarginPower H y (v P y)) :=
      mul_nonneg (half_pos hc).le (mul_nonneg hN_pos.le
        (Finset.sum_nonneg fun y _ => receiveMarginPower_nonneg H y _))
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hexcess_nonneg P]
  · -- 2. v P y i = tStar P y i - √(P/K) * z y i → 0
    obtain ⟨m, hm_pos, hm_coerc⟩ := receiveMarginPower_coercive H hr hH
    intro y i
    rw [Metric.tendsto_nhds]
    intro ε hε
    let η : ℝ := (c / 2) * uniformSignMass r * m * ε ^ 2 / 4
    have hη : 0 < η := by positivity
    filter_upwards [gaussianMimo_highSnr_achievability H hr hH hη, hmaster η hη] with P hach hm
    have havg_v : (c / 2) * (uniformSignMass r * ∑ y' : Fin r → Bool, receiveMarginPower H y' (v P y')) ≤
        2 * η := by linarith [hexcess_nonneg P]
    have hvy : receiveMarginPower H y (v P y) ≤
        ∑ y' : Fin r → Bool, receiveMarginPower H y' (v P y') :=
      Finset.single_le_sum (fun y' _ => receiveMarginPower_nonneg H y' _) (Finset.mem_univ y)
    have hsq : m * (v P y i) ^ 2 ≤ receiveMarginPower H y (v P y) := by
      have h1 : (v P y i) ^ 2 ≤ ∑ j : Fin r, (v P y j) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      exact (mul_le_mul_of_nonneg_left h1 hm_pos.le).trans (hm_coerc y (v P y))
    have hsq_lt : (v P y i) ^ 2 < ε ^ 2 := by
      have hfac : 0 < (c / 2) * uniformSignMass r * m := by positivity
      have h1 : (c / 2) * uniformSignMass r * m * (v P y i) ^ 2 ≤ 2 * η := by
        calc (c / 2) * uniformSignMass r * m * (v P y i) ^ 2
            = (c / 2) * (uniformSignMass r * (m * (v P y i) ^ 2)) := by ring
          _ ≤ (c / 2) * (uniformSignMass r * ∑ y' : Fin r → Bool, receiveMarginPower H y' (v P y')) := by
              gcongr; exact hsq.trans hvy
          _ ≤ 2 * η := havg_v
      dsimp only [η] at h1
      nlinarith [sq_pos_of_pos hε]
    rw [Real.dist_eq, sub_zero]
    have habs : |v P y i| < ε := by
      rw [← sq_abs] at hsq_lt
      exact (sq_lt_sq₀ (abs_nonneg _) hε.le).mp hsq_lt
    simpa only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using habs
  · -- 3. Active margin shifts: √(P/K) * (tStar P y i - √(P/K)) → -log (c * μ y i)
    intro y i hμpos
    have hzi : z y i = 1 := by
      have := (mul_eq_zero.mp (highSnrMultiplier_slack H hH y i)).resolve_left hμpos.ne'
      linarith
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hgap⟩ := exp_neg_add_mul_gap (mul_pos hc hμpos) hε
    let η : ℝ := uniformSignMass r * δ / 4
    have hη : 0 < η := by positivity
    filter_upwards [gaussianMimo_highSnr_achievability H hr hH hη, hmaster η hη] with P hach hm
    have hex_le : excess P ≤ 2 * η := by
      have hvp : 0 ≤ (c / 2) * (uniformSignMass r * ∑ y' : Fin r → Bool, receiveMarginPower H y' (v P y')) :=
        mul_nonneg (half_pos hc).le (mul_nonneg hN_pos.le
          (Finset.sum_nonneg fun y' _ => receiveMarginPower_nonneg H y' _))
      linarith
    have hterm_le : uniformSignMass r *
        (exp (-d P y i) + c * μ y i * d P y i - c * μ y i * (1 - log (c * μ y i))) ≤ excess P := by
      dsimp only [excess]
      refine mul_le_mul_of_nonneg_left ?_ hN_pos.le
      have h1 : (if 0 < μ y i then exp (-d P y i) + c * μ y i * d P y i -
            c * μ y i * (1 - log (c * μ y i)) else 0) ≤
          ∑ j : Fin r, (if 0 < μ y j then exp (-d P y j) + c * μ y j * d P y j -
            c * μ y j * (1 - log (c * μ y j)) else 0) :=
        Finset.single_le_sum
          (f := fun j => if 0 < μ y j then exp (-d P y j) + c * μ y j * d P y j -
            c * μ y j * (1 - log (c * μ y j)) else 0)
          (fun j _ => by
            split_ifs with hp
            · linarith [exp_neg_add_mul_ge (mul_pos hc hp) (d P y j)]
            · exact le_rfl) (Finset.mem_univ i)
      have h2 : (∑ j : Fin r, if 0 < μ y j then exp (-d P y j) + c * μ y j * d P y j -
            c * μ y j * (1 - log (c * μ y j)) else 0) ≤
          ∑ y' : Fin r → Bool, ∑ j : Fin r, if 0 < μ y' j then exp (-d P y' j) + c * μ y' j * d P y' j -
            c * μ y' j * (1 - log (c * μ y' j)) else 0 :=
        Finset.single_le_sum
          (f := fun y' => ∑ j : Fin r, if 0 < μ y' j then exp (-d P y' j) + c * μ y' j * d P y' j -
            c * μ y' j * (1 - log (c * μ y' j)) else 0)
          (fun y' _ => Finset.sum_nonneg fun j _ => by
            split_ifs with hp
            · linarith [exp_neg_add_mul_ge (mul_pos hc hp) (d P y' j)]
            · exact le_rfl) (Finset.mem_univ y)
      have hμpos' : 0 < μ y i := hμpos
      simpa only [hμpos', ↓reduceIte] using h1.trans h2
    have hlt : |d P y i + log (c * μ y i)| < ε := by
      by_contra hge
      push Not at hge
      have h1 := hgap (d P y i) hge
      have h2 := mul_le_mul_of_nonneg_left (show δ ≤ exp (-d P y i) + c * μ y i * d P y i -
        c * μ y i * (1 - log (c * μ y i)) by linarith) hN_pos.le
      dsimp only [η] at hex_le
      have hNδ_pos : 0 < uniformSignMass r * δ := mul_pos hN_pos hδ
      linarith
    rw [Real.dist_eq, sub_neg_eq_add]
    simpa only [d, v, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hzi, mul_one] using hlt

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``exp_neg_add_mul_ge, ``exp_neg_add_mul_gap,
      ``gaussianConditionalEntropy_shift_uniform_on_Icc,
      ``tendsto_sq_mul_sqrt_gaussianConditionalEntropy,
      ``receiveMarginPower_coercive,
      ``highSnr_weights_and_avg_power,
      ``gaussianMimo_highSnr_converse_and_margins] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
