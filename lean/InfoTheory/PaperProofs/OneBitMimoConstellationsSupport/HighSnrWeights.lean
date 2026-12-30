import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.HighSnrConverse

/-! High-SNR power price limit, first-order symbol probability expansion, and full Theorem 4 bundle. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Asymptotics Filter Matrix MeasureTheory ProbabilityTheory Real Set
open InfoTheory.PaperProofs.OpticalIntensityPeakPlateau (normalCdf normalCdf_pos normalPdf normalPdf_formula)
open scoped Topology BigOperators

variable {n r : ℕ}

private theorem prod_one_sub_ge_one_sub_sum'' {ι : Type*} (s : Finset ι) (q : ι → ℝ)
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

/-- Shifting the power parameter `T ↦ T + h` multiplies `g(√T)` by `e^{-h/2}`. -/
private theorem gaussianConditionalEntropy_sqrt_shift (h : ℝ) :
    Tendsto (fun T : ℝ => gaussianConditionalEntropy (sqrt (T + h)) /
        gaussianConditionalEntropy (sqrt T)) atTop (𝓝 (exp (-h / 2))) := by
  let a : ℝ → ℝ := fun s => h / (1 + sqrt (1 + h / s ^ 2))
  have ha_lim : Tendsto a atTop (𝓝 (h / 2)) := by
    have hdiv : Tendsto (fun s : ℝ => h / s ^ 2) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0))).const_mul h
    have h1 : Tendsto (fun s : ℝ => 1 + h / s ^ 2) atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv
    have hsqrt : Tendsto (fun s : ℝ => sqrt (1 + h / s ^ 2)) atTop (𝓝 1) := by
      have hh := (continuous_sqrt.continuousAt (x := (1 : ℝ))).tendsto.comp h1
      rw [sqrt_one] at hh; exact hh
    have hden : Tendsto (fun s : ℝ => 1 + sqrt (1 + h / s ^ 2)) atTop (𝓝 2) := by
      simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using (tendsto_const_nhds (x := (1 : ℝ))).add hsqrt
    exact tendsto_const_nhds.div hden (by norm_num)
  have hshift := (gaussianConditionalEntropy_shift_tendsto_of_tendsto ha_lim).comp tendsto_sqrt_atTop
  rw [show -(h / 2) = -h / 2 by ring] at hshift
  refine hshift.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-h))] with T hT
  have hTpos : 0 < T := (le_max_left 0 (-h)).trans_lt hT
  have hTh_pos : 0 < T + h := by linarith [(le_max_right 0 (-h)).trans_lt hT]
  have hsT : 0 < sqrt T := sqrt_pos.mpr hTpos
  have hsTh : 0 < sqrt (T + h) := sqrt_pos.mpr hTh_pos
  simp only [Function.comp_apply]
  congr 2
  dsimp only [a]
  rw [sq_sqrt hTpos.le]
  have hsqrt_div : sqrt (1 + h / T) = sqrt (T + h) / sqrt T := by
    rw [show 1 + h / T = (T + h) / T by field_simp [hTpos.ne'], sqrt_div hTh_pos.le]
  rw [hsqrt_div]
  have hsum_pos : 0 < sqrt T + sqrt (T + h) := add_pos hsT hsTh
  have hdiff : sqrt (T + h) - sqrt T = h / (sqrt T + sqrt (T + h)) := by
    rw [eq_div_iff hsum_pos.ne']
    have h1 : (sqrt (T + h) - sqrt T) * (sqrt T + sqrt (T + h)) = sqrt (T + h) ^ 2 - sqrt T ^ 2 := by ring
    rw [h1, sq_sqrt hTh_pos.le, sq_sqrt hTpos.le]
    ring
  have h1 : sqrt T + h / (1 + sqrt (T + h) / sqrt T) / sqrt T =
      sqrt T + h / (sqrt T + sqrt (T + h)) := by
    congr 1
    have hden : (1 + sqrt (T + h) / sqrt T) * sqrt T = sqrt T + sqrt (T + h) := by
      field_simp [hsT.ne']
    rw [div_div, hden]
  rw [h1, ← hdiff]
  ring

/-- Theorem 4 (Step 4a): Every supporting power price satisfies `λ(P) / g(√(P/K)) → c / 2`. -/
theorem gaussianMimo_highSnr_price_tendsto (H : Matrix (Fin r) (Fin n) ℝ) (hr : 0 < r)
    (hH : Function.Surjective H.mulVec)
    (hDelta : Tendsto (fun P => ((r : ℝ) * log 2 - gaussianMimoCapacity (H : Fin r → Fin n → ℝ) P) /
        gaussianConditionalEntropy (sqrt (P / highSnrK H hH))) atTop
        (𝓝 (highSnrC H hH * highSnrK H hH)))
    (price : ℝ → ℝ)
    (hPrice : ∀ᶠ P : ℝ in atTop, GaussianPowerSupergradient (H : Fin r → Fin n → ℝ) P (price P)) :
    Tendsto (fun P => price P / gaussianConditionalEntropy (sqrt (P / highSnrK H hH)))
      atTop (𝓝 (highSnrC H hH / 2)) := by
  let K := highSnrK H hH
  let c := highSnrC H hH
  have hK : 0 < K := highSnrK_pos H hr hH
  have hc : 0 < c := highSnrC_pos H hH
  have hT_atTop : Tendsto (fun P : ℝ => P / K) atTop atTop :=
    (tendsto_div_const_atTop_of_pos hK).mpr tendsto_id
  -- For any fixed a > 0, Δ(P ± a) / g(√(P/K)) → c * K * exp(∓ a / (2 * K))
  have hDelta_shift (a : ℝ) :
      Tendsto (fun P => ((r : ℝ) * log 2 - gaussianMimoCapacity (H : Fin r → Fin n → ℝ) (P + a)) /
          gaussianConditionalEntropy (sqrt (P / K))) atTop (𝓝 (c * K * exp (-a / (2 * K)))) := by
    have h1 : Tendsto (fun P => ((r : ℝ) * log 2 - gaussianMimoCapacity (H : Fin r → Fin n → ℝ) (P + a)) /
        gaussianConditionalEntropy (sqrt ((P + a) / K))) atTop (𝓝 (c * K)) :=
      hDelta.comp (tendsto_id.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun P => gaussianConditionalEntropy (sqrt ((P + a) / K)) /
        gaussianConditionalEntropy (sqrt (P / K))) atTop (𝓝 (exp (-(a / K) / 2))) := by
      have hh := (gaussianConditionalEntropy_sqrt_shift (a / K)).comp hT_atTop
      refine hh.congr' (Eventually.of_forall fun P => ?_)
      simp only [Function.comp_apply, add_div]
    rw [show -(a / K) / 2 = -a / (2 * K) by ring] at h2
    refine (h1.mul h2).congr' (Eventually.of_forall fun P => ?_)
    have hg_ne := (gaussianConditionalEntropy_pos (sqrt ((P + a) / K))).ne'
    field_simp [hg_ne]
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Choose a > 0 small enough that cK * (1 - exp(-a/(2K))) / a > c/2 - ε/2
  -- and cK * (exp(a/(2K)) - 1) / a < c/2 + ε/2
  have hderiv_pos : Tendsto (fun a : ℝ => (exp (a / (2 * K)) - 1) / a) (𝓝[>] 0) (𝓝 ((2 * K)⁻¹)) := by
    have hd : HasDerivAt (fun a : ℝ => exp (a / (2 * K))) ((2 * K)⁻¹) 0 := by
      have h1 : HasDerivAt (fun a : ℝ => a / (2 * K)) (1 / (2 * K)) 0 :=
        (hasDerivAt_id (0 : ℝ)).div_const (2 * K)
      simpa using h1.exp
    have hlim := hd.tendsto_slope_zero_right
    refine hlim.congr fun a => ?_
    simp [smul_eq_mul, div_eq_inv_mul]
  have hderiv_neg : Tendsto (fun a : ℝ => (1 - exp (-a / (2 * K))) / a) (𝓝[>] 0) (𝓝 ((2 * K)⁻¹)) := by
    have hd : HasDerivAt (fun a : ℝ => 1 - exp (-a / (2 * K))) ((2 * K)⁻¹) 0 := by
      have h1 : HasDerivAt (fun a : ℝ => -a / (2 * K)) (-1 / (2 * K)) 0 :=
        (hasDerivAt_id (0 : ℝ)).neg.div_const (2 * K)
      have h2 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub h1.exp
      simpa [neg_div] using h2
    have hlim := hd.tendsto_slope_zero_right
    refine hlim.congr fun a => ?_
    simp [smul_eq_mul, div_eq_inv_mul]
  have hupper_lim : Tendsto (fun a : ℝ => c * K * ((exp (a / (2 * K)) - 1) / a)) (𝓝[>] 0) (𝓝 (c / 2)) := by
    have h := hderiv_pos.const_mul (c * K)
    rwa [show c * K * (2 * K)⁻¹ = c / 2 by field_simp [hK.ne']] at h
  have hlower_lim : Tendsto (fun a : ℝ => c * K * ((1 - exp (-a / (2 * K))) / a)) (𝓝[>] 0) (𝓝 (c / 2)) := by
    have h := hderiv_neg.const_mul (c * K)
    rwa [show c * K * (2 * K)⁻¹ = c / 2 by field_simp [hK.ne']] at h
  have ha_ev : ∀ᶠ a : ℝ in 𝓝[>] 0,
      0 < a ∧
      c / 2 - ε / 2 < c * K * ((1 - exp (-a / (2 * K))) / a) ∧
      c * K * ((exp (a / (2 * K)) - 1) / a) < c / 2 + ε / 2 :=
    Filter.Eventually.and self_mem_nhdsWithin
      (((tendsto_order.1 hlower_lim).1 (c / 2 - ε / 2) (by linarith)).and
        ((tendsto_order.1 hupper_lim).2 (c / 2 + ε / 2) (by linarith)))
  obtain ⟨a, ha_pos, ha_lo, ha_hi⟩ := ha_ev.exists
  have hlb_lim : Tendsto (fun P =>
      (((r : ℝ) * log 2 - gaussianMimoCapacity (H : Fin r → Fin n → ℝ) P) /
          gaussianConditionalEntropy (sqrt (P / K)) -
        ((r : ℝ) * log 2 - gaussianMimoCapacity (H : Fin r → Fin n → ℝ) (P + a)) /
          gaussianConditionalEntropy (sqrt (P / K))) / a)
      atTop (𝓝 (c * K * ((1 - exp (-a / (2 * K))) / a))) := by
    have h := (hDelta.sub (hDelta_shift a)).div_const a
    rwa [show (c * K - c * K * exp (-a / (2 * K))) / a = c * K * ((1 - exp (-a / (2 * K))) / a) by ring] at h
  have hub_lim : Tendsto (fun P =>
      (((r : ℝ) * log 2 - gaussianMimoCapacity (H : Fin r → Fin n → ℝ) (P + (-a))) /
          gaussianConditionalEntropy (sqrt (P / K)) -
        ((r : ℝ) * log 2 - gaussianMimoCapacity (H : Fin r → Fin n → ℝ) P) /
          gaussianConditionalEntropy (sqrt (P / K))) / a)
      atTop (𝓝 (c * K * ((exp (a / (2 * K)) - 1) / a))) := by
    have h := ((hDelta_shift (-a)).sub hDelta).div_const a
    rwa [show -(-a) / (2 * K) = a / (2 * K) by ring,
      show (c * K * exp (a / (2 * K)) - c * K) / a = c * K * ((exp (a / (2 * K)) - 1) / a) by ring] at h
  filter_upwards [eventually_gt_atTop a, hPrice,
    (tendsto_order.1 hlb_lim).1 (c / 2 - ε) (by linarith),
    (tendsto_order.1 hub_lim).2 (c / 2 + ε) (by linarith)] with P hPa hsup hlo hhi
  have hg_pos := gaussianConditionalEntropy_pos (sqrt (P / K))
  have hsup_plus : gaussianMimoCapacity (H : Fin r → Fin n → ℝ) (P + a) ≤
      gaussianMimoCapacity (H : Fin r → Fin n → ℝ) P + price P * a := by
    have h := hsup (P + a) (by linarith)
    linarith
  have hsup_minus : gaussianMimoCapacity (H : Fin r → Fin n → ℝ) (P + (-a)) ≤
      gaussianMimoCapacity (H : Fin r → Fin n → ℝ) P + price P * (-a) := by
    have h := hsup (P + (-a)) (by linarith)
    linarith
  have hprice_ge : (((r : ℝ) * log 2 - gaussianMimoCapacity (H : Fin r → Fin n → ℝ) P) /
        gaussianConditionalEntropy (sqrt (P / K)) -
      ((r : ℝ) * log 2 - gaussianMimoCapacity (H : Fin r → Fin n → ℝ) (P + a)) /
        gaussianConditionalEntropy (sqrt (P / K))) / a ≤
      price P / gaussianConditionalEntropy (sqrt (P / K)) := by
    rw [div_le_iff₀ ha_pos, ← sub_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hg_pos]
    linarith
  have hprice_le : price P / gaussianConditionalEntropy (sqrt (P / K)) ≤
      (((r : ℝ) * log 2 - gaussianMimoCapacity (H : Fin r → Fin n → ℝ) (P + (-a))) /
        gaussianConditionalEntropy (sqrt (P / K)) -
      ((r : ℝ) * log 2 - gaussianMimoCapacity (H : Fin r → Fin n → ℝ) P) /
        gaussianConditionalEntropy (sqrt (P / K))) / a := by
    rw [le_div_iff₀ ha_pos, ← sub_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hg_pos]
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Theorem 4 (Step 4b): First-order symbol probability expansion
`2^r w_y^* = 1 + (c/2) T g_0 (K - k_y) + o(T g_0)`. -/
theorem gaussianMimo_highSnr_weights_expansion (H : Matrix (Fin r) (Fin n) ℝ) (hr : 0 < r)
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
          μ = atomicInput x (wStar P) hw hsum) (y : Fin r → Bool) :
    let K := highSnrK H hH
    let c := highSnrC H hH
    let k_y := highSnrOrthantPower H hH y
    Tendsto (fun P =>
      ((2 : ℝ) ^ r * wStar P y - 1 -
        (c / 2) * (P / K) * gaussianConditionalEntropy (sqrt (P / K)) * (K - k_y)) /
      ((P / K) * gaussianConditionalEntropy (sqrt (P / K)))) atTop (𝓝 0) := by
  classical
  let K := highSnrK H hH
  let c := highSnrC H hH
  let z := highSnrUnitMargin H hH
  let k_y := highSnrOrthantPower H hH y
  have hK : 0 < K := highSnrK_pos H hr hH
  have hc : 0 < c := highSnrC_pos H hH
  have hN_pos : 0 < uniformSignMass r := by unfold uniformSignMass; positivity
  have hT_atTop : Tendsto (fun P : ℝ => P / K) atTop atTop :=
    (tendsto_div_const_atTop_of_pos hK).mpr tendsto_id
  have ht0_atTop : Tendsto (fun P : ℝ => sqrt (P / K)) atTop atTop := tendsto_sqrt_atTop.comp hT_atTop
  obtain ⟨hDelta, ht_lim, _⟩ := gaussianMimo_highSnr_converse_and_margins H hr hH tStar wStar hOpt
  obtain ⟨hw_lim, _, hν_sub_w⟩ := highSnr_weights_and_avg_power H hr hH tStar wStar hOpt
  -- Choose a supporting price function price(P) for P > 0
  let price : ℝ → ℝ := fun P =>
    if hP : 0 < P then Classical.choose (gaussianMimoCapacity_has_supergradient (H : Fin r → Fin n → ℝ) hP)
    else 0
  have hPrice_ev : ∀ᶠ P : ℝ in atTop,
      0 ≤ price P ∧ GaussianPowerSupergradient (H : Fin r → Fin n → ℝ) P (price P) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
    simp only [price, hP, ↓reduceDIte]
    exact Classical.choose_spec (gaussianMimoCapacity_has_supergradient (H : Fin r → Fin n → ℝ) hP)
  have hprice_lim := gaussianMimo_highSnr_price_tendsto H hr hH hDelta price
    (by filter_upwards [hPrice_ev] with P hP; exact hP.2)
  -- Show p_y(tStar P y) / (P / K) → k_y
  have hpy_div_T : Tendsto (fun P => receiveMarginPower H y (tStar P y) / (P / K)) atTop (𝓝 k_y) := by
    have hcont : Continuous (receiveMarginPower H y) := by
      unfold receiveMarginPower inputPower signedReceiveMargins
      simp only [Matrix.mulVec, dotProduct]
      fun_prop
    have hscale_lim : Tendsto (fun P => (sqrt (P / K))⁻¹ • tStar P y) atTop (𝓝 (z y)) := by
      rw [tendsto_pi_nhds]
      intro i
      have h1 : Tendsto (fun P => (tStar P y i - sqrt (P / K) * z y i) * (sqrt (P / K))⁻¹) atTop (𝓝 0) := by
        simpa only [Function.comp_apply, mul_zero] using
          (ht_lim y i).mul (tendsto_inv_atTop_zero.comp ht0_atTop)
      have h2 := h1.add (tendsto_const_nhds (x := z y i))
      rw [zero_add] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
      have ht0_pos : 0 < sqrt (P / K) := sqrt_pos.mpr (div_pos hP hK)
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [ht0_pos.ne']
      ring
    have hcomp := (hcont.continuousAt (x := z y)).tendsto.comp hscale_lim
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
    have hTpos : 0 < P / K := div_pos hP hK
    simp only [Function.comp_apply, receiveMarginPower_smul, inv_pow, sq_sqrt hTpos.le]
    ring
  -- Show T * g(√(P/K)) → 0
  have hTg0_lim : Tendsto (fun P => (P / K) * gaussianConditionalEntropy (sqrt (P / K))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun P => sqrt (P / K) ^ 2 * sqrt (gaussianConditionalEntropy (sqrt (P / K))))
        atTop (𝓝 0) := tendsto_sq_mul_sqrt_gaussianConditionalEntropy.comp ht0_atTop
    have hg0_le1 : ∀ᶠ P in atTop, gaussianConditionalEntropy (sqrt (P / K)) ≤ 1 := by
      have hq : Tendsto (fun t : ℝ => normalCdf (-t)) atTop (𝓝 0) := by
        have h1' : Tendsto gaussianPlus atTop (𝓝 1) := tendsto_cdf_atTop (gaussianReal 0 1)
        simp_rw [← gaussianPlus_eq_normalCdf, gaussianPlus_neg]
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1'
      have hb : Tendsto (fun t : ℝ => binEntropy (normalCdf (-t))) atTop (𝓝 0) := by
        have hh := (binEntropy_continuous.continuousAt (x := (0 : ℝ))).tendsto.comp hq
        rw [binEntropy_zero] at hh; exact hh
      filter_upwards [(tendsto_order.1 (hb.comp ht0_atTop)).2 1 zero_lt_one] with P hP; exact hP.le
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
      exact mul_nonneg (div_pos hP hK).le (gaussianConditionalEntropy_nonneg _)
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hg0_le1] with P hP hg1
      have hTpos : 0 < P / K := div_pos hP hK
      rw [sq_sqrt hTpos.le]
      have hnn := gaussianConditionalEntropy_nonneg (sqrt (P / K))
      have hsq : gaussianConditionalEntropy (sqrt (P / K)) ≤
          sqrt (gaussianConditionalEntropy (sqrt (P / K))) := by
        have h1' : sqrt (gaussianConditionalEntropy (sqrt (P / K))) ≤ 1 := by
          rw [← sqrt_one]; exact sqrt_le_sqrt hg1
        nlinarith [sq_sqrt hnn, sqrt_nonneg (gaussianConditionalEntropy (sqrt (P / K)))]
      exact mul_le_mul_of_nonneg_left hsq hTpos.le
  -- Choose canonical optimizer ν_opt(P) for P > 0 so we can work with log(2^r ν^*(y))
  let optLaw : ℝ → ProbabilityMeasure (Fin n → ℝ) := fun P =>
    if hP : 0 ≤ P then Classical.choose (gaussianMimoCapacity_attained (H : Fin r → Fin n → ℝ) hP)
    else ⟨Measure.dirac 0, inferInstance⟩
  have hOptLaw : ∀ᶠ P : ℝ in atTop,
      optLaw P ∈ powerFeasible n P ∧
      gaussianMimoInformation (H : Fin r → Fin n → ℝ) (optLaw P) = gaussianMimoCapacity H P := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
    simp only [optLaw, hP.le, ↓reduceDIte]
    exact Classical.choose_spec (gaussianMimoCapacity_attained (H : Fin r → Fin n → ℝ) hP.le)
  -- Show log(2^r * ν^*(y)) / (T * g0) → (c/2) * (K - k_y) from KKT contact equation
  have hlogν_lim : Tendsto (fun P =>
      log (gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) (optLaw P) y * (2 : ℝ) ^ r) /
      ((P / K) * gaussianConditionalEntropy (sqrt (P / K)))) atTop (𝓝 ((c / 2) * (K - k_y))) := by
    have hmain_lim : Tendsto (fun P =>
        (price P / gaussianConditionalEntropy (sqrt (P / K))) *
          (K - receiveMarginPower H y (tStar P y) / (P / K))) atTop (𝓝 ((c / 2) * (K - k_y))) :=
      hprice_lim.mul ((tendsto_const_nhds (x := K)).sub hpy_div_T)
    -- Bound the remainder |log(2^r ν^*(y)) - price(P) * (P - p_y(t_y^*))| ≤ C_rem * g0
    let B_ach : ℝ := c * K + 1
    let C_rem : ℝ := B_ach + 2 * (2 : ℝ) ^ r * B_ach + 4 * (2 : ℝ) ^ r * B_ach
    have hrem_lim : Tendsto (fun P => C_rem / (P / K)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using
        (tendsto_inv_atTop_zero.comp hT_atTop).const_mul C_rem
    -- Wait: let's prove |(LHS) - main| ≤ C_rem / (P / K) eventually!
    obtain ⟨η₁, hη₁, houtput1⟩ := gaussianMimoOutput_log_small_of_deficit (n := n) r zero_lt_one
    have hgap_lim : Tendsto (fun P => (r : ℝ) * log 2 - gaussianMimoCapacity (H : Fin r → Fin n → ℝ) P)
        atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (r : ℝ) * log 2)).sub
        (gaussianMimoCapacity_tendsto_fullRowRank (H : Fin r → Fin n → ℝ) hH)
    have hw_half : ∀ᶠ P in atTop, uniformSignMass r / 2 ≤ wStar P y := by
      filter_upwards [(tendsto_order.1 (hw_lim y)).1 (uniformSignMass r / 2) (half_lt_self hN_pos)] with P hP
      exact hP.le
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp normalCdf_neg_le_gaussianConditionalEntropy_eventually
    have hloc := gaussianMimo_highSnr_support_margins (H : Fin r → Fin n → ℝ) hr hH (le_max_left 0 M₀)
    have hdiff_zero : Tendsto (fun P =>
        log (gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) (optLaw P) y * (2 : ℝ) ^ r) /
          ((P / K) * gaussianConditionalEntropy (sqrt (P / K))) -
        (price P / gaussianConditionalEntropy (sqrt (P / K))) *
          (K - receiveMarginPower H y (tStar P y) / (P / K))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hrem_lim
      filter_upwards [hOpt, hOptLaw, hPrice_ev, gaussianMimo_highSnr_achievability H hr hH zero_lt_one,
        (tendsto_order.1 hgap_lim).2 η₁ hη₁, hw_half, hloc] with
        P ⟨hP, μ₀, hfeas₀, hC₀, ht32, hwpos, hwsum, hatom⟩ ⟨hfeas, hC⟩ ⟨hp₀, hsup⟩ hach hgap hwh ⟨_, hmarg⟩
      have hTpos : 0 < P / K := div_pos hP hK
      have hg0_pos := gaussianConditionalEntropy_pos (sqrt (P / K))
      have hΔ_le : (r : ℝ) * log 2 - gaussianMimoCapacity (H : Fin r → Fin n → ℝ) P ≤
          B_ach * gaussianConditionalEntropy (sqrt (P / K)) := (div_le_iff₀ hg0_pos).mp hach
      let x := fun y' => receiveInverseGram H *ᵥ signedReceiveMargins y' (tStar P y')
      have hμ_eq := hatom (fun y' => (hwpos y').le) hwsum
      have hx_supp : x y ∈ μ₀.toMeasure.support := by
        rw [hμ_eq, Measure.mem_support_iff_forall]
        intro U hU
        have h1 : ENNReal.ofReal (wStar P y) ≤
            (atomicInput x (wStar P) (fun y' => (hwpos y').le) hwsum).toMeasure {x y} := by
          unfold atomicInput
          change (∑ z : Fin r → Bool, ENNReal.ofReal (wStar P z) • Measure.dirac (x z)) {x y} ≥ _
          rw [← Measure.sum_fintype, Measure.sum_apply _ (measurableSet_singleton _), tsum_fintype]
          have hle := Finset.single_le_sum (f := fun z : Fin r → Bool =>
              (ENNReal.ofReal (wStar P z) • Measure.dirac (x z)) {x y})
            (fun _ _ => bot_le) (Finset.mem_univ y)
          simpa [Measure.dirac_apply' _ (measurableSet_singleton _)] using hle
        exact ((ENNReal.ofReal_pos.mpr (hwpos y)).trans_le h1).trans_le
          (measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hU)))
      have hout_eq : gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) μ₀ =
          gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) (optLaw P) :=
        gaussianMimoOutput_unique (H : Fin r → Fin n → ℝ) hP.le hfeas₀ hfeas hC₀ hC
      have hKKT := gaussianMimo_kkt_support (H : Fin r → Fin n → ℝ) hP.le hp₀ hsup hfeas₀ hC₀ hx_supp
      rw [gaussianMimoConditionalKl_eq_uniform_cross (H : Fin r → Fin n → ℝ) μ₀ (x y), hout_eq] at hKKT
      -- From hKKT: ∑ z', W_{x y}(z') * log(2^r ν(z')) = Δ(P) - H(Y|X=x_y) + price * (P - p_y(t_y^*))
      have hcross_eq : ∑ z' : Fin r → Bool,
            gaussianMimoMass (H : Fin r → Fin n → ℝ) (x y) z' *
              log (gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) (optLaw P) z' * (2 : ℝ) ^ r) =
          ((r : ℝ) * log 2 - gaussianMimoCapacity (H : Fin r → Fin n → ℝ) P) -
            conditionalSignEntropy (H : Fin r → Fin n → ℝ) (x y) +
            price P * (P - receiveMarginPower H y (tStar P y)) := by
        change (r : ℝ) * log 2 - conditionalSignEntropy (H : Fin r → Fin n → ℝ) (x y) -
            (∑ z' : Fin r → Bool, gaussianMimoMass (H : Fin r → Fin n → ℝ) (x y) z' *
              log (gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) (optLaw P) z' * (2 : ℝ) ^ r)) -
            price P * receiveMarginPower H y (tStar P y) =
          gaussianMimoCapacity (H : Fin r → Fin n → ℝ) P - price P * P at hKKT
        linarith
      -- Bound |log(2^r ν(z'))| ≤ 1 for all z'
      have hlog_le1 (z' : Fin r → Bool) :
          |log (gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) (optLaw P) z' * (2 : ℝ) ^ r)| ≤ 1 := by
        have hdef := gaussianSignOutputDeficit_le_gap (H : Fin r → Fin n → ℝ) (optLaw P)
        rw [hC] at hdef
        exact (houtput1 (H : Fin r → Fin n → ℝ) (optLaw P) (hdef.trans hgap.le) z').le
      -- Bound conditionalSignEntropy H (x y) ≤ 2 * 2^r * B_ach * g0
      have hcond_le : conditionalSignEntropy (H : Fin r → Fin n → ℝ) (x y) ≤
          2 * (2 : ℝ) ^ r * B_ach * gaussianConditionalEntropy (sqrt (P / K)) := by
        have hcond_nonneg (u : Fin n → ℝ) : 0 ≤ conditionalSignEntropy (H : Fin r → Fin n → ℝ) u := by
          rw [conditionalSignEntropy_eq_sum (H : Fin r → Fin n → ℝ) u]
          exact Finset.sum_nonneg fun i _ => binEntropy_nonneg (cdf_nonneg _ _) (cdf_le_one _ _)
        have h1 : wStar P y * conditionalSignEntropy (H : Fin r → Fin n → ℝ) (x y) ≤
            ∫ u, conditionalSignEntropy (H : Fin r → Fin n → ℝ) u ∂μ₀.toMeasure := by
          rw [hμ_eq, atomicInput_integral]
          exact Finset.single_le_sum (fun y' _ => mul_nonneg (hwpos y').le (hcond_nonneg (x y')))
            (Finset.mem_univ y)
        have h2 : (∫ u, conditionalSignEntropy (H : Fin r → Fin n → ℝ) u ∂μ₀.toMeasure) ≤
            B_ach * gaussianConditionalEntropy (sqrt (P / K)) := by
          have h3 : (∫ u, conditionalSignEntropy (H : Fin r → Fin n → ℝ) u ∂μ₀.toMeasure) ≤
              (r : ℝ) * log 2 - gaussianMimoCapacity (H : Fin r → Fin n → ℝ) P := by
            rw [← hC₀]; unfold gaussianMimoInformation
            linarith [gaussianMimoOutputEntropy_le_uniform (H : Fin r → Fin n → ℝ) μ₀]
          exact h3.trans hΔ_le
        have h3 : (uniformSignMass r / 2) * conditionalSignEntropy (H : Fin r → Fin n → ℝ) (x y) ≤
            B_ach * gaussianConditionalEntropy (sqrt (P / K)) :=
          (mul_le_mul_of_nonneg_right hwh (hcond_nonneg (x y))).trans (h1.trans h2)
        have h4 : (uniformSignMass r / 2)⁻¹ = 2 * (2 : ℝ) ^ r := by
          unfold uniformSignMass; field_simp [pow_ne_zero r (by norm_num : (2 : ℝ) ≠ 0)]
        have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * (2 : ℝ) ^ r by positivity)
        rw [← h4, ← mul_assoc, inv_mul_cancel₀ (half_pos hN_pos).ne', one_mul] at h5
        rw [h4] at h5
        linarith
      -- Bound 1 - W_{x y}(y) ≤ conditionalSignEntropy H (x y)
      have h1subW : 1 - gaussianMimoMass (H : Fin r → Fin n → ℝ) (x y) y ≤
          conditionalSignEntropy (H : Fin r → Fin n → ℝ) (x y) := by
        have hrow (i : Fin r) : rowReadout (H i) (x y) = outputSign (y i) * tStar P y i := by
          change (H *ᵥ x y) i = signedReceiveMargins y (tStar P y) i
          rw [receiveInverseGram_rightInverse H hH]
        have htail (i : Fin r) : normalCdf (-(tStar P y i)) ≤ gaussianConditionalEntropy (tStar P y i) := by
          have hgt := hmarg μ₀ hfeas₀ hC₀ (price P) hp₀ hsup (x y) hx_supp i
          have habs : |rowReadout (H i) (x y)| = tStar P y i := by
            rw [hrow i, abs_mul, abs_of_pos (show 0 < tStar P y i by linarith [ht32 y i])]
            cases y i <;> simp [outputSign]
          rw [habs] at hgt
          exact hM₀ (tStar P y i) ((le_max_right 0 M₀).trans hgt.le)
        have hmass : gaussianMimoMass (H : Fin r → Fin n → ℝ) (x y) y =
            ∏ i : Fin r, (1 - normalCdf (-(tStar P y i))) := by
          unfold gaussianMimoMass
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [hrow i]
          have hcomp : normalCdf (tStar P y i) = 1 - normalCdf (-(tStar P y i)) := by
            have := gaussianPlus_neg (tStar P y i)
            simp only [gaussianPlus_eq_normalCdf] at this; linarith
          cases y i <;> simp [outputSign, gaussianPlus_eq_normalCdf, hcomp]
        have hent : conditionalSignEntropy (H : Fin r → Fin n → ℝ) (x y) =
            ∑ i : Fin r, gaussianConditionalEntropy (tStar P y i) := by
          rw [conditionalSignEntropy_eq_sum (H : Fin r → Fin n → ℝ) (x y)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hrow i, ← gaussianConditionalEntropy_abs]
          have habs : |outputSign (y i) * tStar P y i| = tStar P y i := by
            rw [abs_mul, abs_of_pos (show 0 < tStar P y i by linarith [ht32 y i])]
            cases y i <;> simp [outputSign]
          rw [habs]
        rw [hmass, hent]
        have hprod := prod_one_sub_ge_one_sub_sum'' Finset.univ (fun i => normalCdf (-(tStar P y i)))
          (fun i _ => (normalCdf_pos _).le)
          (fun i _ => by
            have := gaussianPlus_neg (tStar P y i)
            simp only [gaussianPlus_eq_normalCdf] at this; linarith [normalCdf_pos (tStar P y i)])
        have hsum : ∑ i : Fin r, normalCdf (-(tStar P y i)) ≤
            ∑ i : Fin r, gaussianConditionalEntropy (tStar P y i) :=
          Finset.sum_le_sum fun i _ => htail i
        linarith
      -- Bound |cross - log(2^r ν(y))| ≤ 2 * (1 - W_{x y}(y))
      have hcross_diff : |log (gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) (optLaw P) y * (2 : ℝ) ^ r) -
            ∑ z' : Fin r → Bool, gaussianMimoMass (H : Fin r → Fin n → ℝ) (x y) z' *
              log (gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) (optLaw P) z' * (2 : ℝ) ^ r)| ≤
          2 * (1 - gaussianMimoMass (H : Fin r → Fin n → ℝ) (x y) y) := by
        have hsplit : log (gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) (optLaw P) y * (2 : ℝ) ^ r) -
            ∑ z' : Fin r → Bool, gaussianMimoMass (H : Fin r → Fin n → ℝ) (x y) z' *
              log (gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) (optLaw P) z' * (2 : ℝ) ^ r) =
            (1 - gaussianMimoMass (H : Fin r → Fin n → ℝ) (x y) y) *
              log (gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) (optLaw P) y * (2 : ℝ) ^ r) -
            ∑ z' ∈ Finset.univ.erase y, gaussianMimoMass (H : Fin r → Fin n → ℝ) (x y) z' *
              log (gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) (optLaw P) z' * (2 : ℝ) ^ r) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y)]; ring
        rw [hsplit]
        have hsum_erase : ∑ z' ∈ Finset.univ.erase y, gaussianMimoMass (H : Fin r → Fin n → ℝ) (x y) z' =
            1 - gaussianMimoMass (H : Fin r → Fin n → ℝ) (x y) y := by
          have := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin r → Bool)))
            (fun z' : Fin r → Bool => gaussianMimoMass (H : Fin r → Fin n → ℝ) (x y) z')
            (Finset.mem_univ y)
          rw [gaussianMimoMass_sum (H : Fin r → Fin n → ℝ) (x y)] at this; linarith
        have h1m_nn : 0 ≤ 1 - gaussianMimoMass (H : Fin r → Fin n → ℝ) (x y) y := by
          rw [← hsum_erase]
          exact Finset.sum_nonneg fun z' _ => (gaussianMimoMass_pos (H : Fin r → Fin n → ℝ) (x y) z').le
        have ha1 : |(1 - gaussianMimoMass (H : Fin r → Fin n → ℝ) (x y) y) *
            log (gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) (optLaw P) y * (2 : ℝ) ^ r)| ≤
            1 - gaussianMimoMass (H : Fin r → Fin n → ℝ) (x y) y := by
          rw [abs_mul, abs_of_nonneg h1m_nn]
          exact (mul_le_mul_of_nonneg_left (hlog_le1 y) h1m_nn).trans_eq (mul_one _)
        have ha2 : |∑ z' ∈ Finset.univ.erase y, gaussianMimoMass (H : Fin r → Fin n → ℝ) (x y) z' *
            log (gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) (optLaw P) z' * (2 : ℝ) ^ r)| ≤
            1 - gaussianMimoMass (H : Fin r → Fin n → ℝ) (x y) y := by
          calc
            _ ≤ ∑ z' ∈ Finset.univ.erase y,
                  |gaussianMimoMass (H : Fin r → Fin n → ℝ) (x y) z' *
                    log (gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) (optLaw P) z' * (2 : ℝ) ^ r)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ z' ∈ Finset.univ.erase y, gaussianMimoMass (H : Fin r → Fin n → ℝ) (x y) z' := by
                refine Finset.sum_le_sum fun z' _ => ?_
                rw [abs_mul, abs_of_pos (gaussianMimoMass_pos (H : Fin r → Fin n → ℝ) (x y) z')]
                exact (mul_le_mul_of_nonneg_left (hlog_le1 z')
                  (gaussianMimoMass_pos (H : Fin r → Fin n → ℝ) (x y) z').le).trans_eq (mul_one _)
            _ = 1 - gaussianMimoMass (H : Fin r → Fin n → ℝ) (x y) y := hsum_erase
        exact (abs_sub _ _).trans (by linarith)
      -- Combine!
      have hnum_diff : |log (gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) (optLaw P) y * (2 : ℝ) ^ r) -
            price P * (P - receiveMarginPower H y (tStar P y))| ≤
          C_rem * gaussianConditionalEntropy (sqrt (P / K)) := by
        have hΔ_nn : 0 ≤ (r : ℝ) * log 2 - gaussianMimoCapacity (H : Fin r → Fin n → ℝ) P :=
          sub_nonneg.mpr (gaussianMimoCapacity_lt_signEntropy (H : Fin r → Fin n → ℝ) hr hP.le).le
        have hcond_nn : 0 ≤ conditionalSignEntropy (H : Fin r → Fin n → ℝ) (x y) := by
          rw [conditionalSignEntropy_eq_sum (H : Fin r → Fin n → ℝ) (x y)]
          exact Finset.sum_nonneg fun i _ => binEntropy_nonneg (cdf_nonneg _ _) (cdf_le_one _ _)
        have htri : log (gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) (optLaw P) y * (2 : ℝ) ^ r) -
              price P * (P - receiveMarginPower H y (tStar P y)) =
            (log (gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) (optLaw P) y * (2 : ℝ) ^ r) -
              ∑ z' : Fin r → Bool, gaussianMimoMass (H : Fin r → Fin n → ℝ) (x y) z' *
                log (gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) (optLaw P) z' * (2 : ℝ) ^ r)) +
            (((r : ℝ) * log 2 - gaussianMimoCapacity (H : Fin r → Fin n → ℝ) P) -
              conditionalSignEntropy (H : Fin r → Fin n → ℝ) (x y)) := by linarith [hcross_eq]
        rw [htri]
        have h2 : |((r : ℝ) * log 2 - gaussianMimoCapacity (H : Fin r → Fin n → ℝ) P) -
            conditionalSignEntropy (H : Fin r → Fin n → ℝ) (x y)| ≤
            ((r : ℝ) * log 2 - gaussianMimoCapacity (H : Fin r → Fin n → ℝ) P) +
            conditionalSignEntropy (H : Fin r → Fin n → ℝ) (x y) := by
          rw [abs_le]; constructor <;> linarith
        have h1 : |log (gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) (optLaw P) y * (2 : ℝ) ^ r) -
              ∑ z' : Fin r → Bool, gaussianMimoMass (H : Fin r → Fin n → ℝ) (x y) z' *
                log (gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) (optLaw P) z' * (2 : ℝ) ^ r)| ≤
            2 * conditionalSignEntropy (H : Fin r → Fin n → ℝ) (x y) :=
          hcross_diff.trans (by linarith [h1subW])
        have h3 := (abs_add_le _ _).trans (add_le_add h1 h2)
        dsimp only [C_rem]
        linarith [hΔ_le, hcond_le]
      -- Divide by (P / K) * g0
      have hrewrite : log (gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) (optLaw P) y * (2 : ℝ) ^ r) /
            ((P / K) * gaussianConditionalEntropy (sqrt (P / K))) -
          (price P / gaussianConditionalEntropy (sqrt (P / K))) *
            (K - receiveMarginPower H y (tStar P y) / (P / K)) =
          (log (gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) (optLaw P) y * (2 : ℝ) ^ r) -
            price P * (P - receiveMarginPower H y (tStar P y))) /
          ((P / K) * gaussianConditionalEntropy (sqrt (P / K))) := by
        have hP_eq : P = K * (P / K) := (mul_div_cancel₀ P hK.ne').symm
        conv_rhs => rw [hP_eq]
        field_simp [hTpos.ne', hg0_pos.ne']
      rw [Real.norm_eq_abs, hrewrite, abs_div, abs_of_pos (mul_pos hTpos hg0_pos)]
      calc
        _ ≤ (C_rem * gaussianConditionalEntropy (sqrt (P / K))) /
              ((P / K) * gaussianConditionalEntropy (sqrt (P / K))) :=
            div_le_div_of_nonneg_right hnum_diff (mul_pos hTpos hg0_pos).le
        _ = C_rem / (P / K) := by field_simp [hTpos.ne', hg0_pos.ne']
    simpa only [sub_add_cancel, zero_add] using hdiff_zero.add hmain_lim
  -- Exponentiate: (2^r * ν^*(y) - 1) / (T * g0) → (c/2) * (K - k_y)
  have hν_exp_lim : Tendsto (fun P =>
      ((2 : ℝ) ^ r * gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) (optLaw P) y - 1) /
      ((P / K) * gaussianConditionalEntropy (sqrt (P / K)))) atTop (𝓝 ((c / 2) * (K - k_y))) := by
    let u : ℝ → ℝ := fun P =>
      log (gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) (optLaw P) y * (2 : ℝ) ^ r)
    have hu_lim : Tendsto u atTop (𝓝 0) := by
      have h := hlogν_lim.mul hTg0_lim
      rw [mul_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
      have hpos : 0 < (P / K) * gaussianConditionalEntropy (sqrt (P / K)) :=
        mul_pos (div_pos hP hK) (gaussianConditionalEntropy_pos _)
      exact div_mul_cancel₀ _ hpos.ne'
    -- |exp u - 1 - u| ≤ u^2 for |u| ≤ 1/2 (from Real.exp_bound)
    have hexp_rem : Tendsto (fun P =>
        (exp (u P) - 1 - u P) / ((P / K) * gaussianConditionalEntropy (sqrt (P / K)))) atTop (𝓝 0) := by
      have hsq_lim : Tendsto (fun P => |u P| * (|u P| / ((P / K) * gaussianConditionalEntropy (sqrt (P / K)))))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun P => |u P|) atTop (𝓝 0) := by simpa using hu_lim.abs
        have h2 : Tendsto (fun P => |u P| / ((P / K) * gaussianConditionalEntropy (sqrt (P / K))))
            atTop (𝓝 |(c / 2) * (K - k_y)|) := by
          refine (hlogν_lim.abs).congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
          have hpos : 0 < (P / K) * gaussianConditionalEntropy (sqrt (P / K)) :=
            mul_pos (div_pos hP hK) (gaussianConditionalEntropy_pos _)
          rw [abs_div, abs_of_pos hpos]
        simpa only [zero_mul] using h1.mul h2
      refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hsq_lim.const_mul (2 : ℝ))
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        (tendsto_order.1 hu_lim.abs).2 (1 / 2) (by norm_num)] with P hP hu_half
      have hpos : 0 < (P / K) * gaussianConditionalEntropy (sqrt (P / K)) :=
        mul_pos (div_pos hP hK) (gaussianConditionalEntropy_pos _)
      have hbound : |exp (u P) - 1 - u P| ≤ 2 * u P ^ 2 := by
        have hb := Real.exp_bound (x := u P) (n := 2) (by linarith [hu_half]) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
          Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one, Nat.factorial_two,
          Nat.cast_ofNat] at hb
        have h1 : |exp (u P) - (1 + u P)| ≤ u P ^ 2 * (3 / (2 * 2)) := by
          simpa [sub_sub, sq_abs] using hb
        have h2 : u P ^ 2 * (3 / (2 * 2 : ℝ)) ≤ 2 * u P ^ 2 := by nlinarith [sq_nonneg (u P)]
        rw [show exp (u P) - 1 - u P = exp (u P) - (1 + u P) by ring]
        exact h1.trans h2
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
      calc |exp (u P) - 1 - u P| / ((P / K) * gaussianConditionalEntropy (sqrt (P / K)))
          ≤ (2 * u P ^ 2) / ((P / K) * gaussianConditionalEntropy (sqrt (P / K))) :=
            div_le_div_of_nonneg_right hbound hpos.le
        _ = 2 * (|u P| * (|u P| / ((P / K) * gaussianConditionalEntropy (sqrt (P / K))))) := by
            rw [← sq_abs (u P)]; ring
    have hadd := hexp_rem.add hlogν_lim
    rw [zero_add] at hadd
    refine hadd.congr' (Eventually.of_forall fun P => ?_)
    have hpos : 0 < gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) (optLaw P) y * (2 : ℝ) ^ r :=
      mul_pos (gaussianMimoOutputMass_pos _ _ _) (by positivity)
    have hexp_u : exp (u P) = (2 : ℝ) ^ r * gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) (optLaw P) y := by
      dsimp only [u]; rw [exp_log hpos, mul_comm]
    rw [← add_div, hexp_u]
    ring
  -- Replace ν^*(y) by wStar P y using |ν^*(y) - wStar P y| ≤ (cK + 1) g0 = o(T g0)
  have hνw_diff : Tendsto (fun P =>
      ((2 : ℝ) ^ r * wStar P y - (2 : ℝ) ^ r * gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) (optLaw P) y) /
      ((P / K) * gaussianConditionalEntropy (sqrt (P / K)))) atTop (𝓝 0) := by
    have hupper : Tendsto (fun P => ((2 : ℝ) ^ r * (c * K + 1)) / (P / K)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using
        (tendsto_inv_atTop_zero.comp hT_atTop).const_mul _
    refine squeeze_zero_norm' ?_ hupper
    filter_upwards [eventually_gt_atTop (0 : ℝ), hOptLaw, hν_sub_w] with P hP ⟨hfeas, hC⟩ hbd
    have hTpos : 0 < P / K := div_pos hP hK
    have hg0_pos := gaussianConditionalEntropy_pos (sqrt (P / K))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hTpos hg0_pos),
      show (2 : ℝ) ^ r * wStar P y - (2 : ℝ) ^ r * gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) (optLaw P) y =
        (2 : ℝ) ^ r * (wStar P y - gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) (optLaw P) y) by ring,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ r), abs_sub_comm]
    calc
      (2 : ℝ) ^ r * |gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) (optLaw P) y - wStar P y| /
          ((P / K) * gaussianConditionalEntropy (sqrt (P / K)))
        ≤ (2 : ℝ) ^ r * ((c * K + 1) * gaussianConditionalEntropy (sqrt (P / K))) /
            ((P / K) * gaussianConditionalEntropy (sqrt (P / K))) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hbd (optLaw P) hfeas hC y) (by positivity))
            (mul_pos hTpos hg0_pos).le
      _ = ((2 : ℝ) ^ r * (c * K + 1)) / (P / K) := by field_simp [hTpos.ne', hg0_pos.ne']
  have hfinal := (hνw_diff.add hν_exp_lim).sub (tendsto_const_nhds (x := (c / 2) * (K - k_y)))
  rw [zero_add, sub_self] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
  have hpos : 0 < (P / K) * gaussianConditionalEntropy (sqrt (P / K)) :=
    mul_pos (div_pos hP hK) (gaussianConditionalEntropy_pos _)
  rw [← add_div, sub_add_sub_cancel, div_sub' hpos.ne']
  congr 1
  dsimp only [K, c, k_y]
  ring

/-- Theorem 4 (Full Statement): For every full-row-rank `r × n` real channel `H` (`r > 0`),
(1) for all sufficiently large `P`, the capacity-achieving input is unique, consists of `2^r`
minimum-power points (one per open receive orthant) with positive weights, and is centrally
symmetric;
(2) `Δ(P) ~ c K g(√(P/K)) ~ (c K √(P/K) / (2 √(2π))) exp(-P / (2K))`;
(3) the unique optimal weights and margins satisfy the printed first-order expansions. -/
theorem gaussianMimo_highSnr_theorem (H : Matrix (Fin r) (Fin n) ℝ) (hr : 0 < r)
    (hH : Function.Surjective H.mulVec) :
    let K := highSnrK H hH
    let c := highSnrC H hH
    let z := highSnrUnitMargin H hH
    let μ := highSnrMultiplier H hH
    let k := highSnrOrthantPower H hH
    ∃ (tStar : ℝ → (Fin r → Bool) → (Fin r → ℝ)) (wStar : ℝ → (Fin r → Bool) → ℝ),
      -- Part 1: Uniqueness, 2^r minimum-power support, positivity, central symmetry
      (∀ᶠ P in atTop, 0 < P ∧
        ∃ μOpt : ProbabilityMeasure (Fin n → ℝ),
          μOpt ∈ powerFeasible n P ∧
          gaussianMimoInformation (H : Fin r → Fin n → ℝ) μOpt = gaussianMimoCapacity H P ∧
          (∀ ν : ProbabilityMeasure (Fin n → ℝ), ν ∈ powerFeasible n P →
            gaussianMimoInformation (H : Fin r → Fin n → ℝ) ν = gaussianMimoCapacity H P → ν = μOpt) ∧
          (∀ y i, (3/2 : ℝ) < tStar P y i) ∧
          (∀ y, 0 < wStar P y) ∧
          (∑ y, wStar P y = 1) ∧
          (∀ y, wStar P (reverseSigns y) = wStar P y) ∧
          (∀ y, tStar P (reverseSigns y) = tStar P y) ∧
          let x := fun y => receiveInverseGram H *ᵥ signedReceiveMargins y (tStar P y)
          Function.Injective x ∧
          μOpt.toMeasure.support = Set.range x ∧
          (∀ y, (μOpt.toMeasure {x y}).toReal = wStar P y) ∧
          ∀ (hw : ∀ y, 0 ≤ wStar P y) (hsum : ∑ y, wStar P y = 1),
            μOpt = atomicInput x (wStar P) hw hsum) ∧
      -- Part 2: Sharp capacity deficit asymptotic equivalents
      ((fun P => (r : ℝ) * log 2 - gaussianMimoCapacity (H : Fin r → Fin n → ℝ) P) ~[atTop]
        (fun P => c * K * gaussianConditionalEntropy (sqrt (P / K)))) ∧
      ((fun P => (r : ℝ) * log 2 - gaussianMimoCapacity (H : Fin r → Fin n → ℝ) P) ~[atTop]
        (fun P => c * K * sqrt (P / K) / (2 * sqrt (2 * π)) * exp (-P / (2 * K)))) ∧
      -- Part 3: First-order weights and margin expansions
      (∀ y, Tendsto (fun P =>
        ((2 : ℝ) ^ r * wStar P y - 1 -
          (c / 2) * (P / K) * gaussianConditionalEntropy (sqrt (P / K)) * (K - k y)) /
        ((P / K) * gaussianConditionalEntropy (sqrt (P / K)))) atTop (𝓝 0)) ∧
      (∀ y i, Tendsto (fun P => tStar P y i - sqrt (P / K) * z y i) atTop (𝓝 0)) ∧
      (∀ y i, 0 < μ y i →
        Tendsto (fun P => sqrt (P / K) * (tStar P y i - sqrt (P / K))) atTop (𝓝 (-log (c * μ y i)))) := by
  classical
  let K := highSnrK H hH
  let c := highSnrC H hH
  have hK : 0 < K := highSnrK_pos H hr hH
  have hc : 0 < c := highSnrC_pos H hH
  have huniq := gaussianMimo_highSnr_unique_optimizer H hr hH
  -- Define canonical tStar and wStar via Classical.choose on the unique optimizer property
  let P_prop (P : ℝ) : Prop :=
    0 < P ∧ ∃ μOpt : ProbabilityMeasure (Fin n → ℝ),
      μOpt ∈ powerFeasible n P ∧
      gaussianMimoInformation (H : Fin r → Fin n → ℝ) μOpt = gaussianMimoCapacity H P ∧
      (∀ ν : ProbabilityMeasure (Fin n → ℝ), ν ∈ powerFeasible n P →
        gaussianMimoInformation (H : Fin r → Fin n → ℝ) ν = gaussianMimoCapacity H P → ν = μOpt) ∧
      ∃ (t : (Fin r → Bool) → (Fin r → ℝ)) (w : (Fin r → Bool) → ℝ),
        (∀ y i, (3/2 : ℝ) < t y i) ∧ (∀ y, 0 < w y) ∧ (∑ y, w y = 1) ∧
        (∀ y, w (reverseSigns y) = w y) ∧ (∀ y, t (reverseSigns y) = t y) ∧
        (let x := fun y => receiveInverseGram H *ᵥ signedReceiveMargins y (t y)
         Function.Injective x ∧ μOpt.toMeasure.support = Set.range x ∧
         (∀ y, (μOpt.toMeasure {x y}).toReal = w y) ∧
         ∀ (hw : ∀ y, 0 ≤ w y) (hsum : ∑ y, w y = 1), μOpt = atomicInput x w hw hsum)
  let tStar : ℝ → (Fin r → Bool) → (Fin r → ℝ) := fun P =>
    if h : P_prop P then Classical.choose (Classical.choose_spec h.2).2.2.2 else fun _ _ => 2
  let wStar : ℝ → (Fin r → Bool) → ℝ := fun P =>
    if h : P_prop P then Classical.choose (Classical.choose_spec (Classical.choose_spec h.2).2.2.2)
    else fun _ => uniformSignMass r
  have hPart1 : ∀ᶠ P in atTop, 0 < P ∧
      ∃ μOpt : ProbabilityMeasure (Fin n → ℝ),
        μOpt ∈ powerFeasible n P ∧
        gaussianMimoInformation (H : Fin r → Fin n → ℝ) μOpt = gaussianMimoCapacity H P ∧
        (∀ ν : ProbabilityMeasure (Fin n → ℝ), ν ∈ powerFeasible n P →
          gaussianMimoInformation (H : Fin r → Fin n → ℝ) ν = gaussianMimoCapacity H P → ν = μOpt) ∧
        (∀ y i, (3/2 : ℝ) < tStar P y i) ∧
        (∀ y, 0 < wStar P y) ∧
        (∑ y, wStar P y = 1) ∧
        (∀ y, wStar P (reverseSigns y) = wStar P y) ∧
        (∀ y, tStar P (reverseSigns y) = tStar P y) ∧
        let x := fun y => receiveInverseGram H *ᵥ signedReceiveMargins y (tStar P y)
        Function.Injective x ∧
        μOpt.toMeasure.support = Set.range x ∧
        (∀ y, (μOpt.toMeasure {x y}).toReal = wStar P y) ∧
        ∀ (hw : ∀ y, 0 ≤ wStar P y) (hsum : ∑ y, wStar P y = 1),
          μOpt = atomicInput x (wStar P) hw hsum := by
    filter_upwards [huniq] with P hP
    have hp : P_prop P := hP
    refine ⟨hp.1, Classical.choose hp.2, ?_⟩
    have hspec := Classical.choose_spec hp.2
    have htw := Classical.choose_spec (Classical.choose_spec hspec.2.2.2)
    simp only [tStar, wStar, hp, ↓reduceDIte]
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, htw⟩
  have hOpt : ∀ᶠ P : ℝ in atTop, 0 < P ∧
      ∃ μOpt : ProbabilityMeasure (Fin n → ℝ),
        μOpt ∈ powerFeasible n P ∧
        gaussianMimoInformation (H : Fin r → Fin n → ℝ) μOpt = gaussianMimoCapacity H P ∧
        (∀ y i, (3/2 : ℝ) < tStar P y i) ∧
        (∀ y, 0 < wStar P y) ∧
        (∑ y, wStar P y = 1) ∧
        let x := fun y => receiveInverseGram H *ᵥ signedReceiveMargins y (tStar P y)
        ∀ (hw : ∀ y, 0 ≤ wStar P y) (hsum : ∑ y, wStar P y = 1),
          μOpt = atomicInput x (wStar P) hw hsum := by
    filter_upwards [hPart1] with P ⟨hP, μOpt, h1, h2, _, h4, h5, h6, _, _, _, _, _, h11⟩
    exact ⟨hP, μOpt, h1, h2, h4, h5, h6, h11⟩
  obtain ⟨hDelta, ht_lim, hd_lim⟩ := gaussianMimo_highSnr_converse_and_margins H hr hH tStar wStar hOpt
  have hEquiv1 : (fun P => (r : ℝ) * log 2 - gaussianMimoCapacity (H : Fin r → Fin n → ℝ) P) ~[atTop]
      (fun P => c * K * gaussianConditionalEntropy (sqrt (P / K))) := by
    rw [isEquivalent_iff_tendsto_one]
    · have h := hDelta.div_const (c * K)
      rw [div_self (mul_pos hc hK).ne'] at h
      refine h.congr fun P => ?_
      dsimp only [K, c, Pi.div_apply]
      rw [div_div, mul_comm (gaussianConditionalEntropy _)]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with P _
      exact (mul_pos (mul_pos hc hK) (gaussianConditionalEntropy_pos _)).ne'
  have hEquiv2 : (fun P => (r : ℝ) * log 2 - gaussianMimoCapacity (H : Fin r → Fin n → ℝ) P) ~[atTop]
      (fun P => c * K * sqrt (P / K) / (2 * sqrt (2 * π)) * exp (-P / (2 * K))) := by
    have ht0_atTop : Tendsto (fun P : ℝ => sqrt (P / K)) atTop atTop :=
      tendsto_sqrt_atTop.comp ((tendsto_div_const_atTop_of_pos hK).mpr tendsto_id)
    have hg_equiv : (fun P => c * K * gaussianConditionalEntropy (sqrt (P / K))) ~[atTop]
        (fun P => c * K * (sqrt (P / K) * normalPdf (sqrt (P / K)) / 2)) :=
      (IsEquivalent.refl (u := fun _ : ℝ => c * K)).mul
        (gaussianConditionalEntropy_isEquivalent_pdf_mul.comp_tendsto ht0_atTop)
    refine (hEquiv1.trans hg_equiv).trans_eventuallyEq ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
    simp only [normalPdf_formula, sq_sqrt (div_pos hP hK).le]
    have hexp : -(1 / 2) * (P / K) = -P / (2 * K) := by ring
    rw [hexp]
    ring
  exact ⟨tStar, wStar, hPart1, hEquiv1, hEquiv2,
    fun y => gaussianMimo_highSnr_weights_expansion H hr hH tStar wStar hOpt y,
    ht_lim, hd_lim⟩

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``gaussianMimo_highSnr_price_tendsto,
      ``gaussianMimo_highSnr_weights_expansion,
      ``gaussianMimo_highSnr_theorem] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
