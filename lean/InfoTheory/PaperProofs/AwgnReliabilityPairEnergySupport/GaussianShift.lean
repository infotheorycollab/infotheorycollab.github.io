import InfoTheory.PaperProofs.AwgnZeroRateConverse

/-! Moments of Gaussian likelihood ratios and the resulting shift inequality. -/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

open InfoTheory.Known.GaussianChannel InfoTheory.Problems.AwgnReliabilityLowRate

private theorem letter_neg_llr_exp (x a : ℝ) :
    Integrable (fun t => Real.exp (-a * awgnLetterLLR 1 1 x t)) (gaussianReal x 1) ∧
    (∫ t, Real.exp (-a * awgnLetterLLR 1 1 x t) ∂gaussianReal x 1) =
      Real.exp (a * (a - 1) * x ^ 2 / 2) := by
  have heq (t : ℝ) : Real.exp (-a * awgnLetterLLR 1 1 x t) =
      Real.exp (a * x ^ 2 / 2) * Real.exp ((-a * x) * t) := by
    rw [InfoTheory.PaperProofs.AwgnZeroRateConverse.letterLLR_eq, ← Real.exp_add]
    congr 1
    ring
  simp_rw [heq]
  refine ⟨(integrable_exp_mul_gaussianReal (-a * x)).const_mul _, ?_⟩
  have hmgf := congrFun (mgf_fun_id_gaussianReal (μ := x) (v := 1)) (-a * x)
  rw [integral_const_mul]
  change Real.exp (a * x ^ 2 / 2) * mgf (fun t : ℝ => t) (gaussianReal x 1) (-a * x) = _
  rw [hmgf, ← Real.exp_add]
  congr 1
  norm_num
  ring

set_option maxHeartbeats 700000 in
/-- The exact positive moment of the likelihood ratio of `N(0,I)` to `N(δ,I)`. -/
theorem gaussian_neg_llr_lintegral {n : ℕ} (δ : Fin n → ℝ) (a : ℝ) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (-a * awgnBlockLLR 1 1 δ y)) ∂awgnBlockLaw n 1 δ) =
      ENNReal.ofReal (Real.exp (a * (a - 1) * (∑ i, δ i ^ 2) / 2)) := by
  have heq (y : Fin n → ℝ) : Real.exp (-a * awgnBlockLLR 1 1 δ y) =
      ∏ i, Real.exp (-a * awgnLetterLLR 1 1 (δ i) (y i)) := by
    rw [awgnBlockLLR, mul_sum, Real.exp_sum]
  let μ (i : Fin n) := gaussianReal (δ i) 1
  let g (i : Fin n) (t : ℝ) := ENNReal.ofReal (Real.exp (-a * awgnLetterLLR 1 1 (δ i) t))
  have hmeas (i : Fin n) : Measurable (g i) :=
    ((measurable_awgnLetterLLR 1 1 (δ i)).const_mul (-a)).exp.ennreal_ofReal
  have hprob : ∀ i, IsProbabilityMeasure (μ i) := fun i => by dsimp [μ]; infer_instance
  have hind : iIndepFun (fun i (y : Fin n → ℝ) => g i (y i)) (Measure.pi μ) :=
    iIndepFun_pi (μ := μ) (X := g) (fun i => (hmeas i).aemeasurable)
  have hprod (y : Fin n → ℝ) : ENNReal.ofReal (Real.exp (-a * awgnBlockLLR 1 1 δ y)) =
      ∏ i, g i (y i) := by
    rw [heq y, ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)]
  simp_rw [hprod]
  change (∫⁻ y : Fin n → ℝ, ∏ i, g i (y i) ∂Measure.pi μ) = _
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind
    (fun i => (hmeas i).comp (measurable_pi_apply i))]
  have hletter (i : Fin n) :
      (∫⁻ y : Fin n → ℝ, g i (y i) ∂Measure.pi μ) =
        ENNReal.ofReal (Real.exp (a * (a - 1) * δ i ^ 2 / 2)) := by
    rw [(measurePreserving_eval μ i).lintegral_comp (hmeas i)]
    change (∫⁻ t, ENNReal.ofReal (Real.exp (-a * awgnLetterLLR 1 1 (δ i) t)) ∂gaussianReal (δ i) 1) = _
    rw [← ofReal_integral_eq_lintegral_ofReal (letter_neg_llr_exp (δ i) a).1
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le), (letter_neg_llr_exp (δ i) a).2]
  simp_rw [hletter]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum]
  congr 2
  rw [mul_sum, Finset.sum_div]

/-- Hölder's inequality for a Gaussian mean shift on a measurable event. -/
theorem gaussian_shift_event_holder {n : ℕ} (δ : Fin n → ℝ) {B : Set (Fin n → ℝ)}
    (hB : MeasurableSet B) {a : ℝ} (ha : 1 < a) :
    awgnRefLaw n 1 B ≤
      ENNReal.ofReal (Real.exp ((a - 1) * (∑ i, δ i ^ 2) / 2)) *
        (awgnBlockLaw n 1 δ B) ^ (1 / Real.conjExponent a) := by
  let P := awgnBlockLaw n 1 δ
  let f (y : Fin n → ℝ) := ENNReal.ofReal (Real.exp (-awgnBlockLLR 1 1 δ y))
  let g : (Fin n → ℝ) → ℝ≥0∞ := B.indicator (fun _ => 1)
  have hf : Measurable f := (measurable_awgnBlockLLR 1 1 δ).neg.exp.ennreal_ofReal
  have hconj := Real.HolderConjugate.conjExponent ha
  have hbprod : awgnRefLaw n 1 B = ∫⁻ y, (f * g) y ∂P := by
    rw [awgnRefLaw_eq_withDensity one_pos one_pos δ, withDensity_apply _ hB,
      ← lintegral_indicator hB]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ B <;> simp [f, g, hy]
  have hgmeas : Measurable g := measurable_const.indicator hB
  have hfg := ENNReal.lintegral_mul_le_Lp_mul_Lq P hconj hf.aemeasurable hgmeas.aemeasurable
  have hg : (∫⁻ y, g y ^ Real.conjExponent a ∂P) = P B := by
    have hpoint (y : Fin n → ℝ) : g y ^ Real.conjExponent a = g y := by
      by_cases hy : y ∈ B <;> simp [g, hy, ENNReal.zero_rpow_of_pos hconj.symm.pos]
    simp_rw [hpoint, g, lintegral_indicator_const hB, one_mul]
  have hfm : (∫⁻ y, f y ^ a ∂P) =
      ENNReal.ofReal (Real.exp (a * (a - 1) * (∑ i, δ i ^ 2) / 2)) := by
    have hpoint (y : Fin n → ℝ) : f y ^ a =
        ENNReal.ofReal (Real.exp (-a * awgnBlockLLR 1 1 δ y)) := by
      dsimp only [f]
      rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
        ← Real.exp_mul]
      congr 2
      ring
    simp_rw [hpoint]
    exact gaussian_neg_llr_lintegral δ a
  have hpow : ENNReal.ofReal (Real.exp (a * (a - 1) * (∑ i, δ i ^ 2) / 2)) ^ (1 / a) =
      ENNReal.ofReal (Real.exp ((a - 1) * (∑ i, δ i ^ 2) / 2)) := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 2
    field_simp [(by linarith : 0 < a).ne']
  rw [hg, hfm, hpow] at hfg
  exact hbprod.trans_le hfg

/-- Optimization of the exponent in the logarithmic Hölder bound. -/
theorem sqrt_le_add_sqrt_of_holder_log {A B V : ℝ} (hA : 0 ≤ A) (hV : 0 ≤ V)
    (h : ∀ t : ℝ, 0 < t → B ≤ (1 + 1 / t) * A + (1 + t) * V) :
    Real.sqrt B ≤ Real.sqrt A + Real.sqrt V := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let u := Real.sqrt A + ε / 2
  let v := Real.sqrt V + ε / 2
  have hu : 0 < u := by dsimp [u]; linarith [Real.sqrt_nonneg A]
  have hv : 0 < v := by dsimp [v]; linarith [Real.sqrt_nonneg V]
  have hAu : A ≤ u ^ 2 := by
    rw [← Real.sq_sqrt hA]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by dsimp [u]; linarith) 2
  have hVv : V ≤ v ^ 2 := by
    rw [← Real.sq_sqrt hV]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by dsimp [v]; linarith) 2
  have ht : 0 < u / v := div_pos hu hv
  have hB : B ≤ (u + v) ^ 2 := calc
    B ≤ (1 + 1 / (u / v)) * A + (1 + u / v) * V := h (u / v) ht
    _ ≤ (1 + 1 / (u / v)) * u ^ 2 + (1 + u / v) * v ^ 2 := add_le_add
      (mul_le_mul_of_nonneg_left hAu (by positivity))
      (mul_le_mul_of_nonneg_left hVv (by positivity))
    _ = _ := by field_simp [hu.ne', hv.ne']; ring
  calc
    Real.sqrt B ≤ Real.sqrt ((u + v) ^ 2) := Real.sqrt_le_sqrt hB
    _ = u + v := Real.sqrt_sq (by linarith)
    _ = _ := by dsimp [u, v]; ring

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
