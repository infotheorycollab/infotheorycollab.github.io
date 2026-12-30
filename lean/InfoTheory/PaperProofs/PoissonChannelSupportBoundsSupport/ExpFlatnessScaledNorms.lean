import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessNorms

/-!
# Norm comparison for the scaled Poisson transform
-/

open MeasureTheory Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private lemma evenFourierMeasure_abs_le_mass (μ : Measure ℝ) [IsFiniteMeasure μ] (ω : ℝ) :
    |evenFourierMeasure μ ω| ≤ (μ univ).toReal := by
  unfold evenFourierMeasure
  calc
    _ ≤ ∫ u, |Real.cos (ω * rootCoord u)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _u, (1 : ℝ) ∂μ :=
      integral_mono (integrable_cos_rootCoord_measure μ ω).abs (integrable_const 1) fun _ =>
        Real.abs_cos_le_one _
    _ = _ := by rw [integral_const, Measure.real_def, smul_eq_mul, mul_one]

/-- A scale change multiplies the squared norm by a controlled factor on the
retained frequency band, with an additional bounded Gaussian tail. -/
theorem weighted_poisson_scaled_norm_le {α Ωsq L : ℝ} (hα : 0 < α)
    (hΩsq : 0 ≤ Ωsq) (hL : 0 ≤ L)
    (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hμ₁ : μ₁ (Iio 0) = 0) (hμ₂ : μ₂ (Iio 0) = 0)
    (hband : Real.exp (max 0 (1 - α⁻¹) * Ωsq) ≤ L)
    (htail : ((μ₁ univ).toReal + (μ₂ univ).toReal) ^ 2 *
      Real.exp (-Ωsq / (2 * α)) ≤ 1) :
    (∑' y, (weightedPoissonMeasureOp α μ₁ y - weightedPoissonMeasureOp α μ₂ y) ^ 2) ≤
      (L / Real.sqrt α) *
        (∑' y, (weightedPoissonMeasureOp 1 μ₁ y - weightedPoissonMeasureOp 1 μ₂ y) ^ 2) +
      Real.sqrt 2 := by
  let F (ω : ℝ) := evenFourierMeasure μ₁ ω - evenFourierMeasure μ₂ ω
  let f (a ω : ℝ) := F ω ^ 2 * Real.exp (-(ω ^ 2) / a)
  let tail (ω : ℝ) := Real.exp (-(ω ^ 2) / (2 * α))
  let M := (μ₁ univ).toReal + (μ₂ univ).toReal
  have hαF := weightedPoissonMeasureDiff_l2_eq_plancherel hα μ₁ μ₂ hμ₁ hμ₂
  have h1F := weightedPoissonMeasureDiff_l2_eq_plancherel one_pos μ₁ μ₂ hμ₁ hμ₂
  have hpt (ω : ℝ) : f α ω ≤ L * f 1 ω + tail ω := by
    by_cases hω : ω ^ 2 ≤ Ωsq
    · have he : (1 - α⁻¹) * ω ^ 2 ≤ max 0 (1 - α⁻¹) * Ωsq :=
        mul_le_mul (le_max_right _ _) hω (sq_nonneg _) (le_max_left _ _)
      have hmul : f α ω = Real.exp ((1 - α⁻¹) * ω ^ 2) * f 1 ω := by
        dsimp [f]
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
      rw [hmul]
      have han : 0 ≤ f 1 ω := by dsimp [f]; positivity
      exact (mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr he).trans hband) han).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
    · have hF : |F ω| ≤ M :=
        (abs_sub _ _).trans (add_le_add (evenFourierMeasure_abs_le_mass μ₁ ω)
          (evenFourierMeasure_abs_le_mass μ₂ ω))
      have hF_sq : F ω ^ 2 ≤ M ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hF 2
      have hdecay : Real.exp (-(ω ^ 2) / (2 * α)) ≤ Real.exp (-Ωsq / (2 * α)) := by
        apply Real.exp_le_exp.mpr
        rw [neg_div, neg_div]
        exact neg_le_neg (div_le_div_of_nonneg_right (le_of_not_ge hω) (by positivity))
      have hsplit : f α ω = (F ω ^ 2 * tail ω) * tail ω := by
        unfold f tail
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      rw [hsplit]
      have htail₀ : 0 ≤ tail ω := (Real.exp_pos _).le
      have hweighted : F ω ^ 2 * tail ω ≤ 1 :=
        (mul_le_mul hF_sq hdecay htail₀ (sq_nonneg _)).trans htail
      exact ((mul_le_mul_of_nonneg_right hweighted htail₀).trans_eq (one_mul _)).trans
        (le_add_of_nonneg_left (mul_nonneg hL (by dsimp [f]; positivity)))
  have htail_eq : tail = fun ω => Real.exp (-(1 / (2 * α)) * ω ^ 2) := by
    ext ω
    unfold tail
    congr 1
    ring
  have htail_int : Integrable tail := by
    rw [htail_eq]
    exact integrable_exp_neg_mul_sq (by positivity)
  have htail_eval : ∫ ω, tail ω = Real.sqrt 2 * Real.sqrt (Real.pi * α) := by
    rw [htail_eq, integral_gaussian]
    rw [show Real.pi / (1 / (2 * α)) = 2 * (Real.pi * α) by
      rw [div_div_eq_mul_div, div_one]
      ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hαint : Integrable (f α) := hαF.2.1
  have h1int : Integrable (f 1) := h1F.2.1
  have hint := integral_mono hαint ((h1int.const_mul L).add htail_int) hpt
  simp only [Pi.add_apply] at hint
  rw [integral_add (h1int.const_mul L) htail_int, integral_const_mul, htail_eval] at hint
  rw [hαF.2.2, h1F.2.2]
  change (Real.sqrt (Real.pi * α))⁻¹ * (∫ ω, f α ω) ≤
    L / Real.sqrt α * ((Real.sqrt (Real.pi * 1))⁻¹ * (∫ ω, f 1 ω)) + Real.sqrt 2
  refine (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq ?_
  rw [mul_one, Real.sqrt_mul Real.pi_pos.le]
  have hπ := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hα' := (Real.sqrt_pos.mpr hα).ne'
  field_simp [hπ, hα']

run_cmd do
  let result := ``weighted_poisson_scaled_norm_le
  let extra := (← Lean.collectAxioms result).filter
    (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
