import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorLocalScale

/-! Uniform bounds at a fixed positive fractional spatial depth. -/

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

theorem fractional_spatial_reflection_bounds {B l x u : ℝ}
    (hx : 0 < x) (hl : 0 < l) (hxl : l * B ≤ x ^ 2) (huB : u ≤ B) :
    |(rootCoord u - x) / x| ≤ 1 + 2 / Real.sqrt l ∧
      |(-rootCoord u - x) / x| ≤ 1 + 2 / Real.sqrt l := by
  have hroot : 0 ≤ rootCoord u := by unfold rootCoord; positivity
  have hsqrt := Real.sqrt_le_sqrt hxl
  rw [Real.sqrt_mul hl.le, Real.sqrt_sq hx.le] at hsqrt
  have hup : rootCoord u ≤ 2 * Real.sqrt B := by
    unfold rootCoord
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt huB) (by norm_num)
  have hlx : (rootCoord u) / x ≤ 2 / Real.sqrt l := by
    apply (div_le_div_iff₀ hx (Real.sqrt_pos.mpr hl)).mpr
    have h₁ := mul_le_mul_of_nonneg_right hup (Real.sqrt_nonneg l)
    have h₂ := mul_le_mul_of_nonneg_left hsqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith only [h₁, h₂]
  have h₁ : |rootCoord u - x| / x ≤ 1 + 2 / Real.sqrt l := by
    refine (div_le_div_of_nonneg_right (abs_sub _ _) hx.le).trans ?_
    rw [abs_of_nonneg hroot, abs_of_pos hx, add_div, div_self hx.ne']
    linarith only [hlx]
  have h₂ : |-rootCoord u - x| / x ≤ 1 + 2 / Real.sqrt l := by
    rw [show -rootCoord u - x = -(rootCoord u + x) by ring, abs_neg,
      abs_of_nonneg (add_nonneg hroot hx.le), add_div, div_self hx.ne']
    linarith only [hlx]
  simpa only [abs_div, abs_of_pos hx] using And.intro h₁ h₂

theorem fractional_spatial_weight_bounds (pos : Bool) {B p θ l D x u : ℝ}
    (hB : 0 < B) (hθ : 0 < θ) (hθp : θ ≤ p) (hl : 0 < l) (hD : 0 ≤ D)
    (hxl : l * B ≤ x ^ 2) (hxD : x ^ 2 ≤ D * B) (hu : 0 ≤ u) (k : ℕ) :
    let χ := gammaInputWeight (fractionalGammaNorm p θ B k) (fractionalGammaScale θ B k) k
    let W := (k : ℝ) * (p / θ)
    let U := 2 * W + (k : ℝ) * (|Real.log ((l / 4) / p)| + (D / 4) / θ)
    Real.sqrt (χ u) ≤ Real.exp W ∧
    (if pos then χ u / Real.sqrt (χ (x ^ 2 / 4)) else Real.sqrt (χ (x ^ 2 / 4))) ≤ Real.exp U := by
  intro χ W U
  have hp : 0 < p := hθ.trans_le hθp
  have hW : 0 ≤ W := by dsimp [W]; positivity
  let K := (k : ℝ) * (|Real.log ((l / 4) / p)| + (D / 4) / θ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hxl' : l / 4 ≤ (x ^ 2 / 4) / B := by
    apply (le_div_iff₀ hB).mpr
    nlinarith only [hxl]
  have hxD' : (x ^ 2 / 4) / B ≤ D / 4 := by
    apply (div_le_iff₀ hB).mpr
    nlinarith only [hxD]
  have hden : Real.exp (-K) ≤ Real.sqrt (χ (x ^ 2 / 4)) :=
    fractionalGammaInput_sqrt_lower_on_band (hθ.trans_le hθp) hθ hB
      (by positivity) hxl' hxD' k
  refine ⟨fractionalGammaInput_sqrt_le_exp_scale hθ hθp hB hu k, ?_⟩
  cases pos with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have h := fractionalGammaInput_sqrt_le_exp_scale hθ hθp hB (u := x ^ 2 / 4)
      (by positivity) k
    exact h.trans (Real.exp_le_exp.mpr (show W ≤ 2 * W + K by linarith only [hW, hK]))
  | true =>
    simp only [↓reduceIte]
    have h : χ u ≤ Real.exp (2 * W) := by
      dsimp only [χ, W]
      rw [← mul_assoc]
      exact fractionalGammaInput_le_exp_scale hθ hθp hB hu k
    calc
      _ ≤ Real.exp (2 * W) / Real.exp (-K) :=
        div_le_div₀ (Real.exp_nonneg _) h (Real.exp_pos _) hden
      _ = Real.exp U := by
        rw [← Real.exp_sub]
        congr 1
        change 2 * W - -K = 2 * W + K
        ring

theorem fractional_spatial_far_error {B l δ x A₁ A₂ : ℝ}
    (hlx : l * B ≤ x ^ 2) (h₁ : A₁ + 2 ≤ δ ^ 2 * (l * B) / 2)
    (h₂ : A₂ + 2 ≤ δ ^ 2 * (l * B) / 2) :
    Real.exp (A₁ - (δ * x) ^ 2 / 2) + Real.exp (A₂ - (δ * x) ^ 2 / 2) ≤ 1 := by
  have hdist := mul_le_mul_of_nonneg_left hlx (sq_nonneg δ)
  have h₁' : A₁ - (δ * x) ^ 2 / 2 ≤ -2 := by rw [mul_pow]; linarith only [h₁, hdist]
  have h₂' : A₂ - (δ * x) ^ 2 / 2 ≤ -2 := by rw [mul_pow]; linarith only [h₂, hdist]
  have hExp : Real.exp (-2) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num)
      (by linarith only [Real.add_one_le_exp (2 : ℝ)])
  exact (add_le_add ((Real.exp_le_exp.mpr h₁').trans hExp)
    ((Real.exp_le_exp.mpr h₂').trans hExp)).trans_eq (by norm_num)

run_cmd do
  for result in #[``fractional_spatial_reflection_bounds, ``fractional_spatial_weight_bounds,
      ``fractional_spatial_far_error] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
