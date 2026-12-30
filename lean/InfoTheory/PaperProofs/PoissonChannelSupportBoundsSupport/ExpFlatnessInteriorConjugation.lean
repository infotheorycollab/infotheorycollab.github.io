import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorOutputWeights
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessNorms

/-!
# The common amplitude in the shifted Poisson conjugation
-/

open Filter MeasureTheory

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- Positive common amplitude for both exact shifted kernel identities. -/
noncomputable def gammaConjugationAmplitude (γ : ℝ) (k y : ℕ) : ℝ :=
  Real.sqrt (Real.sqrt (centralBinomWeight y ^ 2 /
      (centralBinomWeight (y - k) * centralBinomWeight (y + k)))) *
    (Real.sqrt (((y + k).factorial : ℝ) * ((y - k).factorial : ℝ)) / (y.factorial : ℝ)) *
    (Real.sqrt ((1 - γ / 2) ^ (y - k) / (1 + γ / 2) ^ (y + k)) / (1 - γ / 2) ^ (y - k))

/-- The exact amplitude in the two Poisson conjugation identities has
explicit two-sided bounds for arbitrary order, count, and scale. -/
theorem gammaConjugationAmplitude_bounds {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {k y : ℕ} (hky : 2 * k ≤ y) (hy : 0 < y) :
    let e := (2 * (k : ℝ) / (2 * ((y - k : ℕ) : ℝ) + 1)) / 4 +
      (k : ℝ) ^ 2 / (2 * ((y - k : ℕ) : ℝ)) + ((k : ℝ) * γ + (y : ℝ) * γ ^ 2) / 2
    Real.exp (-e) ≤ gammaConjugationAmplitude γ k y ∧
      gammaConjugationAmplitude γ k y ≤ Real.exp e := by
  intro e
  let d := 2 * (k : ℝ) / (2 * ((y - k : ℕ) : ℝ) + 1)
  let r := (k : ℝ) ^ 2 / ((y - k : ℕ) : ℝ)
  let g := ((k : ℝ) * γ + (y : ℝ) * γ ^ 2) / 2
  let w₀ := centralBinomWeight (y - k)
  let w₁ := centralBinomWeight y
  let w₂ := centralBinomWeight (y + k)
  let w := Real.sqrt (Real.sqrt (w₁ ^ 2 / (w₀ * w₂)))
  let f := Real.sqrt (((y + k).factorial : ℝ) * ((y - k).factorial : ℝ)) / (y.factorial : ℝ)
  let s := Real.sqrt ((1 - γ / 2) ^ (y - k) / (1 + γ / 2) ^ (y + k)) / (1 - γ / 2) ^ (y - k)
  have hw₀ : 0 < w₀ := centralBinomWeight_pos _
  have hw₁ : 0 < w₁ := centralBinomWeight_pos _
  have hw₂ : 0 < w₂ := centralBinomWeight_pos _
  have h01 : w₀ ≤ w₁ := centralBinomWeight_mono (by omega)
  have h12 : w₁ ≤ w₂ := centralBinomWeight_mono (by omega)
  have hratio : w₂ / w₀ ≤ Real.exp d := (centralBinomWeight_window_ratio hky hy).2
  have hratio_inv : Real.exp (-d) ≤ w₀ / w₂ := by
    rw [Real.exp_neg, ← inv_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (div_pos hw₂ hw₀)).mpr hratio
  have hprod : 0 < w₀ * w₂ := mul_pos hw₀ hw₂
  have hlow : Real.exp (-d) ≤ w₁ ^ 2 / (w₀ * w₂) :=
    hratio_inv.trans (by
      calc
        w₀ / w₂ = w₀ ^ 2 / (w₀ * w₂) := by field_simp [hw₀.ne', hw₂.ne']
        _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ hw₀.le h01 2) hprod.le)
  have hhigh : w₁ ^ 2 / (w₀ * w₂) ≤ Real.exp d := by
    calc
      _ ≤ w₂ ^ 2 / (w₀ * w₂) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hw₁.le h12 2) hprod.le
      _ = w₂ / w₀ := by field_simp [hw₀.ne', hw₂.ne']
      _ ≤ _ := hratio
  have hW : Real.exp (-(d / 4)) ≤ w ∧ w ≤ Real.exp (d / 4) := by
    have he (x : ℝ) : Real.sqrt (Real.sqrt (Real.exp x)) = Real.exp (x / 4) := by
      rw [← Real.exp_half, ← Real.exp_half]
      congr 1
      ring
    have hl := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hlow)
    rw [he, show -d / 4 = -(d / 4) by ring] at hl
    refine ⟨hl, ?_⟩
    simpa only [he] using Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hhigh)
  have hF : Real.exp (-(r / 2)) ≤ f ∧ f ≤ Real.exp (r / 2) := by
    have hf : 0 ≤ f := by dsimp [f]; positivity
    have hf_sq : f ^ 2 = (((y + k).factorial : ℝ) * ((y - k).factorial : ℝ)) /
        (y.factorial : ℝ) ^ 2 := by
      dsimp [f]
      rw [div_pow, Real.sq_sqrt (by positivity)]
    have hf_eq : f = Real.sqrt ((((y + k).factorial : ℝ) * ((y - k).factorial : ℝ)) /
          (y.factorial : ℝ) ^ 2) := by rw [← hf_sq, Real.sqrt_sq hf]
    obtain ⟨hf₁, hf₂⟩ := factorial_conj_ratio_bounds (show k < y by omega)
    have hr : 0 ≤ r := by dsimp [r]; positivity
    rw [hf_eq]
    refine ⟨(Real.exp_le_one_iff.mpr (by linarith)).trans ?_, ?_⟩
    · simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hf₁
    · simpa only [← Real.exp_half] using Real.sqrt_le_sqrt hf₂
  have hS : Real.exp (-g) ≤ s ∧ s ≤ Real.exp g := gammaConjScale_bounds hγ₀ hγ₁ (by omega)
  have hw : 0 ≤ w := (Real.exp_pos _).le.trans hW.1
  have hf : 0 ≤ f := (Real.exp_pos _).le.trans hF.1
  have hs : 0 ≤ s := (Real.exp_pos _).le.trans hS.1
  have hr_half : r / 2 = (k : ℝ) ^ 2 / (2 * ((y - k : ℕ) : ℝ)) := by
    dsimp [r]
    rw [div_div, mul_comm ((y - k : ℕ) : ℝ) 2]
  have he : e = d / 4 + r / 2 + g := by rw [hr_half]
  change Real.exp (-e) ≤ w * f * s ∧ w * f * s ≤ Real.exp e
  rw [he]
  constructor
  · have hl := mul_le_mul (mul_le_mul hW.1 hF.1 (Real.exp_pos _).le hw)
      hS.1 (Real.exp_pos _).le (mul_nonneg hw hf)
    rw [← Real.exp_add, ← Real.exp_add] at hl
    convert hl using 2
    ring
  · have hu := mul_le_mul (mul_le_mul hW.2 hF.2 hf (Real.exp_pos _).le)
      hS.2 hs (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    simpa only [← Real.exp_add] using hu

/-- The two exact shifted Poisson identities integrate against any finite
measure supported on nonnegative intensities. -/
theorem gamma_conjugation_integral {C γ : ℝ} (hC : 0 < C)
    (hγ₀ : 0 < γ) (hγ₂ : γ < 2) {k y : ℕ} (hk : 0 < k) (hky : k ≤ y)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : ∀ᵐ u ∂μ, 0 ≤ u) :
    let χ := gammaInputWeight C γ k
    let η := gammaOutputWeight C γ k y
    let A := gammaConjugationAmplitude γ k y
    let ν := μ.withDensity (fun u => ENNReal.ofReal (Real.sqrt (χ u)))
    (Real.sqrt (η * centralBinomWeight y) * (∫ u, poissonPmf u y ∂μ) =
      A * weightedPoissonMeasureOp (1 - γ / 2) ν (y - k)) ∧
    (Real.sqrt (centralBinomWeight y / η) * (∫ u, χ u * poissonPmf u y ∂μ) =
      A * weightedPoissonMeasureOp (1 + γ / 2) ν (y + k)) := by
  intro χ η A ν
  let αm := 1 - γ / 2
  let αp := 1 + γ / 2
  have hχ_meas : Measurable χ := by
    change Measurable (fun u : ℝ => C * Real.exp (-γ * u) * u ^ (2 * k))
    fun_prop
  have hχzero : χ 0 = 0 := by
    dsimp [χ, gammaInputWeight]
    rw [zero_pow (by omega), mul_zero]
  have hpmfzero : poissonPmf 0 y = 0 := by
    unfold poissonPmf
    rw [zero_pow (by omega)]
    simp
  have hminus (u : ℝ) (hu : 0 ≤ u) :
      Real.sqrt (η * centralBinomWeight y) * poissonPmf u y =
        A * Real.sqrt (centralBinomWeight (y - k)) *
          (Real.sqrt (χ u) * poissonPmf (αm * u) (y - k)) := by
    rcases eq_or_lt_of_le hu with rfl | hpos
    · rw [hχzero, hpmfzero, Real.sqrt_zero, zero_mul, mul_zero, mul_zero]
    · have hc := (gamma_weight_poisson_conjugation hC hγ₀ hγ₂ hpos hky).1
      exact hc.trans (by dsimp only [χ, αm, A, gammaConjugationAmplitude]; ring)
  have hplus (u : ℝ) (hu : 0 ≤ u) :
      Real.sqrt (centralBinomWeight y / η) * (χ u * poissonPmf u y) =
        A * Real.sqrt (centralBinomWeight (y + k)) *
          (Real.sqrt (χ u) * poissonPmf (αp * u) (y + k)) := by
    rcases eq_or_lt_of_le hu with rfl | hpos
    · rw [hχzero, Real.sqrt_zero, zero_mul, zero_mul, mul_zero, mul_zero]
    · have hc := (gamma_weight_poisson_conjugation hC hγ₀ hγ₂ hpos hky).2
      refine Eq.trans (by ring) (hc.trans ?_)
      dsimp only [χ, αp, A, gammaConjugationAmplitude]
      ring
  have hν_eq (α : ℝ) (j : ℕ) :
      ∫ u, poissonPmf (α * u) j ∂ν = ∫ u, Real.sqrt (χ u) * poissonPmf (α * u) j ∂μ :=
    integral_withDensity_ofReal_mul hχ_meas.sqrt
      (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
      ((measurable_poissonPmf j).comp (measurable_const.mul measurable_id))
  constructor
  · unfold weightedPoissonMeasureOp
    rw [hν_eq, ← integral_const_mul, ← mul_assoc, ← integral_const_mul]
    exact integral_congr_ae (hμ.mono hminus)
  · unfold weightedPoissonMeasureOp
    rw [hν_eq, ← integral_const_mul, ← mul_assoc, ← integral_const_mul]
    exact integral_congr_ae (hμ.mono hplus)

run_cmd do
  for result in #[``gammaConjugationAmplitude_bounds, ``gamma_conjugation_integral] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
