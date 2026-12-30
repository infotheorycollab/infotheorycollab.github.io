import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorConjugation

/-!
# The matched-weight norm on an arbitrary finite count window
-/

open scoped BigOperators
open MeasureTheory Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private theorem finite_shifted_sq_sum_le {S : Finset ℕ} {shift : ℕ → ℕ}
    (hshift : InjOn shift (S : Set ℕ)) {F a : ℕ → ℝ} (hF : Summable fun y => F y ^ 2)
    {D : ℝ} (hD : 0 ≤ D) (ha : ∀ y ∈ S, a y ^ 2 ≤ D) :
    (∑ y ∈ S, (a y * F (shift y)) ^ 2) ≤ D * (∑' y, F y ^ 2) := by
  calc
    _ ≤ ∑ y ∈ S, D * F (shift y) ^ 2 := Finset.sum_le_sum fun y hy => by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (ha y hy) (sq_nonneg _)
    _ = D * ∑ y ∈ S, F (shift y) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hD
      rw [← Finset.sum_image (f := fun y => F y ^ 2) hshift]
      exact hF.sum_le_tsum _ fun _ _ => sq_nonneg _

/-- The exact conjugation gives a pair of finite-band squared norm estimates,
with no restriction to a particular frequency or fractional count window. -/
theorem gamma_conjugated_window_norms {C γ U D : ℝ} (hC : 0 < C) (hγ₀ : 0 < γ)
    (hγ₁ : γ ≤ 1) {k : ℕ} (hk : 0 < k) (S : Finset ℕ)
    (hS : ∀ y ∈ S, k ≤ y) (hD : 0 ≤ D)
    (hA : ∀ y ∈ S, gammaConjugationAmplitude γ k y ^ 2 ≤ D)
    (hU₀ : 0 ≤ U) (hU : ∀ u : ℝ, 0 ≤ u → Real.sqrt (gammaInputWeight C γ k u) ≤ U)
    (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hμ₁ : μ₁ (Iio 0) = 0) (hμ₂ : μ₂ (Iio 0) = 0) :
    let χ := gammaInputWeight C γ k
    let η := gammaOutputWeight C γ k
    let ν₁ := μ₁.withDensity (fun u => ENNReal.ofReal (Real.sqrt (χ u)))
    let ν₂ := μ₂.withDensity (fun u => ENNReal.ofReal (Real.sqrt (χ u)))
    let Wm := fun y => Real.sqrt (η y * centralBinomWeight y) *
      ((∫ u, poissonPmf u y ∂μ₁) - ∫ u, poissonPmf u y ∂μ₂)
    let Wp := fun y => Real.sqrt (centralBinomWeight y / η y) *
      ((∫ u, χ u * poissonPmf u y ∂μ₁) - ∫ u, χ u * poissonPmf u y ∂μ₂)
    let F (α : ℝ) (y : ℕ) := weightedPoissonMeasureOp α ν₁ y - weightedPoissonMeasureOp α ν₂ y
    ((∑ y ∈ S, Wm y ^ 2) ≤ D * (∑' y, F (1 - γ / 2) y ^ 2)) ∧
    ((∑ y ∈ S, Wp y ^ 2) ≤ D * (∑' y, F (1 + γ / 2) y ^ 2)) := by
  intro χ η ν₁ ν₂ Wm Wp F
  have hγ₂ : γ < 2 := by linarith
  have hae : ∀ {μ : Measure ℝ}, μ (Iio 0) = 0 → ∀ᵐ u ∂μ, 0 ≤ u := by
    intro μ hμ
    rw [ae_iff]
    exact measure_mono_null (fun _ hu => by simpa using hu) hμ
  have hν₁ : ν₁ (Iio 0) = 0 := withDensity_Iio_zero hμ₁ _
  have hν₂ : ν₂ (Iio 0) = 0 := withDensity_Iio_zero hμ₂ _
  have : IsFiniteMeasure ν₁ := withDensity_isFiniteMeasure_of_le hU₀ ((hae hμ₁).mono hU)
  have : IsFiniteMeasure ν₂ := withDensity_isFiniteMeasure_of_le hU₀ ((hae hμ₂).mono hU)
  have hsum_m : Summable (fun y => F (1 - γ / 2) y ^ 2) :=
    (weightedPoissonMeasureDiff_l2_eq_plancherel (by linarith) ν₁ ν₂ hν₁ hν₂).1
  have hsum_p : Summable (fun y => F (1 + γ / 2) y ^ 2) :=
    (weightedPoissonMeasureDiff_l2_eq_plancherel (by linarith) ν₁ ν₂ hν₁ hν₂).1
  have hshift_m : InjOn (fun y : ℕ => y - k) (S : Set ℕ) := by
    intro x hx y hy he
    have hkx := hS x hx
    have hky := hS y hy
    change x - k = y - k at he
    omega
  have hshift_p : InjOn (fun y : ℕ => y + k) (S : Set ℕ) := by
    intro x _ y _ he
    change x + k = y + k at he
    exact Nat.add_right_cancel he
  constructor
  · refine (Finset.sum_congr rfl ?_).le.trans (finite_shifted_sq_sum_le hshift_m hsum_m hD hA)
    intro y hy
    have h₁ := (gamma_conjugation_integral hC hγ₀ hγ₂ hk (hS y hy) μ₁ (hae hμ₁)).1
    have h₂ := (gamma_conjugation_integral hC hγ₀ hγ₂ hk (hS y hy) μ₂ (hae hμ₂)).1
    dsimp only [Wm, F]
    rw [mul_sub, h₁, h₂, ← mul_sub]
  · refine (Finset.sum_congr rfl ?_).le.trans (finite_shifted_sq_sum_le hshift_p hsum_p hD hA)
    intro y hy
    have h₁ := (gamma_conjugation_integral hC hγ₀ hγ₂ hk (hS y hy) μ₁ (hae hμ₁)).2
    have h₂ := (gamma_conjugation_integral hC hγ₀ hγ₂ hk (hS y hy) μ₂ (hae hμ₂)).2
    dsimp only [Wp, F]
    rw [mul_sub, h₁, h₂, ← mul_sub]

run_cmd do
  let result := ``gamma_conjugated_window_norms
  let extra := (← Lean.collectAxioms result).filter
    (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
