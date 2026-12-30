import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-! Draft: explicit tail cutoff for a finite rational Bessel combination. -/
open Real
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem finiteBesselResidual_abs_le {ι : Type*} (s : Finset ι) (b t : ι → ℝ) (y : ℝ) :
    |entropyTarget y-∑ i ∈ s, b i*besselKernel (t i) y| ≤ 1+∑ i ∈ s, |b i| := by
  have hsum : |∑ i ∈ s, b i*besselKernel (t i) y| ≤ ∑ i ∈ s, |b i| := by
    calc
      _ ≤ ∑ i ∈ s, |b i*besselKernel (t i) y| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ i ∈ s, |b i| := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (besselKernel_abs_le_one _ _)
  have h := abs_add_le (entropyTarget y) (-(∑ i ∈ s, b i*besselKernel (t i) y))
  simp only [← sub_eq_add_neg, abs_neg] at h
  linarith [entropyTarget_abs_le_one y]

/-- A positive affine slope bounds the residual automatically beyond an
explicit cutoff. -/
theorem finiteBesselResidual_tail {ι : Type*} (s : Finset ι) (b t : ι → ℝ)
    {u v y : ℝ} (hu : 0 ≤ u) (hv : 0 < v)
    (hy : (1+∑ i ∈ s, |b i|)/v ≤ y) :
    |entropyTarget y-∑ i ∈ s, b i*besselKernel (t i) y| ≤ u+v*y := by
  have h := finiteBesselResidual_abs_le s b t y
  have hcut := (div_le_iff₀ hv).mp hy
  linarith

run_cmd do
  for declaration in #[``finiteBesselResidual_abs_le, ``finiteBesselResidual_tail] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
