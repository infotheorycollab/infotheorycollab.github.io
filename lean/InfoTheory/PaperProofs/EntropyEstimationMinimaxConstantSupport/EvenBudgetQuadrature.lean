import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.EvenIntegralSplit

/-! Turning pointwise upper bounds and positive-tail bounds into a global budget. -/
open MeasureTheory Set
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem even_integral_upper_of_grid (f : ℝ → ℝ) (hi : Integrable f)
    (he : ∀ x, f (-x) = f x) {R Q T : ℝ} (hR : 0 ≤ R)
    {N : ℕ} (hN : 0 < N) (upper : ℕ → ℝ)
    (hpoint : ∀ i ∈ Finset.range N, f ((i : ℝ)*(R/N)) ≤ upper i)
    (hquad : |(∫ x in (0 : ℝ)..R, f x) -
      (R/N)*∑ i ∈ Finset.range N, f ((i : ℝ)*(R/N))| ≤ Q)
    (htail : (∫ x in Ioi R, f x) ≤ T) :
    (∫ x, f x) ≤ 2*((R/N)*∑ i ∈ Finset.range N, upper i + Q + T) := by
  have hs : ∑ i ∈ Finset.range N, f ((i : ℝ)*(R/N)) ≤ ∑ i ∈ Finset.range N, upper i :=
    Finset.sum_le_sum hpoint
  have hN' : 0 ≤ (N : ℝ) := by positivity
  have hd : 0 ≤ R/(N : ℝ) := div_nonneg hR hN'
  have hs' := mul_le_mul_of_nonneg_left hs hd
  rw [even_integral_split f hi he R]
  have h := (abs_le.mp hquad).2
  linarith

run_cmd do
  for declaration in #[``even_integral_upper_of_grid] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
