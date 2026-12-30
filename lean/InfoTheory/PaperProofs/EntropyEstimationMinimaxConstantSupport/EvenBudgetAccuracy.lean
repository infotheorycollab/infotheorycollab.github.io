import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.EvenBudgetQuadrature

/-! Accuracy of even-function budget bounds with uniformly accurate samples. -/
open MeasureTheory Set
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem even_grid_budget_accuracy (f : ℝ → ℝ) (hi : Integrable f)
    (he : ∀ x, f (-x) = f x) (hnonneg : ∀ x, 0 ≤ f x)
    {R Q T δ : ℝ} (hR : 0 ≤ R) {N : ℕ} (hN : 0 < N) (upper : ℕ → ℝ)
    (hpoint : ∀ i ∈ Finset.range N, upper i ≤ f ((i : ℝ)*(R/N))+δ)
    (hquad : |(∫ x in (0 : ℝ)..R, f x) -
      (R/N)*∑ i ∈ Finset.range N, f ((i : ℝ)*(R/N))| ≤ Q) :
    2*((R/N)*∑ i ∈ Finset.range N, upper i + Q + T) ≤
      (∫ x, f x)+2*(2*Q+T+R*δ) := by
  have hs : ∑ i ∈ Finset.range N, upper i ≤
      (∑ i ∈ Finset.range N, f ((i : ℝ)*(R/N)))+(N : ℝ)*δ := by
    calc
      _ ≤ ∑ i ∈ Finset.range N, (f ((i : ℝ)*(R/N))+δ) := Finset.sum_le_sum hpoint
      _ = _ := by simp [Finset.sum_add_distrib]
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hd : 0 ≤ R/(N : ℝ) := div_nonneg hR hN'.le
  have hs' := mul_le_mul_of_nonneg_left hs hd
  have heq : R/(N : ℝ)*((N : ℝ)*δ) = R*δ := by field_simp
  have ht : 0 ≤ ∫ x in Ioi R, f x := integral_nonneg hnonneg
  rw [even_integral_split f hi he R]
  have h := (abs_le.mp hquad).1
  nlinarith

run_cmd do
  for declaration in #[``even_grid_budget_accuracy] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
