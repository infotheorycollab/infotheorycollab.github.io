import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.FiniteCosineErrorConvergence
import Mathlib.Order.Filter.Finite

/-! A common Taylor order controls any fixed finite set of rational samples. -/
open Filter Polynomial Set
open scoped Topology
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem finite_cosine_errors_uniform (p : ℚ[X]) (l u : ℚ) (N : ℕ)
    (r : ℕ → ℚ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ i ∈ Finset.range N,
      (finiteCosineSampleError p l u (r i) N n : ℝ) < ε := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.range N,
      (finiteCosineSampleError p l u (r i) N n : ℝ) < ε := by
    apply (eventually_all_finset (Finset.range N)).2
    intro i hi
    exact (finiteCosineSampleError_tendsto_zero p l u (r i) N).eventually (Iio_mem_nhds hε)
  exact h.exists

run_cmd do
  for declaration in #[``finite_cosine_errors_uniform] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
