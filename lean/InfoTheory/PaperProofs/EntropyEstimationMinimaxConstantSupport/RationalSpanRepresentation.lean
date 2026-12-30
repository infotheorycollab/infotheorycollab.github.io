import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Draft: finite rational coefficients for an upper-span element. -/
open Set
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- An element of the rational Bessel span has finitely supported rational
coefficients indexed by the actual subunit rational frequencies. -/
theorem rational_bessel_span_finsupp (h : rationalSubunitBesselSpan) :
    ∃ c : {q : ℚ // (q : ℝ) ∈ Set.Ioo 0 1} →₀ ℚ,
      (c.sum fun q b => b • besselKernel_c0 q.property.1) = h.val := by
  apply Finsupp.mem_span_range_iff_exists_finsupp.mp
  exact h.property

run_cmd do
  for declaration in #[``rational_bessel_span_finsupp] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
