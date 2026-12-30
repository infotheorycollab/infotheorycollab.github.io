import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalSpanRepresentation

/-! Draft: pointwise finite evaluation of an upper-span element. -/
open Set
open scoped NNReal
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem rational_bessel_span_finite_evaluation (h : rationalSubunitBesselSpan) :
    ∃ c : {q : ℚ // (q : ℝ) ∈ Set.Ioo 0 1} →₀ ℚ,
      ∀ y : ℝ≥0, h.val y = ∑ q ∈ c.support,
        ((c q : ℚ) : ℝ)*besselKernel (q : ℝ) y := by
  obtain ⟨c,hc⟩ := rational_bessel_span_finsupp h
  refine ⟨c,?_⟩
  intro y
  have he := congrArg (fun f : ZeroAtInftyContinuousMap ℝ≥0 ℝ => f y) hc
  have ht (q : {q : ℚ // (q : ℝ) ∈ Set.Ioo 0 1}) :
      besselKernel_c0 q.property.1 y = besselKernel (q : ℝ) y := rfl
  simpa [Finsupp.sum, Rat.smul_def, ht] using he.symm

run_cmd do
  for declaration in #[``rational_bessel_span_finite_evaluation] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
