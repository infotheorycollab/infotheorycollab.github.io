import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.TruncationUniqueness
import Mathlib.Analysis.Complex.Basic

open MeasureTheory
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- Distinct physical squared-gain laws under the truncation order have a
strict truncation gap at a positive threshold. Complex fading coefficients
may have arbitrary phase distributions and need no moment assumption. -/
theorem squared_gain_positive_truncation_gap (μ₁ μ₂ : Measure ℂ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (horder : ∀ t > 0,
      (∫ s, min s t ∂(μ₂.map (fun h : ℂ => ‖h‖^2))) ≤
       ∫ s, min s t ∂(μ₁.map (fun h : ℂ => ‖h‖^2)))
    (hne : μ₁.map (fun h : ℂ => ‖h‖^2) ≠ μ₂.map (fun h : ℂ => ‖h‖^2)) :
    ∃ t > 0, (∫ s, min s t ∂(μ₂.map (fun h : ℂ => ‖h‖^2))) <
      ∫ s, min s t ∂(μ₁.map (fun h : ℂ => ‖h‖^2)) := by
  have hm : Measurable (fun h : ℂ => ‖h‖^2) := by fun_prop
  let : IsProbabilityMeasure (μ₁.map (fun h : ℂ => ‖h‖^2)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (μ₂.map (fun h : ℂ => ‖h‖^2)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hnonneg (μ : Measure ℂ) : ∀ᵐ s ∂μ.map (fun h : ℂ => ‖h‖^2), 0 ≤ s :=
    (ae_map_iff hm.aemeasurable measurableSet_Ici).mpr (.of_forall fun h => sq_nonneg ‖h‖)
  exact positive_truncation_gap_of_distinct _ _ (hnonneg μ₁) (hnonneg μ₂) horder hne

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``squared_gain_positive_truncation_gap).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "squared_gain_positive_truncation_gap depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.FadingBcStochasticOrders
