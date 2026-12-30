import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiveTranslateMoments
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped Classical ENNReal NNReal
set_option maxHeartbeats 1600000

theorem linearMap_mapped_sq_moments {d r : ℕ} (μ : Measure (Fin d → ℝ))
    (L : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    (hm : ∀ i, Integrable (fun x => (x i)^2) μ) :
    ∀ i, Integrable (fun x => (x i)^2) (μ.map L) := by
  intro i
  apply (integrable_map_measure (show AEStronglyMeasurable (fun x : Fin r → ℝ => (x i)^2) _ from
    (show Measurable (fun x : Fin r → ℝ => (x i)^2) by fun_prop).aestronglyMeasurable)
    L.toContinuousLinearMap.measurable.aemeasurable).2
  exact linearMap_coordinate_sq_integrable μ L hm i

open Lean in
run_cmd do
  for decl in #[``linearMap_mapped_sq_moments] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
