import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Perturb
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open scoped RealInnerProductSpace
namespace Weak
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable (P : Measure E) [IsProbabilityMeasure P] {R : ℝ}
variable {P} {C : E →L[ℝ] E} {φ : E → E} {B D H ε : ℝ}

def traceOp (C : E →L[ℝ] E) : (E →L[ℝ] E) →ₗ[ℝ] ℝ where
  toFun A := LinearMap.trace ℝ E (C.toLinearMap.comp A.toLinearMap)
  map_add' A B := by
    change LinearMap.trace ℝ E (C.toLinearMap.comp (A.toLinearMap + B.toLinearMap)) = _
    rw [LinearMap.comp_add,map_add]
  map_smul' c A := by
    change LinearMap.trace ℝ E (C.toLinearMap.comp (c • A.toLinearMap)) = _
    rw [LinearMap.comp_smul,map_smul]
    rfl

theorem trace_integrable (Q : Measure E) [IsProbabilityMeasure Q] (C : E →L[ℝ] E)
    (hg : Differentiable ℝ (fderiv ℝ φ)) (hd : ∀ z, ‖fderiv ℝ φ z‖ ≤ D) :
    Integrable (CR.traceTerm C φ) Q := by
  have hi : Integrable (fderiv ℝ φ) Q :=
    (integrable_const D).mono' hg.continuous.aestronglyMeasurable (Eventually.of_forall hd)
  exact (traceOp C).toContinuousLinearMap.integrable_comp hi

theorem objective_eq (Q : Measure E) [IsProbabilityMeasure Q] (C : E →L[ℝ] E)
    (hf : Differentiable ℝ φ) (hg : Differentiable ℝ (fderiv ℝ φ))
    (hb : ∀ z, ‖φ z‖ ≤ B) (hd : ∀ z, ‖fderiv ℝ φ z‖ ≤ D) :
    CR.objective Q C φ = 2 * (∫ z, CR.traceTerm C φ z ∂Q) - ∫ z, energy C φ z ∂Q := by
  change (∫ z, 2 * CR.traceTerm C φ z - energy C φ z ∂Q) = _
  rw [integral_sub ((trace_integrable Q C hg hd).const_mul 2)
    (energy_int Q C hf.continuous.measurable hb),integral_const_mul]

end Weak

open Lean in
run_cmd do
  for n in #[``Weak.trace_integrable, ``Weak.objective_eq] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
