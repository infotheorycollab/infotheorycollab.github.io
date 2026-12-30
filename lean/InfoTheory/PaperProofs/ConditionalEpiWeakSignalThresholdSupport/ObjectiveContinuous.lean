import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.TraceTest
import Mathlib.Analysis.InnerProductSpace.LinearMap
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
open InnerProductSpace
open scoped ContDiff

theorem trace_flip (C A : E →L[ℝ] E) : traceOp C A = traceOp A C := by
  change LinearMap.trace ℝ E (C.toLinearMap * A.toLinearMap) =
    LinearMap.trace ℝ E (A.toLinearMap * C.toLinearMap)
  exact LinearMap.trace_mul_comm ℝ _ _

theorem rank_trace_eq (C : E →L[ℝ] E) (x : E) :
    traceOp C (rankOne ℝ x x) = ⟪x,C x⟫ := by
  have he : C.toLinearMap.comp (rankOne ℝ x x).toLinearMap =
      (innerSL ℝ x).toLinearMap.smulRight (C x) := by
    ext y
    simp [rankOne_apply]
  change LinearMap.trace ℝ E (C.toLinearMap.comp (rankOne ℝ x x).toLinearMap) = _
  rw [he,LinearMap.trace_smulRight]
  rfl

theorem objective_continuous (Q : Measure E) [IsProbabilityMeasure Q] {F : E → E}
    (hf : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) :
    Continuous (fun C : E →L[ℝ] E => CR.objective Q C F) := by
  have hd := hf.continuous_fderiv (by simp)
  have hi : Integrable (fderiv ℝ F) Q := hd.integrable_of_hasCompactSupport (hs.fderiv ℝ)
  let G (x : E) := rankOne ℝ (F x) (F x)
  have hg : Continuous G := ((rankOne ℝ).continuous.comp hf.continuous).clm_apply hf.continuous
  have hj : Integrable G Q := hg.integrable_of_hasCompactSupport
    (hs.comp_left (g := fun x => rankOne ℝ x x) (by simp))
  let A := ∫ x, (2:ℝ) • fderiv ℝ F x - G x ∂Q
  have ha : ∀ C : E →L[ℝ] E, CR.objective Q C F = traceOp A C := by
    intro C
    unfold A
    rw [trace_flip]
    let L := (traceOp C).toContinuousLinearMap
    change CR.objective Q C F = L (∫ x, (2:ℝ) • fderiv ℝ F x - G x ∂Q)
    have hInt : Integrable (fun x => (2:ℝ) • fderiv ℝ F x - G x) Q :=
      (hi.smul (2:ℝ)).sub hj
    calc
      CR.objective Q C F = ∫ x, L ((2:ℝ) • fderiv ℝ F x - G x) ∂Q := by
        unfold CR.objective
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        change 2 * traceOp C (fderiv ℝ F x) - ⟪F x,C (F x)⟫ =
          traceOp C ((2:ℝ) • fderiv ℝ F x - G x)
        simp [G,rank_trace_eq,smul_eq_mul]
      _ = L (∫ x, (2:ℝ) • fderiv ℝ F x - G x ∂Q) := L.integral_comp_comm hInt
  simp_rw [ha]
  exact (traceOp A).toContinuousLinearMap.continuous

end Weak

open Lean in
run_cmd do
  for n in #[``Weak.trace_flip, ``Weak.rank_trace_eq, ``Weak.objective_continuous] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
