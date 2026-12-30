import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.WeakLoss
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Moments
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory Real Filter
open scoped ENNReal Topology

namespace Reverse
open scoped RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

open scoped ContDiff
open CR
variable [MeasurableSpace E] [BorelSpace E] {Q : Measure E} [IsProbabilityMeasure Q]
  {b F : E → E}

open Weak

theorem score_identity (h : Score Q b) {C : E →L[ℝ] E} (hp : C.IsPositive) :
    fisher Q C = ENNReal.ofReal (∫ x, energy C b x ∂Q) := by
  refine le_antisymm (iSup_le fun F => iSup_le fun hf => iSup_le fun hc =>
    ENNReal.ofReal_le_ofReal (sub_nonneg.mp (test_loss h hp hf hc).1)) ?_
  let a := ∫ x, energy C b x ∂Q
  have ht : Tendsto (fun ε : ℝ => ENNReal.ofReal (a - ε^2 * ‖C‖)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal a)) := by
    simpa using (show Continuous (fun ε : ℝ => ENNReal.ofReal (a - ε^2 * ‖C‖)) by
      exact ENNReal.continuous_ofReal.comp (show Continuous (fun ε : ℝ => a - ε^2 * ‖C‖) by fun_prop)).continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  refine le_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨F,hf,hc,hu⟩ := dense_tests h (show 0 < ε from he)
  refine le_iSup_of_le F (le_iSup_of_le hf (le_iSup_of_le hc (ENNReal.ofReal_le_ofReal ?_)))
  exact sub_le_comm.mp ((test_loss h hp hf hc).2.trans
    (mul_le_mul_of_nonneg_right hu (norm_nonneg _)))

def fisherMatrix (Q : Measure E) (J : E →ₗ[ℝ] E) :=
  ∃ b : E → E, Score Q b ∧ Moments (Q.map b) J.toContinuousLinearMap

set_option maxHeartbeats 600000 in
theorem fisherMatrix.test {J : E →ₗ[ℝ] E} (hj : fisherMatrix Q J)
    {C : E →L[ℝ] E} (hp : C.IsPositive) :
    0 ≤ LinearMap.trace ℝ E (C.toLinearMap * J) ∧
    fisher Q C = ENNReal.ofReal (LinearMap.trace ℝ E (C.toLinearMap * J)) := by
  obtain ⟨b,h,hb⟩ := hj
  let f (x : E) := ⟪C x,x⟫
  have hf : Continuous f := C.continuous.inner continuous_id
  have ht : (∫ x, f x ∂Q.map b) = LinearMap.trace ℝ E (J * C.toLinearMap) := hb C
  have he : (∫ x, energy C b x ∂Q) = LinearMap.trace ℝ E (C.toLinearMap * J) := calc
    _ = ∫ x, f (b x) ∂Q :=
      integral_congr_ae (Eventually.of_forall fun x => real_inner_comm _ _)
    _ = ∫ x, f x ∂Q.map b :=
      (integral_map h.measurable.aemeasurable hf.aestronglyMeasurable).symm
    _ = _ := ht.trans (LinearMap.trace_mul_comm ℝ _ _)
  have hh : 0 ≤ (∫ x, energy C b x ∂Q) := by
    apply integral_nonneg
    intro x
    exact hp.inner_nonneg_right (b x)
  exact ⟨hh.trans_eq he,(score_identity h hp).trans (congrArg ENNReal.ofReal he)⟩

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.score_identity, ``Reverse.fisherMatrix.test] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
