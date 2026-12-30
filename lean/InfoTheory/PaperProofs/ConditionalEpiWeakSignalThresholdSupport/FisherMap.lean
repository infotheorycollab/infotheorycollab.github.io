import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.FisherTest
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.InverseRoot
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
variable [MeasurableSpace E] [BorelSpace E]

theorem pull_trace (A : E ≃ₗ[ℝ] E) (B : E →ₗ[ℝ] E) :
    LinearMap.trace ℝ E (A.toLinearMap * A.toLinearMap *
      (A.symm.toLinearMap * (B * A.symm.toLinearMap))) = LinearMap.trace ℝ E B := by
  rw [← mul_assoc,mul_assoc A.toLinearMap,right_inv,mul_one,LinearMap.trace_mul_comm,
    mul_assoc,left_inv,mul_one]

theorem pull_fisher (Q : Measure E) (A : E ≃ₗ[ℝ] E) (ha : A.toLinearMap.IsSymmetric) :
    fisher (Q.map A.symm) (ContinuousLinearMap.id ℝ E) ≤
      fisher Q (A.toLinearMap * A.toLinearMap).toContinuousLinearMap := by
  let T := A.symm.toContinuousLinearEquiv
  let R := T.toContinuousLinearMap
  have hm : MeasurableEmbedding (A.symm : E → E) :=
    T.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  refine iSup_le fun F => iSup_le fun hf => iSup_le fun hs => ?_
  let G := R ∘ (F ∘ R)
  have hg : ContDiff ℝ ∞ G := R.contDiff.comp (hf.comp R.contDiff)
  have hk : HasCompactSupport G := (hs.comp_homeomorph T.toHomeomorph).comp_left R.map_zero
  refine le_iSup_of_le G (le_iSup_of_le hg (le_iSup_of_le hk (ENNReal.ofReal_le_ofReal ?_)))
  rw [objective,objective,hm.integral_map]
  apply le_of_eq
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hd : fderiv ℝ G x = R.comp ((fderiv ℝ F (R x)).comp R) := by
    exact (R.hasFDerivAt.comp x (((hf.differentiable (by simp)) (R x)).hasFDerivAt.comp x
      R.hasFDerivAt)).fderiv
  have ht : traceTerm (A.toLinearMap * A.toLinearMap).toContinuousLinearMap G x =
      traceTerm (ContinuousLinearMap.id ℝ E) F (A.symm x) := by
    rw [traceTerm,hd]
    exact pull_trace A (fderiv ℝ F (R x)).toLinearMap
  simp only [ht,ContinuousLinearMap.id_apply]
  let v := F (A.symm x)
  change _ - ⟪v,v⟫ = _ - ⟪A.symm v,A (A (A.symm v))⟫
  rw [A.apply_symm_apply]
  congr 1
  exact (congrArg (fun w => ⟪w,v⟫) (A.apply_symm_apply v)).symm.trans (ha (A.symm v) v)

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.pull_trace, ``Reverse.pull_fisher] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
