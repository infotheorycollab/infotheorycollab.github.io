import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.MapMoments
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Rescale
import Mathlib.Analysis.Normed.Module.FiniteDimension
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.FisherPositive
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

variable [MeasurableSpace E] [BorelSpace E] {P Q : Measure E}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
open Weak Ent


open ContinuousLinearMap

def detScale (T : E →L[ℝ] E) := |T.toLinearMap.det| ^ (2 / (finrank ℝ E : ℝ))

theorem detScale_continuous : Continuous (detScale : (E →L[ℝ] E) → ℝ) := by
  unfold detScale
  exact continuous_det.abs.rpow_const fun _ => Or.inr (by positivity)

theorem det_adjoint_real (T : E →L[ℝ] E) :
    T.adjoint.toLinearMap.det = T.toLinearMap.det := by
  let b := stdOrthonormalBasis ℝ E
  rw [← LinearMap.det_toMatrix b.toBasis,← LinearMap.det_toMatrix b.toBasis T.toLinearMap,
    ← adjoint_toLinearMap,LinearMap.toMatrix_adjoint,Matrix.det_conjTranspose]
  simp

theorem covariance_det (T C : E →L[ℝ] E) (hc : C.IsPositive) :
    rootDet (pushedCov T C).toLinearMap = detScale T * rootDet C.toLinearMap := by
  have he : (pushedCov T C).toLinearMap.det = |T.toLinearMap.det|^2 * C.toLinearMap.det := by
    simp only [pushedCov,toLinearMap_comp,LinearMap.det_comp,det_adjoint_real,sq_abs]
    ring
  have hC := det_nonneg ((isPositive_toLinearMap_iff C).mp hc)
  rw [rootDet,he,Real.mul_rpow (sq_nonneg _) hC,← Real.rpow_natCast,← Real.rpow_mul (abs_nonneg _)]
  congr 1
  unfold detScale
  congr 1
  ring

theorem covariance_positive (T C : E →L[ℝ] E) (hc : C.IsPositive) :
    (pushedCov T C).IsPositive := by
  simpa only [pushedCov,comp_assoc] using hc.conj_adjoint T

theorem covariance_continuous (C : E →L[ℝ] E) :
    Continuous (fun T : E →L[ℝ] E => pushedCov T C) := by
  have h : Continuous fun T : E →L[ℝ] E => T.adjoint := adjoint.continuous
  unfold pushedCov
  change Continuous (fun T : E →L[ℝ] E => T * (C * T.adjoint))
  exact continuous_id.mul (continuous_const.mul h)

theorem transported_fisher_pos (hq : Integrable (fun x : E => ‖x‖^2) Q)
    {S : E ≃ₗ[ℝ] E} (hs : S.toLinearMap.IsPositive) {T : E →L[ℝ] E} (ht : T ≠ 0) :
    0 < CR.fisher Q (pushedCov T S.toLinearMap.toContinuousLinearMap) := by
  have ht' : T.adjoint ≠ 0 := fun h => ht (by
    simpa using congrArg (fun U : E →L[ℝ] E => U.adjoint) h)
  obtain ⟨v,hv⟩ : ∃ v, T.adjoint v ≠ 0 := by
    by_contra! h
    exact ht' (ContinuousLinearMap.ext (by simpa using h))
  obtain ⟨A,ha,hA⟩ := factor hs
  apply fisher_pos_of_direction hq (v := v)
  change 0 < ⟪v,T (S (T.adjoint v))⟫
  rw [← adjoint_inner_left T]
  have hS (x : E) : S x = A (A x) := by
    have h := congrArg (fun L : E →ₗ[ℝ] E => L x) hA
    simpa using h.symm
  rw [hS]
  have h2 := ha.isSymmetric (T.adjoint v) (A (T.adjoint v))
  simp only [LinearEquiv.coe_coe] at h2
  rw [← h2]
  exact real_inner_self_pos.mpr (fun h => hv (A.injective (by simpa using h)))

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.detScale_continuous, ``Reverse.det_adjoint_real, ``Reverse.covariance_det, ``Reverse.covariance_positive, ``Reverse.covariance_continuous, ``Reverse.transported_fisher_pos] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
