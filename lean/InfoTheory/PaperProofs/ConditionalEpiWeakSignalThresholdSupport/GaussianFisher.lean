import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.AffinePullScore
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.MomentMatrix
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.GaussianPower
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


open Potential ProbabilityTheory
open ContinuousLinearMap

theorem standard_gaussian_score {c : ℝ} (h : Law (gaussV (roundOp 1) c) Q) :
    CR.Score Q id := by
  have hg : gradV (gaussV (roundOp 1) c) = (id : E → E) := by
    funext x
    apply ext_inner_left ℝ
    intro v
    rw [project,Potential.slope,(gauss_deriv c (round_symm 1) x).fderiv,round_form,
      one_mul,id,real_inner_comm]
  exact hg ▸ h.score (gauss_upper c (round_symm 1) (fun x => by rw [round_quad];positivity))

theorem inverse_square {A S : E ≃ₗ[ℝ] E}
    (h : A.toLinearMap * A.toLinearMap = S.toLinearMap) :
    A.symm.toLinearMap * A.symm.toLinearMap = S.symm.toLinearMap := by
  have hi : (A.symm.toLinearMap * A.symm.toLinearMap) * S.toLinearMap = 1 := by
    rw [← h,mul_assoc,← mul_assoc A.symm.toLinearMap A.toLinearMap,left_inv,one_mul,left_inv]
  have he := congrArg (fun T : E →ₗ[ℝ] E => T*S.symm.toLinearMap) hi
  simpa only [mul_assoc,right_inv,mul_one,one_mul] using he

theorem gaussian_fisher [IsGaussian Q] (hQ : finiteLaw Q)
    {S : E ≃ₗ[ℝ] E} (hs : S.toLinearMap.IsPositive)
    (hM : Moments (center Q) S.toLinearMap.toContinuousLinearMap) :
    fisherMatrix Q S.symm.toLinearMap := by
  obtain ⟨A,ha,hA⟩ := factor hs
  let B := A.symm.toLinearMap.toContinuousLinearMap
  let J := S.symm.toLinearMap.toContinuousLinearMap
  have hB : B.adjoint = B := ha.toLinearMap_symm.isSymmetric.clm_adjoint_eq
  have hBB : B.comp B = J := by
    apply ContinuousLinearMap.coe_injective
    exact inverse_square hA
  let a := ∫ x, x ∂Q
  let b (x : E) := J (x-a)
  obtain ⟨c,hwhite⟩ := whitened_gaussian_law hQ ha hA hM
  have he : (center Q).map A.symm = Q.map (fun x => B (x-a)) := by
    rw [center,Measure.map_map (show Measurable (A.symm : E → E) from B.continuous.measurable)
      (show Measurable (fun w : E => w - ∫ v, v ∂Q) from measurable_id.sub measurable_const)]
    rfl
  have hscore : CR.Score Q b := by
    have hwhite_score := standard_gaussian_score hwhite
    rw [he] at hwhite_score
    have h := pull_score_affine A.symm.toContinuousLinearEquiv a hwhite_score
    have hb : (fun x => B.adjoint (id (B (x-a)))) = b := by
      funext x
      rw [id,hB]
      exact congrArg (fun L : E →L[ℝ] E => L (x-a)) hBB
    exact hb ▸ h
  have hm := mapped_covariance (center Q) hM J
  have hJ : J.adjoint = J := hs.toLinearMap_symm.isSymmetric.clm_adjoint_eq
  have hx : pushedCov J S.toLinearMap.toContinuousLinearMap = J := by
    rw [pushedCov,hJ]
    apply ContinuousLinearMap.coe_injective
    change S.symm.toLinearMap*(S.toLinearMap*S.symm.toLinearMap) = S.symm.toLinearMap
    rw [right_inv,mul_one]
  rw [hx] at hm
  refine ⟨b,hscore,?_⟩
  have hf : (center Q).map J = Q.map b := by
    rw [center,Measure.map_map (show Measurable (J : E → E) from J.continuous.measurable)
      (show Measurable (fun w : E => w - ∫ v, v ∂Q) from measurable_id.sub measurable_const)]
    rfl
  exact hf ▸ hm

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.standard_gaussian_score, ``Reverse.inverse_square, ``Reverse.gaussian_fisher] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
