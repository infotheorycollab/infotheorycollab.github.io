import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.PositiveRoot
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

theorem root_mul {A B : E →ₗ[ℝ] E} (ha : A.IsPositive) (hb : B.IsPositive) :
    rootDet (A * B) = rootDet A * rootDet B := by
  rw [rootDet,map_mul,Real.mul_rpow (det_nonneg ha) (det_nonneg hb)]
  rfl

theorem left_inv (A : E ≃ₗ[ℝ] E) : A.symm.toLinearMap * A.toLinearMap = 1 := by
  ext x
  exact A.symm_apply_apply x

theorem right_inv (A : E ≃ₗ[ℝ] E) : A.toLinearMap * A.symm.toLinearMap = 1 := by
  ext x
  exact A.apply_symm_apply x

theorem root_inv {A : E ≃ₗ[ℝ] E} (ha : A.toLinearMap.IsPositive) :
    rootDet A.symm.toLinearMap * rootDet A.toLinearMap = 1 := by
  rw [← root_mul (LinearMap.IsPositive.toLinearMap_symm ha) ha,left_inv,rootDet,map_one,one_rpow]

theorem root_pos {A : E ≃ₗ[ℝ] E} (ha : A.toLinearMap.IsPositive) :
    0 < rootDet A.toLinearMap := by
  refine lt_of_le_of_ne (Real.rpow_nonneg (det_nonneg ha) _) fun hz => ?_
  have h := root_inv ha
  rw [← hz,mul_zero] at h
  exact zero_ne_one h

theorem gauss_identity {A B : E ≃ₗ[ℝ] E}
    (ha : A.toLinearMap.IsPositive) (hb : B.toLinearMap.IsPositive) :
    rootDet A.toLinearMap * rootDet B.toLinearMap *
      rootDet (A.symm.toLinearMap + B.symm.toLinearMap) =
        rootDet (A.toLinearMap + B.toLinearMap) := by
  have he : A.toLinearMap * (A.symm.toLinearMap + B.symm.toLinearMap) * B.toLinearMap =
      A.toLinearMap + B.toLinearMap := by
    rw [mul_add, right_inv,add_mul,one_mul,mul_assoc,left_inv,mul_one,add_comm]
  have hp := (LinearMap.IsPositive.toLinearMap_symm ha).add
    (LinearMap.IsPositive.toLinearMap_symm hb)
  rw [← he]
  unfold rootDet
  rw [map_mul,map_mul,Real.mul_rpow
    (mul_nonneg (det_nonneg ha) (det_nonneg hp)) (det_nonneg hb),
    Real.mul_rpow (det_nonneg ha) (det_nonneg hp)]
  ring

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.root_mul, ``Reverse.left_inv, ``Reverse.right_inv, ``Reverse.root_inv, ``Reverse.root_pos, ``Reverse.gauss_identity] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
