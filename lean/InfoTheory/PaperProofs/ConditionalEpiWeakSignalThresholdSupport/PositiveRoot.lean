import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Arithmetic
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

open InnerProductSpace

theorem positive_root {T : E →ₗ[ℝ] E} (h : T.IsPositive) :
    ∃ R : E →ₗ[ℝ] E, R.IsPositive ∧ R * R = T := by
  let b := h.isSymmetric.eigenvectorBasis (n := finrank ℝ E) rfl
  let z := h.isSymmetric.eigenvalues (n := finrank ℝ E) rfl
  let R : E →L[ℝ] E := ∑ i, √(z i) • rankOne ℝ (b i) (b i)
  have hp : R.IsPositive := ContinuousLinearMap.isPositive_sum _ fun i _ =>
    (isPositive_rankOne_self _).smul_of_nonneg (Real.sqrt_nonneg _)
  have he (i) : R (b i) = √(z i) • b i := by
    simp [R,ContinuousLinearMap.sum_apply,rankOne_apply,orthonormal_iff_ite.mp b.orthonormal]
  refine ⟨R.toLinearMap,hp.toLinearMap,b.toBasis.ext fun i => ?_⟩
  rw [OrthonormalBasis.coe_toBasis]
  change R (R (b i)) = T (b i)
  rw [he,map_smul,he,smul_smul,Real.mul_self_sqrt (h.nonneg_eigenvalues rfl i)]
  exact (h.isSymmetric.apply_eigenvectorBasis rfl i).symm

theorem det_nonneg {T : E →ₗ[ℝ] E} (h : T.IsPositive) : 0 ≤ T.det := by
  obtain ⟨R,_,rfl⟩ := positive_root h
  rw [map_mul]
  exact mul_self_nonneg _

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.positive_root, ``Reverse.det_nonneg] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
