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

theorem spectral_gap {C J : E →ₗ[ℝ] E} (hc : C.IsPositive) (hj : J.IsPositive)
    (hs : Function.Surjective C) :
    rootDet C * rootDet J ≤ LinearMap.trace ℝ E (C * J) / finrank ℝ E ∧
    (rootDet C * rootDet J = LinearMap.trace ℝ E (C * J) / finrank ℝ E →
      C * J = (LinearMap.trace ℝ E (C * J) / finrank ℝ E) • LinearMap.id) := by
  obtain ⟨R,hr,he⟩ := positive_root hc
  have hm : (R * J * R).IsPositive := by
    have hh := hj.conj_adjoint R
    rw [hr.isSymmetric.adjoint_eq] at hh
    exact hh
  have ht : LinearMap.trace ℝ E (R * J * R) = LinearMap.trace ℝ E (C * J) := by
    rw [LinearMap.trace_mul_comm,← mul_assoc,he]
  have hd : rootDet (R * J * R) = rootDet C * rootDet J := by
    unfold rootDet
    rw [← Real.mul_rpow (det_nonneg hc) (det_nonneg hj),← he,map_mul,map_mul,map_mul]
    congr 1
    ring
  have ha := arithmetic hm
  rw [ht,hd] at ha
  refine ⟨ha.1,fun h => ?_⟩
  have hx := ha.2 h
  ext x
  obtain ⟨y,rfl⟩ := hs x
  have hy := LinearMap.congr_fun hx (R y)
  rw [← he] at *
  simpa only [Module.End.mul_apply,LinearMap.smul_apply,LinearMap.id_apply,map_smul]
    using congrArg R hy

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.spectral_gap] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
