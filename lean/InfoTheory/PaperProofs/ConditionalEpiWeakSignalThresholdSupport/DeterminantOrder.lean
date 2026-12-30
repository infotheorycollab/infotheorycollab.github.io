import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.MatrixReverse
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold.Reverse
open Module
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

theorem trace_product_nonneg {A B : E →ₗ[ℝ] E} (ha : A.IsPositive) (hb : B.IsPositive) :
    0 ≤ LinearMap.trace ℝ E (A * B) := by
  obtain ⟨R,hr,hrA⟩ := positive_root ha
  have hconj := hb.conj_adjoint R
  rw [hr.isSymmetric.adjoint_eq] at hconj
  have ht : LinearMap.trace ℝ E (R * B * R) = LinearMap.trace ℝ E (A * B) := by
    rw [LinearMap.trace_mul_comm, ← mul_assoc, hrA]
  rw [← ht]
  exact hconj.trace_nonneg

/-- Equality in determinant monotonicity on the positive cone forces equality of the maps. -/
theorem determinant_order {A : E ≃ₗ[ℝ] E} {B : E →ₗ[ℝ] E}
    (ha : A.toLinearMap.IsPositive) (hb : B.IsPositive)
    (horder : (A.toLinearMap - B).IsPositive) :
    rootDet B ≤ rootDet A.toLinearMap ∧
      (rootDet B = rootDet A.toLinearMap → B = A.toLinearMap) := by
  have hi := LinearMap.IsPositive.toLinearMap_symm ha
  have hn : (0:ℝ) < finrank ℝ E := by exact_mod_cast (finrank_pos (R := ℝ) (M := E))
  have ht := trace_product_nonneg hi horder
  rw [mul_sub, left_inv, map_sub, LinearMap.trace_one] at ht
  have htrace : LinearMap.trace ℝ E (A.symm.toLinearMap * B) / finrank ℝ E ≤ 1 :=
    (div_le_one hn).mpr (sub_nonneg.mp ht)
  obtain ⟨hl,he⟩ := spectral_gap hi hb A.symm.surjective
  have hbound := hl.trans htrace
  have hm := mul_le_mul_of_nonneg_right hbound (root_pos ha).le
  rw [one_mul, mul_right_comm, root_inv ha, one_mul] at hm
  refine ⟨hm, fun h => ?_⟩
  rw [h, root_inv ha] at hl he
  have hr := hl.antisymm htrace
  have he' := he hr
  rw [← hr, one_smul, ← Module.End.one_eq_id] at he'
  have hh := congrArg (fun T : E →ₗ[ℝ] E => A.toLinearMap * T) he'
  simpa only [← mul_assoc, right_inv, one_mul, mul_one] using hh

open Lean in
run_cmd do
  for n in #[``trace_product_nonneg, ``determinant_order] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold.Reverse
