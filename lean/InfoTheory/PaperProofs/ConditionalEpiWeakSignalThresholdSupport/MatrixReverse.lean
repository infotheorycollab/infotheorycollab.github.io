import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.InverseRoot
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Sandwich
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

/-- The anisotropic inequality written for finite Fisher matrices. -/
def Anisotropic (p q : ℝ) (J : E →ₗ[ℝ] E) : Prop :=
  ∀ S : E ≃ₗ[ℝ] E, S.toLinearMap.IsPositive →
    rootDet S.toLinearMap * q ≤ p *
      (LinearMap.trace ℝ E (S.toLinearMap * J) / finrank ℝ E)

theorem matrix_reverse {p q : ℝ} {J : E ≃ₗ[ℝ] E}
    (hj : J.toLinearMap.IsPositive) (h : Anisotropic p q J.toLinearMap) :
    q ≤ p * rootDet J.toLinearMap := by
  have hu := h J.symm hj.toLinearMap_symm
  have hn : (finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast (finrank_pos (R := ℝ) (M := E)).ne'
  rw [left_inv,LinearMap.trace_one,div_self hn,mul_one] at hu
  have hb := mul_le_mul_of_nonneg_right hu (root_pos hj).le
  rwa [mul_right_comm,root_inv hj,one_mul] at hb

def gain (p q w : ℝ) (C J : E →ₗ[ℝ] E) :=
  p * (LinearMap.trace ℝ E (C * J) / finrank ℝ E) - w*q

theorem decomposition (p q w : ℝ) (C J : E →ₗ[ℝ] E) :
    gain p q w C J = q * (rootDet C - w) +
      rootDet C * (p * rootDet J - q) +
      p * (LinearMap.trace ℝ E (C * J) / finrank ℝ E - rootDet C * rootDet J) := by
  unfold gain
  ring

theorem zero_gain {p q w : ℝ} {C J : E ≃ₗ[ℝ] E}
    (hc : C.toLinearMap.IsPositive) (hj : J.toLinearMap.IsPositive)
    (hp : 0 < p) (hq : 0 < q) (hw : w ≤ rootDet C.toLinearMap)
    (h : Anisotropic p q J.toLinearMap)
    (hz : gain p q w C.toLinearMap J.toLinearMap ≤ 0) :
    w = rootDet C.toLinearMap ∧ q = p * rootDet J.toLinearMap ∧
    ∃ t : ℝ, C.toLinearMap = t • J.symm.toLinearMap := by
  have hm := matrix_reverse hj h
  obtain ⟨hs,he⟩ := spectral_gap hc hj C.surjective
  rw [decomposition] at hz
  have hn := root_pos hc
  have h₁ := mul_nonneg hq.le (sub_nonneg.mpr hw)
  have h₂ := mul_nonneg hn.le (sub_nonneg.mpr hm)
  have h₃ := mul_nonneg hp.le (sub_nonneg.mpr hs)
  refine ⟨hw.antisymm ?_,hm.antisymm ?_,?_⟩
  · by_contra! hh
    linarith [mul_pos hq (sub_pos.mpr hh)]
  · by_contra! hh
    linarith [mul_pos hn (sub_pos.mpr hh)]
  have hh := he (hs.antisymm (by
    by_contra! ht
    linarith [mul_pos hp (sub_pos.mpr ht)]))
  refine ⟨LinearMap.trace ℝ E (C.toLinearMap * J.toLinearMap) / finrank ℝ E,?_⟩
  have hu := congrArg (fun A : E →ₗ[ℝ] E => A * J.symm.toLinearMap) hh
  simpa only [mul_assoc,right_inv,mul_one,smul_mul_assoc,← Module.End.one_eq_id,one_mul] using hu

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.matrix_reverse, ``Reverse.decomposition, ``Reverse.zero_gain] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
