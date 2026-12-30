import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.MomentMatrix
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Courtade
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.MatrixReverse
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

variable {J K : E →ₗ[ℝ] E}

theorem finite_reverse (hc : courtade E) (hq : finiteLaw Q) (hp : finiteLaw P)
    (hj : fisherMatrix Q J) (hk : fisherMatrix P K) :
    Anisotropic (power Q * power P) (power (Q ∗ P)) (J + K) := by
  intro S hs
  let C := S.toLinearMap.toContinuousLinearMap
  have ht : C.IsPositive := by exact (ContinuousLinearMap.isPositive_toLinearMap_iff C).mp hs
  obtain ⟨h₁,h₂⟩ := hj.test ht
  obtain ⟨h₃,h₄⟩ := hk.test ht
  rw [mul_add,map_add]
  exact anisotropic (extend_scalar hc) hq hp hs h₁ h₃ h₂.le h₄.le

theorem sum_equiv (hq : finiteLaw Q) (hp : finiteLaw P)
    (hj : fisherMatrix Q J) (hk : fisherMatrix P K) :
    ∃ A : E ≃ₗ[ℝ] E, A.toLinearMap.IsPositive ∧ A.toLinearMap = J + K := by
  obtain ⟨hs,ht⟩ := hj.positive hq
  obtain ⟨hu,hv⟩ := hk.positive hp
  have hi : Function.Injective (J+K) := by
    intro x y he
    by_contra hh
    have hz : (J+K) (x-y) = 0 := by rw [map_sub,he,sub_self]
    have hf := add_pos (ht (x-y) (sub_ne_zero.mpr hh)) (hv (x-y) (sub_ne_zero.mpr hh))
    rw [← inner_add_right,← LinearMap.add_apply,hz,inner_zero_right] at hf
    exact lt_irrefl _ hf
  exact ⟨LinearEquiv.ofBijective (J+K) ⟨hi,LinearMap.surjective_of_injective hi⟩,hs.add hu,rfl⟩

theorem determinant_bound (hc : courtade E) (hq : finiteLaw Q) (hp : finiteLaw P)
    (hj : fisherMatrix Q J) (hk : fisherMatrix P K) :
    power (Q ∗ P) ≤ power Q * power P * rootDet (J+K) := by
  obtain ⟨A,ha,he⟩ := sum_equiv hq hp hj hk
  have hf := finite_reverse hc hq hp hj hk
  rw [← he] at hf ⊢
  exact matrix_reverse ha hf

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.finite_reverse, ``Reverse.sum_equiv, ``Reverse.determinant_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
