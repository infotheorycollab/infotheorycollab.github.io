import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.CovarianceAdd
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.ReverseFinite
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.GaussianFisher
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


open ProbabilityTheory

theorem positive_equiv_strict {S : E ≃ₗ[ℝ] E} (hS : S.toLinearMap.IsPositive)
    {x : E} (hx : x ≠ 0) : 0 < ⟪x,S x⟫ := by
  obtain ⟨A,ha,he⟩ := factor hS
  change 0 < ⟪x,S.toLinearMap x⟫
  rw [← he,Module.End.mul_apply]
  have h2 := ha.isSymmetric x (A.toLinearMap x)
  rw [← h2]
  exact real_inner_self_pos.mpr fun hz => hx (A.injective (by simpa using hz))

theorem positive_equiv_sum {S T : E ≃ₗ[ℝ] E}
    (hs : S.toLinearMap.IsPositive) (ht : T.toLinearMap.IsPositive) :
    ∃ U : E ≃ₗ[ℝ] E, U.toLinearMap.IsPositive ∧
      U.toLinearMap = S.toLinearMap + T.toLinearMap := by
  let A := S.toLinearMap + T.toLinearMap
  have hi : Function.Injective A := by
    intro x y he
    by_contra hn
    have hu : A (x-y) = 0 := by rw [map_sub,he,sub_self]
    have hp := add_pos (positive_equiv_strict hs (sub_ne_zero.mpr hn))
      (positive_equiv_strict ht (sub_ne_zero.mpr hn))
    rw [← inner_add_right] at hp
    change 0 < ⟪x-y,A (x-y)⟫ at hp
    rw [hu,inner_zero_right] at hp
    exact lt_irrefl _ hp
  exact ⟨LinearEquiv.ofBijective A ⟨hi,LinearMap.surjective_of_injective hi⟩,hs.add ht,rfl⟩

theorem gaussian_reverse_equality [IsGaussian Q] [IsGaussian P]
    (hq : finiteLaw Q) (hp : finiteLaw P)
    {S T : E ≃ₗ[ℝ] E} (hs : S.toLinearMap.IsPositive) (ht : T.toLinearMap.IsPositive)
    (hS : Moments (center Q) S.toLinearMap.toContinuousLinearMap)
    (hT : Moments (center P) T.toLinearMap.toContinuousLinearMap) :
    fisherMatrix Q S.symm.toLinearMap ∧ fisherMatrix P T.symm.toLinearMap ∧
      power Q * power P * rootDet (S.symm.toLinearMap + T.symm.toLinearMap) = power (Q ∗ P) := by
  obtain ⟨U,hu,hU⟩ := positive_equiv_sum hs ht
  have hC := centered_covariance_conv hq.2 hp.2 hS hT
  have hC' : Moments (center (Q ∗ P)) U.toLinearMap.toContinuousLinearMap := by
    rw [hU]
    exact hC
  refine ⟨gaussian_fisher hq hs hS,gaussian_fisher hp ht hT,?_⟩
  rw [(gaussian_shape_power hq hs hS).2,(gaussian_shape_power hp ht hT).2,
    (gaussian_shape_power (hq.conv hp) hu hC').2,hU]
  exact gauss_identity hs ht

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.positive_equiv_strict, ``Reverse.positive_equiv_sum, ``Reverse.gaussian_reverse_equality] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
