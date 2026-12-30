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


open InnerProductSpace

theorem rank_one_fisher_trace (J : E →ₗ[ℝ] E) (v : E) :
    LinearMap.trace ℝ E ((rankOne ℝ v v).toLinearMap * J) = ⟪v,J v⟫ := by
  rw [LinearMap.trace_mul_comm]
  have he : J * (rankOne ℝ v v).toLinearMap = (innerSL ℝ v).toLinearMap.smulRight (J v) := by
    ext x
    simp [rankOne_apply,Module.End.mul_apply]
  rw [he,LinearMap.trace_smulRight]
  rfl

theorem fisher_unique (hq : finiteLaw Q) {J K : E →ₗ[ℝ] E}
    (hj : fisherMatrix Q J) (hk : fisherMatrix Q K) : J = K := by
  have hD (v : E) : ⟪v,J v⟫ = ⟪v,K v⟫ := by
    let A := rankOne ℝ v v
    have ha := InnerProductSpace.isPositive_rankOne_self (𝕜 := ℝ) v
    obtain ⟨h₁,h₂⟩ := hj.test ha
    obtain ⟨h₃,h₄⟩ := hk.test ha
    have he := congrArg ENNReal.toReal (h₂.symm.trans h₄)
    rw [ENNReal.toReal_ofReal h₁,ENNReal.toReal_ofReal h₃,rank_one_fisher_trace,rank_one_fisher_trace] at he
    exact he
  let A := J-K
  have ha : A.IsSymmetric := (hj.positive hq).1.isSymmetric.sub (hk.positive hq).1.isSymmetric
  have hz (x : E) : ⟪x,A x⟫ = 0 := by
    change ⟪x,J x-K x⟫ = 0
    rw [inner_sub_right,hD,sub_self]
  apply sub_eq_zero.mp
  change A = 0
  ext x
  apply ext_inner_right ℝ
  intro y
  have he := hz (x+y)
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,hz x,hz y,
    ← ha x y,real_inner_comm (A x) y] at he
  change ⟪A x,y⟫ = ⟪(0:E),y⟫
  rw [inner_zero_left]
  linarith

theorem gaussian_fisher_exact [ProbabilityTheory.IsGaussian Q] (hq : finiteLaw Q)
    {S : E ≃ₗ[ℝ] E} (hs : S.toLinearMap.IsPositive)
    (hc : Moments (center Q) S.toLinearMap.toContinuousLinearMap)
    {J : E →ₗ[ℝ] E} (hj : fisherMatrix Q J) :
    J = S.symm.toLinearMap :=
  fisher_unique hq hj (gaussian_fisher hq hs hc)

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.rank_one_fisher_trace, ``Reverse.fisher_unique, ``Reverse.gaussian_fisher_exact] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
