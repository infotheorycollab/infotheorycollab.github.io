import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Deficits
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


theorem sandwich_root {R J C : E →ₗ[ℝ] E} (hr : R.IsPositive) (hj : J.IsPositive)
    (hc : C.IsPositive) (he : R*R = C) :
    (R*J*R).IsPositive ∧
      LinearMap.trace ℝ E (R*J*R) = LinearMap.trace ℝ E (C*J) ∧
      rootDet (R*J*R) = rootDet C * rootDet J := by
  have hm := hj.conj_adjoint R
  rw [hr.isSymmetric.adjoint_eq] at hm
  refine ⟨hm,?_,?_⟩
  · rw [LinearMap.trace_mul_comm,← mul_assoc,he]
  unfold rootDet
  rw [← Real.mul_rpow (det_nonneg hc) (det_nonneg hj),← he,map_mul,map_mul,map_mul]
  congr 1
  ring

theorem strict_slope_of_deficit (h : courtade E)
    (hq : finiteLaw Q) (hp : finiteLaw P) {J K : E →ₗ[ℝ] E}
    (hj : fisherMatrix Q J) (hk : fisherMatrix P K)
    {W : Measure E} [IsProbabilityMeasure W] (hw : finiteLaw W)
    {S T : E ≃ₗ[ℝ] E} (hs : S.toLinearMap.IsPositive)
    (ht : T.toLinearMap.IsPositive) (hT : T.toLinearMap = J+K)
    (hc : Moments (center W) S.toLinearMap.toContinuousLinearMap)
    (hstrict : power (Q ∗ P) < power Q * power P * rootDet (J+K) ∨
      ¬ ∃ t : ℝ, S.toLinearMap = t • T.symm.toLinearMap) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), a ≤ commonGap Q P W t := by
  have ha := finite_reverse h hq hp hj hk
  have hg := (gaussian_maximum hw hs hc).1
  have hpq := mul_pos (power_pos Q) (power_pos P)
  let u := gain (power Q * power P) (power (Q ∗ P)) (power W) S.toLinearMap (J+K)
  have hb : 0 < u := by
    unfold u
    by_contra! hz
    rw [← hT] at ha hz
    obtain ⟨_,he,hk'⟩ := zero_gain hs ht hpq (power_pos (Q ∗ P)) hg ha hz
    rw [hT] at he
    exact hstrict.elim (fun hl => hl.ne he) (fun hl => hl hk')
  obtain ⟨_,_,_,hL⟩ := finite_deficits h hq hp hj hk hw hs hc
  exact ⟨u/2,half_pos hb,hL (u/2) (by change u/2 < u; linarith)⟩

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.sandwich_root, ``Reverse.strict_slope_of_deficit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
