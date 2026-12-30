import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.FisherTest
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Directional
import Mathlib.Analysis.InnerProductSpace.Positive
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


theorem fisher_pos_of_direction (hq : Integrable (fun x : E => ‖x‖^2) Q)
    {C : E →L[ℝ] E} {v : E} (hv : 0 < ⟪v,C v⟫) : 0 < CR.fisher Q C := by
  let a := CR.second Q v 0
  let t := (a+1)⁻¹
  have ha : 0 ≤ a := integral_nonneg fun _ => sq_nonneg _
  have ht : 0 < t := inv_pos.mpr (by linarith)
  have ht' : a*t ≤ 1 := by
    calc
      a*t ≤ (a+1)*t := mul_le_mul_of_nonneg_right (by linarith) ht.le
      _ = 1 := mul_inv_cancel₀ (by linarith)
  have hu := CR.affine_bound Q C (innerSL ℝ v) 0 (t • v) (CR.second_int Q v 0 hq)
  rw [CR.rank_energy,map_smul,map_smul,smul_eq_mul,innerSL_apply_apply] at hu
  change ENNReal.ofReal (2*(t*⟪v,C v⟫) - a*(t^2*⟪v,C v⟫)) ≤ _ at hu
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by
    rw [show 2*(t*⟪v,C v⟫) - a*(t^2*⟪v,C v⟫) = t*⟪v,C v⟫*(2-a*t) by ring]
    exact mul_pos (mul_pos ht hv) (by linarith))) hu

theorem fisher_pos (hq : Integrable (fun x : E => ‖x‖^2) Q)
    {C : E →L[ℝ] E} (hp : C.IsPositive) (hn : C ≠ 0) :
    0 < CR.fisher Q C := by
  by_contra! h
  have hz : ∀ x : E, ⟪x,C x⟫ = 0 := fun x =>
    le_antisymm (le_of_not_gt fun hx => (not_lt_of_ge h) (fisher_pos_of_direction hq hx))
      (by rw [real_inner_comm];exact hp.2 x)
  apply hn
  ext x
  apply ext_inner_right ℝ
  intro y
  have he := hz (x+y)
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,hz x,hz y,
    ← hp.inner_left_eq_inner_right x y,real_inner_comm (C x) y] at he
  have hxy : ⟪C x,y⟫ = 0 := by linarith only [he]
  simpa only [zero_apply, inner_zero_left] using hxy

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.fisher_pos_of_direction, ``Reverse.fisher_pos] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
