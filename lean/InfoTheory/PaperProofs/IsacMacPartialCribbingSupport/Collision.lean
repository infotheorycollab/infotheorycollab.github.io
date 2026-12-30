import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Redraw
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.MeanLaws
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Bridge
open scoped Classical
namespace Packing
variable {X G : Type} [Fintype X] [Fintype G] (P : ProbDist X) (g : X → G)

def weight (x : X) := (fiber P g x)⁻¹

theorem weight_pos (x : X) (hx : 0 < P.pmf x) : 0 < weight P g x :=
  inv_pos.mpr (hx.trans_le (fiber_lower P g x))

theorem weight_mean :
    mean P (fun x => log2 (weight P g x)) = shannonEntropy (P.map g) := by
  rw [← expected_selfInfo,project_mean]
  refine mean_congr P fun x hx => ?_
  have he : (P.map g).pmf (g x) = fiber P g x := by
    unfold ProbDist.map fiber
    apply sum_congr rfl
    intro y _
    split <;> simp_all
  have hp := hx.trans_le (fiber_lower P g x)
  rw [selfInfo,he,ite_eq_right hp.not_ge,weight,log2,log2,Real.log_inv,neg_div]

def collision (x y : X) := if g y = g x then weight P g x else 0

theorem collision_nonneg (x y : X) : 0 ≤ collision P g x y := by
  unfold collision weight
  split
  · exact inv_nonneg.mpr ((P.nonneg x).trans (fiber_lower P g x))
  · exact le_rfl

theorem collision_mean (x : X) : mean P (collision P g x) ≤ 1 := by
  have he : mean P (collision P g x) = fiber P g x * (fiber P g x)⁻¹ := by
    rw [mean,fiber,sum_mul]
    simp only [collision,weight,fiber,mul_ite,mul_zero,ite_mul,zero_mul]
  rw [he]
  by_cases h : fiber P g x = 0 <;> simp [h]
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.weight, ``Packing.weight_pos, ``Packing.weight_mean, ``Packing.collision, ``Packing.collision_nonneg, ``Packing.collision_mean] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
