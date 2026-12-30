import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.WrongAverage
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.JointLetters
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
namespace Packing
variable {X Y G H L R J K : Type}
  [Fintype X] [Fintype Y] [Fintype G] [Fintype H]
  [Fintype L] [Fintype R] [Fintype J] [Fintype K]
  [DecidableEq L] [DecidableEq R] [DecidableEq J] [DecidableEq K]
  (U : Cloud X Y) (g : X → G) (h : Y → H)


variable {O : Type} [Fintype O] (W : X × Y → ProbDist O)

theorem wrong_cut (l : L) (r : R) (j j' : J) (k k' : K) {T : Type} [Fintype T]
    (s : X × Y → T)
    (he : ∀ w z, both (visible g j j') (visible h k k') w =
      both (visible g j j') (visible h k k') z ↔ s w = s z) :
    mean (layer U g h L R J K) (fun w =>
      mean (W (letter U l r j k w))
        (fun y => density (U.atLabel w.1) W s (letter U l r j' k' w) y)) ≤ 1 := by
  let F := fun i x z => mean (W x) (fun y => density (U.atLabel i) W s z y)
  refine (arrow U g h l r j j' k k' F).trans_le ?_
  refine le_trans ?_ (mean_const U.w 1).le
  refine mean_le _ fun i _ => ?_
  refine le_trans ?_ (wrong_average (U.atLabel i) W s)
  refine mean_le _ fun w hw => ?_
  rw [redraw_eq (U.atLabel i) _ s he w hw]

theorem cloud_mean (f : X × Y → ℝ) :
    mean U.w (fun i => mean (U.atLabel i) f) = mean U.law f := by
  simp only [mean,Cloud.law,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem overall (l : L) (r : R) (j : J) (k : K) (f : X × Y → ℝ) :
    mean (layer U g h L R J K) (fun w => f (letter U l r j k w)) = mean U.law f :=
  (letter_mean U g h l r j k (fun _ => f)).trans (cloud_mean U f)
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.wrong_cut, ``Packing.cloud_mean, ``Packing.overall] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
