import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.TagLeft
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.TagRight
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Decode Bridge
open scoped Classical
set_option synthInstance.maxSize 1024
namespace Packing
variable {A B D E X Y G H O L R J K I : Type} {m : ℕ}
  [Fintype A] [Fintype B] [Fintype O] [Fintype X] [Fintype Y] [Fintype G] [Fintype H]
  [Fintype L] [Fintype R] [Fintype J] [Fintype K] [Fintype I]
  [DecidableEq L] [DecidableEq R] [DecidableEq J] [DecidableEq K] [DecidableEq I]
  (C : Channel A B X Y G H O D E) (U : Cloud X Y)
  (l : L) (r : R) (w : Candidates I J K)
  (a : Fin m → A) (b : Fin m → B)

theorem tag_pos (z : Fin U.n × X × Y) (hz : 0 < (input U).pmf z) :
    0 < (U.x z.1).pmf z.2.1 ∧ 0 < (U.y z.1).pmf z.2.2 := by
  change 0 < U.w.pmf z.1 * ((U.x z.1).pmf z.2.1 * (U.y z.1).pmf z.2.2) at hz
  have he := pos_of_mul_pos_right hz (U.w.nonneg z.1)
  exact ⟨pos_of_mul_pos_left he ((U.y z.1).nonneg _),
    pos_of_mul_pos_right he ((U.x z.1).nonneg _)⟩

theorem left_entropy :
    mean (input U) (fun z => log2 (leftWeight C U z)) = C.budget₁ U := by
  rw [input,join_mean]
  unfold Channel.budget₁ Cloud.avg
  refine mean_congr U.w fun i _ => ?_
  rw [Cloud.atLabel,prod_mean]
  simp only [leftWeight,mean_const]
  exact weight_mean (U.x i) C.g

theorem right_entropy :
    mean (input U) (fun z => log2 (rightWeight C U z)) = C.budget₂ U := by
  rw [input,join_mean]
  unfold Channel.budget₂ Cloud.avg
  refine mean_congr U.w fun i _ => ?_
  rw [Cloud.atLabel,prod_mean]
  dsimp only [rightWeight]
  rw [mean_const]
  exact weight_mean (U.y i) C.h

theorem left_vanish (d : ℝ) (hd : d < C.budget₁ U) :
    Filter.Tendsto (missed (input U) (leftWeight C U) d) Filter.atTop (nhds 0) := by
  apply missed_limit
  · exact fun z hz => weight_pos _ _ _ (tag_pos U z hz).1
  · rwa [left_entropy]

theorem right_vanish (d : ℝ) (hd : d < C.budget₂ U) :
    Filter.Tendsto (missed (input U) (rightWeight C U) d) Filter.atTop (nhds 0) := by
  apply missed_limit
  · exact fun z hz => weight_pos _ _ _ (tag_pos U z hz).2
  · rwa [right_entropy]
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.tag_pos, ``Packing.left_entropy, ``Packing.right_entropy, ``Packing.left_vanish, ``Packing.right_vanish] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
