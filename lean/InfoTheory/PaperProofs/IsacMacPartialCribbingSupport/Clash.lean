import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Layer
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Collision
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


theorem independent_collision (p : ProbDist X) (j : J) {l l' : L} (hl : l ≠ l') :
    mean (family L (satellites p g J)) (fun x => collision p g (x l j) (x l' j)) ≤ 1 := by
  rw [pair_mean (satellites p g J) hl (fun u v => collision p g (u j) (v j))]
  refine le_trans ?_ (mean_const (satellites p g J) 1).le
  refine mean_le _ fun u _ => ?_
  exact (sat_true p g j (collision p g (u j))).trans_le (collision_mean _ _ _)

theorem clash_left (R K : Type) [Fintype R] [Fintype K] [DecidableEq R] [DecidableEq K] {l l' : L} (hl : l ≠ l') (j : J) :
    mean (layer U g h L R J K) (fun w =>
      collision (U.x w.1) g (w.2.1 l j) (w.2.1 l' j)) ≤ 1 := by
  rw [layer,join_mean]
  refine le_trans ?_ (mean_const U.w 1).le
  refine mean_le _ fun i _ => ?_
  rw [prod_mean]
  simp only [mean_const]
  exact independent_collision g (U.x i) j hl

theorem clash_right (L J : Type) [Fintype L] [Fintype J] [DecidableEq L] [DecidableEq J] {r r' : R} (hr : r ≠ r') (k : K) :
    mean (layer U g h L R J K) (fun w =>
      collision (U.y w.1) h (w.2.2 r k) (w.2.2 r' k)) ≤ 1 := by
  rw [layer,join_mean]
  refine le_trans ?_ (mean_const U.w 1).le
  refine mean_le _ fun i _ => ?_
  rw [prod_mean]
  dsimp only
  rw [mean_const]
  exact independent_collision h (U.y i) k hr
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.independent_collision, ``Packing.clash_left, ``Packing.clash_right] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
