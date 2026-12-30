import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Layer
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Visible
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


theorem joint_letters (p : ProbDist X) (q : ProbDist Y)
    (j j' : J) (k k' : K) (f : X × Y → X × Y → ℝ) :
    mean (satellites p g J) (fun a => mean (satellites q h K) (fun c =>
      f (a j,c k) (a j',c k'))) =
    mean (p.prod q) (fun w =>
      mean (redraw (p.prod q) (both (visible g j j') (visible h k k')) w) (f w)) := by
  let P := redraw p (visible g j j')
  let Q := redraw q (visible h k k')
  let F := fun x x' => mean q (fun y => mean (Q y) (fun y' => f (x,y) (x',y')))
  trans mean (satellites p g J) (fun a => F (a j) (a j'))
  · exact mean_congr _ fun a _ =>
      sat_joint q h k k' (fun y y' => f (a j,y) (a j',y'))
  rw [sat_joint p g j j' F,prod_mean]
  refine mean_congr _ fun x hx => ?_
  refine (mean_swap (P x) q (fun x' y =>
    mean (Q y) (fun y' => f (x,y) (x',y')))).trans ?_
  refine mean_congr _ fun y hy => ?_
  rw [redraw_both _ _ _ _ _ _ hx hy,prod_mean]

theorem arrow (l : L) (r : R) (j j' : J) (k k' : K) (f : Fin U.n → X × Y → X × Y → ℝ) :
    mean (layer U g h L R J K) (fun w =>
      f w.1 (letter U l r j k w) (letter U l r j' k' w)) =
    mean U.w (fun i => mean (U.atLabel i) (fun w =>
      mean (redraw (U.atLabel i) (both (visible g j j') (visible h k k')) w) (f i w))) := by
  refine (layer_mean U g h l r (fun i a c => f i (a j,c k) (a j',c k'))).trans ?_
  exact mean_congr _ fun i _ => joint_letters g h _ _ j j' k k' (f i)
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.joint_letters, ``Packing.arrow] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
