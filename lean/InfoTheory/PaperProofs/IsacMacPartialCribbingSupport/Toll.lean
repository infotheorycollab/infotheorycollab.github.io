import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.PairCost
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Dialogue
open scoped Classical
variable {R S X Y G H : Type} [Fintype R] [Fintype S] [Fintype X] [Fintype Y]
  [Fintype G] [Fintype H] {n : ℕ}

namespace Policy
variable (P : Policy R S X Y G H n) (p : ProbDist R) (q : ProbDist S) (l : List (G × H))

variable (z : Fin n → Node R S X Y G H)

theorem total_toll (b : Bool) (is : List (Fin n)) (hi : is.Nodup) :
    charge b (P.tree z is p q l) p q =
      P.visits p q l z is (fun _ v _ _ => P.toll b v) := by
  induction is generalizing p q l with
  | nil => simp [tree,charge,schedule,visits,average]
  | cons i is ih =>
    obtain ⟨hne,hnd⟩ := List.nodup_cons.mp hi
    rw [pair_cost,visits_cons _ _ _ _ _ _ _ hne]
    simp only [after,ih _ _ _ hnd,toll,node,average_const]
end Policy
open Lean in
run_cmd do
  for n in #[``Policy.total_toll] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
