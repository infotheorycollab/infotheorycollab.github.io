import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.WrongCut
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


variable {O I : Type} [Fintype O] [Fintype I] [DecidableEq I] (W : X × Y → ProbDist O)

theorem wrong_cloud (l : L) (r : R) (j j' : J) (k k' : K) {i i' : I} (hne : i ≠ i') :
    mean (family I (layer U g h L R J K)) (fun w =>
      mean (W (letter U l r j k (w i)))
        (fun y => density U.law W (fun _ => ()) (letter U l r j' k' (w i')) y)) ≤ 1 := by
  let F := fun x z => mean (W x) (fun y => density U.law W (fun _ => ()) z y)
  refine (pair_mean _ hne (fun v v' => F (letter U l r j k v) (letter U l r j' k' v'))).trans_le ?_
  refine le_trans ?_ (wrong_unconditional U.law W)
  refine le_of_eq ?_
  refine Eq.trans ?_ (overall U g h l r j k (fun x => mean U.law (F x)))
  exact mean_congr _ fun w _ => overall U g h l r j' k' (F (letter U l r j k w))

theorem private_eq (j j' : J) (k k' : K) (w z : X × Y) :
    both (visible g j j') (visible h k k') w = both (visible g j j') (visible h k k') z ↔
      both g h w = both g h z ∧ (j = j' → w.1 = z.1) ∧ (k = k' → w.2 = z.2) := by
  simp only [both,Prod.mk.injEq,visible_iff]
  tauto
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.wrong_cloud, ``Packing.private_eq] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
