import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.MatchTag
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.TagSupport
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Clash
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

def leftWeight (z : Fin U.n × X × Y) := weight (U.x z.1) C.g z.2.1

include r in
theorem left_risk (l₀ : L) (j₀ : J) (d : ℝ) (m : ℕ) :
    riskOf (iidDist (tables C U I L R J K) m) (fun s =>
      matchTag l₀ (fun t u => C.g ((t w.1).2.1 u j₀)) s
        (fun i => C.g ((s i w.1).2.1 l w.2.1)) = l) ≤
      missed (input U) (leftWeight C U) d m + fee (Fintype.card L) d m := by
  let V := fun (s : Table U I L R J K) (u : L) =>
    collision (U.x (s w.1).1) C.g ((s w.1).2.1 l w.2.1) ((s w.1).2.1 u w.2.1)
  refine match_risk (m:=m) (tables C U I L R J K) (input U) l₀ l
    (fun t u => C.g ((t w.1).2.1 u j₀)) (fun t => C.g ((t w.1).2.1 l w.2.1))
    ?_ _ (input_law C U l r w) (leftWeight C U) V
    (fun _ _ => collision_nonneg _ _ _ _) ?_ ?_ d
  · exact fun s hs => (consistent C U l r s hs w.1 j₀ w.2.1 (w.2.2) (w.2.2)).1
  · intro s u hs he
    have hh := (consistent C U u r s hs w.1 j₀ w.2.1 (w.2.2) (w.2.2)).1
    unfold V collision
    rw [ite_eq_left (hh.symm.trans he)]
    rfl
  · intro u hu
    refine (one_mean (layer U C.g C.h L R J K) w.1 (fun t =>
      collision (U.x t.1) C.g (t.2.1 l w.2.1) (t.2.1 u w.2.1))).trans_le ?_
    exact clash_left U C.g C.h R K hu.symm w.2.1
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.leftWeight, ``Packing.left_risk] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
