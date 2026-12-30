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

def rightWeight (z : Fin U.n × X × Y) := weight (U.y z.1) C.h z.2.2

include l in
theorem right_risk (r₀ : R) (k₀ : K) (d : ℝ) (m : ℕ) :
    riskOf (iidDist (tables C U I L R J K) m) (fun s =>
      matchTag r₀ (fun t u => C.h ((t w.1).2.2 u k₀)) s
        (fun i => C.h ((s i w.1).2.2 r w.2.2)) = r) ≤
      missed (input U) (rightWeight C U) d m + fee (Fintype.card R) d m := by
  let V := fun (s : Table U I L R J K) (u : R) =>
    collision (U.y (s w.1).1) C.h ((s w.1).2.2 r w.2.2) ((s w.1).2.2 u w.2.2)
  refine match_risk (m:=m) (tables C U I L R J K) (input U) r₀ r
    (fun t u => C.h ((t w.1).2.2 u k₀)) (fun t => C.h ((t w.1).2.2 r w.2.2))
    ?_ _ (input_law C U l r w) (rightWeight C U) V
    (fun _ _ => collision_nonneg _ _ _ _) ?_ ?_ d
  · exact fun s hs => (consistent C U l r s hs w.1 (w.2.1) (w.2.1) k₀ w.2.2).2
  · intro s u hs he
    have hh := (consistent C U l u s hs w.1 (w.2.1) (w.2.1) k₀ w.2.2).2
    unfold V collision
    rw [ite_eq_left (hh.symm.trans he)]
    rfl
  · intro u hu
    refine (one_mean (layer U C.g C.h L R J K) w.1 (fun t =>
      collision (U.y t.1) C.h (t.2.2 r w.2.2) (t.2.2 u w.2.2))).trans_le ?_
    exact clash_right U C.g C.h L J hu.symm w.2.2
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.rightWeight, ``Packing.right_risk] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
