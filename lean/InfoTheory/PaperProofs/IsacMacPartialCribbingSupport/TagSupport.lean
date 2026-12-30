import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Tables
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

theorem fam_pos {D T : Type} [Fintype D] [Fintype T] [DecidableEq T]
    {P : ProbDist D} (z : T → D) (hz : 0 < (family T P).pmf z) (i : T) :
    0 < P.pmf (z i) := by
  by_contra! hn
  exact hz.ne' (prod_eq_zero (mem_univ i) (le_antisymm hn (P.nonneg _)))

theorem consistent (s : Table U I L R J K) (hs : 0 < (tables C U I L R J K).pmf s)
    (i : I) (j j' : J) (k k' : K) :
    C.g ((s i).2.1 l j) = C.g ((s i).2.1 l j') ∧
    C.h ((s i).2.2 r k) = C.h ((s i).2.2 r k') := by
  have hx := fam_pos (P:=layer U C.g C.h L R J K) s hs i
  let p := family L (satellites (U.x (s i).1) C.g J)
  let q := family R (satellites (U.y (s i).1) C.h K)
  change 0 < U.w.pmf (s i).1 * (p.pmf (s i).2.1 * q.pmf (s i).2.2) at hx
  have he := pos_of_mul_pos_right hx (U.w.nonneg _)
  exact ⟨sat_tag _ C.g j j' _ (fam_pos (P:=satellites (U.x (s i).1) C.g J)
      _ (pos_of_mul_pos_left he (q.nonneg _)) l),
    sat_tag _ C.h k k' _ (fam_pos (P:=satellites (U.y (s i).1) C.h K)
      _ (pos_of_mul_pos_right he (p.nonneg _)) r)⟩
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.fam_pos, ``Packing.consistent] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
