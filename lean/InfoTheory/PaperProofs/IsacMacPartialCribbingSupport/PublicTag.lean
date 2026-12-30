import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Actual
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

theorem correct_tag (is : List (Fin n)) (x : R) (y : S)
    (j : Fin n) (hj : j ∈ is) :
    let v := P.history p q l z is x y j
    v.obs = (P.g (v.f x),P.h (v.k y)) := by
  induction is generalizing p q l with
  | nil => simp at hj
  | cons i is ih =>
    rw [history_cons]
    by_cases e : j = i
    · subst j
      rw [Function.update_self]
      rfl
    rw [Function.update_of_ne e]
    exact ih _ _ _ ((List.mem_cons.mp hj).resolve_left e)
end Policy
open Lean in
run_cmd do
  for n in #[``Policy.correct_tag] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
