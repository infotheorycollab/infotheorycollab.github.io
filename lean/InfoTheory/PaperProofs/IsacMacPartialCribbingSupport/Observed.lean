import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Past
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.PublicTag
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

theorem chronology :
    (List.finRange n).map Fin.val = List.range' 0 (List.finRange n).length := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  simp

theorem actual_history (x : R) (y : S) (j : Fin n) :
    let v := P.history p q [] z (List.finRange n) x y
    ∃ t : List (G × H), t.length = j.val ∧
      agrees (fun k => (P.g ((v k).f x),P.h ((v k).k y))) t ∧
      (v j).f = P.f j t ∧ (v j).k = P.k j t := by
  intro v
  exact P.exposure p q [] z _ chronology x y _ (by simp [agrees])
    (fun k hk => P.correct_tag p q [] z _ x y k hk) j (List.mem_finRange j)
end Policy
open Lean in
run_cmd do
  for n in #[``Policy.chronology, ``Policy.actual_history] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
