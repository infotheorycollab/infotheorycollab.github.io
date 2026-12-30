import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Visit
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

def agrees (w : Fin n → G × H) (t : List (G × H)) :=
  ∀ k : Fin n, k.val < t.length → t.reverse[k.val]? = some (w k)

theorem advance {w : Fin n → G × H} {t : List (G × H)} (ht : agrees w t)
    {i : Fin n} (hi : t.length = i.val) : agrees w (w i :: t) := by
  intro k hk
  rw [List.reverse_cons]
  simp only [List.length_cons] at hk
  by_cases he : k.val < t.length
  · rw [List.getElem?_append_left (by simpa using he)]
    exact ht k he
  have eq : k = i := Fin.ext (by omega)
  subst k
  rw [List.getElem?_append_right (by simpa using hi.le)]
  simp [hi]

theorem exposure (is : List (Fin n)) (hs : is.map Fin.val = List.range' l.length is.length)
    (x : R) (y : S) (w : Fin n → G × H) (hl : agrees w l)
    (hw : ∀ j ∈ is, (P.history p q l z is x y j).obs = w j) :
    ∀ j ∈ is, ∃ t : List (G × H), t.length = j.val ∧ agrees w t ∧
      (P.history p q l z is x y j).f = P.f j t ∧
      (P.history p q l z is x y j).k = P.k j t := by
  induction is generalizing p q l with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq] at hs
    have hne (j : Fin n) (hj : j ∈ is) : j ≠ i := by
      have hm : j.val ∈ is.map Fin.val := List.mem_map_of_mem hj
      rw [hs.2,List.mem_range'] at hm
      intro he
      subst j
      omega
    have he := hw i (by simp)
    rw [history_cons,Function.update_self] at he
    have hn : agrees w (P.seen l i x y :: l) := by
      change P.seen l i x y = w i at he
      rw [he]
      exact advance hl hs.1.symm
    intro j hj
    rw [history_cons]
    rcases List.mem_cons.mp hj with h|h
    · subst j
      rw [Function.update_self]
      exact ⟨l,hs.1.symm,hl,rfl,rfl⟩
    rw [Function.update_of_ne (hne j h)]
    let a := P.leftTag l i x
    let b := P.rightTag l i y
    have ev : pairTag (G:=G) (H:=H) a b = P.seen l i x y := by
      simp [a,b,pairTag,leftTag,rightTag,seen]
    unfold after
    rw [ev]
    refine ih _ _ _ (by simpa using hs.2) hn ?_ j h
    intro k hk
    have hk' := hw k (List.mem_cons_of_mem i hk)
    rw [history_cons,Function.update_of_ne (hne k hk)] at hk'
    unfold after at hk'
    rw [ev] at hk'
    exact hk'
end Policy
open Lean in
run_cmd do
  for n in #[``Policy.agrees, ``Policy.advance, ``Policy.exposure] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
