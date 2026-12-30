import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Policy
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Fork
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

def history (is : List (Fin n)) := label (P.tree z is p q l)

def after (i : Fin n) (is : List (Fin n))
    (a : Fin (Fintype.card G)) (b : Fin (Fintype.card H)) :=
  P.tree z is (Observe.posterior p (P.leftTag l i) a)
    (Observe.posterior q (P.rightTag l i) b) (pairTag a b :: l)

def seen (i : Fin n) (x : R) (y : S) := (P.g (P.f i l x),P.h (P.k i l y))

theorem history_cons (i : Fin n) (is : List (Fin n)) (x : R) (y : S) :
    P.history p q l z (i::is) x y =
      Function.update (label (P.after p q l z i is (P.leftTag l i x) (P.rightTag l i y)) x y)
        i (P.node p q l i (P.seen l i x y)) := by
  simp only [history,tree,label,label_relabel,after,pairTag,leftTag,rightTag,
    Function.comp_apply,Equiv.symm_apply_apply,seen]

def visits (is : List (Fin n)) (F : Fin n → Node R S X Y G H → R → S → ℝ) :=
  average p q (fun x y => ∑ j ∈ is.toFinset, F j (P.history p q l z is x y j) x y)

theorem visits_cons (i : Fin n) (is : List (Fin n)) (hi : i ∉ is)
    (F : Fin n → Node R S X Y G H → R → S → ℝ) :
    P.visits p q l z (i::is) F =
      average p q (fun x y => F i (P.node p q l i (P.seen l i x y)) x y) +
      fork p q (P.leftTag l i) (P.rightTag l i) (fun a b =>
        P.visits (Observe.posterior p (P.leftTag l i) a)
          (Observe.posterior q (P.rightTag l i) b) (pairTag a b :: l) z is F) := by
  have eq (x : R) (y : S) :
      ∑ j ∈ (i::is).toFinset, F j (P.history p q l z (i::is) x y j) x y =
        F i (P.node p q l i (P.seen l i x y)) x y +
        ∑ j ∈ is.toFinset, F j
          (label (P.after p q l z i is (P.leftTag l i x) (P.rightTag l i y)) x y j) x y := by
    rw [List.toFinset_cons,sum_insert (by simpa using hi),history_cons,Function.update_self]
    congr 1
    exact sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ List.mem_toFinset.mp hj))]
  unfold visits
  simp_rw [eq]
  rw [average_add]
  exact congrArg (_ + ·) (fork_mean p q (P.leftTag l i) (P.rightTag l i) (fun a b x y =>
    ∑ j ∈ is.toFinset, F j (label (P.after p q l z i is a b) x y j) x y)).symm
end Policy
open Lean in
run_cmd do
  for n in #[``Policy.history, ``Policy.after, ``Policy.seen, ``Policy.history_cons, ``Policy.visits, ``Policy.visits_cons] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
