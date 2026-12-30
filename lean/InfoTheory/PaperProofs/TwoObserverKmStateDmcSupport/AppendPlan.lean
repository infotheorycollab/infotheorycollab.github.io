import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.PlanRates

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

namespace Nested
variable {G : Type} [Fintype G] [AddCommGroup G] {n m : ℕ}

def join (C : Scheme (Word G n)) (D : Scheme (Word G m)) :
    Scheme (Word G (n+m)) where
  K := C.K × D.K
  L := C.L × D.L
  code := {
    first := fun x => (C.code.first (fun i => x (Fin.castAdd m i)),
      D.code.first (fun i => x (Fin.natAdd n i)))
    aux := fun x => (C.code.aux (fun i => x (Fin.castAdd m i)),
      D.code.aux (fun i => x (Fin.natAdd n i)))
    shift := fun x => Fin.append (C.code.shift (fun i => x (Fin.castAdd m i)))
      (D.code.shift (fun i => x (Fin.natAdd n i)))
    read := fun u v => Fin.append (C.code.read u.1 v.1) (D.code.read u.2 v.2)
  }

lemma append_add (x z : Word G n) (y w : Word G m) :
    Fin.append x y + Fin.append z w = Fin.append (x+z) (y+w) := by
  funext i
  refine Fin.addCases ?_ ?_ i <;> intro j <;> simp

lemma join_win (C : Scheme (Word G n)) (D : Scheme (Word G m))
    (x z : Word G n) (y w : Word G m) :
    (join C D).code.win (Fin.append x y) (Fin.append z w) =
      C.code.win x z * D.code.win y w := by
  have h (a b : Word G n) (c d : Word G m) :
      Fin.append a c = Fin.append b d ↔ a = b ∧ c = d :=
    (Fin.appendEquiv (α:=G) n m).injective.eq_iff.trans (Iff.of_eq (Prod.mk.injEq a c b d))
  simp only [Plan.win,join,append_add,h,Fin.append_left,Fin.append_right]
  split_ifs <;> first | norm_num; done | contradiction | exact False.elim (by tauto)

lemma iid_append (ν : ProbDist G) (x : Word G n) (y : Word G m) :
    (iidDist ν (n+m)).pmf (Fin.append x y) =
      (iidDist ν n).pmf x * (iidDist ν m).pmf y := by
  simp [iidDist,Fin.prod_univ_add]

lemma uniform_append (x : Word G n) (y : Word G m) :
    (ProbDist.uniform : ProbDist (Word G (n+m))).pmf (Fin.append x y) =
      (ProbDist.uniform : ProbDist (Word G n)).pmf x *
      (ProbDist.uniform : ProbDist (Word G m)).pmf y := by
  simp [ProbDist.uniform,Word,Fintype.card_fun,pow_add,mul_comm]

lemma sum_append (f : Word G (n+m) → ℝ) (g : Word G n → ℝ) (h : Word G m → ℝ)
    (hf : ∀ x y,f (Fin.append x y) = g x * h y) :
    ∑ z,f z = (∑ x,g x) * (∑ y,h y) := by
  rw [← (Fin.appendEquiv (α:=G) n m).sum_comp,Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => hf x y

lemma join_success (C : Scheme (Word G n)) (D : Scheme (Word G m)) (ν : ProbDist G) :
    (join C D).code.success (iidDist ν (n+m)) =
      C.code.success (iidDist ν n) * D.code.success (iidDist ν m) := by
  unfold Plan.success
  apply sum_append
  intro x y
  rw [uniform_append,mul_mul_mul_comm]
  congr 1
  apply sum_append
  intro z w
  rw [iid_append,join_win,mul_mul_mul_comm]

end Nested

open Lean in
run_cmd do
  for n in #[``Nested.join_win, ``Nested.join_success] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
