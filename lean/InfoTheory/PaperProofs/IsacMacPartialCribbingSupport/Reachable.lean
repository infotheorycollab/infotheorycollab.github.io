import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Visit
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.TestMass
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

def valid (x : R) (y : S) (v : Node R S X Y G H) :=
  v.obs = (P.g (v.f x),P.h (v.k y)) ∧ 0 < v.px.pmf (v.f x) ∧ 0 < v.py.pmf (v.k y)

theorem next_positive {j : ℕ} (f : R → Fin j) {x : R} (hx : 0 < p.pmf x) :
    0 < (Observe.posterior p f (f x)).pmf x := by
  have h := Observe.mass p f (f x) x
  simp only [ite_true] at h
  exact pos_of_mul_pos_right (hx.trans_eq h.symm) ((p.map f).nonneg _)

theorem valid_path (is : List (Fin n)) {x : R} {y : S} (hx : 0 < p.pmf x) (hy : 0 < q.pmf y)
    (j : Fin n) (hj : j ∈ is) :
    P.valid x y (P.history p q l z is x y j) := by
  induction is generalizing p q l with
  | nil => simp at hj
  | cons i is ih =>
    rw [history_cons]
    by_cases e : j = i
    · subst j
      rw [Function.update_self]
      exact ⟨rfl,hx.trans_le (Decode.side_lower p (P.f i l) x),
        hy.trans_le (Decode.side_lower q (P.k i l) y)⟩
    rw [Function.update_of_ne e]
    exact ih _ _ _ (next_positive p (P.leftTag l i) hx) (next_positive q (P.rightTag l i) hy)
      ((List.mem_cons.mp hj).resolve_left e)
end Policy
open Lean in
run_cmd do
  for n in #[``Policy.valid, ``Policy.next_positive, ``Policy.valid_path] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
