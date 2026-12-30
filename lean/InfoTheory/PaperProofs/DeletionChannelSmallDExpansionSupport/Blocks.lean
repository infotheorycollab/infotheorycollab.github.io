import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Laws
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Forest
import Mathlib.Data.List.OfFn

/-! Finite marginal identities for a stationary binary cylinder law. -/
noncomputable section
open Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

def joinEquiv (m n : ℕ) : Word m × Word n ≃ Word (m+n) where
  toFun xy := Fin.append xy.1 xy.2
  invFun x := (fun i => x (Fin.castAdd n i),fun i => x (Fin.natAdd m i))
  left_inv xy := by simp [Fin.append_left, Fin.append_right]
  right_inv _ := Fin.append_castAdd_natAdd

theorem sum_join (f : Law) (m n : ℕ) :
    (∑ x : Word (m+n), f (List.ofFn x)) =
    ∑ x : Word m, ∑ y : Word n, f (List.ofFn x ++ List.ofFn y) := by
  rw [← Equiv.sum_comp (joinEquiv m n), Fintype.sum_prod_type]
  simp [joinEquiv, List.ofFn_fin_append]

theorem sum_cons (n : ℕ) (f : Law) :
    (∑ x : Word (n+1), f (List.ofFn x)) =
    ∑ y : Word n, (f (false :: List.ofFn y) + f (true :: List.ofFn y)) := by
  let e : Bool × Word n ≃ Word (n+1) := Fin.consEquiv (fun _ => Bool)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool, sum_add_distrib, add_comm]
  simp [e]

namespace StationaryLaw

variable (X : StationaryLaw)

theorem marginal_left (n : ℕ) (u : List Bool) :
    (∑ x : Word n, X.prob (List.ofFn x ++ u)) = X.prob u := by
  induction n with
  | zero => simp [Word]
  | succ n ih =>
    rw [sum_cons n (fun z => X.prob (z ++ u))]
    simp only [List.cons_append, fun z => (X.consistent.2 z).1]
    exact ih

theorem marginal_right (n : ℕ) (u : List Bool) :
    (∑ x : Word n, X.prob (u ++ List.ofFn x)) = X.prob u := by
  induction n generalizing u with
  | zero => simp [Word]
  | succ n ih =>
    rw [sum_cons n (fun z => X.prob (u ++ z)), sum_add_distrib]
    simpa [List.append_assoc] using
      (congrArg₂ (· + ·) (ih (u ++ [false])) (ih (u ++ [true]))).trans (X.consistent.2 u).2

theorem total (n : ℕ) : (∑ x : Word n, X.prob (List.ofFn x)) = 1 := by
  simpa using (X.marginal_left n []).trans X.consistent.1

theorem atom_le (x : List Bool) : X.prob x ≤ 1 := by
  induction x with
  | nil => exact X.consistent.1.le
  | cons a x ih =>
    cases a <;> linarith [(X.consistent.2 x).1, X.nonneg (true::x), X.nonneg (false::x)]

end StationaryLaw

open Lean in
run_cmd do
  for nm in #[``sum_join, ``sum_cons, ``StationaryLaw.marginal_left,
      ``StationaryLaw.marginal_right, ``StationaryLaw.total, ``StationaryLaw.atom_le] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
