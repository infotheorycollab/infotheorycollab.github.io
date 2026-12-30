import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Blocks
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Shift

/-! Expectations of a moving finite context under a stationary law. -/
noncomputable section
open Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
open Context

def lastState (M : ℕ) (w : List Bool) : Word M :=
  w.foldl shift (fun _ => false)

variable {M : ℕ}

theorem lastState_append (u : List Bool) (y : Word M) :
    lastState M (u ++ List.ofFn y) = y := by
  rw [lastState, List.foldl_append]
  apply List.ofFn_injective
  rw [shift_word]
  have he (x : Word M) : (List.ofFn x ++ List.ofFn y).drop (List.ofFn y).length =
      List.ofFn y := by
    rw [show (List.ofFn y).length = (List.ofFn x).length by simp, List.drop_left]
  exact he _

theorem sum_snoc (n : ℕ) (f : Law) :
    (∑ x : Word (n+1), f (List.ofFn x)) =
    ∑ y : Word n, (f (List.ofFn y ++ [false]) + f (List.ofFn y ++ [true])) := by
  let e : Bool × Word n ≃ Word (n+1) := Fin.snocEquiv (fun _ => Bool)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool, sum_add_distrib, add_comm]
  have he (b : Bool) (x : Word n) : List.ofFn (e (b,x)) = List.ofFn x ++ [b] := by
    rw [List.ofFn_succ']
    simp [e,List.concat_eq_append]
  simp_rw [he]

namespace StationaryLaw
variable (X : StationaryLaw)

def mean (V : Word M → ℝ) := ∑ i, X.prob (List.ofFn i) * V i

theorem last_mean (V : Word M → ℝ) (m : ℕ) (hm : M ≤ m) :
    (∑ x : Word m, X.prob (List.ofFn x) * V (lastState M (List.ofFn x))) = X.mean V := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm, sum_join (fun u => X.prob u * V (lastState M u)), sum_comm]
  simp_rw [lastState_append, ← sum_mul, marginal_left]
  rfl

theorem next_mean (V : Word M → ℝ) (m n : ℕ) (hm : M ≤ m) :
    (∑ x : Word m, ∑ y : Word n,
      X.prob (List.ofFn x ++ List.ofFn y) *
      V (lastState M (List.ofFn x ++ List.ofFn y))) = X.mean V := by
  rw [← sum_join (fun u => X.prob u * V (lastState M u)), last_mean _ _ _ (by omega)]

theorem add_site (n : ℕ) (u : List Bool) (f : Law) :
    (∑ y : Word (n+1), X.prob (u ++ List.ofFn y) * f ((List.ofFn y).take n)) =
    ∑ y : Word n, X.prob (u ++ List.ofFn y) * f (List.ofFn y) := by
  rw [sum_snoc n (fun z => X.prob (u ++ z) * f (z.take n))]
  refine sum_congr rfl fun x _ => ?_
  have he (b : Bool) : (List.ofFn x ++ [b]).take n = List.ofFn x := by
    simpa using List.take_left (l₁ := List.ofFn x) (l₂ := [b])
  rw [he, he, ← add_mul, ← List.append_assoc, ← List.append_assoc, (X.consistent.2 _).2]

end StationaryLaw

open Lean in
run_cmd do
  for nm in #[``lastState_append, ``sum_snoc, ``StationaryLaw.last_mean,
      ``StationaryLaw.next_mean, ``StationaryLaw.add_site] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
