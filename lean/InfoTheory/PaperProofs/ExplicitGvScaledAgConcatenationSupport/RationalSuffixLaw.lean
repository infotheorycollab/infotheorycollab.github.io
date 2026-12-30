import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.RationalSuffixExpectation
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.WalshAndCollision
import Lean.Util.CollectAxioms

/-! The rational suffix calculation agrees with averaging uniform binary words. -/

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

private theorem hammingWt_cons {n : ℕ} (a : ZMod 2) (y : Fin n → ZMod 2) :
    hammingWt (Fin.cons a y) = (if a = 0 then 0 else 1) + hammingWt y := by
  simp only [hammingWt_eq_sum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  by_cases h : a = 0 <;> simp [h]

/-- Drawing all remaining bits independently and uniformly has the exact
binomial average used by the rational conditional score. -/
theorem fairSuffixExpectation_eq_binary_average (value : ℕ → ℚ) (n weight : ℕ) :
    fairSuffixExpectation value n weight =
      (∑ y : Fin n → ZMod 2, value (weight + hammingWt y)) / (2 : ℚ) ^ n := by
  induction n generalizing weight with
  | zero =>
      simp [fairSuffixExpectation_zero, hammingWt]
  | succ n ih =>
      rw [fairSuffixExpectation_succ, ih weight, ih (weight + 1)]
      let score := fun y : Fin (n + 1) → ZMod 2 => value (weight + hammingWt y)
      let e := Fin.consEquiv (fun _ : Fin (n + 1) => ZMod 2)
      have hSum : (∑ y : Fin (n + 1) → ZMod 2, score y) =
          (∑ y : Fin n → ZMod 2, value (weight + hammingWt y)) +
          (∑ y : Fin n → ZMod 2, value (weight + 1 + hammingWt y)) := by
        rw [← e.sum_comp score, Fintype.sum_prod_type]
        change (∑ a : ZMod 2, ∑ y : Fin n → ZMod 2, score (Fin.cons a y)) = _
        rw [← (ZMod.finEquiv 2).toEquiv.sum_comp (fun a : ZMod 2 => ∑ y : Fin n → ZMod 2,
          score (Fin.cons a y)), Fin.sum_univ_two]
        simp [score, hammingWt_cons, ← Nat.add_assoc]
      change _ = (∑ y : Fin (n + 1) → ZMod 2, score y) / (2 : ℚ) ^ (n + 1)
      rw [hSum, ← add_div, pow_succ, div_div]

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  let axioms ← collectAxioms ``fairSuffixExpectation_eq_binary_average
  unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "Unexpected axioms for fairSuffixExpectation_eq_binary_average: {axioms}"
