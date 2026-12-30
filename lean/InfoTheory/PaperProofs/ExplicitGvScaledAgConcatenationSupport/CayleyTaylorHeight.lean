import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.CayleyRationalTaylor
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.CayleyPiApprox
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinRatEncoding

/-! Polynomial bit bounds for all finite Taylor evaluations. -/

open Finset
open InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
open scoped BigOperators

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

private theorem factorial_height (n : ℕ) : BernsteinRatHeight (n.factorial : ℚ) (n * n) := by
  apply BernsteinRatHeight.natCast
  rw [pow_mul]
  exact n.factorial_le_pow.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

private theorem exp_term_height {x : ℚ} {height limit j : ℕ} (hx : BernsteinRatHeight x height) (hj : j ≤ limit) :
    BernsteinRatHeight (x ^ j / (j.factorial : ℚ)) (limit * (height + limit)) := by
  have h := (hx.pow j).div (factorial_height j)
  apply h.mono
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul hj (Nat.add_le_add_left hj _)

theorem cayleyExpPartial_height {x : ℚ} {height : ℕ} (hx : BernsteinRatHeight x height) (n : ℕ) :
    BernsteinRatHeight (cayleyExpPartial x n) (2 * n * (2 * n * (height + 2 * n) + 1)) := by
  unfold cayleyExpPartial
  simpa only [card_range] using BernsteinRatHeight.sum (range (2 * n))
    (fun j => x ^ j / (j.factorial : ℚ)) (fun j hj => exp_term_height hx (mem_range.mp hj).le)

theorem cayleyCosPartial_height {x : ℚ} {height : ℕ} (hx : BernsteinRatHeight x height) (n : ℕ) :
    BernsteinRatHeight (cayleyCosPartial x n) (n * (2 * n * (height + 2 * n) + 1)) := by
  unfold cayleyCosPartial
  have hTerm (j : ℕ) (hj : j ∈ range n) :
      BernsteinRatHeight ((-1 : ℚ) ^ j * x ^ (2 * j) / ((2 * j).factorial : ℚ)) (2 * n * (height + 2 * n)) := by
    have hSign : BernsteinRatHeight ((-1 : ℚ) ^ j) 0 := by
      simpa only [Nat.mul_zero] using BernsteinRatHeight.one.neg.pow j
    have hCore := exp_term_height hx (Nat.mul_le_mul_left 2 (mem_range.mp hj).le)
    rw [mul_div_assoc]
    simpa only [zero_add] using hSign.mul hCore
  simpa only [card_range] using BernsteinRatHeight.sum (range n) _ hTerm

theorem arctanPartial_height {x : ℚ} {height : ℕ} (hx : BernsteinRatHeight x height) (n : ℕ) :
    BernsteinRatHeight (arctanPartial x n) (n * (2 * n * (height + 1) + 1)) := by
  unfold arctanPartial
  have hTerm (j : ℕ) (hj : j ∈ range n) :
      BernsteinRatHeight ((-1 : ℚ) ^ j * x ^ (2 * j + 1) / (2 * (j : ℚ) + 1)) (2 * n * (height + 1)) := by
    have hSign : BernsteinRatHeight ((-1 : ℚ) ^ j) 0 := by
      simpa only [Nat.mul_zero] using BernsteinRatHeight.one.neg.pow j
    have hDen : BernsteinRatHeight (2 * (j : ℚ) + 1) (2 * j + 1) := by
      exact_mod_cast (BernsteinRatHeight.natCast (n := 2 * j + 1) Nat.lt_two_pow_self.le)
    have h := ((hSign.mul (hx.pow (2 * j + 1))).div hDen).mono (B' := 2 * n * (height + 1)) (by
      have hDegree : 2 * j + 1 ≤ 2 * n := by
        have hjn := mem_range.mp hj
        omega
      simpa only [zero_add, Nat.mul_add, Nat.mul_one] using Nat.mul_le_mul_right (height + 1) hDegree)
    exact h
  simpa only [card_range] using BernsteinRatHeight.sum (range n) _ hTerm

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``cayleyExpPartial_height, ``cayleyCosPartial_height, ``arctanPartial_height] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
