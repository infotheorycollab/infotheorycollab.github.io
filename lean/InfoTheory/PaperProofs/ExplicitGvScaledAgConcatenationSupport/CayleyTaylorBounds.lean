import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic
import Lean.Util.CollectAxioms

/-! Taylor truncation with explicit precision and a polynomial term count. -/

open Finset NormedSpace
open scoped BigOperators

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

private theorem exp_remainder_factorial {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.exp x - (∑ j ∈ range n, x ^ j / (j.factorial : ℝ)) ≤
      (x ^ n / (n.factorial : ℝ)) * Real.exp x := by
  let term := fun j : ℕ => x ^ j / (j.factorial : ℝ)
  have hSum : HasSum term (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact expSeries_div_hasSum_exp x
  have hTail : Summable fun j => term (j + n) :=
    (summable_nat_add_iff n).mpr hSum.summable
  have hBound (j : ℕ) : term (j + n) ≤ term n * term j := by
    have hFact : (j.factorial : ℝ) * (n.factorial : ℝ) ≤ ((j + n).factorial : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add j n)
    have hPos : (0 : ℝ) < (j.factorial : ℝ) * (n.factorial : ℝ) := by positivity
    dsimp only [term]
    rw [pow_add, div_mul_div_comm, mul_comm (x ^ n), mul_comm (n.factorial : ℝ)]
    exact div_le_div_of_nonneg_left (by positivity) hPos hFact
  have h := hTail.tsum_le_tsum hBound (hSum.summable.mul_left (term n))
  rw [hSum.summable.tsum_mul_left, hSum.tsum_eq] at h
  have hSplit := hSum.summable.sum_add_tsum_nat_add n
  rw [hSum.tsum_eq] at hSplit
  linarith only [h, hSplit]

/-- An even truncation at twice `halfTerms` certifies the desired binary precision. -/
theorem cayley_exp_taylor_error {z : ℂ} {bound halfTerms bits : ℕ}
    (hz : ‖z‖ ≤ (bound : ℝ)) (hSquare : 2 * bound ^ 2 ≤ halfTerms)
    (hBits : 2 * bound + bits ≤ halfTerms) :
    ‖Complex.exp z - (∑ j ∈ range (2 * halfTerms), z ^ j / (j.factorial : ℂ))‖ ≤
      ((2 : ℝ) ^ bits)⁻¹ := by
  have hNorm := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum z (2 * halfTerms)
  refine hNorm.trans ((exp_remainder_factorial (norm_nonneg z) _).trans ?_)
  have hFactNat : halfTerms ^ halfTerms ≤ (2 * halfTerms).factorial := by
    rw [two_mul]
    calc
      _ ≤ (halfTerms + 1) ^ halfTerms := Nat.pow_le_pow_left (Nat.le_succ _) _
      _ ≤ halfTerms.factorial * (halfTerms + 1) ^ halfTerms := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
      _ ≤ _ := Nat.factorial_mul_pow_le_factorial
  have hFraction : ‖z‖ ^ (2 * halfTerms) / ((2 * halfTerms).factorial : ℝ) ≤
      ((2 : ℝ) ^ halfTerms)⁻¹ := by
    have hSq : 2 * ‖z‖ ^ 2 ≤ (halfTerms : ℝ) := by
      calc
        _ ≤ 2 * (bound : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz _) (by norm_num)
        _ ≤ _ := by exact_mod_cast hSquare
    have hPow := pow_le_pow_left₀ (show 0 ≤ 2 * ‖z‖ ^ 2 by positivity) hSq halfTerms
    have hFact : (halfTerms : ℝ) ^ halfTerms ≤ ((2 * halfTerms).factorial : ℝ) := by exact_mod_cast hFactNat
    rw [div_le_iff₀ (show 0 < ((2 * halfTerms).factorial : ℝ) by positivity)]
    apply (le_inv_mul_iff₀ (show 0 < (2 : ℝ) ^ halfTerms by positivity)).mpr
    simpa only [mul_pow, ← pow_mul] using hPow.trans hFact
  have hMagnitude : Real.exp ‖z‖ ≤ (2 : ℝ) ^ (2 * bound) := by
    calc
      _ ≤ Real.exp (bound : ℝ) := Real.exp_le_exp.mpr hz
      _ = (Real.exp 1) ^ bound := by simpa only [mul_one] using Real.exp_nat_mul 1 bound
      _ ≤ (4 : ℝ) ^ bound := pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_three.le.trans (by norm_num)) _
      _ = _ := by rw [pow_mul]; norm_num
  calc
    _ ≤ ((2 : ℝ) ^ halfTerms)⁻¹ * (2 : ℝ) ^ (2 * bound) := by
      exact mul_le_mul hFraction hMagnitude (Real.exp_pos _).le (by positivity)
    _ ≤ _ := by
      apply (inv_mul_le_iff₀ (show 0 < (2 : ℝ) ^ halfTerms by positivity)).mpr
      rw [← div_eq_mul_inv, le_div_iff₀ (show 0 < (2 : ℝ) ^ bits by positivity), ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) hBits

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  let axioms ← collectAxioms ``cayley_exp_taylor_error
  unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "Unexpected axioms for cayley_exp_taylor_error: {axioms}"
