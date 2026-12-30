import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.EntropyScale
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Rational enclosures for the entropy tilt and for the normalization constant. -/

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- A lower rational approximation to `log 2` from the odd logarithm series at `1/3`. -/
def logTwoPartial (terms : ℕ) : ℚ :=
  2 * ∑ j ∈ range terms, (1 / 3 : ℚ) ^ (2 * j + 1) / (2 * (j : ℚ) + 1)

theorem logTwoPartial_bounds (terms : ℕ) :
    0 ≤ Real.log 2 - (logTwoPartial terms : ℝ) ∧
      Real.log 2 - (logTwoPartial terms : ℝ) ≤ (1 / 3 : ℝ) ^ (2 * terms) := by
  have hL := Real.sum_range_le_log_div (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num) terms
  have hU := Real.log_div_le_sum_range_add (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num) terms
  norm_num only [show (1 + (1 / 3 : ℝ)) / (1 - 1 / 3) = 2 by norm_num] at hL hU
  have hCast : (logTwoPartial terms : ℝ) =
      2 * ∑ j ∈ range terms, (1 / 3 : ℝ) ^ (2 * j + 1) / (2 * (j : ℝ) + 1) := by
    simp [logTwoPartial]
  rw [hCast]
  have hError : (1 / 3 : ℝ) ^ (2 * terms + 1) / (1 - (1 / 3 : ℝ) ^ 2) ≤
      (1 / 3 : ℝ) ^ (2 * terms) / 2 := by
    rw [pow_succ]
    norm_num
    nlinarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) (2 * terms)]
  norm_num only [show (1 - (1 / 3 : ℝ) ^ 2) = 8 / 9 by norm_num] at hError
  exact ⟨by linarith only [hL], by linarith only [hU, hError]⟩

/-- The three-term entropy polynomial evaluated in the caller's arithmetic. -/
def balanceDeficitPolynomial {R : Type*} [Field R] (t : R) : R :=
  t ^ 2 / 2 + t ^ 4 / 12 + t ^ 6 / 30

/-- Integrating the third partial sum of the log ratio gives a one-sided enclosure. -/
theorem balanceDeficitPolynomial_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    balanceDeficitPolynomial t ≤ balanceDeficit t ∧
      balanceDeficit t ≤ balanceDeficitPolynomial t + t ^ 8 / 6 := by
  let low := fun x : ℝ => balanceDeficit x - balanceDeficitPolynomial x
  let high := fun x : ℝ => balanceDeficitPolynomial x + x ^ 8 / 6 - balanceDeficit x
  let prime := fun x : ℝ => x + x ^ 3 / 3 + x ^ 5 / 5
  have hPoly (x : ℝ) : HasDerivAt balanceDeficitPolynomial (prime x) x := by
    have h := ((((hasDerivAt_id x).pow 2).div_const 2).add
      (((hasDerivAt_id x).pow 4).div_const 12)).add (((hasDerivAt_id x).pow 6).div_const 30)
    convert h using 1
    · rfl
    · dsimp only [prime]
      norm_num <;> ring
  have hLog (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
      prime x ≤ thetaParam x / 2 ∧ thetaParam x / 2 ≤ prime x + (4 / 3 : ℝ) * x ^ 7 := by
    have hx1 : x < 1 := hx.2.trans_lt (by norm_num)
    have hL := Real.sum_range_le_log_div hx.1 hx1 3
    have hU := Real.log_div_le_sum_range_add hx.1 hx1 3
    have hS : (∑ j ∈ range 3, x ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) = prime x := by
      norm_num [Finset.sum_range_succ, prime]
    have hθ : thetaParam x / 2 = 1 / 2 * Real.log ((1 + x) / (1 - x)) := by
      rw [thetaParam, zParam, one_div_div]
      ring
    rw [hS] at hL hU
    rw [hθ]
    have hxSq : x ^ 2 ≤ 1 / 4 := (pow_le_pow_left₀ hx.1 hx.2 2).trans_eq (by norm_num)
    have hFrac : x ^ 7 / (1 - x ^ 2) ≤ (4 / 3 : ℝ) * x ^ 7 := by
      rw [div_le_iff₀ (by linarith only [hxSq] : 0 < 1 - x ^ 2)]
      nlinarith only [mul_nonneg (show 0 ≤ 1 / 4 - x ^ 2 by linarith only [hxSq]) (pow_nonneg hx.1 7)]
    exact ⟨hL, hU.trans (add_le_add_right hFrac _)⟩
  have hLow (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
      HasDerivAt low (thetaParam x / 2 - prime x) x :=
    (hasDerivAt_balanceDeficit (by linarith only [hx.1]) (by linarith only [hx.2])).sub (hPoly x)
  have hHigh (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
      HasDerivAt high (prime x + (4 / 3 : ℝ) * x ^ 7 - thetaParam x / 2) x := by
    have h := ((hPoly x).add (((hasDerivAt_id x).pow 8).div_const 6)).sub
      (hasDerivAt_balanceDeficit (by linarith only [hx.1]) (by linarith only [hx.2]))
    convert h using 1
    · rfl
    · norm_num <;> ring
  have hMonoLow := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) (1 / 2))
    (fun x hx => (hLow x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hLow x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(hLow x (interior_subset hx)).deriv]; exact sub_nonneg.mpr (hLog x (interior_subset hx)).1)
  have hMonoHigh := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) (1 / 2))
    (fun x hx => (hHigh x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hHigh x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(hHigh x (interior_subset hx)).deriv]; exact sub_nonneg.mpr (hLog x (interior_subset hx)).2)
  have hZero : (0 : ℝ) ∈ Set.Icc 0 (1 / 2) := ⟨le_rfl, by norm_num⟩
  have hLowBound := hMonoLow hZero ⟨ht0, ht1⟩ ht0
  have hHighBound := hMonoHigh hZero ⟨ht0, ht1⟩ ht0
  have hD0 : balanceDeficit 0 = 0 := by simp [balanceDeficit, one_div]
  have hP0 : balanceDeficitPolynomial (0 : ℝ) = 0 := by norm_num [balanceDeficitPolynomial]
  simp only [low, high, hD0, hP0, sub_zero, zero_pow (by decide : 8 ≠ 0), zero_div, add_zero] at hLowBound hHighBound
  constructor <;> linarith only [hLowBound, hHighBound]

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``logTwoPartial_bounds, ``balanceDeficitPolynomial_bounds] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
