import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! Arbitrary-precision rational Taylor certificates for cosine. -/
open Real Set
open scoped ContDiff
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- Rational Taylor coefficient for the `n`th derivative of cosine at zero. -/
def rationalCosDerivative (n : ℕ) : ℚ :=
  if n % 2 = 0 then (-1 : ℚ)^(n/2) else 0

/-- The finite rational Taylor evaluation through degree `n`. -/
def rationalCosTaylor (z : ℚ) (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n+1), rationalCosDerivative k * z^k / (k.factorial : ℚ)

/-- A rational factorial remainder, valid for either sign of the argument. -/
def rationalCosTaylorError (z : ℚ) (n : ℕ) : ℚ :=
  |z|^(n+1) / ((n+1).factorial : ℚ)

private theorem cos_iteratedDeriv_zero (n : ℕ) :
    iteratedDeriv n Real.cos 0 = (rationalCosDerivative n : ℝ) := by
  have hn : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
  rcases hn with h | h
  · conv_lhs => rw [h]
    rw [Real.iteratedDeriv_even_cos]
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply, Real.cos_zero, mul_one]
    unfold rationalCosDerivative
    rw [h]
    simp
  · conv_lhs => rw [h]
    rw [Real.iteratedDeriv_odd_cos]
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply, Real.sin_zero, mul_zero]
    unfold rationalCosDerivative
    rw [h]
    simp

/-- Arbitrarily high-order rational Taylor bounds for cosine at rational
arguments, with a factorial remainder. -/
theorem rational_cos_taylor_certificate (z : ℚ) (n : ℕ) :
    |Real.cos (z : ℝ) - (rationalCosTaylor z n : ℝ)| ≤
      (rationalCosTaylorError z n : ℝ) := by
  by_cases hz : (z : ℝ) = 0
  · have hzq : z = 0 := by exact_mod_cast hz
    subst z
    have hsum : rationalCosTaylor 0 n = 1 := by
      unfold rationalCosTaylor
      rw [Finset.sum_eq_single 0]
      · simp [rationalCosDerivative]
      · intro k hk hk0
        simp [zero_pow hk0]
      · intro hnot
        simp at hnot
    simp [hsum, rationalCosTaylorError]
  · have hneq : (0 : ℝ) ≠ (z : ℝ) := Ne.symm hz
    have hUD := uniqueDiffOn_uIcc hneq
    have ht : taylorWithinEval Real.cos n (uIcc 0 (z : ℝ)) 0 (z : ℝ) =
        (rationalCosTaylor z n : ℝ) := by
      rw [taylor_within_apply]
      unfold rationalCosTaylor
      push_cast
      apply Finset.sum_congr rfl
      intro k hk
      have hk0 : (0 : ℝ) ∈ uIcc 0 (z : ℝ) := by simp
      rw [iteratedDerivWithin_eq_iteratedDeriv hUD Real.contDiff_cos.contDiffAt hk0,
        cos_iteratedDeriv_zero]
      simp only [sub_zero, smul_eq_mul]
      ring
    obtain ⟨y,hy,hr⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hneq
      ((Real.contDiff_cos.of_le le_top).contDiffOn)
    rw [ht] at hr
    rw [hr, abs_div, abs_mul, abs_pow, abs_of_nonneg (by positivity : 0 ≤ ((n+1).factorial : ℝ))]
    have hder := Real.abs_iteratedDeriv_cos_le_one (n+1) y
    unfold rationalCosTaylorError
    push_cast
    simp only [sub_zero]
    gcongr
    exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg _) _) hder


run_cmd do
  for declaration in #[``rationalCosDerivative, ``rationalCosTaylor, ``rationalCosTaylorError,
      ``rational_cos_taylor_certificate] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
