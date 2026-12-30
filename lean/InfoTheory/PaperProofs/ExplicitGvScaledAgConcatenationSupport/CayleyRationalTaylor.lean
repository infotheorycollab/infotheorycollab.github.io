import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.CayleyTaylorBounds
import Mathlib.Analysis.Calculus.MeanValue

/-! Rational Taylor evaluators for the Cayley scores. -/

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- A common polynomial truncation length for a given argument and precision bound. -/
def cayleyTaylorHalfTerms (bound bits : ℕ) : ℕ := max (2 * bound ^ 2) (2 * bound + bits)

/-- Compute the exponential partial sum using rational arithmetic. -/
def cayleyExpPartial (x : ℚ) (halfTerms : ℕ) : ℚ :=
  ∑ j ∈ range (2 * halfTerms), x ^ j / (j.factorial : ℚ)

theorem cayleyExpPartial_error {x : ℚ} {bound bits : ℕ} (hx : |(x : ℝ)| ≤ bound) :
    |Real.exp x - (cayleyExpPartial x (cayleyTaylorHalfTerms bound bits) : ℝ)| ≤ ((2 : ℝ) ^ bits)⁻¹ := by
  let n := cayleyTaylorHalfTerms bound bits
  have h := cayley_exp_taylor_error (z := ((x : ℝ) : ℂ)) (halfTerms := n)
    (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hx) (le_max_left _ _) (le_max_right _ _)
  have hCast : (((Real.exp x - (cayleyExpPartial x n : ℝ)) : ℝ) : ℂ) =
      Complex.exp ((x : ℝ) : ℂ) - ∑ j ∈ range (2 * n), ((x : ℝ) : ℂ) ^ j / (j.factorial : ℂ) := by
    simp [cayleyExpPartial]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hCast]
  exact h

/-- Compute the even terms of the cosine series using rational arithmetic. -/
def cayleyCosPartial (x : ℚ) (halfTerms : ℕ) : ℚ :=
  ∑ j ∈ range halfTerms, (-1 : ℚ) ^ j * x ^ (2 * j) / ((2 * j).factorial : ℚ)

private theorem complexFourierPartial_re (x : ℝ) (n : ℕ) :
    (∑ j ∈ range (2 * n), (((x : ℂ) * Complex.I) ^ j / (j.factorial : ℂ))).re =
      ∑ j ∈ range n, (-1 : ℝ) ^ j * x ^ (2 * j) / ((2 * j).factorial : ℝ) := by
  let z := (x : ℂ) * Complex.I
  have hEven (j : ℕ) : z ^ (2 * j) = (((-1 : ℝ) ^ j * x ^ (2 * j) : ℝ) : ℂ) := by
    have hI : Complex.I ^ (2 * j) = (-1 : ℂ) ^ j := by rw [pow_mul, Complex.I_sq]
    simp only [z, mul_pow, hI, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
    exact mul_comm _ _
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * n.succ = 2 * n + 1 + 1 by omega, sum_range_succ, sum_range_succ,
      Complex.add_re, Complex.add_re, ih, sum_range_succ]
    change _ + (z ^ (2 * n) / ((2 * n).factorial : ℂ)).re +
      (z ^ (2 * n + 1) / ((2 * n + 1).factorial : ℂ)).re = _
    have hZre : z.re = 0 := by
      simp only [z, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        mul_zero, zero_mul, sub_zero]
    rw [pow_succ z, hEven]
    simp only [Complex.div_natCast_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      hZre, mul_zero, zero_mul, sub_zero, zero_div, add_zero]

theorem cayleyCosPartial_error {x : ℚ} {bound bits : ℕ} (hx : |(x : ℝ)| ≤ bound) :
    |Real.cos x - (cayleyCosPartial x (cayleyTaylorHalfTerms bound bits) : ℝ)| ≤ ((2 : ℝ) ^ bits)⁻¹ := by
  let n := cayleyTaylorHalfTerms bound bits
  let z := ((x : ℝ) : ℂ) * Complex.I
  have hz : ‖z‖ ≤ bound := by simpa [z, Complex.norm_mul, Real.norm_eq_abs] using hx
  have h := cayley_exp_taylor_error (z := z) (halfTerms := n) hz (le_max_left _ _) (le_max_right _ _)
  have hRe := (RCLike.abs_re_le_norm (Complex.exp z - ∑ j ∈ range (2 * n), z ^ j / (j.factorial : ℂ))).trans h
  change |(Complex.exp z - ∑ j ∈ range (2 * n), z ^ j / (j.factorial : ℂ)).re| ≤ _ at hRe
  dsimp only [z] at hRe
  rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, complexFourierPartial_re] at hRe
  simpa [cayleyCosPartial, n] using hRe

/-- An exponential evaluation error is bounded by the rounding error in its
argument times an explicit derivative bound, plus the Taylor remainder. -/
theorem cayleyExpPartial_input_error {x : ℝ} {y : ℚ} {bound bits : ℕ}
    (hx : |x| ≤ bound) (hy : |(y : ℝ)| ≤ bound) {error : ℝ} (hInput : |x - (y : ℝ)| ≤ error) :
    |(cayleyExpPartial y (cayleyTaylorHalfTerms bound bits) : ℝ) - Real.exp x| ≤
      Real.exp bound * error + ((2 : ℝ) ^ bits)⁻¹ := by
  have hxI : x ∈ Set.Icc (-(bound : ℝ)) bound := abs_le.mp hx
  have hyI : (y : ℝ) ∈ Set.Icc (-(bound : ℝ)) bound := abs_le.mp hy
  have hDerivative (z : ℝ) (hz : z ∈ Set.Icc (-(bound : ℝ)) bound) : ‖Real.exp z‖ ≤ Real.exp bound := by
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos z)] using Real.exp_le_exp.mpr hz.2
  have hMean := (convex_Icc (-(bound : ℝ)) bound).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (Real.hasDerivAt_exp z).hasDerivWithinAt) hDerivative hyI hxI
  have hExact : |Real.exp x - Real.exp y| ≤ Real.exp bound * |x - (y : ℝ)| := by
    simpa only [Real.norm_eq_abs] using hMean
  have hTaylor := cayleyExpPartial_error (bits := bits) hy
  rw [abs_sub_comm]
  exact (abs_sub_le (Real.exp x) (Real.exp y) _).trans
    (add_le_add (hExact.trans (mul_le_mul_of_nonneg_left hInput (Real.exp_pos _).le)) hTaylor)

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``cayleyExpPartial_error, ``cayleyCosPartial_error, ``cayleyExpPartial_input_error] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
