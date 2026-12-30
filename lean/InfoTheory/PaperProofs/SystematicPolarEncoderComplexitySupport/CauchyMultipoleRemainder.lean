import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite evaluation of the square-truncated bivariate Cauchy expansion. -/

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- A rectangular Taylor truncation, enumerated by total degree. -/
def squareMultipolePolynomial (p : ℕ) (a b : ℂ) : ℂ :=
  ∑ n ∈ range (2 * p), ∑ r ∈ range (n + 1),
    if r < p ∧ n - r < p then a ^ r * b ^ (n - r) * (n.choose r : ℂ) else 0

private def omittedMultipoleDegree (p n : ℕ) (a b : ℂ) : ℂ :=
  ∑ r ∈ range (n + 1),
    if r < p ∧ n - r < p then 0 else a ^ r * b ^ (n - r) * (n.choose r : ℂ)

private theorem omittedMultipoleDegree_eq_zero {p n : ℕ} (h : n < p) (a b : ℂ) :
    omittedMultipoleDegree p n a b = 0 := by
  unfold omittedMultipoleDegree
  apply Finset.sum_eq_zero
  intro r hr
  have hr' : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  exact ite_eq_left ⟨hr'.trans_lt h, (Nat.sub_le n r).trans_lt h⟩

private theorem omittedMultipoleDegree_norm_le (p n : ℕ) (a b : ℂ) :
    ‖omittedMultipoleDegree p n a b‖ ≤ (‖a‖ + ‖b‖) ^ n := by
  unfold omittedMultipoleDegree
  rw [add_pow]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro r _
  split_ifs
  · rw [norm_zero]
    positivity
  · simp only [norm_mul, norm_pow, Complex.norm_natCast, le_refl]

/-- A finite geometric sum through total degree 2p−1 separates the
rectangular truncation from the omitted terms. -/
theorem squareMultipolePolynomial_norm_error (p : ℕ) (a b : ℂ) (h : ‖a‖ + ‖b‖ < 1) :
    ‖(1 - (a + b))⁻¹ - squareMultipolePolynomial p a b‖ ≤
      (‖a‖ + ‖b‖) ^ p / (1 - (‖a‖ + ‖b‖)) := by
  let ρ := ‖a‖ + ‖b‖
  let z := a + b
  have hρ₀ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hDen : 0 < 1 - ρ := sub_pos.mpr h
  have hz : ‖z‖ ≤ ρ := norm_add_le a b
  have hzDen : 1 - ρ ≤ ‖1 - z‖ := by
    have h' := norm_sub_norm_le (1 : ℂ) z
    simp only [norm_one] at h'
    linarith
  have hz₀ : (1 : ℂ) - z ≠ 0 := norm_pos_iff.mp (hDen.trans_le hzDen)
  have hSplit :
      (∑ n ∈ range (2 * p), z ^ n) = squareMultipolePolynomial p a b +
        ∑ n ∈ range (2 * p), omittedMultipoleDegree p n a b := by
    rw [squareMultipolePolynomial, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    rw [show z = a + b from rfl, add_pow, omittedMultipoleDegree, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : r < p ∧ n - r < p <;> simp [hr]
  have hRemainder :
      (1 - z)⁻¹ - (∑ n ∈ range (2 * p), z ^ n) = z ^ (2 * p) / (1 - z) := by
    apply (eq_div_iff hz₀).mpr
    rw [sub_mul, inv_mul_cancel₀ hz₀, geom_sum_mul_neg]
    ring
  have hFiniteNorm :
      ‖∑ n ∈ range (2 * p), omittedMultipoleDegree p n a b‖ ≤
        ∑ n ∈ Ico p (2 * p), ρ ^ n := by
    refine (norm_sum_le _ _).trans ?_
    have hSub : Ico p (2 * p) ⊆ range (2 * p) :=
      fun n hn => Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2
    have hs : (∑ n ∈ range (2 * p), ‖omittedMultipoleDegree p n a b‖) =
        ∑ n ∈ Ico p (2 * p), ‖omittedMultipoleDegree p n a b‖ := by
      symm
      apply Finset.sum_subset hSub
      intro n hn hn'
      have hnp : n < p := lt_of_not_ge fun hle =>
        hn' (Finset.mem_Ico.mpr ⟨hle, Finset.mem_range.mp hn⟩)
      rw [omittedMultipoleDegree_eq_zero hnp, norm_zero]
    rw [hs]
    exact Finset.sum_le_sum fun n _ => omittedMultipoleDegree_norm_le p n a b
  have hTailNorm : ‖z ^ (2 * p) / (1 - z)‖ ≤ ρ ^ (2 * p) / (1 - ρ) := by
    rw [norm_div, norm_pow]
    calc
      _ ≤ ρ ^ (2 * p) / ‖1 - z‖ :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz _) (norm_nonneg _)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hDen hzDen
  have hFiniteSum : (∑ n ∈ Ico p (2 * p), ρ ^ n) = (ρ ^ p - ρ ^ (2 * p)) / (1 - ρ) := by
    rw [Finset.sum_Ico_eq_sub _ (by omega : p ≤ 2 * p)]
    apply (eq_div_iff hDen.ne').mpr
    rw [sub_mul, geom_sum_mul_neg, geom_sum_mul_neg]
    ring
  change ‖(1 - z)⁻¹ - squareMultipolePolynomial p a b‖ ≤ ρ ^ p / (1 - ρ)
  have he : (1 - z)⁻¹ - squareMultipolePolynomial p a b =
      z ^ (2 * p) / (1 - z) + (∑ n ∈ range (2 * p), omittedMultipoleDegree p n a b) := by
    rw [← hRemainder, hSplit]
    ring
  rw [he]
  calc
    _ ≤ ‖z ^ (2 * p) / (1 - z)‖ + ‖∑ n ∈ range (2 * p), omittedMultipoleDegree p n a b‖ :=
      norm_add_le _ _
    _ ≤ ρ ^ (2 * p) / (1 - ρ) + ∑ n ∈ Ico p (2 * p), ρ ^ n := add_le_add hTailNorm hFiniteNorm
    _ = _ := by rw [hFiniteSum, ← add_div]; ring

/-- The bivariate expansion of the kernel, evaluated at the two box offsets. -/
noncomputable def squareMultipoleKernel (p : ℕ) (D u v : ℂ) : ℂ :=
  D⁻¹ * squareMultipolePolynomial p (-u / D) (v / D)

/-- The printed contraction ratio gives the geometric remainder for the
square truncation on one well-separated pair of boxes. -/
theorem squareMultipoleKernel_remainder (p : ℕ) (D u v : ℂ) (hD : D ≠ 0)
    (h : (‖u‖ + ‖v‖) / ‖D‖ ≤ (3 / 5 : ℝ)) :
    ‖(D + u - v)⁻¹ - squareMultipoleKernel p D u v‖ ≤
      (3 / 5 : ℝ) ^ p / (‖D‖ * (2 / 5 : ℝ)) := by
  let a := -u / D
  let b := v / D
  have hρ : ‖a‖ + ‖b‖ ≤ (3 / 5 : ℝ) := by
    simpa only [a, b, norm_div, norm_neg, ← add_div] using h
  have hh := squareMultipolePolynomial_norm_error p a b (hρ.trans_lt (by norm_num))
  have hFactor : D + u - v = D * (1 - (a + b)) := by
    dsimp only [a, b]
    field_simp [hD]
    ring
  have hGap : (2 / 5 : ℝ) ≤ 1 - (‖a‖ + ‖b‖) := by linarith
  have hBound : (‖a‖ + ‖b‖) ^ p / (1 - (‖a‖ + ‖b‖)) ≤ (3 / 5 : ℝ) ^ p / (2 / 5 : ℝ) := by
    calc
      _ ≤ (3 / 5 : ℝ) ^ p / (1 - (‖a‖ + ‖b‖)) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hρ _) (by linarith)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by norm_num) hGap
  rw [hFactor, mul_inv_rev, mul_comm _ D⁻¹]
  change ‖D⁻¹ * (1 - (a + b))⁻¹ - D⁻¹ * squareMultipolePolynomial p a b‖ ≤ _
  rw [← mul_sub, norm_mul, norm_inv]
  calc
    _ ≤ ‖D‖⁻¹ * ((3 / 5 : ℝ) ^ p / (2 / 5 : ℝ)) :=
      mul_le_mul_of_nonneg_left (hh.trans hBound) (by positivity)
    _ = _ := by field_simp [norm_ne_zero_iff.mpr hD]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
