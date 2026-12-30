import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Certified Rational Bounds for `log 2`, `log 3`, `log 5`

Proves tight rational interval bounds on `Real.log 2`, `Real.log 3`, and `Real.log 5`
from Mathlib's `Real.log_two_gt_d9` / `Real.log_two_lt_d9` and the 4-term Taylor series
of `log((1 + x) / (1 - x))` at `x = 1/5` (`3/2`) and `x = 1/9` (`5/4`).
-/

noncomputable section

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- For `x ∈ (0, 1)`, `2 * (x + x^3/3 + x^5/5 + x^7/7) ≤ log((1 + x) / (1 - x))`
    and `log((1 + x) / (1 - x)) ≤ 2 * (x + x^3/3 + x^5/5 + x^7/7 + x^9 / (9 * (1 - x^2)))`. -/
theorem log_one_add_div_one_sub_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7) ≤ Real.log ((1 + x) / (1 - x)) ∧
    Real.log ((1 + x) / (1 - x)) ≤
      2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + x ^ 9 / (9 * (1 - x ^ 2))) := by
  have hd_log : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt (fun u : ℝ => Real.log ((1 + u) / (1 - u))) (2 / (1 - t ^ 2)) t := by
    intro t ht
    have h1p : 0 < 1 + t := by linarith [ht.1]
    have h1m : 0 < 1 - t := by linarith [ht.2, hx1]
    have hd1 : HasDerivAt (fun u : ℝ => 1 + u) 1 t := (hasDerivAt_id t).const_add 1
    have hd2 : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have hdiv : HasDerivAt (fun u : ℝ => (1 + u) / (1 - u))
        ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) t := hd1.div hd2 h1m.ne'
    have hlog := hdiv.log (div_pos h1p h1m).ne'
    convert hlog using 1
    have hden : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2, hx1]
    field_simp [h1p.ne', h1m.ne', hden]
    ring
  have hlow_deriv : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt (fun u : ℝ => Real.log ((1 + u) / (1 - u)) -
          2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7))
        (2 * t ^ 8 / (1 - t ^ 2)) t := by
    intro t ht
    have hp : HasDerivAt (fun u : ℝ => 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7))
        (2 * (1 + t ^ 2 + t ^ 4 + t ^ 6)) t := by
      have h1 : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id t
      have h3 : HasDerivAt (fun u : ℝ => u ^ 3 / 3) (t ^ 2) t := by
        convert (hasDerivAt_pow 3 t).div_const 3 using 1; ring
      have h5 : HasDerivAt (fun u : ℝ => u ^ 5 / 5) (t ^ 4) t := by
        convert (hasDerivAt_pow 5 t).div_const 5 using 1; ring
      have h7 : HasDerivAt (fun u : ℝ => u ^ 7 / 7) (t ^ 6) t := by
        convert (hasDerivAt_pow 7 t).div_const 7 using 1; ring
      exact (((h1.add h3).add h5).add h7).const_mul 2
    have hsub := (hd_log t ht).sub hp
    convert hsub using 1
    have hden : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2, hx1]
    field_simp [hden]
    ring
  have hlow_mono : MonotoneOn (fun u : ℝ => Real.log ((1 + u) / (1 - u)) -
      2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7)) (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · exact fun t ht => (hlow_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hlow_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hlow_deriv t ht').deriv]
      have hden : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2, hx1]
      positivity
  have hlow : 2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7) ≤ Real.log ((1 + x) / (1 - x)) := by
    have h := hlow_mono (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
    simp at h
    linarith
  -- Upper bound: compare derivative `2 * t^8 / (1 - t^2) ≤ 2 * t^8 / (1 - x^2)` on `[0, x]`!
  have hup_deriv : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt (fun u : ℝ => 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 +
          u ^ 9 / (9 * (1 - x ^ 2))) - Real.log ((1 + u) / (1 - u)))
        (2 * t ^ 8 * (1 / (1 - x ^ 2) - 1 / (1 - t ^ 2))) t := by
    intro t ht
    have h9 : HasDerivAt (fun u : ℝ => 2 * (u ^ 9 / (9 * (1 - x ^ 2))))
        (2 * t ^ 8 / (1 - x ^ 2)) t := by
      have h := ((hasDerivAt_pow 9 t).div_const (9 * (1 - x ^ 2))).const_mul 2
      convert h using 1
      have hdenx : 1 - x ^ 2 ≠ 0 := by nlinarith [hx0, hx1]
      norm_num
      field_simp [hdenx]
    have hsub := h9.sub (hlow_deriv t ht)
    have heq : (fun u : ℝ => 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 +
          u ^ 9 / (9 * (1 - x ^ 2))) - Real.log ((1 + u) / (1 - u))) =
        (fun u : ℝ => 2 * (u ^ 9 / (9 * (1 - x ^ 2))) -
          (Real.log ((1 + u) / (1 - u)) - 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7))) := by
      ext u; ring
    rw [heq]
    convert hsub using 1
    ring
  have hup_mono : MonotoneOn (fun u : ℝ => 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 +
      u ^ 9 / (9 * (1 - x ^ 2))) - Real.log ((1 + u) / (1 - u))) (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · exact fun t ht => (hup_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hup_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hup_deriv t ht').deriv]
      apply mul_nonneg (by positivity)
      rw [sub_nonneg]
      apply one_div_le_one_div_of_le (by nlinarith [hx0, hx1])
      nlinarith [ht'.1, ht'.2]
  have hup : Real.log ((1 + x) / (1 - x)) ≤
      2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + x ^ 9 / (9 * (1 - x ^ 2))) := by
    have h := hup_mono (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
    simp at h
    linarith
  exact ⟨hlow, hup⟩

/-- Tight rational bounds on `Real.log (3 / 2)`: `0.4054649 < log(3/2) < 0.4054652`. -/
theorem log_three_halves_bounds :
    (0.4054649 : ℝ) < Real.log (3 / 2 : ℝ) ∧ Real.log (3 / 2 : ℝ) < (0.4054652 : ℝ) := by
  have h := log_one_add_div_one_sub_bounds (x := (1 / 5 : ℝ)) (by norm_num) (by norm_num)
  have heq : (1 + (1 / 5 : ℝ)) / (1 - 1 / 5) = 3 / 2 := by norm_num
  rw [heq] at h
  norm_num at h
  constructor <;> linarith [h.1, h.2]

/-- Tight rational bounds on `Real.log 3`: `1.0986120 < log 3 < 1.0986124`. -/
theorem log_three_bounds :
    (1.0986120 : ℝ) < Real.log 3 ∧ Real.log 3 < (1.0986124 : ℝ) := by
  have h3 : Real.log 3 = Real.log 2 + Real.log (3 / 2 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  rw [h3]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9,
    log_three_halves_bounds.1, log_three_halves_bounds.2]

/-- Tight rational bounds on `Real.log (5 / 4)`: `0.2231435 < log(5/4) < 0.2231436`. -/
theorem log_five_fourths_bounds :
    (0.2231435 : ℝ) < Real.log (5 / 4 : ℝ) ∧ Real.log (5 / 4 : ℝ) < (0.2231436 : ℝ) := by
  have h := log_one_add_div_one_sub_bounds (x := (1 / 9 : ℝ)) (by norm_num) (by norm_num)
  have heq : (1 + (1 / 9 : ℝ)) / (1 - 1 / 9) = 5 / 4 := by norm_num
  rw [heq] at h
  norm_num at h
  constructor <;> linarith [h.1, h.2]

/-- Tight rational bounds on `Real.log 5`: `1.6094378 < log 5 < 1.6094380`. -/
theorem log_five_bounds :
    (1.6094378 : ℝ) < Real.log 5 ∧ Real.log 5 < (1.6094380 : ℝ) := by
  have h5 : Real.log 5 = 2 * Real.log 2 + Real.log (5 / 4 : ℝ) := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    rw [← h4, ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  rw [h5]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9,
    log_five_fourths_bounds.1, log_five_fourths_bounds.2]

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
