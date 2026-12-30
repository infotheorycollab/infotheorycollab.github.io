import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds

open Real

theorem flag_angle :
    12 * arctan ((2 - √3) / (3 + 2*√2)) = 3*arccos (1/3) - π := by
  have h2 := sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h3 := sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have p2 : 0 < √2 := by positivity
  have p3 : 0 < √3 := by positivity
  have p := pi_pos
  let a := √3 - √2
  let b := 2 - √3
  have pa : 0 < a := by unfold a; nlinarith
  have pb : 0 < b := by unfold b; nlinarith
  have ua : a*a < 1 := by
    have : a < 1 := by unfold a; nlinarith
    nlinarith
  have ub : b*b < 1 := by
    have : b < 1 := by unfold b; nlinarith
    nlinarith
  have ea : arctan a + arctan a = arctan (1 / √2) := by
    rw [arctan_add ua]
    congr 1
    rw [div_eq_div_iff (by linarith) p2.ne']
    unfold a
    nlinarith
  have eb : arctan b + arctan b = π / 6 := by
    rw [arctan_add ub, ← arctan_tan (x := π/6) (by linarith) (by linarith), tan_pi_div_six]
    congr 1
    rw [div_eq_div_iff (by linarith) p3.ne']
    unfold b
    nlinarith
  have ec : arccos (1/3) = 2*arctan (1/√2) := by
    have lo := arctan_nonneg.mpr (show (0:ℝ) ≤ 1/√2 by positivity)
    have hi := arctan_lt_pi_div_two (1/√2)
    have eq : cos (2*arctan (1/√2)) = 1/3 := by
      rw [cos_two_mul, cos_arctan, div_pow, sq_sqrt (by positivity), div_pow, h2]
      norm_num
    exact eq ▸ arccos_cos (by linarith : 0 ≤ 2*arctan (1/√2)) (by linarith)
  have ed : arctan a - arctan b = arctan (b / (3 + 2*√2)) := by
    rw [sub_eq_add_neg, ← arctan_neg, arctan_add (by nlinarith [mul_pos pa pb])]
    congr 1
    rw [div_eq_div_iff (by nlinarith [mul_pos pa pb]) (by positivity)]
    unfold a b
    linear_combination -2 * h2 + (√2 - √3 + 4) * h3
  change 12 * arctan (b / (3 + 2*√2)) = _
  linarith

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
