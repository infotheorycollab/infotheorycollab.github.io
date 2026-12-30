import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.KernelResults
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.IntervalCases

namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
open Set Filter Topology MeasureTheory
noncomputable section

open Real
variable {q : ℕ}

lemma log_compare {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log x - log y ≤ x/y-1 := by
  rw [← log_div hx.ne' hy.ne']
  exact log_le_sub_one_of_pos (div_pos hx hy)

lemma low_assortative (hq : 3 ≤ q) (hu : q ≤ 10) :
    ((q:ℝ)-1)/2 < 2*log q := by
  have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hl := log_le_log (by norm_num) hq'
  have h := log_compare (show (0:ℝ) < 3^2 by norm_num) (by linarith : (0:ℝ) < q)
  rw [log_pow] at h
  interval_cases q <;> norm_num at h hl ⊢ <;> linarith [log_three_gt_d9]

lemma high_assortative (hq : 11 ≤ q) :
    2*log q < ((q:ℝ)-1)/2 := by
  have hq' : (11:ℝ) ≤ q := by exact_mod_cast hq
  have h := log_compare (by linarith : (0:ℝ)<q) (show (0:ℝ)<3^2 by norm_num)
  rw [log_pow] at h
  norm_num at h
  linarith [log_three_lt_d9]

lemma low_disassortative (hq : 3 ≤ q) (hu : q ≤ 4) :
    ((q:ℝ)-1)^2 * log (q/((q:ℝ)-1)) < 2*log q := by
  interval_cases q
  · have h := log_lt_log (by norm_num) (by norm_num : ((3:ℝ)/2)^4 < 3^2)
    rw [log_pow,log_pow] at h
    norm_num at h ⊢
    linarith
  · have h := log_lt_log (by norm_num) (by norm_num : ((4:ℝ)/3)^9 < 4^2)
    rw [log_pow,log_pow] at h
    norm_num at h ⊢
    linarith

lemma high_disassortative (hq : 5 ≤ q) :
    2*log q < ((q:ℝ)-1)^2 * log (q/((q:ℝ)-1)) := by
  by_cases he : q = 5
  · subst q
    have h := log_lt_log (by norm_num) (by norm_num : (5:ℝ)^2 < (5/4)^16)
    rw [log_pow,log_pow] at h
    norm_num at h ⊢
    linarith
  have hq' : (6:ℝ) ≤ q := by exact_mod_cast (show 6 ≤ q by omega)
  have hp : (0:ℝ) < q := by linarith
  have h := log_compare hp (show (0:ℝ)<2*3 by norm_num)
  rw [log_mul (by norm_num) (by norm_num)] at h
  have h' := log_compare (by linarith : 0 < (q:ℝ)-1) hp
  have hl : 1/(q:ℝ) ≤ log (q/((q:ℝ)-1)) := by
    rw [log_div hp.ne' (by linarith)]
    rw [show ((q:ℝ)-1)/q = 1 - 1/q by field_simp] at h'
    linarith
  have hh : (q:ℝ)-2 ≤ ((q:ℝ)-1)^2 * (1/q) := by
    rw [← mul_div_assoc,le_div_iff₀ hp]; nlinarith
  exact lt_of_lt_of_le (by linarith [log_two_lt_d9,log_three_lt_d9] : 2*log q < (q:ℝ)-2)
    (hh.trans (mul_le_mul_of_nonneg_left hl (sq_nonneg _)))

end
end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
