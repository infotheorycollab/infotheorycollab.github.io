import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.Giant

namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
open Set Filter Topology MeasureTheory
noncomputable section

open Real

lemma alpha_bound {q : ℕ} (hq : 3 ≤ q) : alphaKL q ≤ 1 / (√q + 1) := by
  have h : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hp : (0:ℝ) < q := by linarith
  have hr := sqrt_pos.mpr hp
  have he := sq_sqrt hp.le
  have ha := self_le_sinh_iff.mpr (show 0 ≤ log (√q) from log_nonneg (by nlinarith))
  rw [sinh_eq,exp_neg,exp_log hr,log_sqrt hp.le] at ha
  have h1 : log q * √q ≤ (q:ℝ)-1 := by
    have h1 := mul_le_mul_of_nonneg_right (by linarith : log q ≤ √q - (√q)⁻¹) hr.le
    rwa [sub_mul,inv_mul_cancel₀ hr.ne',← sq,he] at h1
  have h2 : (q:ℝ) * log q ≤ ((q:ℝ)-1)*√q := by
    nlinarith [mul_le_mul_of_nonneg_right h1 hr.le,
      congrArg (fun z : ℝ ↦ z * log q) he]
  have h3 : 0 < (q:ℝ)-1 := by linarith
  rw [alphaKL,div_le_div_iff₀ (pow_pos h3 2) (by positivity)]
  calc
    _ ≤ (((q:ℝ)-1)*√q - q + 1)*(√q+1) := by gcongr
    _ = _ := by nlinarith [congrArg (fun z : ℝ ↦ ((q:ℝ)-1)*z) he]

lemma delta_bounds {q : ℕ} {c : ℝ} (hq : 3 ≤ q) (hc : 0 ≤ c) (hc' : c ≤ cSym q) :
    c*q < 2 ∧ ((q:ℝ)+1)*((q:ℝ)-2)^2*(c*q)^2 < 4*q*((q:ℝ)-1) := by
  have h : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hp : (0:ℝ) < q := by linarith
  have hr := sqrt_pos.mpr hp
  have he := sq_sqrt hp.le
  have h1 : 0 < (q:ℝ)-1 := by linarith
  have h2 : 0 < (q:ℝ)-2 := by linarith
  have hb : c*q*((q:ℝ)-1) ≤ 2*√q := by
    rw [cSym,le_div_iff₀ h1] at hc'
    have hl := (alpha_bound hq).trans (one_div_le_one_div_of_le hr (by linarith))
    have hc'' : c*((q:ℝ)-1)*√q ≤ 2 := by
      rw [← le_div_iff₀ hr]; exact hc'.trans (by rw [div_eq_mul_one_div (2:ℝ)]; exact mul_le_mul_of_nonneg_left hl (by norm_num))
    nlinarith [mul_le_mul_of_nonneg_right hc'' hr.le,
      congrArg (fun z : ℝ ↦ c*((q:ℝ)-1)*z) he]
  constructor
  · apply lt_of_mul_lt_mul_right _ h1.le
    exact hb.trans_lt (by nlinarith [sq_nonneg ((q:ℝ)-3)])
  apply lt_of_mul_lt_mul_right _ (sq_nonneg ((q:ℝ)-1))
  have hh : ((q:ℝ)+1)*((q:ℝ)-2)^2 < ((q:ℝ)-1)^3 := by nlinarith
  have hs : (c*q*((q:ℝ)-1))^2 ≤ 4*q := by
    nlinarith [pow_le_pow_left₀ (by positivity) hb 2]
  nlinarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ ((q:ℝ)+1)*((q:ℝ)-2)^2 by positivity),
    mul_lt_mul_of_pos_right hh (show 0 < 4*(q:ℝ) by positivity)]

end
end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
