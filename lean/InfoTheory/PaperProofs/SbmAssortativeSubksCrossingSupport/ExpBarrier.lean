import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.GiantBranch
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
open Set Filter Topology MeasureTheory
noncomputable section

open Real
variable {q : ℕ} {d t : ℝ}

lemma exp_start (hq : 3 ≤ q) :
    2*log 2 * exp (-(1/(q:ℝ))) ≤ log q := by
  by_cases h : q = 3
  · subst q
    have he : exp (-(1/(3:ℝ))) ≤ 3/4 := by
      rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
      linarith [add_one_le_exp (1/3)]
    norm_num
    nlinarith [log_two_gt_d9,log_two_lt_d9,log_three_gt_d9]
  have h' : (2:ℝ)^2 ≤ q := by norm_num; exact_mod_cast (by omega : 4 ≤ q)
  have hl := log_le_log (by norm_num) h'
  rw [log_pow] at hl
  have he : exp (-(1/(q:ℝ))) ≤ 1 := exp_le_one_iff.mpr (by simp)
  norm_num at hl
  nlinarith [log_two_gt_d9]

lemma exp_end (hq : 3 ≤ q) (ht : 0 < t) :
    2*log 2 * exp (-(1/t)) ≤ t * log q := by
  have hl := log_le_log (by norm_num : (0:ℝ)<3) (by exact_mod_cast hq : (3:ℝ) ≤ q)
  have h : 1/t ≤ exp (1/t - 1) := by linarith [add_one_le_exp (1/t-1)]
  rw [exp_sub,le_div_iff₀ (exp_pos _),one_div,inv_mul_eq_div,div_le_iff₀ ht] at h
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  have h₁ : 1 < log q := by linarith [log_three_gt_d9]
  have h₂ := mul_le_mul_of_nonneg_left h (show 0 ≤ log q by linarith)
  rw [one_div]
  nlinarith [log_two_lt_d9,exp_one_gt_two]

lemma exp_chord {a b L u : ℝ} (hb : 0 ≤ b) (hd : 1 < d) (hu : d ≤ u)
    (h₁ : a + b * exp (-L) ≤ 2*log q)
    (h₂ : u*a + b * exp (-(L*u)) ≤ 2*log q) :
    d*a + b*exp (-(L*d)) ≤ 2*log q := by
  have he := hd.trans_le hu
  have hd' : d ∈ segment ℝ (1:ℝ) u := by rw [segment_eq_Icc he.le]; exact ⟨hd.le,hu⟩
  obtain ⟨r,s,hr,hs,hrs,heq⟩ := hd'
  have hc := convexOn_exp.2 (mem_univ (-L)) (mem_univ (-(L*u))) hr hs hrs
  simp only [smul_eq_mul,mul_one] at heq hc
  rw [← heq,show -(L*(r+s*u)) = r*(-L)+s*(-(L*u)) by ring]
  linarith only [mul_le_mul_of_nonneg_left hc hb,
    mul_le_mul_of_nonneg_left h₁ hr,mul_le_mul_of_nonneg_left h₂ hs,
    congrArg (fun y ↦ y * (2*log q)) hrs]

end
end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
