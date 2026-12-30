module
public import InfoTheory.PaperProofs.IntervalCertSupport

@[expose] public section

/-! Certified decimal enclosures for the exponential sensor in Proposition 1. -/

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

open InfoTheory.PaperProofs.IntervalCert

private theorem rate_lower_endpoint :
    (13.6108686381 : ℝ) - 1 - Real.log 13.6108686381 < 10 := by
  have hTaylor := exp_le_expHi (a := 2.6108686381) (n := 26) (k := 3) (by decide +kernel)
  have hRounded : expHi 2.6108686381 26 3 < (13.6108686381 : ℚ) := by decide +kernel
  have hExp := hTaylor.trans_lt (show (expHi 2.6108686381 26 3 : ℝ) <
      ((13.6108686381 : ℚ) : ℝ) by exact_mod_cast hRounded)
  have hExp' : Real.exp 2.6108686381 < (13.6108686381 : ℝ) := by
    exact_mod_cast hExp
  have hLog := (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 13.6108686381)).mpr hExp'
  linarith

private theorem rate_upper_endpoint :
    10 < (13.6108686382 : ℝ) - 1 - Real.log 13.6108686382 := by
  have hTaylor := expLo_le_exp (a := 2.6108686382) (n := 26) (k := 3) (by decide +kernel)
  have hRounded : (13.6108686382 : ℚ) < expLo 2.6108686382 26 3 := by decide +kernel
  have hExp := (show ((13.6108686382 : ℚ) : ℝ) <
      (expLo 2.6108686382 26 3 : ℝ) by exact_mod_cast hRounded).trans_le hTaylor
  have hExp' : (13.6108686382 : ℝ) < Real.exp 2.6108686382 := by
    exact_mod_cast hExp
  have hLog := (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 13.6108686382)).mpr hExp'
  linarith

private theorem rateEquation_strictMono :
    StrictMonoOn (fun r : ℝ => r - 1 - Real.log r) (Set.Ioi 1) := by
  intro x hx y _ hxy
  have hx1 : 1 < x := hx
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := hx0.trans hxy
  have hLog := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
  rw [Real.log_div hy0.ne' hx0.ne'] at hLog
  have hDiv : (y - x) / x < y - x := (div_lt_iff₀ hx0).mpr
    (by nlinarith only [mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hx1)])
  have hForm : (y - x) / x = y / x - 1 := by rw [sub_div, div_self hx0.ne']
  rw [hForm] at hDiv
  change x - 1 - Real.log x < y - 1 - Real.log y
  linarith

/-- Every rate above one satisfying the printed equation lies inside all three
printed intervals, including the reverse divergence and its reciprocal. -/
theorem separation_exponential_printed_bounds {r : ℝ} (hr : 1 < r)
    (hroot : r - 1 - Real.log r = 10) :
    r ∈ Set.Icc (13.61086863 : ℝ) 13.61086864 ∧
      (1 / r - 1 + Real.log r) ∈ Set.Icc (1.68433933 : ℝ) 1.68433934 ∧
      (1 / (1 / r - 1 + Real.log r)) ∈ Set.Icc (0.59370459 : ℝ) 0.59370460 := by
  have hL : (13.6108686381 : ℝ) ≤ r := by
    by_contra! hh
    have h := rateEquation_strictMono hr (by norm_num : (13.6108686381 : ℝ) ∈ Set.Ioi 1) hh
    linarith [rate_lower_endpoint]
  have hU : r ≤ (13.6108686382 : ℝ) := by
    by_contra! hh
    have h := rateEquation_strictMono (by norm_num : (13.6108686382 : ℝ) ∈ Set.Ioi 1) hr hh
    linarith [rate_upper_endpoint]
  have hRatL : 1 / (13.6108686382 : ℝ) ≤ 1 / r :=
    one_div_le_one_div_of_le (by linarith) hU
  have hRatU : 1 / r ≤ 1 / (13.6108686381 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) hL
  have hD₁ : 1.68433933 ≤ 1 / r - 1 + Real.log r := by
    linarith only [hL, hRatL, hroot,
      show (1.68433933 : ℝ) ≤ 13.6108686381 + 1 / 13.6108686382 - 12 by norm_num]
  have hD₂ : 1 / r - 1 + Real.log r ≤ 1.68433934 := by
    linarith only [hU, hRatU, hroot,
      show (13.6108686382 : ℝ) + 1 / 13.6108686381 - 12 ≤ 1.68433934 by norm_num]
  refine ⟨⟨by linarith, by linarith⟩, ⟨hD₁, hD₂⟩, ?_, ?_⟩
  · exact (show (0.59370459 : ℝ) ≤ 1 / 1.68433934 by norm_num).trans
      (one_div_le_one_div_of_le (by linarith) hD₂)
  · exact (one_div_le_one_div_of_le (by norm_num) hD₁).trans
      (show (1 : ℝ) / 1.68433933 ≤ 0.59370460 by norm_num)

run_cmd do
  let axioms ← Lean.collectAxioms ``separation_exponential_printed_bounds
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "separation_exponential_printed_bounds depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
