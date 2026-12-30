import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.GaussianMills
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.GaussianCurvature
import InfoTheory.PaperProofs.IntervalCertSupport
import Mathlib.Analysis.Real.Pi.Bounds

/-! The rational scalar certificates for the universal four-symbol threshold. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Real Set
open InfoTheory.PaperProofs.IntervalCert
open InfoTheory.PaperProofs.OpticalIntensityPeakPlateau (normalPdf normalCdf normalPdf_formula
  normalPdf_pos normalCdf_pos)

private theorem exp_enclosure (x lo hi : ℚ)
    (h : ExpOK x 28 10 ∧ lo ≤ expLo x 28 10 ∧ expHi x 28 10 ≤ hi) :
    Encl (exp (x : ℝ)) lo hi :=
  encl_exp 28 10 lo hi (encl_const x rfl) ⟨⟨h.1,h.2.1⟩, ⟨h.1,h.2.2⟩⟩

private theorem log_enclosure (x lo hi : ℚ)
    (h : 0 < x ∧ (ExpOK lo 28 10 ∧ expHi lo 28 10 ≤ x) ∧
      (ExpOK hi 28 10 ∧ x ≤ expLo hi 28 10)) : Encl (log (x : ℝ)) lo hi :=
  encl_log 28 10 lo hi (encl_const x rfl) h

private theorem massScale_bounds : (398/1000 : ℝ) < (sqrt (2 * π))⁻¹ ∧
    (sqrt (2 * π))⁻¹ < (2/5 : ℝ) := by
  have hs : 0 < sqrt (2 * π) := sqrt_pos.mpr (by positivity)
  have hhi : sqrt (2 * π) < (500/199 : ℝ) := by
    apply (sqrt_lt' (by norm_num : 0 < (500/199 : ℝ))).mpr
    nlinarith only [pi_lt_d2]
  have hlo : (5/2 : ℝ) < sqrt (2 * π) := by
    apply (lt_sqrt (by norm_num : 0 ≤ (5/2 : ℝ))).mpr
    nlinarith only [pi_gt_d2]
  constructor
  · rw [← one_div, lt_div_iff₀ hs]
    nlinarith only [hhi]
  · rw [← one_div, div_lt_iff₀ hs]
    nlinarith only [hlo]

private theorem pdf_at_three_halves_bounds : (129/1000 : ℝ) < normalPdf (3/2) ∧
    normalPdf (3/2) < (13/100 : ℝ) := by
  have he := exp_enclosure (-9/8) (3246/10000) (3247/10000) (by decide +kernel)
  have he' : (3246/10000 : ℝ) ≤ exp (-(9/8 : ℝ)) ∧
      exp (-(9/8 : ℝ)) ≤ (3247/10000 : ℝ) := by norm_num [Encl] at he ⊢; exact he
  rw [normalPdf_formula, show -(1/2 : ℝ) * (3/2) ^ 2 = -(9/8) by norm_num]
  have hl := mul_lt_mul_of_pos_right massScale_bounds.1 (exp_pos (-(9/8 : ℝ)))
  have hh := mul_lt_mul_of_pos_right massScale_bounds.2 (exp_pos (-(9/8 : ℝ)))
  constructor
  · nlinarith only [hl, he'.1]
  · nlinarith only [hh, he'.2]

/-- The constant that bounds the density throughout the convexity region. -/
theorem gaussian_density_lt_four_symbol_threshold : normalPdf (3/2) < (13/100 : ℝ) :=
  pdf_at_three_halves_bounds.2

private theorem cdf_neg_three_halves_bounds : (595/10000 : ℝ) < normalCdf (-(3/2)) ∧
    normalCdf (-(3/2)) < (9/100 : ℝ) := by
  have hL := normal_pdf_mul_div_le_tail (3/2)
  have hU := normal_tail_le_pdf_div (t := 3/2) (by norm_num)
  constructor
  · nlinarith only [hL, pdf_at_three_halves_bounds.1]
  · nlinarith only [hU, pdf_at_three_halves_bounds.2]

/-- The tail bound in the localization and Hessian estimates. -/
theorem gaussian_tail_lt_four_symbol_threshold : normalCdf (-(3/2)) < (9/100 : ℝ) :=
  cdf_neg_three_halves_bounds.2

private theorem entropy_le_mass_minus_mass_log {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    binEntropy p ≤ p - p * log p := by
  have hq : 0 < 1 - p := sub_pos.mpr hp'
  have h := log_le_sub_one_of_pos (inv_pos.mpr hq)
  rw [log_inv] at h
  have ht := mul_le_mul_of_nonneg_right h hq.le
  have hinv : ((1 - p)⁻¹ - 1) * (1 - p) = p := by field_simp [hq.ne']; ring
  rw [hinv] at ht
  rw [binEntropy, log_inv, log_inv]
  nlinarith only [ht]

private theorem entropy_ge_mass_log_plus_quadratic {p : ℝ} (hp' : p < 1) :
    -p * log p + p * (1 - p) ≤ binEntropy p := by
  have hq : 0 < 1 - p := sub_pos.mpr hp'
  have h := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos hq) hq.le
  rw [binEntropy, log_inv, log_inv]
  nlinarith only [h]

/-- At the boundary of the convexity region, the conditional sign entropy
exceeds the complete high-power budget of the localization argument. -/
theorem gaussian_entropy_gt_four_symbol_threshold :
    (22/100 : ℝ) < binEntropy (normalCdf (-(3/2))) := by
  have hlog := (log_enclosure (595/10000) (-3) (-28/10) (by decide +kernel)).2
  have hl : log (595/10000 : ℝ) ≤ -(28/10 : ℝ) := by norm_num at hlog ⊢; exact hlog
  have h1 := entropy_ge_mass_log_plus_quadratic (p := (595/10000 : ℝ)) (by norm_num)
  have h2 := binEntropy_strictMonoOn (show (595/10000 : ℝ) ∈ Icc 0 2⁻¹ by norm_num)
    (show normalCdf (-(3/2)) ∈ Icc (0 : ℝ) 2⁻¹ from
      ⟨(normalCdf_pos _).le, gaussian_tail_lt_four_symbol_threshold.le.trans (by norm_num)⟩)
    cdf_neg_three_halves_bounds.1
  exact (show (22/100 : ℝ) < binEntropy (595/10000) by nlinarith only [h1, hl]).trans h2

private theorem density_le_of_exp_le (t : ℝ) {B : ℝ} (hB : exp (-(1/2 : ℝ) * t ^ 2) ≤ B) :
    normalPdf t ≤ (2/5 : ℝ) * B := by
  rw [normalPdf_formula]
  exact mul_le_mul massScale_bounds.2.le hB (exp_pos _).le (by norm_num)

/-- Two equal receive margins with squared size twelve leave a deficit below 0.006 nats. -/
theorem gaussian_entropy_sqrt_twelve : 2 * binEntropy (normalCdf (-sqrt 12)) < (6/1000 : ℝ) := by
  have ht : 0 < sqrt (12 : ℝ) := sqrt_pos.mpr (by norm_num)
  have ht' : (34/10 : ℝ) < sqrt 12 := (lt_sqrt (by norm_num)).mpr (by norm_num)
  have he := (exp_enclosure (-6) 0 (1/400) (by decide +kernel)).2
  have hE : exp (-6) ≤ (1/400 : ℝ) := by norm_num at he ⊢; exact he
  have hd := density_le_of_exp_le (sqrt 12) (show exp (-(1/2 : ℝ) * (sqrt 12) ^ 2) ≤ 1/400 by
    rw [sq_sqrt (by norm_num), show -(1/2 : ℝ) * 12 = -6 by norm_num]; exact hE)
  have hq : normalCdf (-sqrt 12) < (3/10000 : ℝ) := by
    refine (normal_tail_le_pdf_div ht).trans_lt ((div_lt_iff₀ ht).mpr ?_)
    nlinarith only [hd, ht']
  have hg := binEntropy_strictMonoOn
    (show normalCdf (-sqrt 12) ∈ Icc (0 : ℝ) 2⁻¹ from ⟨(normalCdf_pos _).le, hq.le.trans (by norm_num)⟩)
    (show (3/10000 : ℝ) ∈ Icc 0 2⁻¹ by norm_num) hq
  have hc := (log_enclosure (3/10000) (-89/10) 0 (by decide +kernel)).1
  have hl : -(89/10 : ℝ) ≤ log (3/10000 : ℝ) := by norm_num at hc ⊢; exact hc
  have hh := entropy_le_mass_minus_mass_log (p := (3/10000 : ℝ)) (by norm_num) (by norm_num)
  nlinarith only [hg, hh, hl]

/-- Two equal receive margins with squared size ten leave a deficit below 0.014 nats. -/
theorem gaussian_entropy_sqrt_ten : 2 * binEntropy (normalCdf (-sqrt 10)) < (14/1000 : ℝ) := by
  have ht : 0 < sqrt (10 : ℝ) := sqrt_pos.mpr (by norm_num)
  have ht' : (79/25 : ℝ) < sqrt 10 := (lt_sqrt (by norm_num)).mpr (by norm_num)
  have he := (exp_enclosure (-5) 0 (1/148) (by decide +kernel)).2
  have hE : exp (-5) ≤ (1/148 : ℝ) := by norm_num at he ⊢; exact he
  have hd := density_le_of_exp_le (sqrt 10) (show exp (-(1/2 : ℝ) * (sqrt 10) ^ 2) ≤ 1/148 by
    rw [sq_sqrt (by norm_num), show -(1/2 : ℝ) * 10 = -5 by norm_num]; exact hE)
  have hq : normalCdf (-sqrt 10) < (86/100000 : ℝ) := by
    refine (normal_tail_le_pdf_div ht).trans_lt ((div_lt_iff₀ ht).mpr ?_)
    nlinarith only [hd, ht']
  have hg := binEntropy_strictMonoOn
    (show normalCdf (-sqrt 10) ∈ Icc (0 : ℝ) 2⁻¹ from ⟨(normalCdf_pos _).le, hq.le.trans (by norm_num)⟩)
    (show (86/100000 : ℝ) ∈ Icc 0 2⁻¹ by norm_num) hq
  have hc := (log_enclosure (86/100000) (-71/10) 0 (by decide +kernel)).1
  have hl : -(71/10 : ℝ) ≤ log (86/100000 : ℝ) := by norm_num at hc ⊢; exact hc
  have hh := entropy_le_mass_minus_mass_log (p := (86/100000 : ℝ)) (by norm_num) (by norm_num)
  nlinarith only [hg, hh, hl]

theorem four_symbol_logarithm_threshold : -log (89/100 : ℝ) < (12/100 : ℝ) := by
  have hc := (log_enclosure (89/100) (-119/1000) 0 (by decide +kernel)).1
  have hl : -(119/1000 : ℝ) ≤ log (89/100 : ℝ) := by norm_num at hc ⊢; exact hc
  linarith only [hl]

theorem four_symbol_logOdds_threshold : (23/10 : ℝ) < log (normalCdf (3/2) / normalCdf (-(3/2))) := by
  have h := gaussianPlus_neg (3/2)
  rw [gaussianPlus_eq_normalCdf, gaussianPlus_eq_normalCdf] at h
  have hq : 0 < normalCdf (-(3/2)) := normalCdf_pos _
  have hi : (91/9 : ℝ) < normalCdf (3/2) / normalCdf (-(3/2)) := by
    rw [lt_div_iff₀ hq]
    linarith only [h, gaussian_tail_lt_four_symbol_threshold]
  have hc := (log_enclosure (91/9) (2301/1000) 3 (by decide +kernel)).1
  have hl : (2301/1000 : ℝ) ≤ log (91/9 : ℝ) := by norm_num at hc ⊢; exact hc
  have hlog := log_lt_log (by norm_num : (0 : ℝ) < 91/9) hi
  linarith only [hl, hlog]

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``gaussian_density_lt_four_symbol_threshold, ``gaussian_tail_lt_four_symbol_threshold,
      ``gaussian_entropy_gt_four_symbol_threshold, ``gaussian_entropy_sqrt_twelve,
      ``gaussian_entropy_sqrt_ten, ``four_symbol_logarithm_threshold, ``four_symbol_logOdds_threshold] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
