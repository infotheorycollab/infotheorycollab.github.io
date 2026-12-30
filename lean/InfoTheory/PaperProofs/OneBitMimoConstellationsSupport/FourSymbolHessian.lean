import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.FourSymbolEntropyCurvature

/-! The strictly positive Hessian of the entropy and sign interaction in each receive orthant. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Real Set
open InfoTheory.PaperProofs.OpticalIntensityPeakPlateau (normalPdf normalPdf_pos)

private theorem density_le_threshold_of_le {t : ℝ} (ht : (3/2 : ℝ) ≤ t) :
    normalPdf t < (13/100 : ℝ) := by
  have h₀ : (0 : ℝ) ≤ 3/2 := by norm_num
  have hs := (sq_le_sq₀ h₀ (h₀.trans ht)).mpr ht
  have he : exp (-(t ^ 2 / 2)) ≤ exp (-((3/2 : ℝ) ^ 2 / 2)) := by
    apply exp_le_exp.mpr
    linarith only [hs]
  have h := mul_le_mul_of_nonneg_left he (show 0 ≤ gaussianSignDensity 0 from
    (mul_pos (by norm_num) (normalPdf_pos 0)).le)
  rw [← gaussianSignDensity_eq_exp t, ← gaussianSignDensity_eq_exp (3/2)] at h
  unfold gaussianSignDensity at h
  exact (show normalPdf t ≤ normalPdf (3/2) by linarith only [h]).trans_lt
    gaussian_density_lt_four_symbol_threshold

private theorem diag_hessian_bound {u v β : ℝ} (hu : (3/2 : ℝ) ≤ u) (hv : (3/2 : ℝ) ≤ v)
    (hβ : |β| ≤ (12/100 : ℝ)) :
    |β * gaussianSignDensity u * gaussianSignDensity v| <
      deriv (deriv gaussianConditionalEntropy) u - β * u * gaussianSignDensity u * gaussianSignMean v := by
  have hu₀ : 0 < u := (by norm_num : (0 : ℝ) < 3/2).trans_le hu
  have hpu := normalPdf_pos u
  have hpv := normalPdf_pos v
  have hgu : 0 < gaussianSignDensity u := mul_pos (by norm_num) hpu
  have hgv : 0 < gaussianSignDensity v := mul_pos (by norm_num) hpv
  have hm : |gaussianSignMean v| ≤ 1 :=
    abs_le.mpr ⟨(gaussianSignMean_mem v).1.le, (gaussianSignMean_mem v).2.le⟩
  have hD : |β * u * gaussianSignDensity u * gaussianSignMean v| ≤
      (24/100 : ℝ) * u * normalPdf u := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hu₀, abs_of_pos hgu]
    have h := mul_le_of_le_one_right
      (show 0 ≤ |β| * u * gaussianSignDensity u by positivity) hm
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hβ hu₀.le) hgu.le
    exact h.trans (hh.trans_eq (by unfold gaussianSignDensity; ring))
  have hO : |β * gaussianSignDensity u * gaussianSignDensity v| ≤ (624/10000 : ℝ) * normalPdf u := by
    rw [abs_mul, abs_mul, abs_of_pos hgu, abs_of_pos hgv]
    have hh := density_le_threshold_of_le hv
    have h := mul_le_mul (mul_le_mul_of_nonneg_right hβ hgu.le)
      (show gaussianSignDensity v ≤ (26/100 : ℝ) by unfold gaussianSignDensity; linarith only [hh])
      hgv.le (by positivity)
    exact h.trans_eq (by unfold gaussianSignDensity; ring)
  have hg := gaussianEntropy_secondDeriv_large_margin hu
  have hslack := mul_pos (show 0 < (46/100 : ℝ) * u - 624/10000 by linarith only [hu]) hpu
  nlinarith only [hO, hg, hslack, (le_abs_self _).trans hD]

/-- The Hessian quadratic form of the sign entropy plus signed correlation
is positive in every nonzero direction throughout the certified margin region. -/
theorem fourSymbol_entropy_hessian_pos {u v β p q : ℝ} (hu : (3/2 : ℝ) ≤ u) (hv : (3/2 : ℝ) ≤ v)
    (hβ : |β| ≤ (12/100 : ℝ)) (hne : p ≠ 0 ∨ q ≠ 0) :
    0 < (deriv (deriv gaussianConditionalEntropy) u - β * u * gaussianSignDensity u * gaussianSignMean v) * p ^ 2 +
      2 * (β * gaussianSignDensity u * gaussianSignDensity v) * p * q +
      (deriv (deriv gaussianConditionalEntropy) v - β * v * gaussianSignDensity v * gaussianSignMean u) * q ^ 2 := by
  let A := deriv (deriv gaussianConditionalEntropy) u - β * u * gaussianSignDensity u * gaussianSignMean v
  let C := deriv (deriv gaussianConditionalEntropy) v - β * v * gaussianSignDensity v * gaussianSignMean u
  let B := β * gaussianSignDensity u * gaussianSignDensity v
  have hA : |B| < A := diag_hessian_bound hu hv hβ
  have hC : |B| < C := by
    have he : β * gaussianSignDensity v * gaussianSignDensity u = B := by dsimp [B]; ring
    simpa only [he, C] using diag_hessian_bound hv hu hβ
  have hquad : 0 < (A - |B|) * p ^ 2 + (C - |B|) * q ^ 2 := by
    rcases hne with hp | hq
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hA) (sq_pos_of_ne_zero hp))
        (mul_nonneg (sub_nonneg.mpr hC.le) (sq_nonneg _))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hA.le) (sq_nonneg _))
        (mul_pos (sub_pos.mpr hC) (sq_pos_of_ne_zero hq))
  have hcross := neg_abs_le (B * p * q)
  rw [abs_mul, abs_mul] at hcross
  have hyoung := mul_nonneg (abs_nonneg B) (sq_nonneg (|p| - |q|))
  calc
    0 < (A - |B|) * p ^ 2 + (C - |B|) * q ^ 2 := hquad
    _ ≤ A * p ^ 2 + 2 * B * p * q + C * q ^ 2 := by
      rw [sub_sq, sq_abs, sq_abs] at hyoung
      nlinarith only [hcross, hyoung]

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  let axioms ← Lean.collectAxioms ``fourSymbol_entropy_hessian_pos
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "the four-symbol Hessian proof depends on disallowed axioms: {extra}"
