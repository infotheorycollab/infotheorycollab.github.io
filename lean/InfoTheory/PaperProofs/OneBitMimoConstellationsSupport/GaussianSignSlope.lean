import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowCorrelation

/-! Strict comparison of the Gaussian sign secant with its endpoint derivative. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Real Set
open InfoTheory.PaperProofs.OpticalIntensityPeakPlateau (normalPdf normalPdf_formula)

private theorem strictAntiOn_gaussianSignDensity :
    StrictAntiOn (fun t => 2 * normalPdf t) (Ici 0) := by
  intro s hs t _ h
  change 2 * normalPdf t < 2 * normalPdf s
  rw [normalPdf_formula, normalPdf_formula]
  have hsq : s ^ 2 < t ^ 2 := sq_lt_sq₀ hs (hs.trans h.le) |>.mpr h
  have he : exp (-(1 / 2 : ℝ) * t ^ 2) < exp (-(1 / 2 : ℝ) * s ^ 2) :=
    exp_lt_exp.mpr (by linarith only [hsq])
  have hscale : 0 < (sqrt (2 * π))⁻¹ := inv_pos.mpr (sqrt_pos.mpr (by positivity))
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left he hscale) (by norm_num)

/-- The mean value theorem and the strictly decreasing positive-side
Gaussian density give the strict sign-slope inequality away from zero. -/
theorem gaussianSignMean_ratio_gt_density {t : ℝ} (ht : t ≠ 0) :
    2 * normalPdf t < gaussianSignMean t / t := by
  have hp (u : ℝ) (hu : 0 < u) : 2 * normalPdf u < gaussianSignMean u / u := by
    obtain ⟨z, hz, hslope⟩ := exists_hasDerivAt_eq_slope gaussianSignMean
      (fun w => 2 * normalPdf w) hu continuous_gaussianSignMean.continuousOn
      (fun w _ => gaussianSignMean_hasDerivAt w)
    have hstrict := strictAntiOn_gaussianSignDensity hz.1.le hu.le hz.2
    simpa only [gaussianSignMean_zero, sub_zero] using hstrict.trans_eq hslope
  rcases lt_or_gt_of_ne ht with ht | ht
  · have h := hp (-t) (neg_pos.mpr ht)
    rw [gaussianSignMean_odd, neg_div_neg_eq] at h
    have he : normalPdf (-t) = normalPdf t := by simp only [normalPdf_formula, neg_sq]
    rwa [he] at h
  · exact hp t ht

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  let axioms ← Lean.collectAxioms ``gaussianSignMean_ratio_gt_density
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "the strict slope inequality depends on disallowed axioms: {extra}"
