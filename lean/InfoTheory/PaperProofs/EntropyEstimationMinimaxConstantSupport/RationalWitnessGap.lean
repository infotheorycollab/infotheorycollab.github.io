import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalEvenSpectrum
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalSpectrumIntegrability
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.BandFourierIdentification

/-! The actual rational inverse-density witness has the intended cosine gap. -/
open MeasureTheory Real Set Polynomial
open scoped FourierTransform
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- The signed density of a rational inverse band has exactly the even
polynomial-band cosine spectrum. -/
theorem rational_witness_cosine_spectrum {l u : ℚ} (hl : 0 < l) (hlu : l ≤ u)
    (q : ℚ[X]) (s : ℝ) :
    realSignedCosineTransform ((volume : Measure ℝ).withDensityᵥ (computableSpectrumInverse l u q)) s =
      rationalEvenSpectrum l u q s := by
  let φ := rationalEvenSpectrum l u q
  let F : ℝ → ℝ := fun x => φ ((2*π)*x)
  let g := computableSpectrumInverse l u q
  have hl' : 0 ≤ l := hl.le
  have hlr : 0 < (l : ℝ) := by exact_mod_cast hl
  have hlur : (l : ℝ) ≤ u := by exact_mod_cast hlu
  have hc : Continuous φ := rationalEvenSpectrum_continuous hlu q
  have hcompact : HasCompactSupport φ := rationalEvenSpectrum_compact l u q
  have hFc : Continuous F := hc.comp (by fun_prop)
  have hFs : HasCompactSupport F := by
    simpa only [F, smul_eq_mul] using hcompact.comp_smul
      (c := (2*π : ℝ)) (by positivity : (2*π : ℝ) ≠ 0)
  have hFi : Integrable F := hFc.integrable_of_hasCompactSupport hFs
  have hFeven (x : ℝ) : F (-x) = F x := by
    unfold F
    rw [mul_neg]
    exact rationalEvenSpectrum_even l u q _
  have hzero (t : ℝ) (ht : 0 < t) (hout : t ∉ Icc (l : ℝ) u) : φ t = 0 := by
    dsimp only [φ, rationalEvenSpectrum]
    rw [abs_of_pos ht, indicator_of_notMem hout]
  have hband : bandInverse (l : ℝ) (u : ℝ) φ = g := by
    funext r
    unfold bandInverse
    dsimp only [g, computableSpectrumInverse]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hlur] at ht
    change φ t * cos (t*r) = ((computableSpectrumPolynomial l u q).map (Rat.castHom ℝ)).eval t * cos (t*r)
    rw [show φ t = ((computableSpectrumPolynomial l u q).map (Rat.castHom ℝ)).eval t from
      rationalEvenSpectrum_on_band hl' q ht]
  have hinvRe (r : ℝ) : (𝓕⁻ (fun x : ℝ => (F x : ℂ)) r).re = g r := by
    have h := inverse_scaled_spectrum_eq_bandInverse φ hFi (rationalEvenSpectrum_even l u q)
      hlr hlur hzero r
    rw [hband] at h
    exact h
  have hinvIm (r : ℝ) : (𝓕⁻ (fun x : ℝ => (F x : ℂ)) r).im = 0 :=
    inverse_fourier_even_real F hFi hFeven r
  have hinv : (𝓕⁻ (fun x : ℝ => (F x : ℂ))) = fun x => (g x : ℂ) := by
    funext x
    apply Complex.ext
    · simpa using hinvRe x
    · simpa using hinvIm x
  have hgi : Integrable g := computableSpectrumInverse_integrable hlu q
  have hInv : Integrable (𝓕⁻ (fun x : ℝ => (F x : ℂ))) := by rw [hinv]; exact hgi.ofReal
  have hcos := inverse_even_real_cosine_minimal F hFc hFi hFeven hInv s
  simp_rw [hinvRe] at hcos
  have hscale : (2*π)*(s/(2*π)) = s := by field_simp
  dsimp only [F] at hcos
  rw [hscale] at hcos
  rw [realSignedCosineTransform_withDensity g (by
    change Measurable (bandInverse (l : ℝ) (u : ℝ)
      (fun t => ((computableSpectrumPolynomial l u q).map (Rat.castHom ℝ)).eval t))
    exact (bandInverse_continuous _ _ _ (Polynomial.continuous _)).measurable) hgi]
  exact hcos

/-- Every rational positive band starting above one gives an exact unit-gap witness. -/
theorem rational_witness_has_unit_gap {l u : ℚ} (hl : 1 < l) (hlu : l ≤ u)
    (q : ℚ[X]) (s : ℝ) (hs : |s| ≤ 1) :
    realSignedCosineTransform ((volume : Measure ℝ).withDensityᵥ (computableSpectrumInverse l u q)) s = 0 := by
  rw [rational_witness_cosine_spectrum (by linarith : 0 < l) hlu q]
  unfold rationalEvenSpectrum
  apply indicator_of_notMem
  intro h
  have hl' : (1 : ℝ) < l := by exact_mod_cast hl
  linarith [h.1]

/-- The lower-candidate objective is exactly the printed positive-band
inverse-cube integral of the rational polynomial spectrum. -/
theorem rational_witness_objective {l u : ℚ} (hl : 1 < l) (hlu : l ≤ u)
    (q : ℚ[X]) :
    realCosineTail ((volume : Measure ℝ).withDensityᵥ (computableSpectrumInverse l u q)) 1 =
      ∫ s in (l : ℝ)..(u : ℝ),
        ((computableSpectrumPolynomial l u q).map (Rat.castHom ℝ)).eval s * s ^ (-(3 : ℝ)) := by
  have hl' : 0 ≤ l := by linarith
  have hlr : (1 : ℝ) < l := by exact_mod_cast hl
  have hlur : (l : ℝ) ≤ u := by exact_mod_cast hlu
  unfold realCosineTail
  simp_rw [rational_witness_cosine_spectrum (by linarith : 0 < l) hlu q]
  have he : (∫ s in Ioi (1 : ℝ), rationalEvenSpectrum l u q s * s ^ (-(3 : ℝ))) =
      ∫ s in Icc (l : ℝ) u, rationalEvenSpectrum l u q s * s ^ (-(3 : ℝ)) := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    · intro s hs
      exact hlr.trans_le hs.1
    · intro s hs
      have hspos : 0 < s := zero_lt_one.trans hs.1
      have hz : rationalEvenSpectrum l u q s = 0 := by
        unfold rationalEvenSpectrum
        rw [abs_of_pos hspos, indicator_of_notMem hs.2]
      rw [hz, zero_mul]
  rw [he, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlur]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hlur] at hs
  change rationalEvenSpectrum l u q s * s ^ (-(3 : ℝ)) = _
  rw [rationalEvenSpectrum_on_band hl' q hs]

run_cmd do
  for declaration in #[``rational_witness_cosine_spectrum, ``rational_witness_has_unit_gap, ``rational_witness_objective] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
