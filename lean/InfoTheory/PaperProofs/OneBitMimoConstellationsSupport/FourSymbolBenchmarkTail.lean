import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.FourSymbolBenchmarkMoments
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.FourSymbolBenchmarkPi
import InfoTheory.PaperProofs.IntervalCertSupport

namespace InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark

open InfoTheory.PaperProofs.IntervalCert
open InfoTheory.PaperProofs.OpticalIntensityPeakPlateau (normalPdf normalCdf normalPdf_formula)

/-- An integer lower and upper bound for the tail from a density enclosure,
at a common scale d. -/
def tailCheck (a b n d p q l u : ℕ) : Bool :=
  decide (0 < b ∧ 0 < d ∧
    2 * denom b n * l + 2 * coeff a b n * q + 2 * d * a^(2*n) ≤ denom b n * d ∧
    denom b n * d ≤ 2 * denom b n * u + 2 * coeff a b n * p)

theorem tailCheck_sound (a b n d p q l u : ℕ) (t : ℝ) (ht : (b:ℝ)*t = a)
    (hpdf : Encl (normalPdf t) ((p:ℚ)/d) ((q:ℚ)/d))
    (h : tailCheck a b n d p q l u = true) :
    Encl (gaussianPlus (-t)) ((l:ℚ)/d) ((u:ℚ)/d) := by
  unfold tailCheck at h
  obtain ⟨hb, hd, hl, hu⟩ := of_decide_eq_true h
  have hD : 0 < (denom b n:ℝ) := Nat.cast_pos.mpr (denom_pos hb n)
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  obtain ⟨ha, hb'⟩ := cdf_bounds a b n hb ht
  have hl' : 2 * (denom b n : ℝ) * l + 2 * coeff a b n * q + 2 * d * (a:ℝ)^(2*n) ≤
      (denom b n : ℝ) * d := by exact_mod_cast hl
  have hu' : (denom b n : ℝ) * d ≤ 2 * (denom b n : ℝ) * u + 2 * coeff a b n * p := by
    exact_mod_cast hu
  unfold Encl at hpdf ⊢
  rw [gaussianPlus_neg, gaussianPlus_eq_normalCdf]
  push_cast at hpdf ⊢
  have hlp := (div_le_iff₀ hd').mp hpdf.1
  have hup := (le_div_iff₀ hd').mp hpdf.2
  constructor
  · apply (div_le_iff₀ hd').mpr
    apply le_of_mul_le_mul_left _ hD
    linarith only [hl', mul_le_mul_of_nonneg_right hb' hd'.le,
      mul_le_mul_of_nonneg_left hup (Nat.cast_nonneg (coeff a b n))]
  · apply (le_div_iff₀ hd').mpr
    apply le_of_mul_le_mul_left _ hD
    linarith only [hu', mul_le_mul_of_nonneg_right ha hd'.le,
      mul_le_mul_of_nonneg_left hlp (Nat.cast_nonneg (coeff a b n))]

theorem pdf_as_quotient (t : ℝ) :
    normalPdf t = 1 / (Real.sqrt (2 * Real.pi) * Real.exp (t^2/2)) := by
  rw [normalPdf_formula, show -(1 / 2 : ℝ) * t^2 = -(t^2/2) by ring, Real.exp_neg,
    one_div, mul_inv]

end InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark

open Lean InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark in
run_cmd do
  for result in [``tailCheck_sound, ``pdf_as_quotient] do
    let axs ← collectAxioms result
    let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
    unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
