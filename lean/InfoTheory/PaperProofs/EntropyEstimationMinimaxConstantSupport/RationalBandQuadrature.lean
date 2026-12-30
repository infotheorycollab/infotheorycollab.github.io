import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalBandModulus
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalQuadrature

/-! Rational-rate finite quadrature for the lower-certificate inverse. -/
open MeasureTheory Real Set Polynomial
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- A finite left sum approximates the positive-half absolute inverse with a
fully rational error coefficient for rational bands and polynomial spectra. -/
theorem computableSpectrum_abs_left_sum_error {l u R : ℚ}
    (hl : 0 ≤ l) (hlu : l ≤ u) (hR : 0 ≤ R) (q : ℚ[X]) {N : ℕ} (hN : 0 < N) :
    abs ((∫ x in (0 : ℝ)..(R : ℝ), |computableSpectrumInverse l u q x|) -
      ((R : ℝ)/(N : ℝ))*∑ i ∈ Finset.range N,
        |computableSpectrumInverse l u q ((i : ℝ)*((R : ℝ)/(N : ℝ)))|) ≤
      (((u-l)*polynomialCoefficientMajorant (computableSpectrumPolynomial l u q) u*u : ℚ) : ℝ)*
        (R : ℝ)^2/(N : ℝ) := by
  let K : ℝ := (((u-l)*polynomialCoefficientMajorant (computableSpectrumPolynomial l u q) u*u : ℚ) : ℝ)
  have hK : 0 ≤ K := by
    have h := computableSpectrumInverse_rational_modulus hl hlu q 0 1
    have := (abs_nonneg _).trans h
    simpa only [K, zero_sub, abs_neg, abs_one, mul_one] using this
  have hc : Continuous (computableSpectrumInverse l u q) := by
    change Continuous (bandInverse (l : ℝ) (u : ℝ)
      (fun s => ((computableSpectrumPolynomial l u q).map (Rat.castHom ℝ)).eval s))
    exact bandInverse_continuous _ _ _ (Polynomial.continuous _)
  have hLip (x : ℝ) (_ : x ∈ Icc (0 : ℝ) (R : ℝ))
      (y : ℝ) (_ : y ∈ Icc (0 : ℝ) (R : ℝ)) :
      abs (|computableSpectrumInverse l u q x|-|computableSpectrumInverse l u q y|) ≤ K*|x-y| :=
    (abs_abs_sub_abs_le_abs_sub _ _).trans (computableSpectrumInverse_rational_modulus hl hlu q x y)
  have hR' : 0 ≤ (R : ℝ) := by exact_mod_cast hR
  have h := lipschitz_intervalIntegral_left_sum_error hR' hK hN hc.abs.continuousOn hLip
  simpa only [K, sub_zero, zero_add] using h

run_cmd do
  for declaration in #[``computableSpectrum_abs_left_sum_error] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
