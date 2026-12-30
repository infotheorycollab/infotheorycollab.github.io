import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalFrequencyQuadrature
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.InversePiCertificate

/-! Fully rational finite enclosures for point values of inverse spectra. -/
open Real Set Polynomial MeasureTheory
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

def rationalFrequencyApprox (p : ℚ[X]) (l u r : ℚ) (N n : ℕ) : ℚ :=
  (u-l)/N * ∑ i ∈ Finset.range N, rationalFrequencySample p l u r N n i

noncomputable def rationalFrequencyError (p : ℚ[X]) (l u r E : ℚ) (N : ℕ) : ℚ :=
  (polynomialCoefficientMajorant p.derivative u + polynomialCoefficientMajorant p u*|r|)*
    (u-l)^2/N+(u-l)*E

/-- A checked finite rational enclosure of a particular inverse-density value.
The only sample premise is a finite rational inequality. -/
theorem rational_inverse_point_certificate {l u r E lo hi : ℚ}
    (hl : 0 ≤ l) (hlu : l ≤ u) (hlo : 1 ≤ lo)
    (hpil : (lo : ℝ) ≤ π) (hpiu : π ≤ (hi : ℝ))
    (q : ℚ[X]) {N : ℕ} (hN : 0 < N) (n : ℕ)
    (hE : ∀ i ∈ Finset.range N,
      |(computableSpectrumPolynomial l u q).eval (rationalFrequencyNode l u N i)| *
        rationalCosTaylorError (rationalFrequencyNode l u N i*r) n ≤ E) :
    |computableSpectrumInverse l u q (r : ℝ) -
      ((rationalFrequencyApprox (computableSpectrumPolynomial l u q) l u r N n / lo : ℚ) : ℝ)| ≤
      ((rationalFrequencyError (computableSpectrumPolynomial l u q) l u r E N +
        |rationalFrequencyApprox (computableSpectrumPolynomial l u q) l u r N n| * (hi-lo) : ℚ) : ℝ) := by
  let p := computableSpectrumPolynomial l u q
  have hI := rational_frequency_quadrature hl hlu p hN n hE
  have hpi := reciprocal_pi_interval hlo hpil hpiu
  have h := normalized_integral_sample_error hI hpi
  simpa [p, computableSpectrumInverse, rationalFrequencyApprox, rationalFrequencyError, div_eq_mul_inv] using h

run_cmd do
  for declaration in #[``rational_inverse_point_certificate] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
