import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalBandValueBound
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.WeightedBandQuadrature

/-! Rational-rate finite quadrature for candidate second moments. -/
open MeasureTheory Real Set Polynomial
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- The actual rational inverse candidate has a finite-grid second-moment
error bound whose coefficient is a rational expression in its input data. -/
theorem computableSpectrum_weighted_left_sum_error {l u R : ℚ}
    (hl : 0 ≤ l) (hlu : l ≤ u) (hR : 0 ≤ R) (q : ℚ[X]) {N : ℕ} (hN : 0 < N) :
    abs ((∫ x in (0 : ℝ)..(R : ℝ), x^2*|computableSpectrumInverse l u q x|) -
      ((R : ℝ)/(N : ℝ))*∑ i ∈ Finset.range N,
        (((i : ℝ)*((R : ℝ)/(N : ℝ)))^2)*
          |computableSpectrumInverse l u q ((i : ℝ)*((R : ℝ)/(N : ℝ)))|) ≤
      (((R^2*((u-l)*polynomialCoefficientMajorant (computableSpectrumPolynomial l u q) u*u) +
        2*R*((u-l)*polynomialCoefficientMajorant (computableSpectrumPolynomial l u q) u)) * R^2 / N : ℚ) : ℝ) := by
  let p := computableSpectrumPolynomial l u q
  let M : ℝ := (polynomialCoefficientMajorant p u : ℝ)
  let G : ℝ := ((u : ℝ)-l)*M
  have hl' : 0 ≤ (l : ℝ) := by exact_mod_cast hl
  have hlu' : (l : ℝ) ≤ u := by exact_mod_cast hlu
  have hu' : 0 ≤ (u : ℝ) := hl'.trans hlu'
  have hR' : 0 ≤ (R : ℝ) := by exact_mod_cast hR
  have hM : 0 ≤ M := by
    have h := norm_rationalPolynomial_eval_le_majorant p (x := 0) (B := u) (by simpa using hu')
    exact (abs_nonneg _).trans h
  have hG : 0 ≤ G := by unfold G; positivity
  have hradius (s : ℝ) (hs : s ∈ Icc (l : ℝ) u) : |s| ≤ (u : ℝ) := by
    rw [abs_of_nonneg (hl'.trans hs.1)]
    exact hs.2
  have hbound (s : ℝ) (hs : s ∈ Icc (l : ℝ) u) :
      |(p.map (Rat.castHom ℝ)).eval s| ≤ M :=
    norm_rationalPolynomial_eval_le_majorant p (hradius s hs)
  have hvalue (x : ℝ) (_ : x ∈ Icc (0 : ℝ) R) :
      |bandInverse (l : ℝ) (u : ℝ) (fun s => (p.map (Rat.castHom ℝ)).eval s) x| ≤ G := by
    simpa only [G, M, p, bandInverse, computableSpectrumInverse, Rat.cast_mul, Rat.cast_sub] using
      computableSpectrumInverse_uniform_rational_bound hl hlu q x
  have h := bandInverse_weighted_left_sum_error hlu' hM hu' hR' hG _
    ((p.map (Rat.castHom ℝ)).continuous) hbound hradius hvalue hN
  have hpi : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
  have hC : 0 ≤ ((u : ℝ)-l)*M*u := by positivity
  have hK : ((u : ℝ)-l)*M*u/π ≤ ((u : ℝ)-l)*M*u := div_le_self hC hpi
  have hN' : 0 ≤ (N : ℝ) := by positivity
  have he : ((R : ℝ)^2*(((u : ℝ)-l)*M*u/π)+2*R*G)*R^2/N ≤
      ((R : ℝ)^2*(((u : ℝ)-l)*M*u)+2*R*G)*R^2/N := by gcongr
  apply h.trans
  push_cast
  simpa only [p, M, G, bandInverse, computableSpectrumInverse] using he

run_cmd do
  for declaration in #[``computableSpectrum_weighted_left_sum_error] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
