import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.EvenBudgetQuadrature
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalBandQuadrature
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalWeightedQuadrature
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalWeightedIntegrability
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.SignedDensityBudgets
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalTailCertificate

/-! Global variation budgets from sample, quadrature and tail certificates. -/
open MeasureTheory Set Polynomial Real
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem candidate_budget_grid {l u R : ℚ} (hl : 0 ≤ l) (hlu : l ≤ u) (hR : 0 < R)
    (q : ℚ[X]) {N : ℕ} (hN : 0 < N) (upper : ℕ → ℝ)
    (hupper : ∀ i ∈ Finset.range N,
      |computableSpectrumInverse l u q ((i : ℝ)*((R : ℝ)/N))| ≤ upper i) :
    let g := computableSpectrumInverse l u q
    let p := computableSpectrumPolynomial l u q
    let K : ℝ := (((u-l)*polynomialCoefficientMajorant p u*u : ℚ) : ℝ)
    let G : ℝ := (((u-l)*polynomialCoefficientMajorant p u : ℚ) : ℝ)
    let T (j : ℕ) : ℝ := (((u-l)*polynomialCoefficientMajorant ((derivative^[6]) p)
      (max |l| |u|)/((5-(j : ℚ))*R^(5-j)) : ℚ) : ℝ)
    (SignedMeasure.totalVariation ((volume : Measure ℝ).withDensityᵥ g)).real univ ≤
      2*((R : ℝ)/N*∑ i ∈ Finset.range N, upper i + K*(R : ℝ)^2/N+T 0) ∧
    (∫ x : ℝ, x^2 ∂SignedMeasure.totalVariation ((volume : Measure ℝ).withDensityᵥ g)) ≤
      2*((R : ℝ)/N*∑ i ∈ Finset.range N, (((i : ℝ)*((R : ℝ)/N))^2)*upper i +
        ((R : ℝ)^2*K+2*R*G)*(R : ℝ)^2/N+T 2) := by
  dsimp only
  let g := computableSpectrumInverse l u q
  have hR' : 0 ≤ (R : ℝ) := by exact_mod_cast hR.le
  have hi : Integrable g := computableSpectrumInverse_integrable hlu q
  have hw := computableSpectrumInverse_weighted_integrable hlu q
  have hi2 : Integrable (fun x : ℝ => x^2*|g x|) := by
    have h := hw.sub hi.abs
    convert h using 1; ext x; simp only [Pi.sub_apply]; ring
  have he (x : ℝ) : g (-x) = g x := by
    change bandInverse (l : ℝ) (u : ℝ)
      (fun s => ((computableSpectrumPolynomial l u q).map (Rat.castHom ℝ)).eval s) (-x) = _
    exact bandInverse_even _ _ _ _
  have hc : Continuous g := by
    change Continuous (bandInverse (l : ℝ) (u : ℝ)
      (fun s => ((computableSpectrumPolynomial l u q).map (Rat.castHom ℝ)).eval s))
    exact bandInverse_continuous _ _ _ (Polynomial.continuous _)
  constructor
  · rw [signedDensity_variation_real g hi]
    apply even_integral_upper_of_grid (fun x => |g x|) hi.abs (fun x => by rw [he]) hR' hN upper hupper
    · exact computableSpectrum_abs_left_sum_error hl hlu (le_of_lt hR) q hN
    · simpa using computableSpectrumInverse_rational_tail hlu hR q 0 (Or.inl rfl)
  · rw [signedDensity_secondMoment g hc.measurable hi]
    apply even_integral_upper_of_grid (fun x => x^2*|g x|) hi2
      (fun x => by rw [he]; simp) hR' hN
      (fun i => (((i : ℝ)*((R : ℝ)/N))^2)*upper i)
    · intro i hi
      exact mul_le_mul_of_nonneg_left (hupper i hi) (sq_nonneg _)
    · convert computableSpectrum_weighted_left_sum_error hl hlu (le_of_lt hR) q hN using 1; push_cast; ring
    · simpa using computableSpectrumInverse_rational_tail hlu hR q 2 (Or.inr rfl)

run_cmd do
  for declaration in #[``candidate_budget_grid] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
