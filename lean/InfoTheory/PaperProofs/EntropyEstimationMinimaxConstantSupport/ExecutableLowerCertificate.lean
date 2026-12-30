import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ExecutableBudgetCertificate
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CandidateMomentIntegrable
import InfoTheory.PaperProofs.EntropyRationalCandidateLower

/-! Soundness of executable rational budget tests for the lower objective. -/
open MeasureTheory Set Polynomial Real
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem executable_budget_implies_lower_bound {a : ℝ} (ha : 0 ≤ a) {l u R : ℚ}
    (hl : 1 < l) (hlu : l ≤ u) (hR : 0 < R) (coeffs : List ℚ)
    {N : ℕ} (hN : 0 < N) (n k : ℕ) (hk : 1 ≤ k)
    (hMass : (executableBudgetUpper l u R coeffs N n k 0 : ℝ) ≤ 1)
    (hMoment : (executableBudgetUpper l u R coeffs N n k 2 : ℝ) ≤ 4*a) :
    (∫ s in (l : ℝ)..(u : ℝ),
      ((computableSpectrumPolynomial l u (rationalPolynomialOfList coeffs)).map (Rat.castHom ℝ)).eval s *
        s ^ (-(3 : ℝ))) ≤ entropyApproximationConstant a := by
  let q := rationalPolynomialOfList coeffs
  let g := computableSpectrumInverse l u q
  let ν : SignedMeasure ℝ := (volume : Measure ℝ).withDensityᵥ g
  have hi : Integrable g := computableSpectrumInverse_integrable hlu q
  have hf : ν.totalVariation univ ≠ ⊤ := by
    change (SignedMeasure.totalVariation ((volume : Measure ℝ).withDensityᵥ g)) univ ≠ ⊤
    rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_withDensityᵥ hi,
      withDensity_apply _ MeasurableSet.univ]
    simp only [setLIntegral_univ]
    exact ne_of_lt ((hasFiniteIntegral_iff_eNorm).1 hi.hasFiniteIntegral)
  have hl0 : 0 ≤ l := by linarith
  have hb := executable_budget_certificate hl0 hlu hR coeffs hN n k hk
  dsimp only at hb
  have hm : ν.totalVariation univ ≤ 1 := by
    apply (ENNReal.toReal_le_toReal hf (by simp)).1
    simpa only [ENNReal.toReal_one, ← measureReal_def] using hb.1.trans hMass
  have hsecond : (∫ r : ℝ, r^2 ∂ν.totalVariation) ≤ 4*a := hb.2.trans hMoment
  exact rational_witness_objective_le_constant ha hl hlu q hm
    (candidate_secondMoment_integrable hlu q) hsecond

run_cmd do
  for declaration in #[``executable_budget_implies_lower_bound] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
