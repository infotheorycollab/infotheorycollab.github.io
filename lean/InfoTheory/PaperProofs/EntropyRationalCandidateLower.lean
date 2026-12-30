import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalWitnessGap

/-! A certified rational-band witness gives a rigorous finite-budget lower bound. -/
open MeasureTheory Real Set Polynomial
open scoped NNReal
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- If the actual rational inverse density satisfies the two printed budgets,
its positive-band objective is a lower bound for the finite-budget constant. -/
theorem rational_witness_objective_le_constant {a : ℝ} (ha : 0 ≤ a)
    {l u : ℚ} (hl : 1 < l) (hlu : l ≤ u) (q : ℚ[X])
    (hnorm : (SignedMeasure.totalVariation ((volume : Measure ℝ).withDensityᵥ (computableSpectrumInverse l u q))) univ ≤ 1)
    (hint : Integrable (fun r : ℝ => r^2)
      (SignedMeasure.totalVariation ((volume : Measure ℝ).withDensityᵥ (computableSpectrumInverse l u q))))
    (hmom : (∫ r : ℝ, r^2 ∂(SignedMeasure.totalVariation ((volume : Measure ℝ).withDensityᵥ
      (computableSpectrumInverse l u q)))) ≤ 4*a) :
    (∫ s in (l : ℝ)..(u : ℝ),
      ((computableSpectrumPolynomial l u q).map (Rat.castHom ℝ)).eval s * s ^ (-(3 : ℝ))) ≤
      entropyApproximationConstant a := by
  let ν : SignedMeasure ℝ := (volume : Measure ℝ).withDensityᵥ (computableSpectrumInverse l u q)
  let σ : SignedMeasure ℝ≥0 := ν.map entropyRadiusSquared
  have hνeven : ν.map (fun x => -x) = ν := by
    apply realDensity_even _ (computableSpectrumInverse_integrable hlu q)
    intro x
    change bandInverse (l : ℝ) (u : ℝ)
      (fun t => ((computableSpectrumPolynomial l u q).map (Rat.castHom ℝ)).eval t) (-x) = _
    exact bandInverse_even _ _ _ _
  have he : signedRadiusMeasure σ = ν := signedRadiusMeasure_map_inverse ν hνeven
  have hgap : ∀ t ∈ Icc (0 : ℝ) 1, witnessBesselTransform σ t = 0 := by
    apply (witnessBesselTransform_cosine_gap_iff σ).2
    intro s hs
    rw [← realSignedCosineTransform_radius, he]
    exact rational_witness_has_unit_gap hl hlu q s (abs_le.mpr hs)
  have hmass : witnessVariation σ univ ≤ 1 := by
    change σ.totalVariation univ ≤ 1
    rw [← signedRadiusMeasure_totalVariation σ, he]
    exact hnorm
  have hintσ : Integrable (fun y : ℝ≥0 => (y : ℝ)) (witnessVariation σ) := by
    change Integrable (fun y : ℝ≥0 => (y : ℝ)) σ.totalVariation
    exact (signedRadiusMeasure_integrable_sq_iff σ).1 (he.symm ▸ hint)
  have hmσ : (∫ y : ℝ≥0, (y : ℝ) ∂witnessVariation σ) ≤ a := by
    change (∫ y : ℝ≥0, (y : ℝ) ∂σ.totalVariation) ≤ a
    change (∫ r : ℝ, r^2 ∂ν.totalVariation) ≤ 4*a at hmom
    rw [← he, signedRadiusMeasure_sq_moment] at hmom
    linarith
  have hobj : realCosineTail ν 1 = witnessIntegral σ entropyTarget_c0 := by
    rw [← he]
    unfold realCosineTail
    simp only [realSignedCosineTransform_radius]
    exact (witness_entropyTarget_cosine_tail σ hgap).symm
  rw [← rational_witness_objective hl hlu q]
  change realCosineTail ν 1 ≤ _
  rw [hobj]
  exact witnessEntropyTarget_le_approximationConstant ha σ ⟨hmass,hintσ,hmσ⟩ hgap

run_cmd do
  for declaration in #[``rational_witness_objective_le_constant] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
