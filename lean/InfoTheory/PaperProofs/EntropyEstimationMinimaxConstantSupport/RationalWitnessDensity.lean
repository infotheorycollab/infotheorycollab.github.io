import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.WitnessBudgetTransfer
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ObjectiveBandIntegrable
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.BandedWitnessObjective
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.WeightedSpectrum
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalWeightedIntegrability

/-! Draft: rational spectra approximate strict smooth witnesses in budgets and objective. -/
open MeasureTheory Real Set Polynomial
open scoped ContDiff NNReal ENNReal
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem rational_spectrum_approximates_strict_witness (ν : SignedMeasure ℝ) {A : ℝ}
    (hν : ν.map (fun x => -x) = ν) (hvar : ν.totalVariation univ < 1)
    (hmom : (∫ r : ℝ, r^2 ∂ν.totalVariation) < 4*A)
    (hsm : ContDiff ℝ ∞ (realSignedCosineTransform ν))
    {L U : ℝ} (hL : 1 < L) (hLU : L < U)
    (hgap : ∀ s, |s| ≤ L → realSignedCosineTransform ν s = 0)
    (hband : ∀ s, U < |s| → realSignedCosineTransform ν s = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ l u : ℚ, 1 < l ∧ l < u ∧ ∃ q : ℚ[X],
      (∫ r, |computableSpectrumInverse l u q r|) < 1 ∧
      (∫ r, r^2*|computableSpectrumInverse l u q r|) < 4*A ∧
      |(∫ s in (l : ℝ)..(u : ℝ),
        ((computableSpectrumPolynomial l u q).map (Rat.castHom ℝ)).eval s * s^(-(3 : ℝ))) -
        realCosineTail ν 1| < ε := by
  let f := realSignedCosineTransform ν
  obtain ⟨l,u,hl,hlL,hUu,happrox⟩ := exists_computableSpectrum_weighted hsm hL hLU hgap hband
  have hlu : (l : ℝ) < u := by linarith
  have hluq : l < u := by exact_mod_cast hlu
  have hlq : (1 : ℚ) < l := by exact_mod_cast hl
  have hfin : ν.totalVariation univ ≠ ⊤ := ne_of_lt (lt_of_lt_of_le hvar (by simp))
  have hv : ν.totalVariation.real univ < 1 := by
    have h := (ENNReal.toReal_lt_toReal hfin (by simp : (1 : ℝ≥0∞) ≠ ⊤)).2 hvar
    simpa [measureReal_def] using h
  let M : ℝ := min (min (1-ν.totalVariation.real univ)
      (4*A-(∫ r : ℝ, r^2 ∂ν.totalVariation))) ε
  have hM : 0 < M := by dsimp [M]; positivity
  let δ : ℝ := M/(2*(1+((u : ℝ)-l)))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hden : 0 < 2*(1+((u : ℝ)-l)) := by positivity
  have hδeq : δ*(2*(1+((u : ℝ)-l))) = M := by dsimp [δ]; exact div_mul_cancel₀ _ (ne_of_gt hden)
  have hδvar : δ < 1-ν.totalVariation.real univ := by
    have hm := min_le_left (min (1-ν.totalVariation.real univ)
      (4*A-(∫ r : ℝ, r^2 ∂ν.totalVariation))) ε
    have hm' := min_le_left (1-ν.totalVariation.real univ) (4*A-(∫ r : ℝ, r^2 ∂ν.totalVariation))
    nlinarith
  have hδmom : δ < 4*A-(∫ r : ℝ, r^2 ∂ν.totalVariation) := by
    have hm := min_le_left (min (1-ν.totalVariation.real univ)
      (4*A-(∫ r : ℝ, r^2 ∂ν.totalVariation))) ε
    have hm' := min_le_right (1-ν.totalVariation.real univ) (4*A-(∫ r : ℝ, r^2 ∂ν.totalVariation))
    nlinarith
  have hδε : ((u : ℝ)-l)*δ < ε := by
    have hm := min_le_right (min (1-ν.totalVariation.real univ)
      (4*A-(∫ r : ℝ, r^2 ∂ν.totalVariation))) ε
    nlinarith
  obtain ⟨q,hunif,herr,herrlt⟩ := happrox δ hδ
  let g := computableSpectrumInverse l u q
  let h := bandInverse l u f
  let p := fun s => ((computableSpectrumPolynomial l u q).map (Rat.castHom ℝ)).eval s
  have hp : Continuous p := (Polynomial.continuous _)
  have hg : Continuous g := by
    change Continuous (bandInverse (l : ℝ) (u : ℝ) p)
    exact bandInverse_continuous _ _ _ hp
  have hh : Continuous h := bandInverse_continuous _ _ _ hsm.continuous
  have hdensity : (volume : Measure ℝ).withDensityᵥ h = ν :=
    actual_banded_witness_eq_bandInverse ν hν hsm (by linarith) hlL hLU hUu hgap hband
  have hgb := computableSpectrumInverse_weighted_integrable hluq.le q
  have hb := witness_budget_transfer ν g h hg hh hdensity hgb herr
  have hpint := objective_band_intervalIntegrable (by linarith : (0 : ℝ) < l) hlu.le p hp
  have hfint := objective_band_intervalIntegrable (by linarith : (0 : ℝ) < l) hlu.le f hsm.continuous
  have ho := objective_uniform_transfer (by linarith : (1 : ℝ) ≤ l) hlu.le p f hδ.le hpint hfint
    (fun s hs => (hunif s hs).le)
  have htail := banded_witness_tail_eq_interval ν hl hlL hLU hUu hgap hband
  refine ⟨l,u,hlq,hluq,q,?_,?_,?_⟩
  · change (∫ r, |g r|) < 1
    linarith [hb.1]
  · change (∫ r, r^2*|g r|) < 4*A
    linarith [hb.2]
  · change |(∫ s in (l : ℝ)..(u : ℝ), p s*s^(-(3 : ℝ))) - realCosineTail ν 1| < ε
    rw [htail]
    exact ho.trans_lt hδε

run_cmd do
  for declaration in #[``rational_spectrum_approximates_strict_witness] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
