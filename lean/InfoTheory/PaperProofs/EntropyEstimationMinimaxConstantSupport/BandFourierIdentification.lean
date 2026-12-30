import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.InverseScaledCosine
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CosineBandSymmetry
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ActualSmoothWitness

/-! Identify the inverse Fourier density with the printed inverse band integral. -/
open MeasureTheory Real Set
open scoped FourierTransform ContDiff
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- The inverse Fourier density of an even two-band spectrum equals its
positive-band inverse cosine integral, with the exact `1/π` normalization. -/
theorem inverse_scaled_spectrum_eq_bandInverse (φ : ℝ → ℝ)
    (hi : Integrable (fun x : ℝ => φ ((2*π)*x)))
    (heven : ∀ x, φ (-x) = φ x) {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    (hzero : ∀ s : ℝ, 0 < s → s ∉ Icc l u → φ s = 0) (r : ℝ) :
    (𝓕⁻ (fun x : ℝ => (φ ((2*π)*x) : ℂ)) r).re = bandInverse l u φ r := by
  rw [inverse_scaled_spectrum_real φ hi r,
    even_cosine_integral_eq_twice_band φ heven hl hlu hzero r]
  unfold bandInverse
  let I : ℝ := ∫ s in l..u, φ s*cos (s*r)
  change (2*I)/(2*π) = I/π
  field_simp
  <;> ring

/-- An actual even smooth witness with a strict low-frequency gap and bounded
spectrum is exactly the signed density of the printed inverse-band integral. -/
theorem actual_banded_witness_eq_bandInverse (ν : SignedMeasure ℝ)
    (hν : ν.map (fun x => -x) = ν)
    (hsm : ContDiff ℝ ∞ (realSignedCosineTransform ν))
    {L U l u : ℝ} (hL : 0 < l) (hlL : l < L) (hLU : L < U) (hUu : U < u)
    (hgap : ∀ s : ℝ, |s| ≤ L → realSignedCosineTransform ν s = 0)
    (hband : ∀ s : ℝ, U < |s| → realSignedCosineTransform ν s = 0) :
    (volume : Measure ℝ).withDensityᵥ (bandInverse l u (realSignedCosineTransform ν)) = ν := by
  let φ := realSignedCosineTransform ν
  have hlu : l ≤ u := by linarith
  have hc : HasCompactSupport φ := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -U) (b := U))
    intro s hs
    have hne : φ s ≠ 0 := hs
    exact abs_le.mp (le_of_not_gt (fun h => hne (hband s h)))
  have hscale : HasCompactSupport (fun x : ℝ => φ ((2*π)*x)) := by
    simpa only [smul_eq_mul] using hc.comp_smul
      (c := (2*π : ℝ)) (by positivity : (2*π : ℝ) ≠ 0)
  have hcont : Continuous (fun x : ℝ => φ ((2*π)*x)) :=
    hsm.continuous.comp (by fun_prop)
  have hi : Integrable (fun x : ℝ => φ ((2*π)*x)) :=
    hcont.integrable_of_hasCompactSupport hscale
  have heven (s : ℝ) : φ (-s) = φ s := by
    unfold φ realSignedCosineTransform
    simp only [neg_mul, cos_neg]
  have hzero (s : ℝ) (hs : 0 < s) (hout : s ∉ Icc l u) : φ s = 0 := by
    have hsabs : |s| = s := abs_of_pos hs
    by_cases hsl : s < l
    · apply hgap s
      rw [hsabs]
      linarith
    · apply hband s
      rw [hsabs]
      have hsu : u < s := by
        have : ¬ (s ≤ u) := by
          intro hsu
          exact hout ⟨le_of_not_gt hsl, hsu⟩
        exact lt_of_not_ge this
      linarith
  have hfun : (fun r : ℝ => (𝓕⁻ (fun x : ℝ => (φ ((2*π)*x) : ℂ)) r).re) =
      bandInverse l u φ := by
    funext r
    exact inverse_scaled_spectrum_eq_bandInverse φ hi heven hL hlu hzero r
  have hid := actual_banded_witness_inverse_density ν hν hsm U hband
  change (volume : Measure ℝ).withDensityᵥ
    (fun r : ℝ => (𝓕⁻ (fun x : ℝ => (φ ((2*π)*x) : ℂ)) r).re) = ν at hid
  rw [hfun] at hid
  exact hid

run_cmd do
  for declaration in #[``inverse_scaled_spectrum_eq_bandInverse, ``actual_banded_witness_eq_bandInverse] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
