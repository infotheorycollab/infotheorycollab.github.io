import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.InverseSignedWitness
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.InverseSchwartz

/-! Signed inverse-density identification for smooth compact spectra. -/
open MeasureTheory Real
open scoped FourierTransform ContDiff
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- A projected signed witness with an even smooth compact spectrum is exactly
its inverse-Fourier density, with all analytic integrability requirements proved. -/
theorem projected_witness_eq_smooth_inverse_density (σ : SignedMeasure ℂ)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hcompact : HasCompactSupport f)
    (heven : ∀ x, f (-x) = f x)
    (hspec : ∀ s : ℝ, f (s/(2*π)) = (planarWitnessFourier σ (s : ℂ)).re) :
    (volume : Measure ℝ).withDensityᵥ
      (fun r : ℝ => (𝓕⁻ (fun x : ℝ => (f x : ℂ)) r).re) = evenRealProjection σ :=
  projected_witness_eq_inverse_density σ f hf.continuous
    (hf.continuous.integrable_of_hasCompactSupport hcompact) heven
    (inverse_fourier_integrable_of_smooth_compact f hf hcompact) hspec

/-- Any even signed real witness with a smooth compact scaled cosine spectrum
is the signed measure defined by the inverse Fourier density. -/
theorem even_witness_eq_smooth_inverse_density (ν : SignedMeasure ℝ)
    (hν : ν.map (fun x => -x) = ν) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (hcompact : HasCompactSupport f)
    (heven : ∀ x, f (-x) = f x)
    (hspec : ∀ s : ℝ, f (s/(2*π)) = realSignedCosineTransform ν s) :
    (volume : Measure ℝ).withDensityᵥ
      (fun r : ℝ => (𝓕⁻ (fun x : ℝ => (f x : ℂ)) r).re) = ν := by
  let F : ℝ → ℂ := fun x => (f x : ℂ)
  let g : ℝ → ℝ := fun r => (𝓕⁻ F r).re
  have hfi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hcompact
  have hi : Integrable (𝓕⁻ F) := inverse_fourier_integrable_of_smooth_compact f hf hcompact
  have hF : Integrable F := hfi.ofReal
  have hcont : Continuous (𝓕 F) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hF
  have hgcont : Continuous g := by
    have hinv : 𝓕⁻ F = (𝓕 F) ∘ (fun r : ℝ => -r) := by
      funext r
      exact Real.fourierInv_eq_fourier_neg F r
    unfold g
    rw [hinv]
    exact Complex.continuous_re.comp (hcont.comp continuous_neg)
  have hgi : Integrable g := Complex.reCLM.integrable_comp hi
  have hgeven : ∀ x, g (-x) = g x := by
    intro x
    unfold g
    rw [inverse_fourier_even F (fun x => by simp [F, heven x]) x]
  apply realSignedCosineTransform_injective_even _ ν (realDensity_even g hgi hgeven) hν
  funext s
  rw [realSignedCosineTransform_withDensity g hgcont.measurable hgi]
  exact (inverse_even_real_cosine_minimal f hf.continuous hfi heven hi s).trans (hspec s)

run_cmd do
  for declaration in #[``projected_witness_eq_smooth_inverse_density, ``even_witness_eq_smooth_inverse_density] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
