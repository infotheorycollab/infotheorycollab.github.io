import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.InverseFourierParity
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RealDensityPairing

/-! Identify a projected witness with its inverse-Fourier signed density. -/
open MeasureTheory Real
open scoped FourierTransform
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- A real even integrable spectrum with integrable inverse determines the
projected signed witness exactly, including Mathlib's $2π$ normalization. -/
theorem projected_witness_eq_inverse_density (σ : SignedMeasure ℂ)
    (f : ℝ → ℝ) (hf : Continuous f) (hfi : Integrable f)
    (heven : ∀ x, f (-x) = f x)
    (hInv : Integrable (𝓕⁻ (fun x : ℝ => (f x : ℂ))))
    (hspec : ∀ s : ℝ, f (s/(2*π)) = (planarWitnessFourier σ (s : ℂ)).re) :
    (volume : Measure ℝ).withDensityᵥ
      (fun r : ℝ => (𝓕⁻ (fun x : ℝ => (f x : ℂ)) r).re) = evenRealProjection σ := by
  let F : ℝ → ℂ := fun x => (f x : ℂ)
  let g : ℝ → ℝ := fun r => (𝓕⁻ F r).re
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
  have hgi : Integrable g := Complex.reCLM.integrable_comp hInv
  have hgeven : ∀ x, g (-x) = g x := by
    intro x
    unfold g
    rw [inverse_fourier_even F (fun x => by simp [F, heven x]) x]
  apply evenRealProjection_eq_density σ g hgcont.measurable hgi hgeven
  intro s
  exact (inverse_even_real_cosine_minimal f hf hfi heven hInv s).trans (hspec s)

run_cmd do
  for declaration in #[``projected_witness_eq_inverse_density] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
