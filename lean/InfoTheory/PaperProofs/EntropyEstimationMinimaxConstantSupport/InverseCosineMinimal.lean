import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CosineFourierNormalization

/-! Minimal integrability hypotheses for real-even Fourier inversion. -/
open MeasureTheory Real
open scoped FourierTransform
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- Integrability of the Fourier and inverse Fourier transforms is equivalent. -/
theorem integrable_fourier_of_inverse {F : ℝ → ℂ} (hInv : Integrable (𝓕⁻ F)) :
    Integrable (𝓕 F) := by
  have he : 𝓕⁻ F = (𝓕 F) ∘ (fun x : ℝ => -x) := by
    funext x
    exact Real.fourierInv_eq_fourier_neg F x
  rw [he] at hInv
  exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
    measurableEmbedding_neg).mp hInv

/-- An even real spectrum is recovered as the cosine transform of its real
inverse density, assuming only integrability of the spectrum and its inverse. -/
theorem inverse_even_real_cosine_minimal (f : ℝ → ℝ) (hf : Continuous f)
    (hfi : Integrable f) (heven : ∀ x, f (-x) = f x)
    (hInv : Integrable (𝓕⁻ (fun x : ℝ => (f x : ℂ)))) (s : ℝ) :
    (∫ r : ℝ, (𝓕⁻ (fun x : ℝ => (f x : ℂ)) r).re * cos (s*r)) =
      f (s/(2*π)) :=
  inverse_even_real_cosine f hf hfi heven (integrable_fourier_of_inverse hInv) hInv s

run_cmd do
  for declaration in #[``integrable_fourier_of_inverse, ``inverse_even_real_cosine_minimal] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
