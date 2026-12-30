import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.InverseCosineMinimal

/-! Parity of the inverse transform, used to build even signed densities. -/
open MeasureTheory Real
open scoped FourierTransform
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- Inverse Fourier transformation preserves evenness. -/
theorem inverse_fourier_even (F : ℝ → ℂ) (heven : ∀ x, F (-x) = F x) (r : ℝ) :
    (𝓕⁻ F) (-r) = (𝓕⁻ F) r := by
  have h := Real.fourierInv_comp_linearIsometry
    (LinearIsometryEquiv.neg ℝ (E := ℝ)) F r
  have he : F ∘ (LinearIsometryEquiv.neg ℝ (E := ℝ)) = F := by
    funext x
    exact heven x
  rw [he] at h
  exact h.symm

run_cmd do
  for declaration in #[``inverse_fourier_even] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
