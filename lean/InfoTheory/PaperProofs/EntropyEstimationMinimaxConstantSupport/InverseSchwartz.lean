import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.InverseFourierParity
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! Compact smooth spectra have integrable inverse Fourier transforms. -/
open MeasureTheory Real
open scoped FourierTransform SchwartzMap ContDiff
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- The inverse transform of an actual real smooth compactly supported
spectrum is integrable, via its Schwartz representative. -/
theorem inverse_fourier_integrable_of_smooth_compact (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (hcompact : HasCompactSupport f) :
    Integrable (𝓕⁻ (fun x : ℝ => (f x : ℂ))) := by
  have hc : HasCompactSupport (fun x : ℝ => (f x : ℂ)) :=
    hcompact.comp_left Complex.ofReal_zero
  have hs : ContDiff ℝ ∞ (fun x : ℝ => (f x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hf
  let F : 𝓢(ℝ,ℂ) := hc.toSchwartzMap hs
  have hi : Integrable (fun x : ℝ => (𝓕⁻ F : 𝓢(ℝ,ℂ)) x) :=
    (𝓕⁻ F : 𝓢(ℝ,ℂ)).integrable
  rw [SchwartzMap.fourierInv_coe] at hi
  change Integrable (𝓕⁻ (fun x : ℝ => (f x : ℂ))) at hi
  exact hi

run_cmd do
  for declaration in #[``inverse_fourier_integrable_of_smooth_compact] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
