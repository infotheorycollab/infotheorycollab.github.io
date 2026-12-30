import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Even integrable functions split into finite and positive-tail contributions. -/
open MeasureTheory Set
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem even_integral_split (f : ℝ → ℝ) (hi : Integrable f)
    (he : ∀ x, f (-x) = f x) (R : ℝ) :
    (∫ x, f x) = 2*((∫ x in (0 : ℝ)..R, f x)+(∫ x in Ioi R, f x)) := by
  have hf : (fun x : ℝ => f |x|) = f := by
    funext x
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, he]
  rw [← hf, integral_comp_abs]
  rw [hf, intervalIntegral.integral_interval_add_Ioi hi.integrableOn hi.integrableOn]

run_cmd do
  for declaration in #[``even_integral_split] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
