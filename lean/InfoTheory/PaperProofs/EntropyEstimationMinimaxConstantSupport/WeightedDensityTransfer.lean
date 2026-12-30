import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! Weighted L1 control transfers strict variation and moment budgets. -/
open MeasureTheory Real
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- Weighted L1 error controls both variation mass and the squared-radius
moment of an approximating density, with coefficient one. -/
theorem weighted_density_budget_transfer (g h : ℝ → ℝ)
    (hg0 : Integrable (fun r => |g r|)) (hh0 : Integrable (fun r => |h r|))
    (hg2 : Integrable (fun r => r^2*|g r|)) (hh2 : Integrable (fun r => r^2*|h r|))
    (herr : Integrable (fun r => (1+r^2)*|g r-h r|)) :
    (∫ r, |g r|) ≤ (∫ r, |h r|) + ∫ r, (1+r^2)*|g r-h r| ∧
    (∫ r, r^2*|g r|) ≤ (∫ r, r^2*|h r|) + ∫ r, (1+r^2)*|g r-h r| := by
  have hp (r : ℝ) : |g r| ≤ |h r| + |g r-h r| := by
    have htriangle := abs_add_le (g r-h r) (h r)
    rw [sub_add_cancel] at htriangle
    linarith
  constructor
  · have hi := integral_mono hg0 (hh0.add herr) (fun r => by
      change |g r| ≤ |h r| + (1+r^2)*|g r-h r|
      have := hp r
      nlinarith [sq_nonneg r, abs_nonneg (g r-h r),
        mul_nonneg (sq_nonneg r) (abs_nonneg (g r-h r))])
    simpa only [Pi.add_apply, integral_add hh0 herr] using hi
  · have hi := integral_mono hg2 (hh2.add herr) (fun r => by
      change r^2*|g r| ≤ r^2*|h r| + (1+r^2)*|g r-h r|
      have ht := mul_le_mul_of_nonneg_left (hp r) (sq_nonneg r)
      nlinarith [abs_nonneg (g r-h r)])
    simpa only [Pi.add_apply, integral_add hh2 herr] using hi

run_cmd do
  for declaration in #[``weighted_density_budget_transfer] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
