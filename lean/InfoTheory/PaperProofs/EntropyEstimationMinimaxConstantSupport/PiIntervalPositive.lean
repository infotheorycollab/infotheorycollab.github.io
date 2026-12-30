import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.PiRationalBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Positivity of the computable Leibniz lower endpoints. -/
open Real
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem piLowerRational_ge_one {n : ℕ} (hn : 1 ≤ n) : 1 ≤ piLowerRational n := by
  obtain ⟨hl, hu, hw⟩ := pi_rational_leibniz_certificate n
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hw' : (piUpperRational n : ℝ)-(piLowerRational n : ℝ) = 4/(4*(n : ℝ)+1) := by
    have hcast := congrArg (fun x : ℚ => (x : ℝ)) hw
    push_cast at hcast
    exact hcast
  have hd : 0 < 4*(n : ℝ)+1 := by linarith
  have hb : (4 : ℝ)/(4*(n : ℝ)+1) ≤ 1 := by
    apply (div_le_one hd).mpr
    linarith
  have h : (1 : ℝ) ≤ (piLowerRational n : ℝ) := by linarith [Real.pi_gt_three]
  exact_mod_cast h

run_cmd do
  for declaration in #[``piLowerRational_ge_one] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
