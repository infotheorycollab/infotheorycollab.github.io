import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
noncomputable section
namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
open scoped Classical BigOperators

/-- Coordinatewise squared error for a no-intercept estimator, with the
raw cross term displayed explicitly. No centering or independence is assumed. -/
theorem blockLinearEstimator_error {n : ℕ} (x z : Fin n → ℝ) (t c : ℝ) :
    (∑ i, (x i - c * (Real.sqrt t * x i + z i))^2) =
      (1-c*Real.sqrt t)^2 * (∑ i, (x i)^2) + c^2 * (∑ i, (z i)^2) -
      2*c*(1-c*Real.sqrt t) * (∑ i, x i * z i) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The paper's normalized linear-estimation risk, optimized at its
no-intercept coefficient. This includes zero input power and zero SNR. -/
theorem blockLinearEstimator_optimal (v t : ℝ) (hv : 0 ≤ v) (ht : 0 ≤ t) :
    let c := Real.sqrt t * v / (1+t*v)
    (1-c*Real.sqrt t)^2 * v + c^2 = v/(1+t*v) := by
  have hd : 0 < 1+t*v := by positivity
  have hs : (Real.sqrt t)^2 = t := Real.sq_sqrt ht
  have hs4 : (Real.sqrt t)^4 = t^2 := by
    rw [show (4 : ℕ) = 2*2 by norm_num, pow_mul, hs]
  dsimp only
  field_simp
  ring_nf
  simp only [hs4, hs]
  ring

open Lean in
run_cmd do
  for decl in #[``blockLinearEstimator_error, ``blockLinearEstimator_optimal] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
