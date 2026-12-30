import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Algebraic strict curvature of the Gaussian cloud log-determinant.
The identity with physical mutual information is a separate obligation. -/
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- The negative second derivative of a nontrivial scalar log-ratio is
strictly positive for every nonnegative gain. -/
theorem gaussian_cloud_curvature_pos {a b t : ℝ} (hb : 0 ≤ b) (hba : b < a) (ht : 0 ≤ t) :
    0 < a^2/(1+t*a)^2 - b^2/(1+t*b)^2 := by
  have ha : 0 < a := lt_of_le_of_lt hb hba
  have hda : 0 < 1+t*a := by positivity
  have hdb : 0 < 1+t*b := by positivity
  have hquot : b/(1+t*b) < a/(1+t*a) := by
    apply (div_lt_div_iff₀ hdb hda).2
    nlinarith
  have hq0 : 0 ≤ b/(1+t*b) := div_nonneg hb hdb.le
  have he : b^2/(1+t*b)^2 = (b/(1+t*b))^2 := by rw [div_pow]
  have he' : a^2/(1+t*a)^2 = (a/(1+t*a))^2 := by rw [div_pow]
  rw [he, he']
  nlinarith

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``gaussian_cloud_curvature_pos).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "gaussian_cloud_curvature_pos depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.FadingBcStochasticOrders
