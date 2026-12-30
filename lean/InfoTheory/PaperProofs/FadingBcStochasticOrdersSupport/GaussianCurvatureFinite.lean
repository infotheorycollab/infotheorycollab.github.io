import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

open MeasureTheory Set
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- The weighted Gaussian curvature integral on a bounded interval. -/
theorem gaussian_curvature_weighted_integral {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) :
    (∫ t in (0 : ℝ)..s, t * (a^2/(1+a*t)^2)) =
      Real.log (1+a*s) + (1/(1+a*s)) - 1 := by
  let F := fun t : ℝ => Real.log (1+a*t) + 1/(1+a*t)
  let f := fun t : ℝ => t * (a^2/(1+a*t)^2)
  have hden (x : ℝ) (hx : x ∈ Icc 0 s) : 1+a*x ≠ 0 := by
    have hx0 : 0 ≤ x := hx.1
    positivity
  have hd (x : ℝ) (hx : x ∈ uIcc (0 : ℝ) s) : HasDerivAt F (f x) x := by
    have hx' : x ∈ Icc 0 s := by simpa [uIcc_of_le hs] using hx
    have hn := hden x hx'
    have hbase := (hasDerivAt_const x 1).add ((hasDerivAt_const x a).mul (hasDerivAt_id x))
    have hh := (hbase.log hn).add ((hasDerivAt_const x 1).div hbase hn)
    convert hh using 1
    · ext t
      rfl
    · dsimp [f]
      field_simp
      ring
  have hc : ContinuousOn f (uIcc (0 : ℝ) s) := by
    have hn : ContinuousOn (fun _ : ℝ => a^2) (uIcc (0 : ℝ) s) := continuousOn_const
    have hd : ContinuousOn (fun x : ℝ => (1+a*x)^2) (uIcc (0 : ℝ) s) := by fun_prop
    refine continuousOn_id.mul (hn.div hd ?_)
    intro x hx
    have hx' : x ∈ Icc 0 s := by simpa [uIcc_of_le hs] using hx
    change (1+a*x)^2 ≠ 0
    exact pow_ne_zero _ (hden x hx')
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  simpa [F,f] using he

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``gaussian_curvature_weighted_integral).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "gaussian_curvature_weighted_integral depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.FadingBcStochasticOrders
