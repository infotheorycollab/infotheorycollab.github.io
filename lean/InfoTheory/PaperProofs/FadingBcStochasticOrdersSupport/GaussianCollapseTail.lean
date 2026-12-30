import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

open Filter
open scoped Topology
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- Two logarithmic capacity bounds are dominated at high power by any
positive linear supporting-tangent slope. -/
theorem two_log_capacity_bounds_o_linear {a b k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hk : 0 < k) (c : ℝ) :
    ∀ᶠ p : ℝ in atTop,
      Real.log (1+a*p) + Real.log (1+b*p) + c ≤ k*p := by
  let C := Real.log (1+a) + Real.log (1+b) + c
  have hlim : Tendsto (fun p : ℝ => Real.log p / p) atTop (𝓝 0) := by
    simpa only [Function.id_def] using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hsmall := (tendsto_order.1 hlim).2 (k/4) (by positivity)
  filter_upwards [hsmall, eventually_gt_atTop (max 1 (4*C/k))] with p hp hpbig
  have hp1 : 1 < p := lt_of_le_of_lt (le_max_left _ _) hpbig
  have hp0 : 0 < p := by linarith
  have hC : 4*C/k < p := lt_of_le_of_lt (le_max_right _ _) hpbig
  have hCp : 4*C < k*p := by simpa [mul_comm] using (div_lt_iff₀ hk).mp hC
  have hlp : Real.log p < (k/4)*p := (div_lt_iff₀ hp0).mp hp
  have hloga : Real.log (1+a*p) ≤ Real.log p + Real.log (1+a) := by
    have hineq : 1+a*p ≤ p*(1+a) := by nlinarith
    have hlog := Real.log_le_log (by positivity : 0 < 1+a*p) hineq
    simpa [Real.log_mul hp0.ne' (by positivity : (1+a) ≠ 0)] using hlog
  have hlogb : Real.log (1+b*p) ≤ Real.log p + Real.log (1+b) := by
    have hineq : 1+b*p ≤ p*(1+b) := by nlinarith
    have hlog := Real.log_le_log (by positivity : 0 < 1+b*p) hineq
    simpa [Real.log_mul hp0.ne' (by positivity : (1+b) ≠ 0)] using hlog
  dsimp [C] at hCp
  nlinarith

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``two_log_capacity_bounds_o_linear).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "two_log_capacity_bounds_o_linear depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.FadingBcStochasticOrders
