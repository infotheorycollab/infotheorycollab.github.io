import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Envelope
import Mathlib.Analysis.SpecificLimits.Basic
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Boundary
open Filter Topology

theorem ceil_bounds {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n) :
    x ≤ (⌈x*n⌉₊ : ℝ)/n ∧ (⌈x*n⌉₊ : ℝ)/n ≤ x + 1/n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  constructor
  · exact (le_div_iff₀ hp).mpr (Nat.le_ceil _)
  rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  exact (Nat.ceil_lt_add_one (by positivity)).le

theorem ceil_limit {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => (⌈x*n⌉₊ : ℝ)/n) atTop (𝓝 x) := by
  have ht : Tendsto (fun n : ℕ => x+1/(n:ℝ)) atTop (𝓝 x) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.const_add x
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact (eventually_gt_atTop 0).mono fun _ hn => (ceil_bounds hx hn).1
  exact (eventually_gt_atTop 0).mono fun _ hn => (ceil_bounds hx hn).2

theorem overhead :
    Tendsto (fun n : ℕ => log (n+1)/n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => log n/n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun n : ℕ => 2*(log n/n)) atTop (𝓝 0) by simpa using ht.const_mul 2) ?_ ?_
  · exact Eventually.of_forall fun n => div_nonneg (Real.log_nonneg (by simp)) (by positivity)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hp : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hh := Real.log_le_log (by positivity : (0:ℝ) < n+1)
    (show (n:ℝ)+1 ≤ (n:ℝ)^2 by nlinarith)
  rw [Real.log_pow] at hh
  push_cast at hh
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hh (by positivity)

theorem curve_limit {p : ℝ} (hp : 0 < p) (hu : p < 1/2) :
    Tendsto (fun n : ℕ => (curve p ((⌈θ p*n⌉₊ : ℝ)/n) - log (n+1)/n)/log 2)
      atTop (𝓝 (globalBound p)) := by
  have hc : Continuous (curve p) := by unfold curve; fun_prop
  have hl := hc.continuousAt.tendsto.comp (ceil_limit (theta_pos hp hu).le)
  simpa [globalBound,Function.comp_def] using (hl.sub overhead).div_const (log 2)

end Boundary

open Lean in
run_cmd do
  for n in #[``Boundary.ceil_bounds, ``Boundary.ceil_limit, ``Boundary.overhead, ``Boundary.curve_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
