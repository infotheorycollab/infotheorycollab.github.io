import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Simulation
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Filter Topology

theorem fraction_limit {e : ℕ → ℕ} {f : ℕ → ℝ} {r : ℝ} (hf : Tendsto f atTop (𝓝 1))
    (he : ∀ n : ℕ, ((e n:ℝ)-n*r)^2 ≤ n^2*(1-f n+1/n)) :
    Tendsto (fun n : ℕ => (e n : ℝ)/n) atTop (𝓝 r) := by
  have hl : Tendsto (fun n : ℕ => √(1-f n+1/n)) atTop (𝓝 0) := by
    simpa using ((hf.const_sub 1).add tendsto_one_div_atTop_nhds_zero_nat).sqrt
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
  · exact Eventually.of_forall (fun _ => norm_nonneg _)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [Real.norm_eq_abs]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs,show (e n:ℝ)/n-r = (e n-n*r)/n by field_simp,div_pow,div_le_iff₀ (by positivity)]
  linarith only [he n]

theorem raw_limit {e : ℕ → ℕ} {r : ℝ}
    (hl : Tendsto (fun n : ℕ => (e n : ℝ)/n) atTop (𝓝 r)) (hb : ∀ n, e n ≤ n) :
    Tendsto (fun n : ℕ => ((n-e n:ℕ):ℝ)/n) atTop (𝓝 (1-r)) := by
  apply (hl.const_sub 1).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [Nat.cast_sub (hb n),sub_div,div_self hp.ne']

theorem net_limit {e : ℕ → ℕ} {r : ℝ}
    (hl : Tendsto (fun n : ℕ => (e n : ℝ)/n) atTop (𝓝 r)) (R a : ℝ) :
    Tendsto (fun n : ℕ => (n*R-e n*a)/n) atTop (𝓝 (R-r*a)) := by
  apply ((hl.mul_const a).const_sub R).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  field_simp

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.fraction_limit, ``PPT.raw_limit, ``PPT.net_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
