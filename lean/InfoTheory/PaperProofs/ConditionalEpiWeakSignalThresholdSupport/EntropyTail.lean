import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Weights
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open Set
namespace Bump
variable {j k : ℕ}


theorem mass_le_one (j : ℕ) : mass j ≤ 1 := by
  rw [← total.tsum_eq]
  exact total.summable.le_tsum j (fun i _ => (mass_pos i).le)

theorem sqrt_mass_le (j : ℕ) : √(mass j) ≤ (1/2:ℝ)^j := by
  rcases j.eq_zero_or_pos with h|h
  · rw [h,pow_zero]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by simpa using mass_le_one 0⟩
  refine le_trans ?_ (scale_le h)
  have hr : 0 < radius j := by linarith [large h]
  have hj : 1 ≤ (j:ℝ) := by exact_mod_cast h
  have hj' : 0 < (j:ℝ) := by linarith
  rw [scale,mass,if_neg h.ne',atom,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  field_simp
  nlinarith

/-- The tail entropy is finite even after taking absolute values. -/
theorem entropy_series : Summable (fun j => |mass j * log (mass j)|) := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) ?_
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 < 1)).mul_left 2)
  intro j
  have hp := mass_pos j
  rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hp.le
    (Real.log_nonpos hp.le (mass_le_one j)))]
  have hs := Real.sqrt_pos.mpr hp
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [Real.log_inv,Real.log_sqrt hp.le] at h
  have he : mass j * (√(mass j))⁻¹ = √(mass j) := by
    rw [← div_eq_mul_inv,div_eq_iff hs.ne',Real.mul_self_sqrt hp.le]
  nlinarith only [mul_le_mul_of_nonneg_left h hp.le,he,hp,sqrt_mass_le j]

theorem vanishing : Tendsto scale atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 < 1)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact inv_nonneg.mpr (by linarith [large hn] : 0 ≤ radius n)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn using scale_le hn

end Bump

open Lean in
run_cmd do
  for n in #[``Bump.mass_le_one, ``Bump.sqrt_mass_le, ``Bump.entropy_series, ``Bump.vanishing] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
