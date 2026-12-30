import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Survivors

/-! Use a deterministic prefix shorter than the mean by n/log(n+1).
Its relative length tends to 1-d, and its failure probability tends to zero. -/
noncomputable section
open Real Filter Finset
open scoped Topology
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

def retainedFraction (d : ℝ) (n : ℕ) := 1-d-(log (n+1:ℝ))⁻¹
def cutoff (d : ℝ) (n : ℕ) := ⌊retainedFraction d n * n⌋₊

variable {d : ℝ}

theorem shifted_top : Tendsto (fun n : ℕ => (n+1:ℝ)) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

theorem length_cost_limit (k : ℕ) :
    Tendsto (fun n : ℕ => log (n+1:ℝ)^k / n) atTop (𝓝 0) := by
  simpa [Function.comp_def] using
    (tendsto_pow_log_div_mul_add_atTop 1 (-1) k one_ne_zero).comp shifted_top

theorem fraction_limit (d : ℝ) : Tendsto (retainedFraction d) atTop (𝓝 (1-d)) := by
  unfold retainedFraction
  simpa [Function.comp_def] using
    (tendsto_const_nhds (x := 1-d)).sub (tendsto_log_atTop.comp shifted_top).inv_tendsto_atTop

theorem cutoff_limits (hu : d < 1) :
    Tendsto (cutoff d) atTop atTop ∧
    Tendsto (fun n : ℕ => (cutoff d n : ℝ) / n) atTop (𝓝 (1-d)) := by
  have h := (fraction_limit d).pos_mul_atTop (sub_pos.mpr hu) tendsto_natCast_atTop_atTop
  refine ⟨tendsto_nat_floor_atTop.comp h, ?_⟩
  have hh := (tendsto_nat_floor_div_atTop.comp h).mul (fraction_limit d)
  rw [one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [(fraction_limit d).eventually (lt_mem_nhds (sub_pos.mpr hu)),
    eventually_gt_atTop (0:ℕ)] with n hn hn'
  simp only [Function.comp_apply,cutoff]
  field_simp

namespace StationaryLaw
variable (X : StationaryLaw)

theorem short_limit (hd : 0 ≤ d) (hu : d < 1) :
    Tendsto (fun n => X.shortMass d n (cutoff d n)) atTop (𝓝 0) := by
  have hh := (length_cost_limit 2).mul_const (d*(1-d))
  rw [zero_mul] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards with n
    apply sum_nonneg
    intro y _
    split
    · exact le_rfl
    · exact X.trace_nonneg hd hu n y
  filter_upwards [(fraction_limit d).eventually (lt_mem_nhds (sub_pos.mpr hu)),
    eventually_gt_atTop (0:ℕ)] with n hn hn'
  have hl : 0 < log (n+1:ℝ) := log_pos (by simpa using (show (0:ℝ) < n by positivity))
  have hm : (cutoff d n : ℝ) ≤ (1-d)*n - n/log (n+1:ℝ) := by
    refine (Nat.floor_le (mul_nonneg hn.le (Nat.cast_nonneg _))).trans_eq ?_
    unfold retainedFraction
    rw [div_eq_mul_inv]; ring
  have hp := X.short_bound hd hu n (cutoff d n) (by positivity) hm
  refine (le_div_iff₀ (by positivity : 0 < ((n:ℝ)/log (n+1:ℝ))^2)).mpr hp |>.trans_eq ?_
  field_simp

end StationaryLaw
open Lean in
run_cmd do
  for nm in #[``shifted_top,``length_cost_limit,``fraction_limit,``cutoff_limits,
      ``StationaryLaw.short_limit] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
