import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Moments
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Limits

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds

open Real Filter
open scoped Topology

noncomputable def ridgeTau (d : ℕ) :=
  ridgeB / ridgeH d ridgeB * (((d:ℝ)+1)/(d+1/2)) ^ ((d:ℝ)/2)

theorem ridgeTau_limit :
    Tendsto ridgeTau atTop (𝓝 (3/4 * exp (1/4))) := by
  have hp := ridgeB_pos
  have h := ((tendsto_const_nhds (x := ridgeB)).div ridgeH_limit
    (by positivity)).mul ridge_ratio
  rw [div_div_eq_mul_div, div_one, ← sq, ridgeB_sq] at h
  exact h

theorem ridge_asymptotic :
    Tendsto (fun d : ℕ => d * ((ridgeTau d) ^ ((-2:ℝ)/d) - 1)) atTop
      (𝓝 (2*log (4/3) - 1/2)) :=
  gain_limit _ ridgeTau_limit

/-- Transfer of the two coefficient estimates to the limiting inequalities.
The ridge estimate and Zador estimate are explicit premises on the ratio. -/
theorem asymptotic_transfer (ratio : ℕ → ℝ)
    (lower : ∀ d ≥ 3, (ridgeTau d) ^ ((-2:ℝ)/d) ≤ ratio d)
    (upper : ∀ d ≥ 3, ratio d ≤ (1+2/(d:ℝ))*Gamma (1+2/(d:ℝ))) :
    0.075364 < 2*log (4/3) - 1/2 ∧
    2*log (4/3) - 1/2 ≤ liminf (fun d : ℕ => d * (ratio d - 1)) atTop ∧
    liminf (fun d : ℕ => d * (ratio d - 1)) atTop ≤
      limsup (fun d : ℕ => d * (ratio d - 1)) atTop ∧
    limsup (fun d : ℕ => d * (ratio d - 1)) atTop ≤ 2*(1-eulerMascheroniConstant) := by
  let f (d : ℕ) := d * (ratio d - 1)
  have h₁ : (fun d : ℕ => d * ((ridgeTau d) ^ ((-2:ℝ)/d) - 1)) ≤ᶠ[atTop] f := by
    filter_upwards [eventually_ge_atTop 3] with d hd
    exact mul_le_mul_of_nonneg_left (sub_le_sub (lower d hd) le_rfl) (Nat.cast_nonneg _)
  have h₂ : f ≤ᶠ[atTop] (fun d : ℕ => d * ((1+2/(d:ℝ))*Gamma (1+2/(d:ℝ)) - 1)) := by
    filter_upwards [eventually_ge_atTop 3] with d hd
    exact mul_le_mul_of_nonneg_left (sub_le_sub (upper d hd) le_rfl) (Nat.cast_nonneg _)
  have b₁ := ridge_asymptotic.isBoundedUnder_ge.mono_ge h₁
  have b₂ := zador_asymptotic.isBoundedUnder_le.mono_le h₂
  refine ⟨log_margin, ?_, liminf_le_limsup b₂ b₁, ?_⟩
  · apply (le_liminf_iff b₂.isCoboundedUnder_ge b₁).mpr
    intro x hx
    filter_upwards [h₁,ridge_asymptotic.eventually (lt_mem_nhds hx)] with d hd h
    exact lt_of_lt_of_le h hd
  · apply (limsup_le_iff b₁.isCoboundedUnder_le b₂).mpr
    intro x hx
    filter_upwards [h₂,zador_asymptotic.eventually (gt_mem_nhds hx)] with d hd h
    exact lt_of_le_of_lt hd h

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
