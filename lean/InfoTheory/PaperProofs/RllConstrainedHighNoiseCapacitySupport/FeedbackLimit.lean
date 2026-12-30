import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FeedbackGain

/-! Corollary 1, the asymptotic conclusions under the published
Sabag–Permuter–Kashyap feedback capacity formula. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Filter Asymptotics
open scoped Topology
noncomputable section

lemma feedback_window :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ≤ (1/6:ℝ)^6 := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < (1/6:ℝ)^6))] with t ht hu
  exact ⟨ht,le_of_lt hu⟩

theorem feedback_gain_asymptotic (spk : SabagPermuterKashyap2016) :
    ∃ e : ℝ → ℝ, e =O[𝓝[>] 0] (fun t => t^(1/6:ℝ)) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, feedbackNats t-noFeedbackNats t =
        profileC (Real.log 2-1/2)*t^(5/3:ℝ)*(1+e t) := by
  refine ⟨gainError, isBigO_iff.mpr ⟨100,?_⟩,?_⟩
  · filter_upwards [feedback_window] with t ht
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    exact (feedback_gain_bounds spk ht.1 ht.2).2.1
  filter_upwards [feedback_window] with t ht
  have hc : 0 < gainCoefficient := by unfold gainCoefficient; linarith [profileC_decimals.1]
  have hp : 0 < gainCoefficient*t^(5/3:ℝ) := mul_pos hc (Real.rpow_pos_of_pos ht.1 _)
  unfold gainError
  rw [show ∀ x : ℝ, 1+(x-1) = x by intro x; ring]
  exact (mul_div_cancel₀ _ hp.ne').symm

theorem feedback_increase (spk : SabagPermuterKashyap2016) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, noFeedbackNats t < feedbackNats t := by
  filter_upwards [feedback_window] with t ht
  exact (feedback_gain_bounds spk ht.1 ht.2).1

theorem feedback_ratio_limit (spk : SabagPermuterKashyap2016) :
    Tendsto lossRatio (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have he := h.rpow_const_nhds_zero (by norm_num : (0:ℝ) < 1/6)
  have hu : Tendsto (fun t : ℝ => 10*(t^(1/6:ℝ))^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (he.pow 2).const_mul 10
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [feedback_window] with t ht
    exact (feedback_gain_bounds spk ht.1 ht.2).2.2.1
  filter_upwards [feedback_window] with t ht
  exact (feedback_gain_bounds spk ht.1 ht.2).2.2.2

end
run_cmd do
  for result in #[``feedback_window, ``feedback_gain_asymptotic, ``feedback_increase, ``feedback_ratio_limit] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
