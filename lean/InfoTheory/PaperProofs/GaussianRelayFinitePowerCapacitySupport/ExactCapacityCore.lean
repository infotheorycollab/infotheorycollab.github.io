import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.CitedCoding

/-! Combining the operational weighted converse with Gaussian DF achievability. -/

noncomputable section

open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity

/-- The operational part of the weighted converse in Theorem 1(a). -/
def OperationalWeightedConverse : Prop :=
  ∀ {a b P₁ P₂ μ : ℝ}, 1 < a → 0 ≤ b → 0 < P₁ → 0 ≤ P₂ →
    μ ∈ Set.Icc (0 : ℝ) (1 - 1 / a ^ 2) →
    relayCapacity a b P₁ P₂ ≤ ENNReal.ofReal (weightedCutRate a (relayStrength b P₁ P₂) P₁ μ)

/-- The exact-capacity conclusion of Theorem 1(b) given its operational converse. -/
theorem exact_df_capacity_of_operational_converse (hDF : GaussianDecodeForwardAchievable)
    (hConverse : OperationalWeightedConverse) {a b P₁ P₂ : ℝ}
    (ha : 1 < a) (hb : 0 ≤ b) (hP₁ : 0 < P₁) (hP₂ : 0 ≤ P₂)
    (hThreshold : b ^ 2 * P₂ / P₁ ≤ thresholdSq a) :
    let s := relayStrength b P₁ P₂
    let ρ := crossingCorrelation a s
    ρ ∈ Set.Ioo (0 : ℝ) 1 ∧
      relayCapacity a b P₁ P₂ = ENNReal.ofReal (decodeForwardRate a s P₁) ∧
      decodeForwardRate a s P₁ = gaussianRate (a ^ 2 * (1 - ρ ^ 2) * P₁) := by
  intro s ρ
  have hs : 0 ≤ s := mul_nonneg hb (Real.sqrt_nonneg _)
  have hThresh : s ^ 2 ≤ thresholdSq a := by
    change relayStrength b P₁ P₂ ^ 2 ≤ _
    rwa [relayStrength_sq b hP₁ hP₂]
  have hSat := hThresh.trans_lt (thresholdSq_lt_saturation ha)
  have ⟨hρ, _, hρ₀⟩ := crossingCorrelation_spec ha hs hSat.le
  have hμ₀ : 0 ≤ crossingWeight a s := div_nonneg hs
    (add_nonneg hs (mul_nonneg (sq_nonneg _) hρ.1))
  have hμ₁ := (thresholdSq_iff_crossingWeight ha hs hSat.le).mp hThresh
  have hUpper := hConverse ha hb hP₁ hP₂ ⟨hμ₀, hμ₁⟩
  rw [weighted_cut_at_crossing ha hs hSat.le hP₁.le] at hUpper
  have hLower := hDF (show 0 < a by linarith) hb hP₁ hP₂
  exact ⟨⟨hρ₀ hSat, hρ.2⟩, le_antisymm hUpper hLower, decode_forward_at_crossing ha hs hSat.le hP₁.le⟩

/-- The operational weighted bound follows also from the published Gaussian EGN converse. -/
theorem operational_weighted_converse_via_egn (hEGN : GaussianEgnConverse)
    (hCut : GaussianCutsetConverse) : OperationalWeightedConverse := by
  intro a b P₁ P₂ μ ha hb hP₁ hP₂ hμ
  exact (relay_capacity_le_egn hEGN hCut ha hb hP₁ hP₂).trans (ENNReal.ofReal_le_ofReal
    (egn_le_weighted_cut ha hb hP₁ hP₂ hμ))

/-- Both capacity bounds in Theorem 1, using the alternate route through the published EGN converse. -/
theorem exact_df_capacity_via_egn (hDF : GaussianDecodeForwardAchievable)
    (hEGN : GaussianEgnConverse) (hCut : GaussianCutsetConverse) {a b P₁ P₂ : ℝ}
    (ha : 1 < a) (hb : 0 ≤ b) (hP₁ : 0 < P₁) (hP₂ : 0 ≤ P₂) :
    let s := relayStrength b P₁ P₂
    let ρ := crossingCorrelation a s
    (∀ μ ∈ Set.Icc (0 : ℝ) (1 - 1 / a ^ 2),
      relayCapacity a b P₁ P₂ ≤ ENNReal.ofReal (weightedCutRate a s P₁ μ) ∧
        egnRate a b P₁ P₂ ≤ weightedCutRate a s P₁ μ) ∧
    (b ^ 2 * P₂ / P₁ ≤ thresholdSq a → ρ ∈ Set.Ioo (0 : ℝ) 1 ∧
      relayCapacity a b P₁ P₂ = ENNReal.ofReal (decodeForwardRate a s P₁) ∧
      decodeForwardRate a s P₁ = gaussianRate (a ^ 2 * (1 - ρ ^ 2) * P₁)) := by
  intro s ρ
  have hConverse : OperationalWeightedConverse := operational_weighted_converse_via_egn hEGN hCut
  refine ⟨fun μ hμ ↦ ⟨hConverse ha hb hP₁ hP₂ hμ, egn_le_weighted_cut ha hb hP₁ hP₂ hμ⟩, ?_⟩
  exact exact_df_capacity_of_operational_converse hDF hConverse ha hb hP₁ hP₂

/-- The finite-power unit-power example in the manuscript. -/
theorem unit_power_capacity_example_of_operational_converse (hDF : GaussianDecodeForwardAchievable)
    (hConverse : OperationalWeightedConverse) : relayCapacity 2 1 1 1 = 1 := by
  have ⟨_, hEq, hDf⟩ := exact_df_capacity_of_operational_converse hDF hConverse
    (a := 2) (b := 1) (P₁ := 1) (P₂ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [thresholdSq])
  have hs : relayStrength 1 1 1 = 1 := by simp [relayStrength]
  have hRoot : Real.sqrt (9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hρ : crossingCorrelation 2 1 = 1 / 2 := by norm_num [crossingCorrelation, hRoot]
  rw [hEq, hDf, hs, hρ]
  have hRate : gaussianRate (2 ^ 2 * (1 - (1 / 2 : ℝ) ^ 2) * 1) = 1 := by
    have hq : (2 : ℝ) ^ 2 * (1 - (1 / 2 : ℝ) ^ 2) * 1 = 3 := by norm_num
    have hLog : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have hDen : 2 * Real.log 2 ≠ 0 := mul_ne_zero (by norm_num) (Real.log_pos (by norm_num)).ne'
    rw [hq]
    unfold gaussianRate
    rw [show (1 + 3 : ℝ) = 4 by norm_num, hLog, div_self hDen]
  rw [hRate, ENNReal.ofReal_one]

/-- The unit-power capacity example follows from the alternate cited-input proof. -/
theorem unit_power_capacity_example_via_egn (hDF : GaussianDecodeForwardAchievable)
    (hEGN : GaussianEgnConverse) (hCut : GaussianCutsetConverse) : relayCapacity 2 1 1 1 = 1 :=
  unit_power_capacity_example_of_operational_converse hDF
    (operational_weighted_converse_via_egn hEGN hCut)

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
