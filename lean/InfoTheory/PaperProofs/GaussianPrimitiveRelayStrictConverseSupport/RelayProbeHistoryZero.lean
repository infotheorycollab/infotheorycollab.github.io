import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryStateStatistics

/-! The first innovation starts from a history with no observations. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

theorem awgnJoint_zero {n : ℕ} (μ : Measure (V n)) :
    awgnJoint μ 0 = μ.prod (gam n 1) := by
  simp [awgnJoint]

theorem awgnMarg_zero {n : ℕ} (μ : Measure (V n)) [IsProbabilityMeasure μ] :
    awgnMarg μ 0 = gam n 1 := by
  rw [awgnMarg, awgnJoint_zero, Measure.map_snd_prod, measure_univ, one_smul]

theorem awgnMI_zero {n : ℕ} (μ : Measure (V n)) [IsProbabilityMeasure μ] :
    awgnMI μ 0 = 0 := by
  rw [awgnMI, awgnJoint_zero, awgnMarg_zero, klDiv_self, ENNReal.toReal_zero]

/-- At zero SNR the Gaussian posterior equals the input distribution everywhere. -/
theorem awgnPosterior_zero {n : ℕ} (μ : Measure (V n)) [IsProbabilityMeasure μ] (a : V n) :
    awgnPosterior μ 0 a = μ := by
  have hD : awgnMargDensity μ 0 a = ENNReal.ofReal (gd 1 a) := by
    simp [awgnMargDensity]
  have hRatio : awgnPosteriorRatio μ 0 a = 1 := by
    funext z
    unfold awgnPosteriorRatio
    rw [hD, Real.sqrt_zero, zero_smul, sub_zero, ENNReal.div_self
      (ENNReal.ofReal_pos.mpr (gd_pos zero_lt_one a)).ne' ENNReal.ofReal_ne_top]
    rfl
  rw [awgnPosterior_apply, hRatio, withDensity_one]

/-- The signal in the empty history has the ordinary initial input law, even
when the next probe will have nonzero coefficient. -/
theorem relayProbeHistoryJoint_swap_eq_posterior_zero {n : ℕ}
    (μ : Measure (V n)) [IsProbabilityMeasure μ] (u : ℝ) :
    (relayProbeHistoryJoint 0 μ u).map Prod.swap =
      ((relayProbeHistoryJoint 0 μ u).map Prod.snd) ⊗ₘ relayProbeHistoryPosterior μ 0 := by
  have hK : relayProbeHistoryPosterior (j := 0) μ 0 =
      Kernel.const (Fin 0 → V n) μ := by
    ext a s hs
    rw [relayProbeHistoryPosterior, Kernel.comap_apply, awgnPosterior_zero, Kernel.const_apply]
  rw [relayProbeHistoryJoint_zero, Measure.prod_swap, Measure.map_snd_prod, measure_univ,
    one_smul, hK, Measure.compProd_const]

/-- Bayes disintegration at the accumulated SNR includes the empty history. -/
theorem relayProbeHistoryJoint_swap_eq_posterior_all {n j : ℕ}
    (μ : Measure (V n)) [IsProbabilityMeasure μ] {u : ℝ} (hu : 0 ≤ u) :
    (relayProbeHistoryJoint j μ u).map Prod.swap =
      ((relayProbeHistoryJoint j μ u).map Prod.snd) ⊗ₘ
        relayProbeHistoryPosterior μ ((j : ℝ) * u ^ 2) := by
  obtain rfl | hj := Nat.eq_zero_or_pos j
  · simpa using relayProbeHistoryJoint_swap_eq_posterior_zero μ u
  · have hT := relayProbeHistory_sqrt_snr j hu
    rw [relayProbeHistoryMarg_eq_withDensity hj μ hT]
    exact relayProbeHistoryJoint_swap_eq_posterior hj μ hT

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
