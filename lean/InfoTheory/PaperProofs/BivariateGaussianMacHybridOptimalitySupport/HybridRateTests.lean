import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.HighSnrOperationalReduction
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.HybridChannelRegression

/-! Translate the conditional covariance tests into the printed information inequalities. -/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

theorem hybrid_rate_tests (s : GaussianHybridParameters) (ρ : ℝ)
    (hIndividual :
      let O := hybridReceivedRows ρ (s.q 0) (s.q 1) (s.gains 0) (s.gains 1) (s.digital 0) (s.digital 1)
      let G := O * Oᵀ
      ∀ i, G.det / auxiliaryOutputMinor G (1 - i) < 1) :
    GaussianHybridRateTests s ρ := by
  have h (i : Fin 2) := s.individual_rate_of_covariance ρ i (hIndividual i)
  have hSum := s.sum_rate_residual_formulas ρ
  exact ⟨fun i => ⟨(h i).1, (h i).2.1⟩, ⟨hSum.1, hSum.2.1⟩, fun i => (h i).2.2⟩

theorem hybrid_sum_rate_eq_of_covariance (s : GaussianHybridParameters) (ρ : ℝ)
    (hDet :
      let O := hybridReceivedRows ρ (s.q 0) (s.q 1) (s.gains 0) (s.gains 1) (s.digital 0) (s.digital 1)
      let G := O * Oᵀ
      G.det = G 2 2) :
    s.sumSource ρ = s.sumChannel ρ := by
  let O := hybridReceivedRows ρ (s.q 0) (s.q 1) (s.gains 0) (s.gains 1) (s.digital 0) (s.digital 1)
  let G := O * Oᵀ
  have hG : G.PosDef := hybrid_received_covariance_posDef ρ _ _ _ _ _ _
  obtain ⟨hSource, hChan, M, -, hS, hY⟩ := s.sum_rate_residual_formulas ρ
  change G.det = G 2 2 at hDet
  change (s.sumChannel ρ).toReal = (1 / 2 : ℝ) * Real.log (M / (G.det / G 2 2)) at hY
  rw [hDet, div_self (hG.diag_pos : 0 < G 2 2).ne', div_one] at hY
  simpa only [ENNReal.ofReal_toReal hSource, ENNReal.ofReal_toReal hChan] using
    congrArg ENNReal.ofReal (hS.trans hY.symm)

theorem hybrid_sum_rate_lt_of_covariance (s : GaussianHybridParameters) (ρ : ℝ)
    (hDet :
      let O := hybridReceivedRows ρ (s.q 0) (s.q 1) (s.gains 0) (s.gains 1) (s.digital 0) (s.digital 1)
      let G := O * Oᵀ
      G.det / G 2 2 < 1) :
    (s.sumSource ρ).toReal < (s.sumChannel ρ).toReal := by
  let O := hybridReceivedRows ρ (s.q 0) (s.q 1) (s.gains 0) (s.gains 1) (s.digital 0) (s.digital 1)
  let G := O * Oᵀ
  have hG : G.PosDef := hybrid_received_covariance_posDef ρ _ _ _ _ _ _
  obtain ⟨-, -, M, hM, hS, hY⟩ := s.sum_rate_residual_formulas ρ
  rw [hS, hY]
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  apply Real.log_lt_log hM
  have hRatio : 0 < G.det / G 2 2 := div_pos hG.det_pos hG.diag_pos
  exact (lt_div_iff₀ hRatio).mpr (mul_lt_of_lt_one_right hM hDet)

theorem optimalHybrid_role_rate_tests {ρ p : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hp : 0 ≤ p) (hh : hybridThreshold ρ < p) :
    let s := optimalHybridParameters hρ hρ₁ hp hh
    GaussianHybridRateTests s ρ ∧ s.sumSource ρ = s.sumChannel ρ := by
  intro s
  have h := scheme_actual_covariance_tests hρ hρ₁ hp hh
  refine ⟨hybrid_rate_tests s ρ ?_, hybrid_sum_rate_eq_of_covariance s ρ h.2.1⟩
  dsimp only
  intro i
  fin_cases i
  · exact h.2.2.2.1
  · exact h.2.2.2.2

theorem optimalHybrid_swapped_rate_tests {ρ p : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hp : 0 ≤ p) (hh : hybridThreshold ρ < p) :
    let s := (optimalHybridParameters hρ hρ₁ hp hh).swapped
    GaussianHybridRateTests s ρ ∧ s.sumSource ρ = s.sumChannel ρ := by
  intro s
  have h := scheme_swapped_covariance_tests hρ hρ₁ hp hh
  refine ⟨hybrid_rate_tests s ρ ?_, hybrid_sum_rate_eq_of_covariance s ρ h.2.1⟩
  dsimp only
  intro i
  fin_cases i
  · exact h.2.2.2.1
  · exact h.2.2.2.2

theorem repairHybrid_rate_tests {ρ η p : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hη : 0 < η) (hSlack : η * (1 + η) < p) :
    let s := repairHybridParameters hη p
    GaussianHybridRateTests s ρ ∧ (s.sumSource ρ).toReal < (s.sumChannel ρ).toReal := by
  intro s
  have h := repair_actual_covariance_tests hρ hρ₁ hη hSlack
  exact ⟨hybrid_rate_tests s ρ h.1, hybrid_sum_rate_lt_of_covariance s ρ h.2⟩

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
