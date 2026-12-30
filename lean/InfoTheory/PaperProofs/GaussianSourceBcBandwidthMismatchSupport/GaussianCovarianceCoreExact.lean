import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDualSnrHessian
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianProjectedFrobenius

/-! The noise-floor and source-MMSE clauses of Theorem 1(b). -/

noncomputable section

open MeasureTheory Matrix
open scoped MeasureTheory Matrix

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- The complete covariance comparison for a radially bounded Gaussian code,
including its noise floor, MMSE derivative, and rank-n refinement. -/
theorem theorem1_part_b_actual {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hk : 0 < k)
    (hP : 0 < P) (hN : 0 < N1) {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    let μ := dualSnrMeasure code
    let c := cParam P N1
    let d := 1 + s * (1 - c)
    let A := dualSnrSourceCovariance code t s
    let B := dualSnrChannelCovariance code t s
    let C := dualSnrCrossCovariance code t s
    let V := dualSnrChannelDeviation code t s
    let B₁ (ω : DualSnrSample code) := B ω -
      ((1 - c) / d) • (1 : Matrix (Fin n) (Fin n) ℝ)
    (∀ᵐ ω ∂μ, conditionalCrossCovariance μ (dualSnrSignalSigma code t s)
        (dualSnrStrongOutput (code := code)) (dualSnrStrongOutput (code := code)) ω =
          ((1 - c) / d) • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      B₁ ω = (d ^ 2 * (P + N1))⁻¹ • dualSnrInputCovariance code t s ω ∧
      (B₁ ω).PosSemidef ∧ (Matrix.fromBlocks (A ω) (C ω) (C ω)ᵀ (B₁ ω)).PosSemidef) ∧
    -(1 + s) * deriv (dualSnrSourceMmse code t) s = (1 + s) * frobBracket μ k C ∧
    (1 + s) * frobBracket μ k C ≤ (c / d) * dualSnrSourceMmse code t s +
      Real.sqrt (frobBracket μ k A * frobBracket μ k V) ∧
    (n < k → ∃ Q : DualSnrSample code → Matrix (Fin k) (Fin k) ℝ,
      (∀ i j, StronglyMeasurable[dualSnrSigma code t s] (fun ω => Q ω i j)) ∧
      (∀ ω, (Q ω).IsSymm ∧ Q ω * Q ω = Q ω ∧ (Q ω).rank = n) ∧
      (1 + s) * frobBracket μ k C ≤
        (c / d) * ((∫ ω, (Q ω * A ω).trace ∂μ) / (k : ℝ)) +
          Real.sqrt (frobBracket μ k A * frobBracket μ k V)) := by
  intro μ c d A B C V B₁
  have hFloor := dualSnrStrongOutput_conditionalNoiseFloor code hP hN t hs.le
  have hSplit := dualSnrChannelCovariance_noiseSplit code hP hN t hs.le
  have hB := dualSnrChannelCovariance_residual_posSemidef code hP hN t hs.le
  have hBlock := dualSnrCovarianceBlock_noisePeeled code hP hN t hs.le
  have hDerivative := (dualSnrMmse_derivative_identities code hP hN hρ ht hs).1.deriv
  refine ⟨?_, ?_, dualSnrCovariance_integrated_bound hk code hP hN hρ t hs.le,
    fun hnk => dualSnrCovariance_integrated_rank_bound hnk code hP hN hρ t hs.le⟩
  · filter_upwards [hFloor, hSplit, hB, hBlock] with ω h₁ h₂ h₃ h₄
    have hB₁ : B₁ ω = (d ^ 2 * (P + N1))⁻¹ • dualSnrInputCovariance code t s ω := by
      change dualSnrChannelCovariance code t s ω - ((1 - c) / d) • 1 = _
      rw [h₂, add_sub_cancel_left]
    exact ⟨h₁, hB₁, h₃, by rw [hB₁]; exact h₄⟩
  · simp only [μ, C, hDerivative, neg_mul_neg]

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
