import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDualSnrSmoothness
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDualSnrHessian

/-! Lemma 1(2) on the two-SNR MMSE of a clipped Gaussian code. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- The two actual MMSEs are smooth at positive SNRs, extend continuously to
the zero-gain boundaries, and have the three stated covariance derivatives. -/
theorem lemma1_actual_dualSnr_regularities {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hk : 0 < k)
    (hP : 0 < P) (hN : 0 < N1) {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ) :
    let m (p : ℝ × ℝ) := dualSnrSourceMmse code p.1 p.2
    let g (p : ℝ × ℝ) := dualSnrChannelMmse code p.1 p.2
    let μ := dualSnrMeasure code
    (ContDiffOn ℝ ∞ m (Ioi 0 ×ˢ Ioi 0) ∧ ContDiffOn ℝ ∞ g (Ioi 0 ×ˢ Ioi 0)) ∧
      (∀ L ≥ 0, ContinuousOn m (Icc 0 L ×ˢ Icc 0 L) ∧ ContinuousOn g (Icc 0 L ×ˢ Icc 0 L)) ∧
      (∀ t ≥ 0, m (t, 0) = (1 + t)⁻¹) ∧
      ∀ t s : ℝ, 0 < t → 0 < s →
        -deriv (fun v => m (t, v)) s = frobBracket μ k (dualSnrCrossCovariance code t s) ∧
        -deriv (fun u => m (u, s)) t = frobBracket μ k (dualSnrSourceCovariance code t s) ∧
        -deriv (fun v => g (t, v)) s = frobBracket μ k (dualSnrChannelCovariance code t s) := by
  intro m g μ
  refine ⟨dualSnrMmse_contDiffOn code hP hN hρ, fun L hL =>
    dualSnrMmse_continuousOn code hP hN hρ hL, fun t ht => dualSnrSourceMmse_zero code hk ht,
    fun t s ht hs => ?_⟩
  obtain ⟨hC, hA, hB⟩ := dualSnrMmse_derivative_identities code hP hN hρ ht hs
  exact ⟨by simpa only [m, μ, hC.deriv, neg_neg], by simpa only [m, μ, hA.deriv, neg_neg],
    by simpa only [g, μ, hB.deriv, neg_neg]⟩

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
