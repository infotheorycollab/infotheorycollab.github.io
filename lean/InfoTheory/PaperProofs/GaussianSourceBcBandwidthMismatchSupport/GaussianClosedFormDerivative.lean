import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianStrongProjectedVarianceCeiling
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianWeakProjectedVariance
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianProjectedFrobenius
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDualSnrHessian
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.ClosedFormHighSnr

/-! The exact fixed-source-SNR differential inequality for Corollary 1(a). -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Real
open scoped Matrix

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- The actual strong and weak projected traces and the physical
degradation yield the closed-form drift for the actual MMSE. -/
theorem dualSnrSourceMmse_weakDifference_derivative_le {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hn : 0 < n) (hnk : n < k)
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2)
    {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ) {t s u D1 D2 : ℝ} (ht : 0 < t) (htu : t ≤ u)
    (hs : 0 < s) (hsw : s ≤ wParam P N1 N2)
    (hCap : code.distortion 0 ≤ 1) (hD₁ : code.distortion 0 ≤ D1) (hD₂ : code.distortion 1 ≤ D2) :
    let w := wParam P N1 N2
    let b := (n : ℝ) / (k : ℝ)
    let d1 := p2pLimit P N1 b
    let d2 := p2pLimit P N2 b
    let μ := dualSnrMeasure code
    let m := dualSnrSourceMmse code t;
    -(deriv (fun r : ℝ => (1 + r) * (m r - m w)) s) ≤
      closedFormKu b D1 D2 d1 d2 u +
      sqrt (frobBracket μ k (dualSnrSourceCovariance code t s) *
        frobBracket μ k (dualSnrChannelDeviation code t s)) := by
  intro w b d1 d2 μ m
  letI : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  letI : MeasurableSpace (DegradedSnrSample code) :=
    @Prod.instMeasurableSpace (DualSnrSample code) (Fin n → ℝ) inferInstance inferInstance
  let Z := frobBracket μ k (dualSnrCrossCovariance code t s)
  let E := sqrt (frobBracket μ k (dualSnrSourceCovariance code t s) *
    frobBracket μ k (dualSnrChannelDeviation code t s))
  let A := dualSnrSourceCovariance code t s
  let A₁ := dualSnrStrongPosteriorCovariance code t
  let A₂ := dualSnrSourceCovariance code t w
  let ν := degradedSnrMeasure code
  let mix := mixDegradedSnrSample (code := code) w s
  have hk : 0 < k := hn.trans hnk
  obtain ⟨Q, hQm, hQ, hCov⟩ := dualSnrStrongPosterior_integrated_rank_bound hnk code hρ t hs.le
  have hTower := dualSnrDegradedPosterior_projection_integral_le code t
    (wParam_pos hP hN1 hN12) hs.le hsw Q hQm (ae_of_all _ fun ω => ⟨(hQ ω).1,(hQ ω).2.1⟩)
  have hScaled : (∫ ω, (Q ω * A ω).trace ∂μ) / (k : ℝ) ≤
      m s - m w + (∫ ω, (Q (mix ω) * A₂ ω.1).trace ∂ν) / (k : ℝ) := by
    have h := div_le_div_of_nonneg_right hTower (Nat.cast_nonneg k)
    rw [add_div, sub_div] at h
    exact h
  have hUpper := dualSnrWeakPosterior_projectedVariance_le code hn hnk hP hN1 hN12 hρ
    ht.le htu hs.le hsw hD₂ hQm (ae_of_all _ hQ)
  have hLower := dualSnrStrongPosterior_projectedVariance_ge_of_ceiling code hn hnk hP hN1
    ht.le htu hCap hD₁ hQm (ae_of_all _ hQ)
  have hComp : (1 + s) * Z ≤ m s - m w + closedFormKu b D1 D2 d1 d2 u + E := by
    change (1 + s) * Z ≤ (∫ ω, (Q ω * A ω).trace ∂μ) / (k : ℝ) -
      (∫ ω, (Q ω * A₁ ω).trace ∂μ) / (k : ℝ) + E at hCov
    change (∫ ω, (Q (mix ω) * A₂ ω.1).trace ∂ν) / (k : ℝ) ≤
      b * xPlus b D2 (d2 / (1 + u)) at hUpper
    change b * xMinus b D1 (d1 / (1 + u)) ≤ (∫ ω, (Q ω * A₁ ω).trace ∂μ) / (k : ℝ) at hLower
    unfold closedFormKu
    rw [mul_sub]
    linarith only [hScaled, hUpper, hLower, hCov]
  have hMmse : HasDerivAt m (-Z) s := (dualSnrMmse_derivative_identities code hP hN1 hρ ht hs).1
  have hDeriv : HasDerivAt (fun r : ℝ => (1 + r) * (m r - m w))
      (1 * (m s - m w) + (1 + s) * -Z) s :=
    ((hasDerivAt_id s).const_add 1).mul (hMmse.sub_const (m w))
  rw [hDeriv.deriv]
  change -(1 * (m s - m w) + (1 + s) * -Z) ≤ closedFormKu b D1 D2 d1 d2 u + E
  linarith only [hComp]

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
