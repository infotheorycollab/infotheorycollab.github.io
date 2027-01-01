import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianFiniteUniversalBound
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianProjectedVariance
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianReceiverDistortion

/-! The actual two-branch compression differential inequality. -/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real
open scoped MeasureTheory Matrix

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- The two observation-measurable rank projections and the posterior
log-determinant bounds give the printed compression drift for the actual
source MMSE. -/
theorem dualSnrSourceMmse_scaled_derivative_le_compressionDrift {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hn : 0 < n) (hnk : n < k)
    (hP : 0 < P) (hN1 : 0 < N1) {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ)
    {D1 : ℝ} (hD : code.distortion 0 ≤ D1) (hD₁ : D1 ≤ 1)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    let b := (n : ℝ) / (k : ℝ)
    let c := cParam P N1
    let d₁ := p2pLimit P N1 b
    let μ := dualSnrMeasure code
    let m (u : ℝ) := (1 + t) * dualSnrSourceMmse code t u;
    -(deriv m s) ≤ Psi0 b c d₁ D1 s (m s) / (1 + s) +
      (1 + t) / (1 + s) * sqrt (frobBracket μ k (dualSnrSourceCovariance code t s) *
        frobBracket μ k (dualSnrChannelDeviation code t s)) := by
  intro b c d₁ μ m
  let A := dualSnrSourceCovariance code t s
  let D := code.distortion 0
  let d := dFn b c s
  let r := dualSnrSourceMmse code t s
  let α := c / (1 + s * (1 - c))
  let E := sqrt (frobBracket μ k A * frobBracket μ k (dualSnrChannelDeviation code t s))
  let Z := frobBracket μ k (dualSnrCrossCovariance code t s)
  have hk := hn.trans hnk
  have hb : 0 < b := div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hk)
  have hb₁ : b < 1 := (div_lt_one (Nat.cast_pos.mpr hk)).mpr (Nat.cast_lt.mpr hnk)
  have hc := cParam_lt_one hP hN1
  have hα : 0 ≤ α := div_nonneg (cParam_pos hP hN1).le (by dsimp [c]; nlinarith [hs.le])
  have hOne : 0 < 1 + t := by positivity
  have hOneS : 0 < 1 + s := by positivity
  have hd : 0 < d := dFn_pos hc hs.le
  have hFloor : d / (1 + t) ≤ r := dualSnrSourceMmse_ge_entropyFloor code hk hn hP hN1 hρ ht.le hs.le
  have hScale : (1 + t) * (b * xPlus b r (d / (1 + t))) = b * xPlus b (m s) d := by
    have h := xPlus_homog hb hb₁ (div_pos hd hOne) hFloor hOne
    rw [show (1 + t) * (d / (1 + t)) = d from mul_div_cancel₀ _ hOne.ne'] at h
    change xPlus b (m s) d = (1 + t) * xPlus b r (d / (1 + t)) at h
    rw [h]
    ring
  have hd₁ : 0 < d₁ := p2pLimit_pos hP hN1
  have hDfloor : d₁ ≤ D := by
    simpa only [d₁, b, D, noisePair, Matrix.cons_val_zero] using
      code.p2pLimit_le_distortion hk hn hP 0 (by simpa only [noisePair, Matrix.cons_val_zero] using hN1)
  have hDp : 0 < D := hd₁.trans_le hDfloor
  have hxD : 0 < xMinus b D d₁ := (xMinus_spec hb hb₁ hd₁ hDfloor).1
  have hAnti : xMinus b D1 d₁ ≤ xMinus b D d₁ :=
    (xMinus_strictAnti_M hb hb₁ hd₁).antitoneOn hDfloor (hDfloor.trans hD) hD
  have hDen : 0 < 1 + t * D := by positivity
  have hDenLe : 1 + t * D ≤ 1 + t := by
    linarith only [mul_le_mul_of_nonneg_left (hD.trans hD₁) ht.le]
  have hStrongScale : b * xMinus b D1 d₁ ≤ (1 + t) * (b * xMinus b D d₁ / (1 + t * D)) := calc
    _ ≤ b * xMinus b D d₁ := mul_le_mul_of_nonneg_left hAnti hb.le
    _ = (1 + t) * (b * xMinus b D d₁ / (1 + t)) := (mul_div_cancel₀ _ hOne.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (mul_nonneg hb.le hxD.le) hDen hDenLe) hOne.le
  obtain ⟨Q_A, hQ_A_m, hQ_A, hA⟩ := dualSnrCovariance_integrated_rank_bound hnk code hP hN1 hρ t hs.le
  have hUpperA := dualSnrSourceCovariance_projectedVariance_le code hn hnk hP hN1 hρ ht.le hs.le
    hQ_A_m (ae_of_all _ hQ_A)
  have hA' : (1 + t) * ((1 + s) * Z) ≤ α * (b * xPlus b (m s) d) + (1 + t) * E := by
    have hRaw : (1 + s) * Z ≤ α * (b * xPlus b r (d / (1 + t))) + E :=
      hA.trans (add_le_add_left (mul_le_mul_of_nonneg_left hUpperA hα) E)
    have h := mul_le_mul_of_nonneg_left hRaw hOne.le
    rw [mul_add, mul_left_comm (1 + t) α, hScale] at h
    exact h
  obtain ⟨Q_F, hQ_F_m, hQ_F, hF⟩ := dualSnrStrongPosterior_integrated_rank_bound hnk code hρ t hs.le
  have hUpperF := dualSnrSourceCovariance_projectedVariance_le code hn hnk hP hN1 hρ ht.le hs.le
    hQ_F_m (ae_of_all _ hQ_F)
  have hLowerF := dualSnrStrongPosterior_projectedVariance_ge code hn hnk hP hN1 ht.le
    hQ_F_m (ae_of_all _ hQ_F)
  have hF' : (1 + t) * ((1 + s) * Z) ≤
      b * (xPlus b (m s) d - xMinus b D1 d₁) + (1 + t) * E := by
    have hRaw : (1 + s) * Z ≤ b * xPlus b r (d / (1 + t)) -
        b * xMinus b D d₁ / (1 + t * D) + E :=
      hF.trans (add_le_add_left (sub_le_sub hUpperF hLowerF) E)
    have h := mul_le_mul_of_nonneg_left hRaw hOne.le
    rw [mul_add, mul_sub, hScale] at h
    rw [mul_sub]
    exact h.trans (add_le_add_left (sub_le_sub_left hStrongScale _) _)
  have hBranches : (1 + t) * ((1 + s) * Z) ≤ Psi0 b c d₁ D1 s (m s) + (1 + t) * E := by
    unfold Psi0
    rw [← min_add_add_right]
    exact le_min hF' hA'
  have hDeriv := ((dualSnrMmse_derivative_identities code hP hN1 hρ ht hs).1).const_mul (1 + t)
  have hExact : deriv m s = (1 + t) * -Z := hDeriv.deriv
  rw [hExact]
  have h := (div_le_div_iff_of_pos_right hOneS).mpr hBranches
  clear hBranches
  rw [add_div] at h
  convert h using 1 <;> field_simp [hOneS.ne'] <;> ring

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
