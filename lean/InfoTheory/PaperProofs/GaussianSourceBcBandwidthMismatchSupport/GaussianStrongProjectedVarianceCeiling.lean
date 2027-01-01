import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianProjectedVariance
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianReceiverDistortion

/-! The strong projection comparison with an arbitrary stated distortion ceiling. -/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped MeasureTheory Matrix

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- The strong covariance projected bound for Corollary 1(a). The decoder
can be capped at one while the stated distortion ceiling remains arbitrary. -/
theorem dualSnrStrongPosterior_projectedVariance_ge_of_ceiling {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hn : 0 < n) (hnk : n < k)
    (hP : 0 < P) (hN1 : 0 < N1) {t s u D1 : ℝ} (ht : 0 ≤ t) (htu : t ≤ u)
    (hCap : code.distortion 0 ≤ 1) (hCeiling : code.distortion 0 ≤ D1)
    {Q : DualSnrSample code → Matrix (Fin k) (Fin k) ℝ}
    (hQm : ∀ i j, StronglyMeasurable[dualSnrSigma code t s] (fun ω => Q ω i j))
    (hQ : ∀ᵐ ω ∂dualSnrMeasure code, (Q ω).IsSymm ∧ Q ω * Q ω = Q ω ∧ (Q ω).rank = n) :
    let A := dualSnrStrongPosteriorCovariance code t
    let μ := dualSnrMeasure code
    let b := (n : ℝ) / (k : ℝ)
    let d1 := p2pLimit P N1 b
    b * xMinus b D1 (d1 / (1 + u)) ≤ (∫ ω, (Q ω * A ω).trace ∂μ) / (k : ℝ) := by
  intro A μ b d1
  let D := code.distortion 0
  let L := 1 + t * D
  let d := d1 / L
  let e := d1 / (1 + u)
  have hk := hn.trans hnk
  have hb : 0 < b := div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hk)
  have hb₁ : b < 1 := (div_lt_one (Nat.cast_pos.mpr hk)).mpr (Nat.cast_lt.mpr hnk)
  have hD₀ : 0 ≤ D := code.distortion_nonneg 0
  have hd1 : 0 < d1 := p2pLimit_pos hP hN1
  have hFloor : d1 ≤ D := by
    simpa only [d1, b, D, noisePair, Matrix.cons_val_zero] using
      code.p2pLimit_le_distortion hk hn hP 0 (by simpa [noisePair] using hN1)
  have hL₀ : 0 < L := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht hD₀)
  have hL₁ : 1 ≤ L := le_add_of_nonneg_right (mul_nonneg ht hD₀)
  have hLU : L ≤ 1 + u := by
    have h := mul_le_mul_of_nonneg_left hCap ht
    dsimp only [L]
    linarith only [h, htu]
  have hU : 0 < 1 + u := hL₀.trans_le hLU
  have hd : 0 < d := div_pos hd1 hL₀
  have he : 0 < e := div_pos hd1 hU
  have hed : e ≤ d := div_le_div_of_nonneg_left hd1.le hL₀ hLU
  have hdD : d ≤ D / L := div_le_div_of_nonneg_right hFloor hL₀.le
  have hDC : D / L ≤ D1 := (div_le_self hD₀ hL₁).trans hCeiling
  have hM := (xMinus_strictAnti_M hb hb₁ hd).antitoneOn hdD (hdD.trans hDC) hDC
  have hDet : xMinus b D1 e ≤ xMinus b D1 d := by
    rcases hed.eq_or_lt with h | h
    · rw [h]
    · exact (xMinus_strictMono_d hb hb₁ he h (hdD.trans hDC)).le
  have hScale : xMinus b (D / L) d = xMinus b D d1 / L := by
    change xMinus b (D / L) (d1 / L) = _
    have h := xMinus_homog hb hb₁ hd1 hFloor (inv_pos.mpr hL₀)
    simpa only [div_eq_mul_inv, mul_comm] using h
  have hBase := dualSnrStrongPosterior_projectedVariance_ge code hn hnk hP hN1 ht hQm hQ
  have hCompare := mul_le_mul_of_nonneg_left (hDet.trans hM) hb.le
  rw [hScale, ← mul_div_assoc] at hCompare
  exact hCompare.trans hBase

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
