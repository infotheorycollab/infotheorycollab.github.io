import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCompressionIntegralContinuity
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCompressionRhs
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.CompressionWiring

/-! Removing the small linear tilt after taking the finite-code limit. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

theorem compressionCutoff_mono {u v D2 : ℝ} (hD₂ : 0 < D2) (hD₂u : D2 < u)
    (huv : u ≤ v) (hv : v < 1) : Tstar u D2 ≤ Tstar v D2 := by
  have hu := huv.trans_lt hv
  have hPosu : 0 < D2 * (1 - u) := mul_pos hD₂ (sub_pos.mpr hu)
  have hPosv : 0 < D2 * (1 - v) := mul_pos hD₂ (sub_pos.mpr hv)
  have hFactor : 0 ≤ D2 * (1 - D2) * (v - u) :=
    mul_nonneg (mul_nonneg hD₂.le (sub_nonneg.mpr (hD₂u.trans hu).le)) (sub_nonneg.mpr huv)
  unfold Tstar
  rw [div_le_div_iff₀ hPosu hPosv]
  linarith only [show (v - D2) * (D2 * (1 - u)) - (u - D2) * (D2 * (1 - v)) =
    D2 * (1 - D2) * (v - u) by ring, hFactor]

/-- Both factors depending on the path endpoint increase when the
subsolution is raised pointwise. -/
theorem compressionRhsIntegrand_mono_of_subsolution_le {b c d1 D1 w T₁ T₂ : ℝ}
    (hb : 0 < b) (hb₁ : b < 1) (hc₀ : 0 < c) (hc₁ : c < 1) (hw : 0 < w)
    (sub₁ sub₂ : AdmissibleSubsolution b c d1 D1 w)
    (hle : ∀ s ∈ Ioc 0 w, sub₁.u s ≤ sub₂.u s)
    (hT₁ : 0 ≤ T₁) (hT : T₁ ≤ T₂)
    {s : ℝ} (hs : s ∈ Ioc 0 w) :
    compressionRhsIntegrand sub₁ T₁ s ≤
      compressionRhsIntegrand sub₂ T₂ s := by
  have h₁ := sub₁.lam_integrable_actual hb hb₁ hc₀ hc₁ hw
  have h₂ := sub₂.lam_integrable_actual hb hb₁ hc₀ hc₁ hw
  have hW := W_ratio_mono_of_le hb hb₁ hc₀ hc₁ hw sub₁ sub₂ hle h₁ h₂ hs.1.le hs.2
  have hW₀ (sub : AdmissibleSubsolution b c d1 D1 w) : 0 ≤ sub.W s / sub.W w :=
    div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hT₂ := hT₁.trans hT
  have hd := dFn_pos (b := b) hc₁ hs.1.le
  have hFrac : 0 ≤ 1 / (1 + s) :=
    div_nonneg zero_le_one (add_nonneg zero_le_one hs.1.le)
  have hDen₁ : 0 < 1 + T₁ := by positivity
  have hDen₂ : 0 < 1 + T₂ := by positivity
  have hB₀ : 0 ≤ 1 - dFn b c s / (1 + T₁) := by
    apply sub_nonneg.mpr
    exact (div_le_one hDen₁).mpr ((dFn_le_one hb hc₀ hc₁ hs.1.le).trans (by linarith))
  have hB : 1 - dFn b c s / (1 + T₁) ≤
      1 - dFn b c s / (1 + T₂) :=
    sub_le_sub_left (div_le_div_of_nonneg_left hd.le hDen₁ (by linarith)) 1
  unfold compressionRhsIntegrand
  refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ hFrac) hB hB₀ (mul_nonneg (sq_nonneg _) hFrac)
  exact pow_le_pow_left₀ (hW₀ sub₁) hW 2

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
