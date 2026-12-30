import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianNoiseFloor
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCovarianceIntegrability
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.CoreEngine

/-! The covariance inequalities for the actual dual-SNR observations. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory Matrix

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- The actual channel-covariance deviation `(1+s) B − Iₙ`. -/
def dualSnrChannelDeviation {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (t s : ℝ)
    (ω : DualSnrSample code) : Matrix (Fin n) (Fin n) ℝ :=
  (1 + s) • dualSnrChannelCovariance code t s ω - 1

/-- Pointwise comparison of the actual Gaussian posterior covariances. -/
theorem dualSnrCovariance_pointwise_bound {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hP : 0 < P) (hN1 : 0 < N1) (t : ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    let c := cParam P N1
    ∀ᵐ ω ∂dualSnrMeasure code,
      (1 + s) * frobNormSq (dualSnrCrossCovariance code t s ω) ≤
        (c / (1 + s * (1 - c))) * (dualSnrSourceCovariance code t s ω).trace +
          frobNorm (dualSnrSourceCovariance code t s ω) * frobNorm (dualSnrChannelDeviation code t s ω) := by
  intro c
  have hc := cParam_pos hP hN1
  have hc₁ := cParam_lt_one hP hN1
  have hd : 0 < 1 + s * (1 - c) := add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg hs (sub_nonneg.mpr hc₁.le))
  filter_upwards [dualSnrCovarianceBlock_posSemidef code t s,
    dualSnrChannelCovariance_noiseSplit code hP hN1 t hs,
    dualSnrCovarianceBlock_noisePeeled code hP hN1 t hs] with ω hBlock hSplit hPeeled
  have hB := posSemidef_isSymm (posSemidef_fromBlocks_botRight hBlock)
  have hDev : (dualSnrChannelDeviation code t s ω).IsSymm := by
    simp [dualSnrChannelDeviation, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, hB.eq]
  exact block_psd_frob_bound hPeeled hs (div_nonneg hc.le hd.le) hDev
    (scaled_B1_identity hc₁ hs hSplit)

/-- The normalized Frobenius bracket comparison for the actual Gaussian code.
This is the covariance comparison in Theorem 1(b). -/
theorem dualSnrCovariance_integrated_bound {P N1 N2 : ℝ} {k n : ℕ} (hk : 0 < k)
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hP : 0 < P) (hN1 : 0 < N1)
    {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ) (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    let c := cParam P N1
    let μ := dualSnrMeasure code
    let A := dualSnrSourceCovariance code t s
    (1 + s) * frobBracket μ k (dualSnrCrossCovariance code t s) ≤
      (c / (1 + s * (1 - c))) * ((∫ ω, (A ω).trace ∂μ) / (k : ℝ)) +
      Real.sqrt (frobBracket μ k A * frobBracket μ k (dualSnrChannelDeviation code t s)) := by
  intro c μ A
  let C := dualSnrCrossCovariance code t s
  let D := dualSnrChannelDeviation code t s
  let α := c / (1 + s * (1 - c))
  obtain ⟨hTrace, hA, _, hC, hD, hProd⟩ := dualSnrCovariance_integrability code hρ t s
  change Integrable (fun ω => (A ω).trace) μ at hTrace
  change Integrable (fun ω => frobNormSq (A ω)) μ at hA
  change Integrable (fun ω => frobNormSq (C ω)) μ at hC
  change Integrable (fun ω => frobNormSq (D ω)) μ at hD
  change Integrable (fun ω => frobNorm (A ω) * frobNorm (D ω)) μ at hProd
  have hLeft : Integrable (fun ω => (1 + s) * frobNormSq (C ω)) μ := hC.const_mul _
  have hScaledTrace : Integrable (fun ω => α * (A ω).trace) μ := hTrace.const_mul α
  have hRight : Integrable (fun ω => α * (A ω).trace + frobNorm (A ω) * frobNorm (D ω)) μ :=
    hScaledTrace.add hProd
  have hIneq := integral_mono_ae hLeft hRight (dualSnrCovariance_pointwise_bound code hP hN1 t hs)
  rw [integral_const_mul, integral_add hScaledTrace hProd, integral_const_mul] at hIneq
  have hCS := integral_sqrt_mul_sqrt_le hA hD
    (fun ω => frobNormSq_nonneg (A ω)) (fun ω => frobNormSq_nonneg (D ω)) hProd
  have hk₀ : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  let a := ∫ ω, frobNormSq (A ω) ∂μ
  let d := ∫ ω, frobNormSq (D ω) ∂μ
  have ha : 0 ≤ a := integral_nonneg fun ω => frobNormSq_nonneg (A ω)
  have hd : 0 ≤ d := integral_nonneg fun ω => frobNormSq_nonneg (D ω)
  have hScale : Real.sqrt a * Real.sqrt d / (k : ℝ) =
      Real.sqrt (a / (k : ℝ) * (d / (k : ℝ))) := by
    rw [Real.sqrt_mul (div_nonneg ha hk₀.le), Real.sqrt_div ha, Real.sqrt_div hd]
    have hk_sq : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk₀.le
    field_simp [hk₀.ne', (Real.sqrt_pos.mpr hk₀).ne']
    rw [hk_sq, mul_assoc]
  change (1 + s) * ((∫ ω, frobNormSq (C ω) ∂μ) / (k : ℝ)) ≤
    α * ((∫ ω, (A ω).trace ∂μ) / (k : ℝ)) + Real.sqrt (a / (k : ℝ) * (d / (k : ℝ)))
  rw [← hScale, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (hIneq.trans (add_le_add le_rfl hCS)) hk₀.le

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
