import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.ConditionalTrace
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.XpmProperties
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDualSnrLogDet
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianTraceLogDet
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianReceiverLogDet
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianStrongDecoderEstimator
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianStrongProjection

/-! Fischer and Jensen for the actual projected source covariances. -/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real
open scoped MeasureTheory Matrix

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

private theorem idempotent_matrix_trace_eq_rank {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hIdempotent : Q * Q = Q) : Q.trace = (Q.rank : ℝ) := by
  have hLinear : IsIdempotentElem Q.mulVecLin := by
    change Q.mulVecLin.comp Q.mulVecLin = Q.mulVecLin
    rw [← Matrix.mulVecLin_mul, hIdempotent]
  have h := ((LinearMap.isProj_range_iff_isIdempotentElem Q.mulVecLin).2 hLinear).trace
  change LinearMap.trace ℝ (Fin k → ℝ) Q.mulVecLin = (Q.rank : ℝ) at h
  rw [← Matrix.toLin'_apply', Matrix.trace_toLin'_eq] at h
  exact h

/-- Projected variance extrema for a random covariance with trace and determinant bounds. -/
theorem gaussianProjectedVariance_bounds {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {k n : ℕ} (hn : 0 < n) (hnk : n < k)
    {Q A : Ω → Matrix (Fin k) (Fin k) ℝ}
    (hQm : ∀ i j, Measurable (fun ω => Q ω i j))
    (hAm : ∀ i j, Measurable (fun ω => A ω i j))
    (hQ : ∀ᵐ ω ∂μ, (Q ω).IsSymm ∧ Q ω * Q ω = Q ω ∧ (Q ω).rank = n)
    (hA : ∀ᵐ ω ∂μ, (A ω).PosDef)
    (hTrace : Integrable (fun ω => (A ω).trace) μ)
    (hLogDet : Integrable (fun ω => log (A ω).det) μ)
    {M d : ℝ} (hd : 0 < d) (hdM : d ≤ M)
    (hM : (∫ ω, (A ω).trace ∂μ) / (k : ℝ) ≤ M)
    (hLog : log d ≤ (∫ ω, log (A ω).det ∂μ) / (k : ℝ)) :
    let b := (n : ℝ) / (k : ℝ)
    b * xMinus b M d ≤ (∫ ω, (Q ω * A ω).trace ∂μ) / (k : ℝ) ∧
      (∫ ω, (Q ω * A ω).trace ∂μ) / (k : ℝ) ≤ b * xPlus b M d := by
  have hProj : ∀ᵐ ω ∂μ, (Q ω).IsSymm ∧ Q ω * Q ω = Q ω ∧ (Q ω).trace = (n : ℝ) := by
    filter_upwards [hQ] with ω ⟨hSym, hId, hRank⟩
    exact ⟨hSym, hId, (idempotent_matrix_trace_eq_rank hId).trans (by rw [hRank])⟩
  obtain ⟨hQTrace, hQLog, hQComplementLog⟩ :=
    projected_trace_log_integrable hn hnk hQm hAm hA hProj hTrace hLogDet
  exact proj_variance_bounds_of_logdet hn hnk hA hProj hTrace hQTrace hLogDet
    hQLog hQComplementLog hd hdM hM hLog

/-- Lemma 2(b), upper comparison for the expected projected trace of A. -/
theorem dualSnrSourceCovariance_projectedVariance_le {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hn : 0 < n) (hnk : n < k)
    (hP : 0 < P) (hN1 : 0 < N1) {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    {Q : DualSnrSample code → Matrix (Fin k) (Fin k) ℝ}
    (hQm : ∀ i j, StronglyMeasurable[dualSnrSigma code t s] (fun ω => Q ω i j))
    (hQ : ∀ᵐ ω ∂dualSnrMeasure code, (Q ω).IsSymm ∧ Q ω * Q ω = Q ω ∧ (Q ω).rank = n) :
    let A := dualSnrSourceCovariance code t s
    let μ := dualSnrMeasure code
    let b := (n : ℝ) / (k : ℝ)
    let m := (∫ ω, (A ω).trace ∂μ) / (k : ℝ)
    (∫ ω, (Q ω * A ω).trace ∂μ) / (k : ℝ) ≤
      b * xPlus b m (dFn b (cParam P N1) s / (1 + t)) := by
  intro A μ b m
  letI : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  have hk := hn.trans hnk
  have hH := dualSnrSigma_le code t s
  have hAm := (dualSnrCovarianceEntries_stronglyMeasurable code t s).1
  have hTrace := (dualSnrCovariance_integrability code hρ t s).1
  obtain ⟨hA, hLogDet, hLog⟩ := dualSnrSourceCovariance_logDet_ge code hk hn hP hN1 ht hs
  have hd : 0 < dFn b (cParam P N1) s / (1 + t) :=
    div_pos (dFn_pos (cParam_lt_one hP hN1) hs) (by positivity)
  have hm := gaussianTrace_ge_of_logDet_lower hk hA hTrace hLogDet hd hLog
  exact (gaussianProjectedVariance_bounds hn hnk (fun i j => ((hQm i j).mono hH).measurable)
    (fun i j => ((hAm i j).mono hH).measurable) hQ hA hTrace hLogDet hd hm le_rfl hLog).2

/-- Lemma 2(b), lower comparison for the expected projected trace of the
actual strong posterior A₁, with the original decoder distortion. -/
theorem dualSnrStrongPosterior_projectedVariance_ge {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hn : 0 < n) (hnk : n < k)
    (hP : 0 < P) (hN1 : 0 < N1) {t s : ℝ} (ht : 0 ≤ t)
    {Q : DualSnrSample code → Matrix (Fin k) (Fin k) ℝ}
    (hQm : ∀ i j, StronglyMeasurable[dualSnrSigma code t s] (fun ω => Q ω i j))
    (hQ : ∀ᵐ ω ∂dualSnrMeasure code, (Q ω).IsSymm ∧ Q ω * Q ω = Q ω ∧ (Q ω).rank = n) :
    let A := dualSnrStrongPosteriorCovariance code t
    let μ := dualSnrMeasure code
    let b := (n : ℝ) / (k : ℝ)
    let D := code.distortion 0
    b * xMinus b D (p2pLimit P N1 b) / (1 + t * D) ≤
      (∫ ω, (Q ω * A ω).trace ∂μ) / (k : ℝ) := by
  intro A μ b D
  letI : MeasurableSpace (StrongSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω (Fin k → ℝ) code.mΩ inferInstance
  letI : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  have hk := hn.trans hnk
  have hH := dualSnrSigma_le code t s
  have hStrong := (strongSnrObservation_measurable code t).comap_le
  have hIn (i j : Fin k) : Measurable (fun ω => strongSnrSourceCovariance code t ω i j) := by
    unfold strongSnrSourceCovariance conditionalCrossCovariance
    exact ((stronglyMeasurable_condExp.sub (stronglyMeasurable_condExp.mul
      stronglyMeasurable_condExp)).mono hStrong).measurable
  have hAm (i j : Fin k) : Measurable (fun ω => A ω i j) :=
    (hIn i j).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hTrace : Integrable (fun ω => (A ω).trace) μ :=
    integrable_finsetSum _ fun i _ => (dualSnrStrongPosteriorCovariance_moments code t).1 i i
  obtain ⟨hA, hLogDet, hLog⟩ := dualSnrStrongPosterior_logDet_ge code hk hn hP hN1 ht
  have hMMSE := dualSnrStrongPosteriorMmse_le code hk hP hN1 ht
  let d := p2pLimit P N1 b
  have hN : 0 < noisePair N1 N2 0 := by simpa [noisePair] using hN1
  have hDPos : 0 < D := code.distortion_pos hk 0 hN
  have hd : 0 < d := p2pLimit_pos hP hN1
  have hDen : 0 < 1 + t * D := by
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht hDPos.le)
  have hScaled := gaussianTrace_ge_of_logDet_lower hk hA hTrace hLogDet
    (div_pos hd hDen) hLog
  have hD : d ≤ D := (div_le_div_iff_of_pos_right hDen).mp (hScaled.trans hMMSE)
  have hLower := (gaussianProjectedVariance_bounds hn hnk
    (fun i j => ((hQm i j).mono hH).measurable) hAm hQ hA hTrace hLogDet
      (div_pos hd hDen) (div_le_div_of_nonneg_right hD hDen.le) hMMSE hLog).1
  have hb₀ : 0 < b := div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hk)
  have hb₁ : b < 1 := (div_lt_one (Nat.cast_pos.mpr hk)).mpr (Nat.cast_lt.mpr hnk)
  have hHom : xMinus b (D / (1 + t * D)) (d / (1 + t * D)) =
      xMinus b D d / (1 + t * D) := by
    have hDscale : D / (1 + t * D) = (1 + t * D)⁻¹ * D := by ring
    have hdScale : d / (1 + t * D) = (1 + t * D)⁻¹ * d := by ring
    rw [hDscale, hdScale, xMinus_homog hb₀ hb₁ hd hD (inv_pos.mpr hDen)]
    ring
  rw [hHom, ← mul_div_assoc] at hLower
  exact hLower

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
