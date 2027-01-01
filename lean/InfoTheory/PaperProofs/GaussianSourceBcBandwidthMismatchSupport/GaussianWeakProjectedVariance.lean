import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianProjectedVariance
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianProjectedTowers
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDecoderEstimator

/-! The weak posterior's projected variance on the physical degradation coupling. -/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real
open scoped MeasureTheory Matrix

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- The upper projected variance comparison for the true weak posterior
of Corollary 1(a) is valid on the fresh-noise coupling. -/
theorem dualSnrWeakPosterior_projectedVariance_le {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hn : 0 < n) (hnk : n < k)
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2)
    {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ) {t s u D2 : ℝ} (ht : 0 ≤ t) (htu : t ≤ u)
    (hs : 0 ≤ s) (hsw : s ≤ wParam P N1 N2)
    (hD₂ : code.distortion 1 ≤ D2)
    {Q : DualSnrSample code → Matrix (Fin k) (Fin k) ℝ}
    (hQm : ∀ i j, StronglyMeasurable[dualSnrSigma code t s] (fun ω => Q ω i j))
    (hQ : ∀ᵐ ω ∂dualSnrMeasure code, (Q ω).IsSymm ∧ Q ω * Q ω = Q ω ∧ (Q ω).rank = n) :
    letI : MeasurableSpace (DegradedSnrSample code) := @Prod.instMeasurableSpace
      (DualSnrSample code) (Fin n → ℝ)
      (@Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance)
      inferInstance
    let w := wParam P N1 N2
    let b := (n : ℝ) / (k : ℝ)
    let d2 := p2pLimit P N2 b
    (∫ ω, (Q (mixDegradedSnrSample (code := code) w s ω) *
      dualSnrSourceCovariance code t w ω.1).trace ∂degradedSnrMeasure code) / (k : ℝ) ≤
      b * xPlus b D2 (d2 / (1 + u)) := by
  letI : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  letI : MeasurableSpace (DegradedSnrSample code) :=
    @Prod.instMeasurableSpace (DualSnrSample code) (Fin n → ℝ) inferInstance inferInstance
  let w := wParam P N1 N2
  let b := (n : ℝ) / (k : ℝ)
  let ν := dualSnrMeasure code
  let μ := degradedSnrMeasure code
  let mix := mixDegradedSnrSample (code := code) w s
  let A := dualSnrSourceCovariance code t w
  let B := A ∘ (Prod.fst : DegradedSnrSample code → DualSnrSample code)
  let R := Q ∘ mix
  let d2 := p2pLimit P N2 b
  have hk := hn.trans hnk
  have hw := wParam_pos hP hN1 hN12
  have hN2 := hN1.trans hN12
  have hu := ht.trans htu
  have hFst : MeasurePreserving Prod.fst μ ν := measurePreserving_fst
  have hMix : MeasurePreserving mix μ ν := mixDegradedSnrSample_preserving code hw hs hsw
  have hProj := hMix.quasiMeasurePreserving.ae
    (p := fun ω => (Q ω).IsSymm ∧ Q ω * Q ω = Q ω ∧ (Q ω).rank = n) hQ
  have hRm (i j : Fin k) : Measurable (fun ω => R ω i j) :=
    (((hQm i j).mono (dualSnrSigma_le code t s)).measurable).comp hMix.measurable
  have hAm (i j : Fin k) : Measurable (fun ω => A ω i j) :=
    (((dualSnrCovarianceEntries_stronglyMeasurable code t w).1 i j).mono
      (dualSnrSigma_le code t w)).measurable
  have hBm (i j : Fin k) : Measurable (fun ω => B ω i j) := (hAm i j).comp hFst.measurable
  have hTr := (dualSnrCovariance_integrability code hρ t w).1
  obtain ⟨hA, hLog, hLower⟩ := dualSnrSourceCovariance_logDet_ge code hk hn hP hN1 ht hw.le
  have hPosDef : ∀ᵐ ω ∂μ, (B ω).PosDef :=
    hFst.quasiMeasurePreserving.ae (p := fun ω => (A ω).PosDef) hA
  have hTrB : Integrable (fun ω => (B ω).trace) μ := hFst.integrable_comp_of_integrable hTr
  have hLogB : Integrable (fun ω => log (B ω).det) μ := hFst.integrable_comp_of_integrable hLog
  have hLogFloor : log (d2 / (1 + u)) ≤ (∫ ω, log (B ω).det ∂μ) / (k : ℝ) := by
    have hMeas : AEStronglyMeasurable (fun ω => log (A ω).det) (μ.map Prod.fst) :=
      hFst.map_eq.symm ▸ hLog.aestronglyMeasurable
    have hInt := integral_map hFst.measurable.aemeasurable hMeas
    rw [hFst.map_eq] at hInt
    change (∫ ω, log (A ω).det ∂ν) = ∫ ω, log (B ω).det ∂μ at hInt
    rw [← hInt]
    rw [dFn_wParam hP hN1 hN12] at hLower
    have hDen : 0 < 1 + t := add_pos_of_pos_of_nonneg zero_lt_one ht
    have hDen' : 0 < 1 + u := add_pos_of_pos_of_nonneg zero_lt_one hu
    have hd2 : 0 < d2 := p2pLimit_pos hP hN2
    have hRatio : d2 / (1 + u) ≤ d2 / (1 + t) :=
      div_le_div_of_nonneg_left hd2.le hDen (add_le_add_right htu 1)
    exact (Real.log_le_log (div_pos hd2 hDen') hRatio).trans hLower
  have hD₂₀ : 0 ≤ code.distortion 1 := code.distortion_nonneg 1
  have hMean : (∫ ω, (B ω).trace ∂μ) / (k : ℝ) ≤ D2 := by
    have hMeas : AEStronglyMeasurable (fun ω => (A ω).trace) (μ.map Prod.fst) :=
      hFst.map_eq.symm ▸ hTr.aestronglyMeasurable
    have hInt := integral_map hFst.measurable.aemeasurable hMeas
    rw [hFst.map_eq] at hInt
    change (∫ ω, (A ω).trace ∂ν) = ∫ ω, (B ω).trace ∂μ at hInt
    rw [← hInt]
    exact (dualSnrSourceMmse_weak_le code hk hP hN1 hN12 ht).trans
      ((div_le_self hD₂₀ (le_add_of_nonneg_right (mul_nonneg ht hD₂₀))).trans hD₂)
  have hd : 0 < d2 / (1 + u) := div_pos (p2pLimit_pos hP hN2) (by positivity)
  have hDom := (gaussianTrace_ge_of_logDet_lower hk hPosDef hTrB hLogB hd hLogFloor).trans hMean
  exact (gaussianProjectedVariance_bounds hn hnk hRm hBm hProj hPosDef hTrB hLogB
    hd hDom hMean hLogFloor).2

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
