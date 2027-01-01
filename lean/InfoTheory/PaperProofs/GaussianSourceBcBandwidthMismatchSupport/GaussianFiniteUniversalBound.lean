import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCovarianceCoreExact
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDeficitArea
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDecoderEstimator
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDualSnrLogDet
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDualSnrC1
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.UniversalBound
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianTraceLogDet

/-! The finite-blocklength universal outer bound for the actual Gaussian model. -/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set Filter
open scoped ContDiff ENNReal Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- The unit-variance source gives a universal upper bound on its normalized
posterior trace, by comparing with the zero estimator. -/
theorem dualSnrSourceMmse_le_one {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hk : 0 < k) (t s : ℝ) :
    dualSnrSourceMmse code t s ≤ 1 := by
  letI : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  let μ := dualSnrMeasure code
  let S (sample : DualSnrSample code) := code.S sample.1
  have hS : MeasurePreserving S μ (awgnNoise k 1) :=
    (show MeasurePreserving code.S code.prob (awgnNoise k 1) from
      ⟨code.S_meas, code.S_law⟩).comp (dualSnrMeasure_preserving_fst code)
  have hTrace := conditionalTrace_integral_le_estimatorMse (dualSnrSigma_le code t s)
    (U := S) (W := fun _ => 0) (dualSnrSource_coord_memLp code 2 (by norm_num))
    (fun _ => MemLp.zero') (fun _ => stronglyMeasurable_const)
  have hSquare : (∫ sample, vecNormSq (S sample) ∂μ) = (k : ℝ) := calc
    _ = ∫ x, vecNormSq x ∂awgnNoise k 1 := by
      rw [← hS.map_eq, integral_map hS.measurable.aemeasurable]
      exact GaussianIcWeakGainSumrate.measurable_sqn.aestronglyMeasurable
    _ = _ := by rw [show vecNormSq = GaussianIcWeakGainSumrate.sqn from rfl,
      GaussianIcWeakGainSumrate.noise_second zero_le_one, mul_one]
  simp only [sub_zero] at hTrace
  rw [hSquare] at hTrace
  exact (div_le_one (Nat.cast_pos.mpr hk)).mpr hTrace

/-- The determinant lower bound for the concrete source posterior gives
its normalized trace lower bound used by the finite-SNR outer integral. -/
theorem dualSnrSourceMmse_ge_entropyFloor {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hk : 0 < k) (hn : 0 < n)
    (hP : 0 < P) (hN1 : 0 < N1) {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    dFn ((n : ℝ) / (k : ℝ)) (cParam P N1) s / (1 + t) ≤ dualSnrSourceMmse code t s := by
  obtain ⟨hPos, hLogInt, hLog⟩ := dualSnrSourceCovariance_logDet_ge code hk hn hP hN1 ht hs
  exact gaussianTrace_ge_of_logDet_lower hk hPos (dualSnrCovariance_integrability code hρ t s).1 hLogInt
    (div_pos (dFn_pos (cParam_lt_one hP hN1) hs) (by positivity)) hLog

/-- The integrated squared norm of the actual source covariance is
jointly continuous on the positive SNR quadrant. -/
theorem dualSnrSourceCovarianceBracket_continuousOn {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hP : 0 < P) (hN1 : 0 < N1)
    {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ) :
    ContinuousOn (fun p : ℝ × ℝ => frobBracket (dualSnrMeasure code) k
      (dualSnrSourceCovariance code p.1 p.2)) (Ioi 0 ×ˢ Ioi 0) := by
  let μ := dualSnrMeasure code
  let m := dualSnrSourceMmse code
  let S : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0
  let a (p : ℝ × ℝ) := frobBracket μ k (dualSnrSourceCovariance code p.1 p.2)
  have hM : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => m p.1 p.2) S :=
    (dualSnrMmse_contDiffOn_one code hP hN1 hρ).1
  have hS : IsOpen S := isOpen_Ioi.prod isOpen_Ioi
  have hSlope (p : ℝ × ℝ) (hp : p ∈ S) :
      a p = -fderiv ℝ (fun p : ℝ × ℝ => m p.1 p.2) p (1, 0) := by
    have hD := (hM.contDiffAt (hS.mem_nhds hp)).differentiableAt_one
    have hLine : HasDerivAt (fun τ => (τ, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have hA : HasDerivAt (fun τ => m τ p.2) (-a p) p.1 :=
      (dualSnrMmse_derivative_identities code hP hN1 hρ hp.1 hp.2).2.1
    have hAt : HasFDerivAt (fun q : ℝ × ℝ => m q.1 q.2)
        (fderiv ℝ (fun q : ℝ × ℝ => m q.1 q.2) p) (p.1, p.2) := hD.hasFDerivAt
    have hChain := hAt.comp_hasDerivAt p.1 hLine
    change HasDerivAt (fun τ => m τ p.2)
      (fderiv ℝ (fun q : ℝ × ℝ => m q.1 q.2) p (1, 0)) p.1 at hChain
    rw [hChain.unique hA, neg_neg]
  have hF := hM.continuousOn_fderiv_of_isOpen hS le_rfl
  have hVal : ContinuousOn (fun p => -fderiv ℝ (fun p : ℝ × ℝ => m p.1 p.2) p (1, 0)) S :=
    (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous).comp_continuousOn hF).neg
  exact hVal.congr hSlope

/-- The finite-blocklength inequality in Theorem 2 for a radially bounded
Gaussian broadcast code with actual distortion upper bounds. -/
theorem theorem2_finite_code_actual_cutoff {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hk : 0 < k) (hn : 0 < n)
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ)
    {D1 D2 : ℝ} (hD1_code : code.distortion 0 ≤ D1) (hD2_code : code.distortion 1 ≤ D2)
    (hD1_ge : p2pLimit P N1 ((n : ℝ) / (k : ℝ)) ≤ D1)
    (hD2_pos : 0 < D2) (hD2_lt : D2 < N2 / (P + N2))
    (T : ℝ) (hT_pos : 0 < T)
    (hT_le : T ≤ Tmax (muFn (cParam P N1) (wParam P N1 N2)) D2) :
    let b : ℝ := (n : ℝ) / (k : ℝ)
    let c : ℝ := cParam P N1
    let w : ℝ := wParam P N1 N2
    let μw : ℝ := muFn c w
    let d₁ : ℝ := p2pLimit P N1 b
    let δ : ℝ := deltaExcess D1 d₁
    (∫⁻ t in Ioo (0 : ℝ) (T),
        ENNReal.ofReal (((1 / (1 + t) - μw * D2 / (1 + t * D2)) ^ 2) /
          (δ + Real.log ((1 + t) / (1 + t * d₁))))) ≤
      ENNReal.ofReal (∫ s in Ioc (0 : ℝ) w, univRhsIntegrand b c (T) s) := by
  classical
  let μ := dualSnrMeasure code
  let m := dualSnrSourceMmse code
  let g := dualSnrChannelMmse code
  let b := (n : ℝ) / (k : ℝ)
  let S : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0
  let a (p : ℝ × ℝ) := frobBracket μ k (dualSnrSourceCovariance code p.1 p.2)
  let sourceSquare (t s : ℝ) := S.piecewise a (fun _ => 0) (t, s)
  let channelDeviation (t s : ℝ) := frobBracket μ k (dualSnrChannelDeviation code t s)
  have hSmooth := dualSnrMmse_contDiffOn_one code hP hN1 hρ
  have hM : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => m p.1 p.2) S := hSmooth.1
  have hG : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => g p.1 p.2) S := hSmooth.2
  have hS : IsOpen S := isOpen_Ioi.prod isOpen_Ioi
  have hASq (t s : ℝ) (ht : 0 < t) (hs : 0 < s) : sourceSquare t s = a (t, s) :=
    Set.piecewise_eq_of_mem S a _ (show (t, s) ∈ S from ⟨ht, hs⟩)
  have hAM : Measurable (fun p : ℝ × ℝ => sourceSquare p.1 p.2) :=
    (dualSnrSourceCovarianceBracket_continuousOn code hP hN1 hρ).measurable_piecewise
      continuousOn_const hS.measurableSet
  have hAN (t s : ℝ) : 0 ≤ sourceSquare t s := by
    unfold sourceSquare
    by_cases h : (t, s) ∈ S
    · rw [Set.piecewise_eq_of_mem S a _ h]
      exact frobBracket_nonneg μ k _
    · rw [Set.piecewise_eq_of_notMem S a _ h] <;> exact le_rfl
  have hBCont (t : ℝ) (ht : 0 < t) (s : ℝ) (hs : 0 < s) : ContinuousAt (channelDeviation t) s := by
    have hB := (dualSnrMmse_derivative_identities code hP hN1 hρ ht hs).2.2
    have hBd := continuousAt_deriv_snd_of_contDiffOn_one hG ht hs
    have hBf : ContinuousAt (fun u => frobBracket μ k (dualSnrChannelCovariance code t u)) s := by
      refine hBd.neg.congr ?_
      filter_upwards [eventually_gt_nhds hs] with u hu
      have hDeriv : HasDerivAt (fun σ => g t σ)
          (-frobBracket μ k (dualSnrChannelCovariance code t u)) u :=
        (dualSnrMmse_derivative_identities code hP hN1 hρ ht hu).2.2
      change -(deriv (fun σ => g t σ) u) = _
      rw [hDeriv.deriv, neg_neg]
    have hC : ContinuousAt (fun u => b - 2 * (1 + u) * g t u +
        (1 + u) ^ 2 * frobBracket μ k (dualSnrChannelCovariance code t u)) s :=
      (continuousAt_const.sub ((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).mul
        hB.continuousAt)).add (((continuousAt_const.add continuousAt_id).pow 2).mul hBf)
    refine hC.congr ?_
    exact Eventually.of_forall fun u => (dualSnrChannelDeviation_bracket_eq code hk hρ t u).symm
  refine universalFiniteBound_of_mmse_cutoff hP hN1 hN12 hk hn (code := code) m
    (fun t s => -frobBracket μ k (dualSnrCrossCovariance code t s))
    sourceSquare channelDeviation (m 0) hM
    (fun t ht s hs => (dualSnrMmse_derivative_identities code hP hN1 hρ ht hs).1)
    (fun t ht s hs => ?_) hAN (fun _ _ => frobBracket_nonneg μ k _) hAM hBCont
    (fun t ht s hs => ?_) (fun t ht => ?_)
    (fun t ht => (dualSnrMmse_tendsto_channelZero code hk hP hN1 hρ ht.le).1)
    (fun s hs => (dualSnrMmse_tendsto_sourceZero code hP hN1 hρ hs.le).1)
    (fun t ht => dualSnrSourceMmse_weak_le code hk hP hN1 hN12 ht.le)
    (fun s _ => dualSnrSourceMmse_le_one code hk 0 s)
    (fun t ht s hs => dualSnrSourceMmse_ge_entropyFloor code hk hn hP hN1 hρ ht.le hs.le)
    hD1_code hD2_code hD1_ge hD2_pos hD2_lt T hT_pos hT_le
  · rw [hASq t s ht hs]
    exact (dualSnrMmse_derivative_identities code hP hN1 hρ ht hs).2.1
  · rw [hASq t s ht hs, neg_mul_neg]
    exact dualSnrCovariance_integrated_bound hk code hP hN1 hρ t hs.le
  · have h := dualSnrWeightedCovariance_integral_eq_and_le code hk hn hP hN1 hρ ht
    exact ⟨h.2.2.1, h.2.2.2.2⟩

theorem theorem2_finite_code_actual {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hk : 0 < k) (hn : 0 < n)
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ)
    {D1 D2 : ℝ} (hD1_code : code.distortion 0 ≤ D1) (hD2_code : code.distortion 1 ≤ D2)
    (hD1_ge : p2pLimit P N1 ((n : ℝ) / (k : ℝ)) ≤ D1)
    (hD2_pos : 0 < D2) (hD2_lt : D2 < N2 / (P + N2)) :
    let b : ℝ := (n : ℝ) / (k : ℝ)
    let c : ℝ := cParam P N1
    let w : ℝ := wParam P N1 N2
    let μw : ℝ := muFn c w
    let d₁ : ℝ := p2pLimit P N1 b
    let δ : ℝ := deltaExcess D1 d₁
    (∫⁻ t in Ioo (0 : ℝ) (Tmax μw D2),
        ENNReal.ofReal (((1 / (1 + t) - μw * D2 / (1 + t * D2)) ^ 2) /
          (δ + Real.log ((1 + t) / (1 + t * d₁))))) ≤
      ENNReal.ofReal (∫ s in Ioc (0 : ℝ) w, univRhsIntegrand b c (Tmax μw D2) s) := by
  let c := cParam P N1
  let w := wParam P N1 N2
  let μw := muFn c w
  have hμw_eq : μw = 1 + P / N2 := muFn_wParam hP hN1 hN12
  have hμw_gt1 : 1 < μw := by rw [hμw_eq]; linarith [div_pos hP (lt_trans hN1 hN12)]
  have hμwD2 : μw * D2 < 1 := by
    have hinv := muFn_wParam_inv hP hN1 hN12
    have hμw_pos : 0 < μw := lt_trans zero_lt_one hμw_gt1
    calc μw * D2 < μw * (N2 / (P + N2)) := mul_lt_mul_of_pos_left hD2_lt hμw_pos
      _ = μw * μw⁻¹ := by rw [← hinv]
      _ = 1 := mul_inv_cancel₀ hμw_pos.ne'
  have hT_pos : 0 < Tmax μw D2 := Tmax_pos hμw_gt1 hD2_pos hμwD2
  exact theorem2_finite_code_actual_cutoff code hk hn hP hN1 hN12 hρ
    hD1_code hD2_code hD1_ge hD2_pos hD2_lt _ hT_pos le_rfl

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
