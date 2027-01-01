import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianClosedFormDerivative
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianFiniteUniversalBound
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCovarianceUniformBound
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianGronwallAbsoluteContinuity
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianSqrtProductIntegral

/-! Integrating the closed-form differential inequality at one source SNR. -/

noncomputable section

open Filter MeasureTheory Set Real
open scoped ContDiff

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

set_option maxHeartbeats 1300000 in
private theorem sourceMmse_channel_absolutelyContinuous {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hP : 0 < P) (hN1 : 0 < N1)
    {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ) {t w : ℝ} (ht : 0 < t) (hw : 0 < w) :
    AbsolutelyContinuousOnInterval (dualSnrSourceMmse code t) 0 w := by
  let m := dualSnrSourceMmse code t
  let path (s : ℝ) := (t, s)
  have hPath : Continuous path := continuous_const.prodMk continuous_id
  have hMaps : MapsTo path (Icc 0 w) (Icc 0 (max t w) ×ˢ Icc 0 (max t w)) :=
    fun _ hs => ⟨⟨ht.le, le_max_left t w⟩, ⟨hs.1, hs.2.trans (le_max_right t w)⟩⟩
  have hMmseCont : ContinuousOn m (Icc 0 w) := by
    have h := (dualSnrMmse_continuousOn code hP hN1 hρ
      (ht.le.trans (le_max_left t w))).1.comp hPath.continuousOn hMaps
    exact h
  have hM1 : ContDiffOn ℝ 1 m (Ioi 0) := by
    have h := ((dualSnrMmse_contDiffOn_one code hP hN1 hρ).1).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hs => ⟨ht, hs⟩)
    exact h
  have hD (s : ℝ) (hs : 0 < s) : HasDerivAt m
      (-frobBracket (dualSnrMeasure code) k (dualSnrCrossCovariance code t s)) s :=
    (dualSnrMmse_derivative_identities code hP hN1 hρ ht hs).1
  have hNonpos (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) w) : deriv m s ≤ 0 := by
    rw [(hD s hs.1).deriv]
    exact neg_nonpos.mpr (frobBracket_nonneg (dualSnrMeasure code) k _)
  exact absolutelyContinuousOnInterval_of_nonpos_deriv hw hMmseCont
    (fun s hs => (hD s hs.1).differentiableAt)
    ((hM1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono Ioc_subset_Ioi_self) hNonpos

private theorem covariance_budget_on_subinterval {V : ℝ → ℝ} {r w budget : ℝ}
    (hr : 0 ≤ r) (hrw : r < w) (hVNN : ∀ s, 0 ≤ V s)
    (hVI : IntegrableOn (fun s => V s / (1 + s)) (Ioi 0))
    (hBudget : (∫ s in Ioi (0 : ℝ), V s / (1 + s)) ≤ budget) :
    IntegrableOn V (Ioc r w) ∧ (∫ s in Ioc r w, V s) ≤ (1 + w) * budget := by
  let J := Ioc r w
  have hDen (s : ℝ) (hs : 0 < s) : 0 < 1 + s := add_pos zero_lt_one hs
  have hSub : J ⊆ Ioi 0 := fun _ hs => hr.trans_lt hs.1
  have hLocal := hVI.mono_set hSub
  have hFactor (s : ℝ) (hs : s ∈ J) : (1 + s) * (V s / (1 + s)) = V s :=
    mul_div_cancel₀ _ (hDen s (hSub hs)).ne'
  have hPoint (s : ℝ) (hs : s ∈ J) : V s ≤ (1 + w) * (V s / (1 + s)) := by
    calc
      V s = (1 + s) * (V s / (1 + s)) := (hFactor s hs).symm
      _ ≤ (1 + w) * (V s / (1 + s)) :=
        mul_le_mul_of_nonneg_right (add_le_add_right hs.2 1)
          (div_nonneg (hVNN s) (hDen s (hSub hs)).le)
  have hVInt : IntegrableOn V J := by
    have hDenMeas : Measurable (fun s : ℝ => 1 + s) := measurable_const.add measurable_id
    have hMeas := hDenMeas.aestronglyMeasurable.mul hLocal.aestronglyMeasurable
    refine (hLocal.const_mul (1 + w)).mono' (hMeas.congr ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hFactor s hs
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_of_nonneg (hVNN s)]
      exact hPoint s hs
  refine ⟨hVInt, ?_⟩
  calc
    (∫ s in J, V s) ≤ ∫ s in J, (1 + w) * (V s / (1 + s)) :=
      setIntegral_mono_on hVInt (hLocal.const_mul _) measurableSet_Ioc hPoint
    _ = (1 + w) * (∫ s in J, V s / (1 + s)) := integral_const_mul _ _
    _ ≤ (1 + w) * budget := by
      apply mul_le_mul_of_nonneg_left _ (hDen w (hr.trans_lt hrw)).le
      apply le_trans _ hBudget
      exact setIntegral_mono_set hVI
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => div_nonneg (hVNN s) (hDen s hs).le)
        (Eventually.of_forall hSub)

private theorem integrate_weightedMmseDifference {m E : ℝ → ℝ} {r w K : ℝ}
    (hr : 0 ≤ r) (hrw : r < w) (hM : AbsolutelyContinuousOnInterval m 0 w)
    (hE : IntegrableOn E (Ioc r w))
    (hDiff : ∀ᵐ s ∂volume.restrict (Ioc r w),
      -deriv (fun x : ℝ => (1 + x) * (m x - m w)) s ≤ K + E s) :
    (1 + r) * (m r - m w) ≤ (w - r) * K + ∫ s in Ioc r w, E s := by
  let F (s : ℝ) := (1 + s) * (m s - m w)
  let J := Ioc r w
  have hAffine : LipschitzWith 1 (fun s : ℝ => 1 + s) :=
    (Isometry.of_dist_eq fun x y => by simp [Real.dist_eq]).lipschitzWith
  have hAffineAc : AbsolutelyContinuousOnInterval (fun s : ℝ => 1 + s) 0 w :=
    hAffine.lipschitzOnWith.absolutelyContinuousOnInterval
  have hConstAc : AbsolutelyContinuousOnInterval (fun _ : ℝ => m w) 0 w :=
    (LipschitzWith.const (m w)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hFAc : AbsolutelyContinuousOnInterval F r w :=
    (hAffineAc.mul (hM.sub hConstAc)).mono (by
      rw [uIcc_of_le hrw.le, uIcc_of_le (hr.trans hrw.le)]
      exact Icc_subset_Icc hr le_rfl)
  have hFI : IntegrableOn (deriv F) J :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hrw.le).mp hFAc.intervalIntegrable_deriv
  have hFTC : (∫ s in J, deriv F s) = -F r := by
    have h := hFAc.integral_deriv_eq_sub
    rw [intervalIntegral.integral_of_le hrw.le, show F w = 0 by simp [F], zero_sub] at h
    exact h
  have hKI : IntegrableOn (fun _ : ℝ => K) J :=
    integrableOn_const (μ := volume) (s := J) (C := K) measure_Ioc_lt_top.ne
  have hBound : (∫ s in J, -deriv F s) ≤ (∫ s in J, K + E s) :=
    integral_mono_ae hFI.neg (hKI.add hE) hDiff
  rw [integral_neg, hFTC, neg_neg, integral_add hKI hE, setIntegral_const,
    smul_eq_mul, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hrw.le)] at hBound
  exact hBound

private theorem covariance_path_bound {m A V : ℝ → ℝ} {r w K L D B : ℝ}
    (hr : 0 ≤ r) (hrw : r < w) (hM : AbsolutelyContinuousOnInterval m 0 w)
    (hLower : L ≤ m r) (hUpper : m w ≤ D)
    (hAInt : IntegrableOn A (Ioc r w)) (hVInt : IntegrableOn V (Ioc r w))
    (hANN : ∀ s, 0 ≤ A s) (hVNN : ∀ s, 0 ≤ V s)
    (hVBound : (∫ s in Ioc r w, V s) ≤ B)
    (hDiff : ∀ᵐ s ∂volume.restrict (Ioc r w),
      -deriv (fun x : ℝ => (1 + x) * (m x - m w)) s ≤ K + sqrt (A s * V s)) :
    (1 + r) * (L - D) ≤ (w - r) * K + sqrt (B * ∫ s in Ioc r w, A s) := by
  let J := Ioc r w
  obtain ⟨hErr, hCS⟩ := integral_sqrt_product_bound
    (μ := volume.restrict J) (f := A) (g := V) hAInt hVInt
    (ae_of_all _ hANN) (ae_of_all _ hVNN)
  have hStart : (1 + r) * (L - D) ≤ (1 + r) * (m r - m w) :=
    mul_le_mul_of_nonneg_left (sub_le_sub hLower hUpper) (add_nonneg zero_le_one hr)
  have hBound : (1 + r) * (m r - m w) ≤ (w - r) * K + ∫ s in J, sqrt (A s * V s) :=
    integrate_weightedMmseDifference hr hrw hM hErr hDiff
  have hRad : sqrt ((∫ s in J, A s) * (∫ s in J, V s)) ≤ sqrt (B * ∫ s in J, A s) := by
    calc
      _ ≤ sqrt ((∫ s in J, A s) * B) :=
        sqrt_le_sqrt (mul_le_mul_of_nonneg_left hVBound (integral_nonneg hANN))
      _ = _ := congrArg sqrt (mul_comm _ _)
  exact hStart.trans (hBound.trans (add_le_add le_rfl (hCS.trans hRad)))

set_option maxHeartbeats 1800000 in
private theorem source_covariance_integrable_channel_path {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hP : 0 < P) (hN1 : 0 < N1)
    {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ) {t r w : ℝ} (ht : 0 < t) (hr : 0 ≤ r) :
    IntegrableOn (fun s => frobBracket (dualSnrMeasure code) k (dualSnrSourceCovariance code t s))
      (Ioc r w) := by
  let μ := dualSnrMeasure code
  let A (s : ℝ) := frobBracket μ k (dualSnrSourceCovariance code t s)
  let J := Ioc r w
  have hANN (s : ℝ) : 0 ≤ A s := frobBracket_nonneg μ k _
  obtain ⟨B, _, hABound⟩ := dualSnrSourceCovariance_bracket_uniformly_bounded code
  let path (s : ℝ) := (t, s)
  have hPath : Continuous path := continuous_const.prodMk continuous_id
  have hAMaps : MapsTo path J (Ioi 0 ×ˢ Ioi 0) := fun _ hs => ⟨ht, hr.trans_lt hs.1⟩
  have hACont : ContinuousOn A J := by
    apply (dualSnrSourceCovarianceBracket_continuousOn code hP hN1 hρ).comp hPath.continuousOn
    exact hAMaps
  have hMeas : AEStronglyMeasurable A (volume.restrict J) :=
    (hACont.aemeasurable measurableSet_Ioc).aestronglyMeasurable
  have hConst : IntegrableOn (fun _ : ℝ => B) J volume :=
    integrableOn_const (μ := volume) (s := J) (C := B) measure_Ioc_lt_top.ne
  have hDom (s : ℝ) : ‖A s‖ ≤ B := (Real.norm_of_nonneg (hANN s)).le.trans (hABound t s)
  exact hConst.mono' hMeas (ae_of_all _ hDom)

private theorem channel_covariance_budget {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hk : 0 < k) (hn : 0 < n)
    (hP : 0 < P) (hN1 : 0 < N1) {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ)
    {t r w D1 : ℝ} (ht : 0 < t) (hr : 0 ≤ r) (hrw : r < w)
    (hD₁ : code.distortion 0 ≤ D1) :
    let V (s : ℝ) := frobBracket (dualSnrMeasure code) k (dualSnrChannelDeviation code t s)
    let d1 := p2pLimit P N1 ((n : ℝ) / (k : ℝ))
    IntegrableOn V (Ioc r w) ∧
      (∫ s in Ioc r w, V s) ≤ (1 + w) * (deltaExcess D1 d1 + t) := by
  intro V d1
  let δ := deltaExcess D1 d1
  have hVNN (s : ℝ) : 0 ≤ V s := frobBracket_nonneg (dualSnrMeasure code) k _
  have hWgt := dualSnrWeightedCovariance_integral_eq_and_le code hk hn hP hN1 hρ ht
  have hVSpan : IntegrableOn (fun s => V s / (1 + s)) (Ioi 0) := hWgt.2.2.1
  have hVUpper : (∫ s in Ioi (0 : ℝ), V s / (1 + s)) ≤ δ + t := by
    have hd : 0 < d1 := p2pLimit_pos hP hN1
    have hActual : 0 < code.distortion 0 := code.distortion_pos hk 0 (by simpa [noisePair] using hN1)
    have hδ : deltaExcess (code.distortion 0) d1 ≤ δ :=
      log_le_log (div_pos hActual hd) (div_le_div_of_nonneg_right hD₁ hd.le)
    have hDen : 1 ≤ 1 + t * d1 := le_add_of_nonneg_right (mul_nonneg ht.le hd.le)
    have hNum : 0 < 1 + t := add_pos zero_lt_one ht
    have hRatPos : 0 < (1 + t) / (1 + t * d1) :=
      div_pos hNum (zero_lt_one.trans_le hDen)
    have hRat : (1 + t) / (1 + t * d1) ≤ 1 + t := div_le_self hNum.le hDen
    have hLog : log ((1 + t) / (1 + t * d1)) ≤ t := by
      linarith only [log_le_sub_one_of_pos hRatPos, hRat]
    exact hWgt.2.2.2.2.trans (add_le_add hδ hLog)
  exact covariance_budget_on_subinterval (V := V) hr hrw hVNN hVSpan hVUpper

set_option maxHeartbeats 2400000 in
/-- The per-source-SNR inequality in the proof of Corollary 1(a),
including the Cauchy--Schwarz bound with the actual averaged covariance. -/
theorem corollary1_finiteCode_path_bound {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hn : 0 < n) (hnk : n < k)
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ)
    {D1 D2 t u r : ℝ} (hCap : code.distortion 0 ≤ 1)
    (hD₁ : code.distortion 0 ≤ D1) (hD₂ : code.distortion 1 ≤ D2)
    (ht : 0 < t) (htu : t ≤ u) (hr : 0 ≤ r) (hrw : r < wParam P N1 N2) :
    let w := wParam P N1 N2
    let b := (n : ℝ) / (k : ℝ)
    let d1 := p2pLimit P N1 b
    let d2 := p2pLimit P N2 b
    let δ := deltaExcess D1 d1
    let A (s : ℝ) := frobBracket (dualSnrMeasure code) k (dualSnrSourceCovariance code t s)
    IntegrableOn A (Ioc r w) ∧
      (1 + r) * (dFn b (cParam P N1) r / (1 + u) - D2) ≤
        (w - r) * closedFormKu b D1 D2 d1 d2 u +
          sqrt ((1 + w) * (δ + t) * ∫ s in Ioc r w, A s) := by
  intro w b d1 d2 δ A
  let μ := dualSnrMeasure code
  let m := dualSnrSourceMmse code t
  let V (s : ℝ) := frobBracket μ k (dualSnrChannelDeviation code t s)
  let F (s : ℝ) := (1 + s) * (m s - m w)
  let J := Ioc r w
  have hk := hn.trans hnk
  have hw := wParam_pos hP hN1 hN12
  have hMAc : AbsolutelyContinuousOnInterval m 0 w :=
    sourceMmse_channel_absolutelyContinuous code hP hN1 hρ ht hw
  have hANN (s : ℝ) : 0 ≤ A s := frobBracket_nonneg μ k _
  have hVNN (s : ℝ) : 0 ≤ V s := frobBracket_nonneg μ k _
  have hAInt : IntegrableOn A J := source_covariance_integrable_channel_path
    code hP hN1 hρ ht hr
  obtain ⟨hVInt, hVBound⟩ := channel_covariance_budget
    code hk hn hP hN1 hρ (w := w) ht hr hrw hD₁
  let K := closedFormKu b D1 D2 d1 d2 u
  have hDiff : ∀ᵐ s ∂volume.restrict J, -deriv F s ≤ K + sqrt (A s * V s) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
    dsimp only [F, K, A, V, m, μ, d1, d2, b, w]
    exact dualSnrSourceMmse_weakDifference_derivative_le code hn hnk hP hN1 hN12 hρ
      (t := t) (s := s) (u := u) (D1 := D1) (D2 := D2) ht htu
      (hr.trans_lt hs.1) hs.2 hCap hD₁ hD₂
  have hSource := dualSnrSourceMmse_ge_entropyFloor code hk hn hP hN1 hρ ht.le hr
  have hDenT : 0 < 1 + t := add_pos zero_lt_one ht
  have hDenLe : 1 + t ≤ 1 + u := add_le_add le_rfl htu
  have hCompare : dFn b (cParam P N1) r / (1 + u) ≤ dFn b (cParam P N1) r / (1 + t) :=
    div_le_div_of_nonneg_left (dFn_pos (cParam_lt_one hP hN1) hr).le hDenT hDenLe
  have hSrc : dFn b (cParam P N1) r / (1 + u) ≤ m r := hCompare.trans hSource
  have hD₂₀ : 0 ≤ code.distortion 1 := code.distortion_nonneg 1
  have hWeak : m w ≤ D2 := (dualSnrSourceMmse_weak_le code hk hP hN1 hN12 ht.le).trans
    ((div_le_self hD₂₀ (le_add_of_nonneg_right (mul_nonneg ht.le hD₂₀))).trans hD₂)
  refine ⟨hAInt, covariance_path_bound (m := m) (A := A) (V := V) (K := K)
    (B := (1 + w) * (δ + t)) hr hrw hMAc hSrc hWeak hAInt hVInt hANN hVNN hVBound hDiff⟩

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
