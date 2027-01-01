import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.CompressionWiring
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCompressionDerivative
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCovarianceUniformBound
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianGronwallAbsoluteContinuity
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianSubsolutionMeasurability

/-! The finite-code Gronwall comparison at a fixed positive source SNR. -/

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped MeasureTheory Topology ContDiff

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- For the actual source MMSE, integrating both compression branches and
applying Cauchy–Schwarz gives the per-source-SNR comparison used in
Theorem 4(a). -/
theorem theorem4_part_a_gronwall_step_actual {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hn : 0 < n) (hnk : n < k)
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ)
    {D1 D2 : ℝ} (hD1 : code.distortion 0 ≤ D1) (hD1le : D1 ≤ 1)
    (hD2 : code.distortion 1 ≤ D2) (hD2p : 0 < D2)
    (sub : AdmissibleSubsolution ((n : ℝ) / (k : ℝ)) (cParam P N1)
      (p2pLimit P N1 ((n : ℝ) / (k : ℝ))) D1 (wParam P N1 N2))
    {t : ℝ} (ht : 0 < t) :
    let w := wParam P N1 N2
    let d₁ := p2pLimit P N1 ((n : ℝ) / (k : ℝ))
    let μ := dualSnrMeasure code
    let wgt (s : ℝ) := (sub.W s / sub.W w) ^ 2 * (1 / (1 + s))
    AEMeasurable wgt (volume.restrict (Ioc 0 w)) ∧
      IntegrableOn (fun s => wgt s * frobBracket μ k (dualSnrSourceCovariance code t s)) (Ioc 0 w) ∧
      sub.u w / (1 + t) - D2 / (1 + t * D2) ≤
        sqrt (∫ s in Ioc (0 : ℝ) w, wgt s * frobBracket μ k (dualSnrSourceCovariance code t s)) *
        sqrt (deltaExcess D1 d₁ + log ((1 + t) / (1 + t * d₁))) := by
  intro w d₁ μ wgt
  let b := (n : ℝ) / (k : ℝ)
  let c := cParam P N1
  let u := sub.u
  let m (s : ℝ) := (1 + t) * dualSnrSourceMmse code t s
  let φ (s : ℝ) := u s - m s
  let Q (s : ℝ) := frobBracket μ k (dualSnrSourceCovariance code t s)
  let V (s : ℝ) := frobBracket μ k (dualSnrChannelDeviation code t s)
  let I := Ioc (0 : ℝ) w
  have hk := hn.trans hnk
  have hb : 0 < b := div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hk)
  have hb₁ : b < 1 := (div_lt_one (Nat.cast_pos.mpr hk)).mpr (Nat.cast_lt.mpr hnk)
  have hc₀ := cParam_pos hP hN1
  have hc₁ := cParam_lt_one hP hN1
  have hw := wParam_pos hP hN1 hN12
  have hOne : 0 < 1 + t := by positivity
  have hLam := sub.lam_integrable_actual hb hb₁ hc₀ hc₁ hw
  have hUac : AbsolutelyContinuousOnInterval u 0 w :=
    absolutelyContinuousOnInterval_of_integral_representation hw.le sub.u_deriv_int
      (fun s (hs : s ∈ Icc (0 : ℝ) w) => sub.u_ftc 0 s le_rfl hs.1 hs.2)
  have hMCont : ContinuousOn m (Icc 0 w) := by
    let path (s : ℝ) := (t, s)
    have hPath : Continuous path := continuous_const.prodMk continuous_id
    have hMaps : MapsTo path (Icc 0 w) (Icc 0 (max t w) ×ˢ Icc 0 (max t w)) :=
      fun _ hs => ⟨⟨ht.le, le_max_left t w⟩, ⟨hs.1, hs.2.trans (le_max_right t w)⟩⟩
    have h := (dualSnrMmse_continuousOn code hP hN1 hρ
      (ht.le.trans (le_max_left t w))).1.comp hPath.continuousOn hMaps
    exact h.const_mul (1 + t)
  have hSmooth : ContDiffOn ℝ 1 m (Ioi 0) := by
    have h := ((dualSnrMmse_contDiffOn_one code hP hN1 hρ).1).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hs => ⟨ht, hs⟩)
    exact h.const_smul (1 + t)
  have hMder (s : ℝ) (hs : 0 < s) : HasDerivAt m
      ((1 + t) * (-frobBracket μ k (dualSnrCrossCovariance code t s))) s :=
    ((dualSnrMmse_derivative_identities code hP hN1 hρ ht hs).1).const_mul (1 + t)
  have hMac : AbsolutelyContinuousOnInterval m 0 w :=
    absolutelyContinuousOnInterval_of_nonpos_deriv hw hMCont
      (fun s hs => (hMder s hs.1).differentiableAt)
      ((hSmooth.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono Ioc_subset_Ioi_self)
      (by
        intro s hs
        rw [(hMder s hs.1).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos hOne.le
          (neg_nonpos.mpr (frobBracket_nonneg μ k _)))
  have hFTC := gronwall_weightedDifference_ftc hw.le (hUac.sub hMac) hLam
  have hFTCeq : (fun s => sub.W s * (deriv φ s + sub.lam s * φ s)) =ᵐ[volume.restrict I]
      (fun s => sub.W s * (deriv u s - deriv m s + sub.lam s * (u s - m s))) := by
    have hKnots : ∀ᵐ s ∂volume, s ∉ (sub.knots : Set ℝ) := by
      rw [ae_iff]
      simpa using sub.knots.finite_toSet.measure_zero volume
    have hEnd : ∀ᵐ s ∂volume, s ≠ w := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hKnots,
      ae_restrict_of_ae hEnd] with s hs hKnot hEnd
    have hU := sub.u_diff s ⟨hs.1, lt_of_le_of_ne hs.2 hEnd⟩ hKnot
    have hM := (hMder s hs.1).differentiableAt
    rw [show deriv φ s = deriv u s - deriv m s from (hU.hasDerivAt.sub hM.hasDerivAt).deriv]
  have hFTCInt := hFTC.1.congr hFTCeq
  have hFTCEnd := hFTC.2.trans (integral_congr_ae hFTCeq)
  have hM0 : m 0 = 1 := by
    have h := dualSnrSourceMmse_zero code hk ht.le
    change dualSnrSourceMmse code t 0 = (1 + t)⁻¹ at h
    change (1 + t) * dualSnrSourceMmse code t 0 = 1
    rw [h, mul_inv_cancel₀ hOne.ne']
  have hMf (s : ℝ) (hs : s ∈ I) : dFn b c s ≤ m s :=
    (div_le_iff₀' hOne).mp (dualSnrSourceMmse_ge_entropyFloor code hk hn hP hN1 hρ ht.le hs.1.le)
  have hMw : m w ≤ (1 + t) * (D2 / (1 + t * D2)) := by
    have hDist : 0 ≤ code.distortion 1 := code.distortion_nonneg 1
    have h := dualSnrSourceMmse_weak_le code hk hP hN1 hN12 ht.le
    have h2 : code.distortion 1 / (1 + t * code.distortion 1) ≤ D2 / (1 + t * D2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hD2]
    exact mul_le_mul_of_nonneg_left (h.trans h2) hOne.le
  have hQ (s : ℝ) : 0 ≤ Q s := frobBracket_nonneg μ k _
  have hV (s : ℝ) : 0 ≤ V s := frobBracket_nonneg μ k _
  have hDiff : ∀ᵐ s ∂(volume.restrict I), -deriv m s ≤
      Psi0 b c d₁ D1 s (m s) / (1 + s) + (1 + t) / (1 + s) * sqrt (Q s * V s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact dualSnrSourceMmse_scaled_derivative_le_compressionDrift code hn hnk hP hN1 hρ hD1 hD1le ht hs.1
  have hWCont : ContinuousOn sub.W (Icc 0 w) := by
    have h := (absolutelyContinuousOnInterval_exp_intervalIntegral hw.le hLam).continuousOn
    rw [uIcc_of_le hw.le] at h
    refine h.congr fun s hs => ?_
    exact congrArg Real.exp (intervalIntegral.integral_of_le hs.1).symm
  have hWContI := hWCont.mono (Ioc_subset_Icc_self (a := (0 : ℝ)) (b := w))
  obtain ⟨BW, hBW⟩ := isCompact_Icc.exists_bound_of_continuousOn hWCont
  obtain ⟨BQ, hBQ, hQU⟩ := dualSnrSourceCovariance_bracket_uniformly_bounded code
  have hQCont : ContinuousOn Q I := by
    apply (dualSnrSourceCovarianceBracket_continuousOn code hP hN1 hρ).comp
      (continuous_const.prodMk continuous_id).continuousOn
    exact fun s hs => ⟨ht, hs.1⟩
  have hQInt : IntegrableOn Q I :=
    (integrableOn_const (μ := volume) (s := I) (C := BQ) measure_Ioc_lt_top.ne).mono'
      (hQCont.aemeasurable measurableSet_Ioc).aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
        rw [Real.norm_of_nonneg (hQ s)]
        exact hQU t s)
  have hWwP : 0 < sub.W w := exp_pos _
  have hDenPos (s : ℝ) (hs : s ∈ I) : 0 < 1 + s := add_pos zero_lt_one hs.1
  have hWeight : ContinuousOn (fun s => (sub.W s / sub.W w) ^ 2 * (1 / (1 + s))) I :=
    ((hWContI.div_const _).pow 2).mul (continuousOn_const.div
      (continuous_const.add continuous_id).continuousOn (fun s hs => (hDenPos s hs).ne'))
  have hQWeightInt : IntegrableOn (fun s => (sub.W s / sub.W w) ^ 2 * (1 / (1 + s)) * Q s) I := by
    refine (hQInt.const_mul ((BW / sub.W w) ^ 2)).mono'
      ((hWeight.mul hQCont).aemeasurable measurableSet_Ioc).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hBW' := hBW s ⟨hs.1.le, hs.2⟩
    have hWs : 0 ≤ sub.W s := (exp_pos _).le
    rw [Real.norm_of_nonneg hWs] at hBW'
    have hInv : 1 / (1 + s) ≤ 1 := (div_le_one (by linarith [hs.1])).mpr (by linarith [hs.1])
    rw [Real.norm_of_nonneg
      (mul_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg zero_le_one (hDenPos s hs).le)) (hQ s))]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hInv (sq_nonneg _)).trans (by
        rw [mul_one]
        exact pow_le_pow_left₀ (div_nonneg hWs hWwP.le) (div_le_div_of_nonneg_right hBW' hWwP.le) 2)) (hQ s)
  have hWeighted := dualSnrWeightedCovariance_integral_eq_and_le code hk hn hP hN1 hρ ht
  have hVInt : IntegrableOn (fun s => V s / (1 + s)) I :=
    hWeighted.2.2.1.mono_set Ioc_subset_Ioi_self
  have hVI : (∫ s in Ioc (0 : ℝ) w, V s / (1 + s)) ≤
      deltaExcess D1 d₁ + log ((1 + t) / (1 + t * d₁)) := by
    have hSub := setIntegral_mono_set hWeighted.2.2.1
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => div_nonneg (hV s) (by linarith [mem_Ioi.mp hs]))
      (Eventually.of_forall fun s (hs : s ∈ I) => hs.1)
    have hDPos := code.distortion_pos hk (0 : Fin 2) (by simpa [noisePair] using hN1)
    have hd : 0 < d₁ := p2pLimit_pos hP hN1
    have hDelta : deltaExcess (code.distortion 0) d₁ ≤ deltaExcess D1 d₁ :=
      Real.log_le_log (div_pos hDPos hd) (div_le_div_of_nonneg_right hD1 hd.le)
    exact hSub.trans (hWeighted.2.2.2.2.trans (add_le_add_left hDelta _))
  let E (s : ℝ) := sub.W s * ((1 + t) * (sqrt (Q s / (1 + s)) * sqrt (V s / (1 + s))))
  have hE : IntegrableOn E I := by
    have hDen : ContinuousOn (fun s : ℝ => 1 + s) I := (continuous_const.add continuous_id).continuousOn
    have hQa : IntegrableOn (fun s => Q s / (1 + s)) I := by
      refine hQInt.mono' ((hQCont.div hDen (fun s hs => (hDenPos s hs).ne')).aemeasurable
        measurableSet_Ioc).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_of_nonneg (div_nonneg (hQ s) (hDenPos s hs).le)]
      exact (div_le_self (hQ s) (by linarith [hs.1]))
    have hM := (hWContI.aemeasurable measurableSet_Ioc).aestronglyMeasurable.mul
      (((Real.continuous_sqrt.comp_aestronglyMeasurable hQa.aestronglyMeasurable).mul
        (Real.continuous_sqrt.comp_aestronglyMeasurable hVInt.aestronglyMeasurable)).const_mul (1 + t))
    refine ((hQa.add hVInt).const_mul (BW * (1 + t))).mono' hM ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hQa₀ : 0 ≤ Q s / (1 + s) := div_nonneg (hQ s) (hDenPos s hs).le
    have hVa₀ : 0 ≤ V s / (1 + s) := div_nonneg (hV s) (hDenPos s hs).le
    have hF : sqrt (Q s / (1 + s)) * sqrt (V s / (1 + s)) ≤
        Q s / (1 + s) + V s / (1 + s) := by
      nlinarith only [sq_nonneg (sqrt (Q s / (1 + s)) - sqrt (V s / (1 + s))),
        sq_sqrt hQa₀, sq_sqrt hVa₀, mul_nonneg (sqrt_nonneg (Q s / (1 + s))) (sqrt_nonneg (V s / (1 + s)))]
    have hWB := hBW s ⟨hs.1.le, hs.2⟩
    have hWpos : 0 ≤ sub.W s := (exp_pos _).le
    rw [Real.norm_of_nonneg hWpos] at hWB
    rw [show ‖E s‖ = E s from Real.norm_of_nonneg (mul_nonneg hWpos (mul_nonneg hOne.le
      (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))))]
    change sub.W s * ((1 + t) * (sqrt (Q s / (1 + s)) * sqrt (V s / (1 + s)))) ≤ _
    calc
      _ = (sub.W s * (1 + t)) * (sqrt (Q s / (1 + s)) * sqrt (V s / (1 + s))) :=
        (mul_assoc _ _ _).symm
      _ ≤ (BW * (1 + t)) * (Q s / (1 + s) + V s / (1 + s)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hWB hOne.le) hF
          (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) (mul_nonneg (hWpos.trans hWB) hOne.le)
  have hEInt : IntegrableOn (fun s => sub.W s * ((1 + t) / (1 + s) * sqrt (Q s * V s))) I := by
    refine hE.congr_fun (fun s hs => ?_) measurableSet_Ioc
    have h : 0 < 1 + s := by linarith [hs.1]
    unfold E
    rw [← sqrt_mul (div_nonneg (hQ s) h.le), div_mul_div_comm,
      show (1 + s) * (1 + s) = (1 + s) ^ 2 by ring, sqrt_div (mul_nonneg (hQ s) (hV s)), sqrt_sq h.le]
    ring
  exact ⟨hWeight.aemeasurable measurableSet_Ioc, hQWeightInt,
    theorem4_part_a_gronwall_step hb hb₁ hc₀ hc₁ hw ht sub hM0 hMf hMw
      (fun s _ => hQ s) (fun s _ => hV s) hFTCEnd hDiff hFTCInt hEInt hQWeightInt hVInt hVI⟩

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
