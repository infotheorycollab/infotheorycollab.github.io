import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDualSnrInformationFTC
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDiagonalProductLaw
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianSideSourceInformation
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianActualPathDeficit
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianWeightedIntegralReduction

/-! The finite-SNR area bound and the weighted channel-covariance identity. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (sqn)

set_option maxHeartbeats 1200000 in
/-- The finite area under the actual channel MMSE deficit is bounded by the
strong user's excess distortion and the source-side information cost. -/
theorem dualSnrChannelMmseDeficit_finiteArea_le {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hk : 0 < k) (hn : 0 < n)
    (hP : 0 < P) (hN1 : 0 < N1) {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ)
    {t R : ℝ} (ht : 0 < t) (hR : 0 < R) :
    let d₁ := p2pLimit P N1 ((n : ℝ) / (k : ℝ))
    (∫ s in Ioc (0 : ℝ) R, dualSnrChannelMmseDeficit code t s) ≤
      deltaExcess (code.distortion 0) d₁ + log ((1 + t) / (1 + t * d₁)) := by
  intro d₁
  letI : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  let ν := code.prob.map (dualSnrDiagonalInput code)
  let A := gaussianObservationJoint ν (diagonalGaussianDrift (diagSnrVec k n t R)) 1
  let A₀ := gaussianObservationJoint ν (diagonalGaussianDrift (diagSnrVec k n t 0)) 1
  let U := (dualSnrMeasure code).map (dualSnrObservation (code := code) t R)
  let J := (dualSnrMeasure code).map (fun ω =>
    (dualSnrStrongOutput (code := code) ω, (dualSnrObservation (code := code) 0 R ω).2))
  let I₀ := klDiv A₀ (ν.prod A₀.snd)
  let I₁ := klDiv A (ν.prod A.snd)
  let I₂ := klDiv J (J.fst.prod J.snd)
  let I₃ := klDiv U (U.fst.prod U.snd)
  let b := (n : ℝ) / (k : ℝ)
  let g := dualSnrChannelMmse code t
  have hκ : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hInput := dualSnrDiagonalInput_measurable code
  haveI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hInput.aemeasurable).mpr inferInstance
  have hPrior (i : Fin (k + n)) : MemLp (fun u : Fin (k + n) → ℝ => u i) 2 ν :=
    (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable hInput.aemeasurable).2
      (dualSnrDiagonalInput_coord_memLp code i)
  have hPriorMoment : Integrable (fun u => sqn (diagonalGaussianDrift (diagSnrVec k n t 0) u)) ν := by
    unfold sqn
    exact integrable_finsetSum Finset.univ fun i _ =>
      ((hPrior i).const_smul (sqrt (diagSnrVec k n t 0 i))).integrable_sq
  have hFin₀ : I₀ ≠ ∞ := (gaussianObservation_jointInformation_eq_entropyDiff ν
    (diagonalGaussianDrift_measurable _) hPriorMoment zero_lt_one).1
  have hJointFirst : J.fst = (dualSnrMeasure code).map (dualSnrStrongOutput (code := code)) := by
    have hG : Measurable (dualSnrStrongOutput (code := code)) := measurable_pi_iff.mpr fun i =>
      ((((measurable_pi_apply i).comp code.X_meas).add ((measurable_pi_apply i).comp (code.Z_meas 0))).comp
        measurable_fst).div_const _
    exact Measure.fst_map_prodMk hG (measurable_snd.comp (dualSnrObservation_measurable code 0 R))
  have hDeficit := dualSnrStrongPath_informationDeficit_le code hk hn hP hN1 hρ hR.le
  dsimp only at hDeficit
  rw [← hJointFirst] at hDeficit
  have hFin₂ : I₂ ≠ ∞ := hDeficit.1
  have hSide := dualSnrObservation_information_le_sideCost code hk hn hP hN1 ht.le hR.le
  change I₃ ≤ ENNReal.ofReal ((k : ℝ) / 2 * log ((1 + t) / (1 + t * d₁))) at hSide
  have hFin₃ : I₃ ≠ ∞ := ne_of_lt (hSide.trans_lt ENNReal.ofReal_lt_top)
  have hSplit : I₁ + I₃ = I₀ + I₂ := dualSnrDiagonalInformation_add_observationInformation code t R
  have hFin₁ : I₁ ≠ ∞ := by
    intro hTop
    rw [hTop, top_add] at hSplit
    exact (ENNReal.add_ne_top.mpr ⟨hFin₀, hFin₂⟩) hSplit.symm
  have hSplitReal := congrArg ENNReal.toReal hSplit
  rw [ENNReal.toReal_add hFin₁ hFin₃, ENNReal.toReal_add hFin₀ hFin₂] at hSplitReal
  have hMMSE := dualSnrDiagonalJointInformation_difference_eq_integral code hk hP hN1 hρ ht hR.le
  change I₁.toReal - I₀.toReal = (k : ℝ) / 2 * ∫ s in Ioc (0 : ℝ) R, g s at hMMSE
  have hMMSEIntegral : (∫ s in Ioc (0 : ℝ) R, g s) = 2 * (I₂.toReal - I₃.toReal) / (k : ℝ) := by
    apply (eq_div_iff hκ.ne').mpr
    nlinarith only [hSplitReal, hMMSE]
  let L := max t R
  let path (s : ℝ) := (t, s)
  have hPath : ContinuousOn path (Icc 0 R) := (continuous_const.prodMk continuous_id).continuousOn
  have hMaps : MapsTo path (Icc 0 R) (Icc 0 L ×ˢ Icc 0 L) :=
    fun _ hs => ⟨⟨ht.le, le_max_left _ _⟩, ⟨hs.1, hs.2.trans (le_max_right _ _)⟩⟩
  have hg : ContinuousOn g (Icc 0 R) := by
    change ContinuousOn ((fun p : ℝ × ℝ => dualSnrChannelMmse code p.1 p.2) ∘ path) (Icc 0 R)
    exact (dualSnrMmse_continuousOn code hP hN1 hρ (show 0 ≤ L from ht.le.trans (le_max_left _ _))).2.comp
      hPath hMaps
  have hRational : ContinuousOn (fun s : ℝ => b / (1 + s)) (Icc 0 R) :=
    continuousOn_const.div (continuous_const.add continuous_id).continuousOn fun s hs =>
      (add_pos_of_pos_of_nonneg zero_lt_one hs.1).ne'
  have hIntRational : IntervalIntegrable (fun s : ℝ => b / (1 + s)) volume 0 R :=
    hRational.intervalIntegrable_of_Icc hR.le
  have hIntG : IntervalIntegrable g volume 0 R := hg.intervalIntegrable_of_Icc hR.le
  have hLog : (∫ s in Ioc (0 : ℝ) R, b / (1 + s)) = b * log (1 + R) := by
    have hF (s : ℝ) (hs : s ∈ Ioo 0 R) :
        HasDerivAt (fun x : ℝ => b * log (1 + x)) (b / (1 + s)) s := by
      have hPos : 0 < 1 + s := by linarith [hs.1]
      have h := (Real.hasDerivAt_log hPos.ne').comp s ((hasDerivAt_id s).const_add 1)
      have hScale : HasDerivAt (fun x : ℝ => b * log (1 + x)) (b * ((1 + s)⁻¹ * 1)) s := h.const_mul b
      simpa only [mul_one, ← div_eq_mul_inv] using hScale
    have hCont : ContinuousOn (fun x : ℝ => b * log (1 + x)) (Icc 0 R) :=
      (Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn
        (fun s hs => by change 1 + s ≠ 0; linarith [hs.1])).const_mul b
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hCont hF
      hIntRational
    rw [intervalIntegral.integral_of_le hR.le] at h
    simpa only [add_zero, log_one, mul_zero, sub_zero] using h
  have hEq : (∫ s in Ioc (0 : ℝ) R, dualSnrChannelMmseDeficit code t s) =
      b * log (1 + R) - 2 * I₂.toReal / (k : ℝ) + 2 * I₃.toReal / (k : ℝ) := by
    change (∫ s in Ioc (0 : ℝ) R, b / (1 + s) - g s) = _
    rw [integral_sub ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp hIntRational)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp hIntG),
      hLog, hMMSEIntegral]
    ring
  have hDen : 0 < 1 + t * d₁ := by
    have hd₁ : 0 < d₁ := p2pLimit_pos hP hN1
    positivity
  have hd₁le : d₁ ≤ 1 := by
    have h := dFn_gt_d1 hP hN1 (b := b) (div_pos (Nat.cast_pos.mpr hn) hκ) (s := 0) le_rfl
    rw [dFn_zero] at h
    exact h.le
  have hSideRate : 0 ≤ log ((1 + t) / (1 + t * d₁)) :=
    log_nonneg ((one_le_div hDen).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hd₁le ht.le]))
  have hSideReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hSide
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity : 0 ≤ (k : ℝ) / 2) hSideRate)] at hSideReal
  have hSideScaled : 2 * I₃.toReal / (k : ℝ) ≤ log ((1 + t) / (1 + t * d₁)) := by
    apply (div_le_iff₀ hκ).mpr
    nlinarith only [hSideReal]
  rw [hEq]
  exact add_le_add hDeficit.2 hSideScaled

/-- The actual Gaussian posterior satisfies the exact weighted covariance
identity and the printed bound, using the actual strong decoder distortion. -/
theorem dualSnrWeightedCovariance_integral_eq_and_le {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hk : 0 < k) (hn : 0 < n)
    (hP : 0 < P) (hN1 : 0 < N1) {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ) {t : ℝ} (ht : 0 < t) :
    let L := dualSnrChannelMmseDeficit code t
    let V (s : ℝ) := frobBracket (dualSnrMeasure code) k (dualSnrChannelDeviation code t s)
    let d₁ := p2pLimit P N1 ((n : ℝ) / (k : ℝ))
    (∀ s ≥ 0, 0 ≤ L s) ∧ IntegrableOn L (Ioi 0) ∧
      IntegrableOn (fun s => V s / (1 + s)) (Ioi 0) ∧
      (∫ s in Ioi (0 : ℝ), V s / (1 + s)) = (∫ s in Ioi (0 : ℝ), L s) - L 0 ∧
      (∫ s in Ioi (0 : ℝ), V s / (1 + s)) ≤
        deltaExcess (code.distortion 0) d₁ + log ((1 + t) / (1 + t * d₁)) := by
  intro L V d₁
  obtain ⟨hL, hInt, hV, hEq, hUpper⟩ := dualSnrWeightedCovariance_integral_of_finiteArea
    code hk hn hP hN1 hρ ht (fun _ hR => dualSnrChannelMmseDeficit_finiteArea_le code hk hn hP hN1 hρ ht hR)
  exact ⟨hL, hInt, hV, hEq, hUpper.trans (sub_le_self _ (hL 0 le_rfl))⟩

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
