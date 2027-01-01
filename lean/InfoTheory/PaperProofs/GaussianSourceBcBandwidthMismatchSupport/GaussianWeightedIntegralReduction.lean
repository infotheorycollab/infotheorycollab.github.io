import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianWeightedDeficitDerivative
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianWeightedIntegralCalculus

/-! The weighted covariance identity from finite-SNR MMSE area bounds. -/

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- For the actual Gaussian posterior, a uniform upper bound on the
finite-SNR deficit area gives the exact weighted improper integral and
the same upper bound after deducting the endpoint deficit. -/
theorem dualSnrWeightedCovariance_integral_of_finiteArea {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hk : 0 < k) (hn : 0 < n)
    (hP : 0 < P) (hN : 0 < N1) {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ) {t : ℝ} (ht : 0 < t)
    {C : ℝ} (hArea : ∀ R > (0 : ℝ),
      (∫ s in Ioc (0 : ℝ) R, dualSnrChannelMmseDeficit code t s) ≤ C) :
    let L := dualSnrChannelMmseDeficit code t
    let V (s : ℝ) := frobBracket (dualSnrMeasure code) k (dualSnrChannelDeviation code t s)
    (∀ s ≥ 0, 0 ≤ L s) ∧
      IntegrableOn L (Ioi 0) ∧
      IntegrableOn (fun s => V s / (1 + s)) (Ioi 0) ∧
      (∫ s in Ioi (0 : ℝ), V s / (1 + s)) = (∫ s in Ioi (0 : ℝ), L s) - L 0 ∧
      (∫ s in Ioi (0 : ℝ), V s / (1 + s)) ≤ C - L 0 := by
  intro L V
  have hL (s : ℝ) (hs : 0 ≤ s) : 0 ≤ L s :=
    sub_nonneg.mpr (dualSnrChannelMmse_le_linear code hk hn hP hN t hs)
  have hG (R : ℝ) (hR : 0 ≤ R) : ContinuousOn (dualSnrChannelMmse code t) (Icc 0 R) := by
    let U := max t R
    have hU : 0 ≤ U := ht.le.trans (le_max_left _ _)
    let path (s : ℝ) := (t, s)
    let mmse (p : ℝ × ℝ) := dualSnrChannelMmse code p.1 p.2
    have hMap : MapsTo path (Icc 0 R) (Icc 0 U ×ˢ Icc 0 U) :=
      fun _ hs => ⟨⟨ht.le, le_max_left _ _⟩, ⟨hs.1, hs.2.trans (le_max_right _ _)⟩⟩
    have hPath : ContinuousOn path (Icc 0 R) :=
      (continuous_const.prodMk continuous_id).continuousOn
    have hMmse : ContinuousOn mmse (Icc 0 U ×ˢ Icc 0 U) :=
      (dualSnrMmse_continuousOn code hP hN hρ hU).2
    change ContinuousOn (mmse ∘ path) (Icc 0 R)
    exact ContinuousOn.comp (g := mmse) (f := path) hMmse hPath hMap
  have hCont (R : ℝ) (hR : 0 ≤ R) : ContinuousOn L (Icc 0 R) := by
    have hDen : ContinuousOn (fun s : ℝ => 1 + s) (Icc 0 R) :=
      (continuous_const.add continuous_id).continuousOn
    have hNum : ContinuousOn (fun _ : ℝ => (n : ℝ) / (k : ℝ)) (Icc 0 R) :=
      continuousOn_const
    have hFrac : ContinuousOn (fun s : ℝ => ((n : ℝ) / (k : ℝ)) / (1 + s)) (Icc 0 R) :=
      hNum.div hDen (fun s hs => by linarith [hs.1])
    exact hFrac.sub (hG R hR)
  have hL₀ : ContinuousWithinAt L (Ici 0) 0 := by
    refine ((hCont 1 zero_le_one) 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)]
      with s hs h₁
    exact ⟨hs, h₁.le⟩
  have hPosCont (s : ℝ) (hs : 0 < s) : ContinuousAt L s := by
    have hD := hasDerivAt_dualSnrWeightedChannelMmseDeficit code hk hP hN hρ ht hs
    have hQ := hD.continuousAt.div
      (((continuous_const.add continuous_id).pow 2).continuousAt)
      (pow_ne_zero 2 (by linarith : 1 + s ≠ 0))
    refine hQ.congr ?_
    filter_upwards [eventually_gt_nhds hs] with r hr
    exact mul_div_cancel_left₀ _ (pow_ne_zero 2 (by linarith : 1 + r ≠ 0))
  have hInt : IntegrableOn L (Ioi 0) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (l := (atTop : Filter ℝ)) C 0
      (fun R => ?_) tendsto_id ?_
    · by_cases hR : 0 < R
      · have h : IntervalIntegrable L volume 0 R :=
          (hCont R hR.le).intervalIntegrable_of_Icc hR.le
        simpa only [id_eq] using (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp h
      · simp only [id_eq, Ioc_eq_empty hR, integrableOn_empty]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      simp only [id_eq]
      rw [intervalIntegral.integral_of_le hR.le]
      have hEq : (∫ s in Ioc (0 : ℝ) R, ‖L s‖) = ∫ s in Ioc (0 : ℝ) R, L s :=
        setIntegral_congr_fun measurableSet_Ioc fun s hs => Real.norm_of_nonneg (hL s hs.1.le)
      rw [hEq]
      exact hArea R hR
  have hLim := intervalIntegral_tendsto_integral_Ioi 0 hInt tendsto_id
  have hUpper : (∫ s in Ioi (0 : ℝ), L s) ≤ C := by
    refine le_of_tendsto hLim ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    simpa only [id_eq, intervalIntegral.integral_of_le hR.le] using hArea R hR
  obtain ⟨hWeighted, hEq⟩ := weightedMmseDeficit_integral_eq hL₀ (fun s hs => hL s hs.le) hInt hPosCont
    (fun s _ => frobBracket_nonneg _ _ _)
    (fun s hs => hasDerivAt_dualSnrWeightedChannelMmseDeficit code hk hP hN hρ ht hs)
    (fun s hs => hasDerivAt_dualSnrFirstWeightedChannelMmseDeficit code hk hP hN hρ ht hs)
  exact ⟨hL, hInt, hWeighted, hEq, hEq.le.trans (sub_le_sub_right hUpper _)⟩

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
