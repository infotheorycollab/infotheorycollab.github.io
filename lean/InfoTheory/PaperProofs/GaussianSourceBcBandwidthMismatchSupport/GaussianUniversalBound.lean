import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianFiniteUniversalBound

/-! The universal bound at the actual operational distortion region. -/

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- The extended integral version holds at arbitrary operational bandwidth
ratios by clipping, approximation, and the actual finite-code bound. -/
theorem theorem2_universal_outer_bound_actual_cutoff_ennreal {P N1 N2 b D1 D2 : ℝ}
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hb : 0 < b)
    (hach : (D1, D2) ∈ AchievableRegion2 P N1 N2 b)
    (hD1_ge : p2pLimit P N1 b ≤ D1) (hD2_lt : D2 < N2 / (P + N2))
    (T : ℝ) (hT : 0 < T)
    (hT_le : T ≤ Tmax (muFn (cParam P N1) (wParam P N1 N2)) D2) :
    let c := cParam P N1
    let w := wParam P N1 N2
    let μw := muFn c w
    let d₁ := p2pLimit P N1 b
    let δ := deltaExcess D1 d₁
    (∫⁻ t in Ioo (0 : ℝ) T,
      ENNReal.ofReal (((1 / (1 + t) - μw * D2 / (1 + t * D2)) ^ 2) /
        (δ + log ((1 + t) / (1 + t * d₁))))) ≤
      ENNReal.ofReal (∫ s in Ioc (0 : ℝ) w, univRhsIntegrand b c T s) := by
  refine theorem2_universal_outer_bound_cutoff hP hN1 hN12 hb hach hD1_ge hD2_lt T hT hT_le ?_
  intro k n hk hn code ρ hρ D1' D2' hD1' hD2' hFloor hPos hLt T' hT' hT'_le
  exact theorem2_finite_code_actual_cutoff code hk hn hP hN1 hN12 hρ hD1' hD2' hFloor hPos hLt T' hT' hT'_le

/-- The extended integral version holds at arbitrary operational bandwidth
ratios by clipping, approximation, and the actual finite-code bound. -/
theorem theorem2_universal_outer_bound_actual_ennreal {P N1 N2 b D1 D2 : ℝ}
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hb : 0 < b)
    (hach : (D1, D2) ∈ AchievableRegion2 P N1 N2 b)
    (hD1_ge : p2pLimit P N1 b ≤ D1) (hD2_lt : D2 < N2 / (P + N2)) :
    let c := cParam P N1
    let w := wParam P N1 N2
    let μw := muFn c w
    let d₁ := p2pLimit P N1 b
    let δ := deltaExcess D1 d₁
    (∫⁻ t in Ioo (0 : ℝ) (Tmax μw D2),
      ENNReal.ofReal (((1 / (1 + t) - μw * D2 / (1 + t * D2)) ^ 2) /
        (δ + log ((1 + t) / (1 + t * d₁))))) ≤
      ENNReal.ofReal (∫ s in Ioc (0 : ℝ) w, univRhsIntegrand b c (Tmax μw D2) s) := by
  have hμ : 1 < muFn (cParam P N1) (wParam P N1 N2) := by
    rw [muFn_wParam hP hN1 hN12]
    linarith [div_pos hP (hN1.trans hN12)]
  have hμpos := zero_lt_one.trans hμ
  have hD : muFn (cParam P N1) (wParam P N1 N2) * D2 < 1 := by
    calc
      _ < muFn (cParam P N1) (wParam P N1 N2) * (N2 / (P + N2)) :=
        mul_lt_mul_of_pos_left hD2_lt hμpos
      _ = 1 := by rw [← muFn_wParam_inv hP hN1 hN12, mul_inv_cancel₀ hμpos.ne']
  exact theorem2_universal_outer_bound_actual_cutoff_ennreal hP hN1 hN12 hb hach hD1_ge hD2_lt
    _ (Tmax_pos hμ (hach.1 1) hD) le_rfl

/-- Theorem 2 as a real-valued integral inequality on the achievable
Gaussian distortion region, including the threshold and integrability. -/
theorem theorem2_universal_outer_bound_actual {P N1 N2 b D1 D2 : ℝ}
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hb : 0 < b)
    (hach : (D1, D2) ∈ AchievableRegion2 P N1 N2 b)
    (hδ : 0 ≤ deltaExcess D1 (p2pLimit P N1 b)) (hD2_lt : D2 < N2 / (P + N2))
    (T : ℝ) (hT : 0 < T)
    (hT_le : T ≤ Tmax (muFn (cParam P N1) (wParam P N1 N2)) D2) :
    let c := cParam P N1
    let w := wParam P N1 N2
    let μw := muFn c w
    let d₁ := p2pLimit P N1 b
    let δ := deltaExcess D1 d₁
    let lhs (t : ℝ) := ((1 / (1 + t) - μw * D2 / (1 + t * D2)) ^ 2) /
      (δ + log ((1 + t) / (1 + t * d₁)))
    0 < Tmax μw D2 ∧ IntegrableOn lhs (Ioc 0 T) ∧
      (∫ t in Ioc (0 : ℝ) T, lhs t) ≤ ∫ s in Ioc (0 : ℝ) w, univRhsIntegrand b c T s := by
  intro c w μw d₁ δ lhs
  have hd₁ : 0 < d₁ := p2pLimit_pos hP hN1
  have hd₁lt : d₁ < 1 := p2pLimit_lt_one hP hN1 hb
  have hD1 : 0 < D1 := hach.1 0
  have hD2 : 0 < D2 := hach.1 1
  have hD1_ge : d₁ ≤ D1 := by
    have h := (Real.log_nonneg_iff (div_pos hD1 hd₁)).mp hδ
    exact (one_le_div hd₁).mp h
  have hMu : 1 < μw := by
    rw [show μw = 1 + P / N2 from muFn_wParam hP hN1 hN12]
    linarith [div_pos hP (hN1.trans hN12)]
  have hMuP : 0 < μw := zero_lt_one.trans hMu
  have hMuD : μw * D2 < 1 := calc
    _ < μw * (N2 / (P + N2)) := mul_lt_mul_of_pos_left hD2_lt hMuP
    _ = μw * μw⁻¹ := by rw [muFn_wParam_inv hP hN1 hN12]
    _ = 1 := mul_inv_cancel₀ hMuP.ne'
  have hTmax : 0 < Tmax μw D2 := Tmax_pos hMu hD2 hMuD
  have hBound : (∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (lhs t)) ≤
      ENNReal.ofReal (∫ s in Ioc (0 : ℝ) w, univRhsIntegrand b c T s) := by
    have h := theorem2_universal_outer_bound_actual_cutoff_ennreal hP hN1 hN12 hb hach hD1_ge hD2_lt T hT hT_le
    change (∫⁻ t in Ioo (0 : ℝ) T, ENNReal.ofReal (lhs t)) ≤ _ at h
    rwa [setLIntegral_congr Ioo_ae_eq_Ioc] at h
  have hL : Measurable lhs := by
    unfold lhs
    exact (((measurable_const.div (measurable_const.add measurable_id)).sub
      (measurable_const.div (measurable_const.add (measurable_id.mul_const D2)))).pow_const 2).div
      (measurable_const.add (Real.measurable_log.comp
        ((measurable_const.add measurable_id).div (measurable_const.add (measurable_id.mul_const d₁)))))
  have hLNonneg (t : ℝ) (ht : t ∈ Ioc 0 T) : 0 ≤ lhs t :=
    div_nonneg (sq_nonneg _) (add_nonneg hδ (log_ratio_pos hd₁ hd₁lt ht.1).le)
  have hLFinite : (∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (lhs t)) ≠ ∞ :=
    ne_of_lt (hBound.trans_lt ENNReal.ofReal_lt_top)
  have hInt : IntegrableOn lhs (Ioc 0 T) := by
    have h := integrable_toReal_of_lintegral_ne_top (ENNReal.measurable_ofReal.comp hL).aemeasurable hLFinite
    refine h.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact ENNReal.toReal_ofReal (hLNonneg t ht)
  have hRight : 0 ≤ ∫ s in Ioc (0 : ℝ) w, univRhsIntegrand b c T s := by
    apply setIntegral_nonneg measurableSet_Ioc
    intro s hs
    unfold univRhsIntegrand
    have hD := dFn_le_one hb (cParam_pos hP hN1) (cParam_lt_one hP hN1) hs.1.le
    exact mul_nonneg (div_nonneg (by linarith [hs.1]) (sq_nonneg _))
      (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (hD.trans (by linarith))))
  have hToReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound
  rw [← ofReal_integral_eq_lintegral_ofReal hInt
    (ae_restrict_of_forall_mem measurableSet_Ioc hLNonneg),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc hLNonneg),
    ENNReal.toReal_ofReal hRight] at hToReal
  exact ⟨hTmax, hInt, hToReal⟩

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
