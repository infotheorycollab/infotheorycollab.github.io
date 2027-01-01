import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCompressionOperational
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.SliceOde

/-! Operational slice and open-neighborhood exclusions for the compressed case. -/

noncomputable section

open Filter MeasureTheory Set Real
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- The exact optimal-slice subsolution bounds every achievable second
distortion on the strong-receiver-optimal slice. -/
theorem theorem4_part_b_slice_actual {P N1 N2 b : ℝ}
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hb : 0 < b) (hb₁ : b < 1) :
    let w := wParam P N1 N2
    let d1 := p2pLimit P N1 b
    let d2 := p2pLimit P N2 b
    ∃ sub : AdmissibleSubsolution b (cParam P N1) d1 d1 w,
      ContDiff ℝ 1 sub.u ∧
      (∀ s ∈ Icc (0 : ℝ) w, HasDerivAt sub.u (-(Psi0 b (cParam P N1) d1 d1 s (sub.u s) / (1 + s))) s) ∧
      d2 < sub.u w ∧ ∀ D2, (d1, D2) ∈ AchievableRegion2 P N1 N2 b → sub.u w ≤ D2 := by
  intro w d1 d2
  obtain ⟨sub, hC1, hODE⟩ := exists_exact_slice_subsolution hP hN1 hN12 hb hb₁
    (le_refl d1) (barrier_holds_at_d1 hP hN1 hN12 hb hb₁)
  have hw := wParam_pos hP hN1 hN12
  have hWeak : d2 < sub.u w := by
    change p2pLimit P N2 b < sub.u w
    rw [← dFn_wParam hP hN1 hN12]
    exact sub.u_gt_d w ⟨hw, le_rfl⟩
  refine ⟨sub, hC1, hODE, hWeak, fun D2 hAch => ?_⟩
  have hd₀ : 0 < d1 := p2pLimit_pos hP hN1
  have hd₁ : d1 < 1 := p2pLimit_lt_one hP hN1 hb
  refine (theorem4_part_b_slice_exclusion hP hN1 hN12 hb hb₁ sub (hAch.1 1) fun hGap => ?_).2
  have h := theorem4_part_a_operational_ennreal hP hN1 hN12 hb hb₁ le_rfl hd₁.le hAch sub hGap
  have hZero : deltaExcess (p2pLimit P N1 b) (p2pLimit P N1 b) = 0 := by
    unfold deltaExcess
    rw [div_self hd₀.ne', Real.log_one]
  have hPair : distPair d1 D2 1 = D2 := by simp [distPair]
  simpa only [compressionLhsIntegrand, compressionRhsIntegrand, hZero, hPair] using h

/-- Lowering the weak distortion and raising the subsolution endpoint enlarge
the nonnegative compression integral. -/
theorem compressionLhsIntegral_mono {u v D E δ d1 : ℝ}
    (hD : 0 < D) (hDE : D ≤ E) (hEu : E < u) (huv : u ≤ v) (hv : v < 1)
    (hδ : 0 ≤ δ) (hd₀ : 0 < d1) (hd₁ : d1 < 1) :
    (∫⁻ t in Ioo 0 (Tstar u E), compressionLhsIntegrand u E δ d1 t) ≤
      ∫⁻ t in Ioo 0 (Tstar v D), compressionLhsIntegrand v D δ d1 t := by
  have hE : 0 < E := hD.trans_le hDE
  have hu : u < 1 := huv.trans_lt hv
  have hu₀ : 0 < u := hE.trans hEu
  have hEDen : 0 < E * (1 - u) := mul_pos hE (sub_pos.mpr hu)
  have hDDen : 0 < D * (1 - u) := mul_pos hD (sub_pos.mpr hu)
  have hT : Tstar u E ≤ Tstar v D := by
    calc
      _ ≤ Tstar u D := by
        unfold Tstar
        rw [div_le_div_iff₀ hEDen hDDen]
        have h := mul_nonneg (sub_nonneg.mpr hDE) (mul_nonneg hu₀.le (sub_nonneg.mpr hu.le))
        nlinarith only [h]
      _ ≤ _ := compressionCutoff_mono hD (hDE.trans_lt hEu) huv hv
  refine (setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun t ht => ?_)).trans
    (lintegral_mono_set (Ioo_subset_Ioo le_rfl hT))
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_
    (add_nonneg hδ (log_ratio_pos hd₀ hd₁ ht.1).le))
  have hGap := comp_g_pos hE hEu hu ht.1.le ht.2
  have ht₀ : 0 ≤ t := ht.1.le
  have hDenD : 0 < 1 + t * D := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht₀ hD.le)
  have hDenE : 0 < 1 + t * E := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht₀ hE.le)
  have hWeak : D / (1 + t * D) ≤ E / (1 + t * E) := by
    rw [div_le_div_iff₀ hDenD hDenE]
    nlinarith only [hDE]
  exact pow_le_pow_left₀ hGap.le
    (sub_le_sub (div_le_div_of_nonneg_right huv (add_nonneg zero_le_one ht₀)) hWeak) 2

/-- An open rectangle containing the two point-to-point distortions
is excluded from the actual two-receiver achievable region. -/
theorem theorem4_part_b_open_neighborhood_actual {P N1 N2 b : ℝ}
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hb : 0 < b) (hb₁ : b < 1) :
    ∃ O : Set (ℝ × ℝ), IsOpen O ∧ (p2pLimit P N1 b, p2pLimit P N2 b) ∈ O ∧
      Disjoint O (AchievableRegion2 P N1 N2 b) := by
  let c := cParam P N1
  let w := wParam P N1 N2
  let d1 := p2pLimit P N1 b
  let d2 := p2pLimit P N2 b
  have hc₀ := cParam_pos hP hN1
  have hc₁ := cParam_lt_one hP hN1
  have hw := wParam_pos hP hN1 hN12
  have hd₀ : 0 < d1 := p2pLimit_pos hP hN1
  have hd₁ : d1 < 1 := p2pLimit_lt_one hP hN1 hb
  have hd₂ : 0 < d2 := p2pLimit_pos hP (hN1.trans hN12)
  obtain ⟨γ, hγ, Dmax, hDmax, hNear⟩ := exists_subsolutions_near_optimal_first_distortion
    hP hN1 hN12 hb hb₁
  let u := d2 + γ
  let E := d2 + γ / 2
  have hE : 0 < E := by dsimp [E]; positivity
  have hEu : E < u := by dsimp [E, u]; linarith
  obtain ⟨sub0, hSub0⟩ := hNear d1 ⟨le_rfl, hDmax⟩
  have hu : u < 1 := hSub0.trans_le (sub0.u_le_one w ⟨hw.le, le_rfl⟩)
  obtain ⟨δ₀, hδ₀, hDivergence⟩ :=
    compression_lintegral_gt_of_small_excess hE hEu hu hd₀ hd₁ (R := w)
  let B := min Dmax (min 1 (d1 * exp δ₀))
  have hB : d1 < B := lt_min hDmax (lt_min hd₁ (by
    simpa only [mul_one] using mul_lt_mul_of_pos_left (one_lt_exp_iff.mpr hδ₀) hd₀))
  have hdE : d2 < E := lt_add_of_pos_right d2 (half_pos hγ)
  refine ⟨Iio B ×ˢ Iio E, isOpen_Iio.prod isOpen_Iio, ⟨hB, hdE⟩, ?_⟩
  refine disjoint_left.mpr fun x hx hAch => ?_
  rcases x with ⟨D1, D2⟩
  have hD1 : d1 ≤ D1 := by
    simpa [d1, noisePair, distPair] using
      achievableRegionK_distortion_ge_p2pLimit hP hAch 0 (by simpa [noisePair] using hN1)
  have hD2 : 0 < D2 := hAch.1 1
  have hD1₁ : D1 ≤ 1 := hx.1.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hD1exp : D1 < d1 * exp δ₀ := hx.1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hδ : deltaExcess D1 d1 ∈ Ico 0 δ₀ := by
    refine ⟨log_nonneg ((one_le_div hd₀).mpr hD1), ?_⟩
    unfold deltaExcess
    rw [← log_exp δ₀]
    exact log_lt_log (div_pos (hd₀.trans_le hD1) hd₀) ((div_lt_iff₀ hd₀).mpr (by simpa [mul_comm] using hD1exp))
  obtain ⟨sub, hSub⟩ := hNear D1 ⟨hD1, hx.1.trans_le (min_le_left _ _)⟩
  have hEnd := sub.u_w_lt_one hP hN1 hN12 hb hb₁ hD1
  have hGap : D2 < sub.u w := hx.2.trans (hEu.trans hSub)
  let T := Tstar (sub.u w) D2
  have hT : 0 ≤ T := (Tstar_pos hD2 hGap hEnd).le
  have hLam := sub.lam_integrable_actual hb hb₁ hc₀ hc₁ hw
  have hRight : (∫ s in Ioc (0 : ℝ) w, compressionRhsIntegrand sub T s) ≤ w := by
    calc
      _ ≤ ∫ _ in Ioc (0 : ℝ) w, (1 : ℝ) := setIntegral_mono_on
        (compressionRhsIntegrand_integrable hb hb₁ hc₀ hc₁ hw hT sub)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
        (fun _ hs => (compressionRhsIntegrand_bounds hb hb₁ hc₀ hc₁ sub hLam hT hs).2)
      _ = w := by rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc,
        sub_zero, ENNReal.toReal_ofReal hw.le]
  have hLeft := compressionLhsIntegral_mono hD2 hx.2.le hEu hSub.le hEnd hδ.1 hd₀ hd₁
  have hBound := theorem4_part_a_operational_ennreal hP hN1 hN12 hb hb₁ hD1 hD1₁ hAch sub hGap
  have hBelow := hLeft.trans (hBound.trans (ENNReal.ofReal_le_ofReal hRight))
  exact (not_lt_of_ge hBelow) (hDivergence _ hδ)

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
