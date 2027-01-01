import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianClosedFormPath

/-! The exact closed-form inequality for each actual radially bounded code. -/

noncomputable section

open Filter MeasureTheory Set Real
open scoped ContDiff ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

set_option maxHeartbeats 1500000 in
private theorem sourceMmse_source_absolutelyContinuous {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hP : 0 < P) (hN1 : 0 < N1)
    {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ) {u s : ℝ} (hu : 0 < u) (hs : 0 < s) :
    AbsolutelyContinuousOnInterval (fun t => dualSnrSourceMmse code t s) 0 u := by
  let m (t : ℝ) := dualSnrSourceMmse code t s
  let path (t : ℝ) := (t, s)
  have hPath : Continuous path := continuous_id.prodMk continuous_const
  have hMaps : MapsTo path (Icc 0 u) (Icc 0 (max u s) ×ˢ Icc 0 (max u s)) :=
    fun _ ht => ⟨⟨ht.1, ht.2.trans (le_max_left u s)⟩, ⟨hs.le, le_max_right u s⟩⟩
  have hCont : ContinuousOn m (Icc 0 u) := by
    have h := (dualSnrMmse_continuousOn code hP hN1 hρ (hu.le.trans (le_max_left u s))).1.comp
      hPath.continuousOn hMaps
    exact h
  have hSmooth : ContDiffOn ℝ 1 m (Ioi 0) := by
    have h := (dualSnrMmse_contDiffOn_one code hP hN1 hρ).1.comp
      (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ ht => ⟨ht, hs⟩)
    exact h
  have hD (t : ℝ) (ht : 0 < t) : HasDerivAt m
      (-frobBracket (dualSnrMeasure code) k (dualSnrSourceCovariance code t s)) t :=
    (dualSnrMmse_derivative_identities code hP hN1 hρ ht hs).2.1
  have hNonpos (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) u) : deriv m t ≤ 0 := by
    rw [(hD t ht.1).deriv]
    exact neg_nonpos.mpr (frobBracket_nonneg (dualSnrMeasure code) k _)
  exact absolutelyContinuousOnInterval_of_nonpos_deriv hu hCont
    (fun t ht => (hD t ht.1).differentiableAt)
    ((hSmooth.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono Ioc_subset_Ioi_self) hNonpos

private theorem integral_of_nonpositive_derivative {m A : ℝ → ℝ} {u : ℝ}
    (hu : 0 ≤ u) (hAC : AbsolutelyContinuousOnInterval m 0 u)
    (hD : ∀ t ∈ Ioc (0 : ℝ) u, HasDerivAt m (-A t) t) :
    (∫ t in Ioc 0 u, A t) = m 0 - m u := by
  have hFTC := hAC.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hu] at hFTC
  have hEq : (∫ t in Ioc (0 : ℝ) u, deriv m t) = ∫ t in Ioc (0 : ℝ) u, -A t :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht => (hD t ht).deriv
  rw [hEq, integral_neg] at hFTC
  calc
    (∫ t in Ioc (0 : ℝ) u, A t) = -(-(∫ t in Ioc (0 : ℝ) u, A t)) := (neg_neg _).symm
    _ = -(m u - m 0) := congrArg Neg.neg hFTC
    _ = m 0 - m u := neg_sub _ _

/-- The MMSE derivative in source SNR integrates to the drop from its
zero-source-SNR boundary, on any positive fixed channel SNR. -/
theorem dualSnrSourceCovariance_integral_sourceSNR {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hP : 0 < P) (hN1 : 0 < N1)
    {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ) {u s : ℝ} (hu : 0 < u) (hs : 0 < s) :
    (∫ t in Ioc 0 u, frobBracket (dualSnrMeasure code) k (dualSnrSourceCovariance code t s)) =
      dualSnrSourceMmse code 0 s - dualSnrSourceMmse code u s := by
  exact integral_of_nonpositive_derivative (m := fun t => dualSnrSourceMmse code t s)
    (A := fun t => frobBracket (dualSnrMeasure code) k (dualSnrSourceCovariance code t s))
    hu.le (sourceMmse_source_absolutelyContinuous code hP hN1 hρ hu hs)
    (fun t ht => (dualSnrMmse_derivative_identities code hP hN1 hρ ht.1 hs).2.1)

/-- Corollary 1(a) at finite blocklength for a clipped Gaussian code.
A capped strong decoder supplies the comparison even when the external
distortion ceilings are above one. -/
theorem corollary1_finite_code_actual {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hn : 0 < n) (hnk : n < k)
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2)
    {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ) {D1 D2 r u : ℝ}
    (hCap : code.distortion 0 ≤ 1) (hD₁ : code.distortion 0 ≤ D1) (hD₂ : code.distortion 1 ≤ D2)
    (hr : 0 ≤ r) (hrw : r < wParam P N1 N2) (hu : 0 < u) :
    let w := wParam P N1 N2
    let b := (n : ℝ) / (k : ℝ)
    let c := cParam P N1
    let d1 := p2pLimit P N1 b
    let d2 := p2pLimit P N2 b
    let δ := deltaExcess D1 d1
    (1 + r) * (dFn b c r / (1 + u) - D2) ≤
      (w - r) * closedFormKu b D1 D2 d1 d2 u +
      (if δ = 0 then 0 else sqrt ((w - r) * (1 + w) / log (1 + u / δ))) := by
  classical
  intro w b c d1 d2 δ
  let μ := dualSnrMeasure code
  let J := Ioc r w
  let I := Ioc (0 : ℝ) u
  let S : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0
  let A (p : ℝ × ℝ) := frobBracket μ k (dualSnrSourceCovariance code p.1 p.2)
  let a := S.piecewise A (fun _ => 0)
  let B (t : ℝ) := ∫ s in J, a (t, s)
  have hk := hn.trans hnk
  have hb : 0 < b := div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hk)
  have hb₁ : b < 1 := (div_lt_one (Nat.cast_pos.mpr hk)).mpr (Nat.cast_lt.mpr hnk)
  have hd₀ : 0 < d1 := p2pLimit_pos hP hN1
  have hdD : d1 ≤ D1 := (show d1 ≤ code.distortion 0 from by
    simpa only [d1, b, noisePair, Matrix.cons_val_zero] using
      code.p2pLimit_le_distortion hk hn hP 0 (by simpa [noisePair] using hN1)).trans hD₁
  have hδ : 0 ≤ δ := log_nonneg ((one_le_div hd₀).mpr hdD)
  have ha (t s : ℝ) (ht : 0 < t) (hs : 0 < s) : a (t, s) = A (t, s) :=
    Set.piecewise_eq_of_mem S A _ (show (t, s) ∈ S from ⟨ht, hs⟩)
  have hAM : Measurable a :=
    (dualSnrSourceCovarianceBracket_continuousOn code hP hN1 hρ).measurable_piecewise
      continuousOn_const (measurableSet_Ioi.prod measurableSet_Ioi)
  have hAN (p : ℝ × ℝ) : 0 ≤ a p := by
    by_cases h : p ∈ S
    · dsimp only [a]
      rw [Set.piecewise_eq_of_mem S A _ h]
      exact frobBracket_nonneg μ k _
    · simp [a, h]
  obtain ⟨M, hM, hMax⟩ := dualSnrSourceCovariance_bracket_uniformly_bounded code
  have hUpper (p : ℝ × ℝ) : a p ≤ M := by
    by_cases h : p ∈ S
    · dsimp only [a]
      rw [Set.piecewise_eq_of_mem S A _ h]
      exact hMax p.1 p.2
    · simpa [a, h] using hM
  let η := (volume : Measure ℝ).restrict I
  let ν := (volume : Measure ℝ).restrict J
  have hProd : Integrable a (η.prod ν) := by
    refine (integrable_const M).mono' hAM.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (hAN p)]
    exact hUpper p
  have hBI : IntegrableOn B I := hProd.integral_prod_left
  have hForS (s : ℝ) (hs : s ∈ J) : (∫ t in I, a (t, s)) ≤ 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioc fun t ht => ha t s ht.1 (hr.trans_lt hs.1)]
    rw [dualSnrSourceCovariance_integral_sourceSNR code hP hN1 hρ hu (hr.trans_lt hs.1)]
    have hZero := dualSnrSourceMmse_le_one code hk 0 s
    have hs₀ : 0 ≤ s := hr.trans hs.1.le
    have hFloor := dualSnrSourceMmse_ge_entropyFloor code hk hn hP hN1 hρ hu.le hs₀
    have hNonneg : 0 ≤ dualSnrSourceMmse code u s :=
      (div_nonneg (dFn_pos (cParam_lt_one hP hN1) hs₀).le
        (add_nonneg zero_le_one hu.le)).trans hFloor
    exact (sub_le_self _ hNonneg).trans hZero
  have hArea : (∫ t in I, B t) ≤ w - r := by
    change (∫ t, ∫ s, a (t, s) ∂ν ∂η) ≤ w - r
    rw [integral_integral_swap (f := fun t s => a (t, s)) hProd]
    calc
      _ ≤ ∫ _ in J, (1 : ℝ) := setIntegral_mono_on hProd.integral_prod_right
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hForS
      _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hrw.le)]
  refine corollary1_closed_form_averaging hb hb₁ (cParam_lt_one hP hN1) hr hrw hu hδ B
    (fun t _ => integral_nonneg fun s => hAN (t, s)) hBI hArea (fun t ht => ?_)
  have hPath := (corollary1_finiteCode_path_bound code hn hnk hP hN1 hN12 hρ hCap hD₁ hD₂
    ht.1 ht.2 hr hrw).2
  change _ ≤ _ + sqrt ((1 + w) * (δ + t) * ∫ s in J, a (t, s))
  rw [setIntegral_congr_fun measurableSet_Ioc fun s hs => ha t s ht.1 (hr.trans_lt hs.1)]
  exact hPath

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
