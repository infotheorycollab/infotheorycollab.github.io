import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.Bernstein

/-! # Decaying functions of exponential type `π` are Paley--Wiener -/

namespace InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics

open MeasureTheory Filter Set
open scoped Topology FourierTransform

/-- Phragmén--Lindelöf in the upper half-plane, allowing a quadratic factor. -/
lemma norm_le_upper_poly {G : ℂ → ℂ} (hG : Differentiable ℂ G) {τ C B : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ z : ℂ, ‖G z‖ ≤ C * (1 + ‖z‖) ^ 2 * Real.exp (τ * |z.im|)) (hB : ∀ x : ℝ, ‖G x‖ ≤ B)
    {z : ℂ} (hz : 0 ≤ z.im) : ‖G z‖ ≤ B * Real.exp (τ * z.im) := by
  -- it suffices to have the bound with `τ + δ`, `δ > 0`
  suffices H : ∀ δ > 0, ‖G z‖ ≤ B * Real.exp ((τ + δ) * z.im) by
    have h1 : Tendsto (fun δ : ℝ => B * Real.exp ((τ + δ) * z.im)) (𝓝[>] 0)
        (𝓝 (B * Real.exp ((τ + 0) * z.im))) :=
      ((by fun_prop : Continuous fun δ : ℝ => B * Real.exp ((τ + δ) * z.im)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    rw [add_zero] at h1
    exact ge_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun δ hδ => H δ hδ)
  intro δ hδ
  set f : ℂ → ℂ := fun w => Complex.exp (-((τ + δ : ℝ) : ℂ) * w) * G (Complex.I * w) with hf
  have hfd : Differentiable ℂ f :=
    ((differentiable_id.const_mul _).cexp).mul (hG.comp (differentiable_id.const_mul _))
  have hnorm : ∀ w : ℂ, ‖f w‖ = Real.exp (-(τ + δ) * w.re) * ‖G (Complex.I * w)‖ := fun w => by
    rw [hf]; simp only [norm_mul, Complex.norm_exp]; congr 2; simp
  have hbd : ∀ w : ℂ, 0 ≤ w.re → ‖f w‖ ≤ C * (1 + ‖w‖) ^ 2 * Real.exp (-δ * w.re) := fun w hw => by
    rw [hnorm]
    have h1 := hC (Complex.I * w)
    have h2 : (Complex.I * w).im = w.re := by simp
    have h3 : ‖Complex.I * w‖ = ‖w‖ := by simp
    rw [h2, h3, abs_of_nonneg hw] at h1
    calc _ ≤ Real.exp (-(τ + δ) * w.re) * (C * (1 + ‖w‖) ^ 2 * Real.exp (τ * w.re)) := by gcongr
      _ = C * (1 + ‖w‖) ^ 2 * (Real.exp (-(τ + δ) * w.re) * Real.exp (τ * w.re)) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  have key : ∀ w : ℂ, 0 ≤ w.re → ‖f w‖ ≤ B := fun w hw => by
    refine PhragmenLindelof.right_half_plane_of_bounded_on_real hfd.diffContOnCl
      ⟨1, by norm_num, 2, ?_⟩ ?_ (fun x => ?_) hw
    · refine Asymptotics.IsBigO.of_bound C ?_
      refine eventually_inf_principal.2 (Eventually.of_forall fun w (hw : 0 < w.re) => ?_)
      rw [Real.rpow_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have h4 : Real.exp (-δ * w.re) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have h5 : (1 + ‖w‖) ^ 2 ≤ Real.exp (2 * ‖w‖) := by
        have : 1 + ‖w‖ ≤ Real.exp ‖w‖ := by linarith [Real.add_one_le_exp ‖w‖]
        calc _ ≤ Real.exp ‖w‖ ^ 2 := by gcongr
          _ = _ := by rw [← Real.exp_nat_mul]; norm_num
      calc ‖f w‖ ≤ C * (1 + ‖w‖) ^ 2 * Real.exp (-δ * w.re) := hbd w hw.le
        _ ≤ C * Real.exp (2 * ‖w‖) * 1 := by gcongr
        _ = _ := mul_one _
    · refine isBoundedUnder_of_eventually_le (a := C * ((2 / δ) ^ 2 * Real.exp δ))
        ((eventually_ge_atTop 0).mono fun x hx => ?_)
      refine (hbd x (by simpa using hx)).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx, Complex.ofReal_re, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC0
      have h6 : 1 + x ≤ 2 / δ * Real.exp (δ / 2 * (1 + x)) := by
        have := Real.add_one_le_exp (δ / 2 * (1 + x))
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
        nlinarith
      calc (1 + x) ^ 2 * Real.exp (-δ * x)
          ≤ (2 / δ * Real.exp (δ / 2 * (1 + x))) ^ 2 * Real.exp (-δ * x) := by gcongr
        _ = (2 / δ) ^ 2 * (Real.exp (2 * (δ / 2 * (1 + x))) * Real.exp (-δ * x)) := by
            rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring
        _ = _ := by rw [← Real.exp_add]; congr 2; ring
    · rw [hnorm]
      have h3 : Complex.I * (x * Complex.I) = ((-x : ℝ) : ℂ) := by
        push_cast; linear_combination (x : ℂ) * Complex.I_sq
      rw [h3]; simpa using hB (-x)
  have h4 := key (-Complex.I * z) (by simpa using hz)
  rw [hnorm] at h4
  have h5 : Complex.I * (-Complex.I * z) = z := by linear_combination -z * Complex.I_sq
  have h6 : (-Complex.I * z).re = z.im := by simp
  rw [h5, h6] at h4
  calc ‖G z‖ = Real.exp ((τ + δ) * z.im) * (Real.exp (-(τ + δ) * z.im) * ‖G z‖) := by
        rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    _ ≤ Real.exp ((τ + δ) * z.im) * B := by gcongr
    _ = _ := mul_comm _ _

lemma norm_add_I_sq (z : ℂ) : ‖(z + Complex.I) ^ 2‖ = z.re ^ 2 + (z.im + 1) ^ 2 := by
  rw [norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring

set_option maxHeartbeats 1000000 in
/-- Quadratic decay on the line propagates to horizontal lines: upper half-plane. -/
lemma decay_upper {G : ℂ → ℂ} (hG : Differentiable ℂ G) {τ C B : ℝ}
    (hC : ∀ z : ℂ, ‖G z‖ ≤ C * Real.exp (τ * |z.im|))
    (hB : ∀ x : ℝ, (1 + x ^ 2) * ‖G x‖ ≤ B) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖G z‖ ≤ B * Real.exp (τ * z.im) / (1 + z.re ^ 2) := by
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  have hFd : Differentiable ℂ fun w => (w + Complex.I) ^ 2 * G w :=
    ((differentiable_id.add_const _).pow 2).mul hG
  have hgrow : ∀ w : ℂ, ‖(w + Complex.I) ^ 2 * G w‖
      ≤ C * (1 + ‖w‖) ^ 2 * Real.exp (τ * |w.im|) := fun w => by
    rw [norm_mul, norm_pow]
    have h1 : ‖w + Complex.I‖ ≤ 1 + ‖w‖ := by
      have := norm_add_le w Complex.I
      rw [Complex.norm_I] at this; linarith
    have h2 : ‖w + Complex.I‖ ^ 2 ≤ (1 + ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 := mul_le_mul h2 (hC w) (norm_nonneg _) (sq_nonneg _)
    linarith
  have hreal : ∀ x : ℝ, ‖((x : ℂ) + Complex.I) ^ 2 * G x‖ ≤ B := fun x => by
    rw [norm_mul, norm_add_I_sq, Complex.ofReal_re, Complex.ofReal_im]
    have h1 := hB x
    have h2 : x ^ 2 + (0 + 1) ^ 2 = 1 + x ^ 2 := by ring
    rw [h2]; exact h1
  have h := norm_le_upper_poly hFd hC0 hgrow hreal hz
  rw [norm_mul, norm_add_I_sq] at h
  rw [le_div_iff₀ (by positivity)]
  have h4 : 1 + z.re ^ 2 ≤ z.re ^ 2 + (z.im + 1) ^ 2 := by nlinarith
  have h5 := mul_le_mul_of_nonneg_right h4 (norm_nonneg (G z))
  linarith

/-- Quadratic decay on the line propagates to all horizontal lines. -/
lemma decay_strip {G : ℂ → ℂ} (hG : Differentiable ℂ G) {τ C B : ℝ}
    (hC : ∀ z : ℂ, ‖G z‖ ≤ C * Real.exp (τ * |z.im|))
    (hB : ∀ x : ℝ, (1 + x ^ 2) * ‖G x‖ ≤ B) (z : ℂ) :
    ‖G z‖ ≤ B * Real.exp (τ * |z.im|) / (1 + z.re ^ 2) := by
  rcases le_total 0 z.im with h | h
  · rw [abs_of_nonneg h]; exact decay_upper hG hC hB h
  · have h1 := decay_upper (G := fun w => G (-w)) (hG.comp differentiable_neg)
      (fun w => by simpa using hC (-w)) (fun x => by simpa using hB (-x)) (z := -z)
      (by simpa using h)
    rw [abs_of_nonpos h]; simpa using h1

/-- Shifting a horizontal line of integration. -/
lemma integral_shift {H : ℂ → ℂ} (hH : Differentiable ℂ H) {A c : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c)
    (hb : ∀ z : ℂ, ‖H z‖ ≤ A * Real.exp (c * |z.im|) / (1 + z.re ^ 2)) (y : ℝ) :
    ∫ x : ℝ, H (x + y * Complex.I) = ∫ x : ℝ, H x := by
  have hint : ∀ y : ℝ, Integrable fun x : ℝ => H (x + y * Complex.I) := fun y => by
    refine (integrable_inv_one_add_sq.const_mul (A * Real.exp (c * |y|))).mono'
      (hH.continuous.comp (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have := hb (x + y * Complex.I)
    simpa [div_eq_mul_inv] using this
  have hlim : ∀ y : ℝ, Tendsto (fun R : ℝ => ∫ x in (-R)..R, H (x + y * Complex.I)) atTop
      (𝓝 (∫ x : ℝ, H (x + y * Complex.I))) := fun y =>
    intervalIntegral_tendsto_integral (hint y) tendsto_neg_atTop_atBot tendsto_id
  have hvert : ∀ s : ℝ → ℝ, (∀ R, (s R) ^ 2 = R ^ 2) →
      Tendsto (fun R : ℝ => ∫ v in (0 : ℝ)..y, H (s R + v * Complex.I)) atTop (𝓝 0) := by
    intro s hs
    have h1 : Tendsto (fun R : ℝ => A * Real.exp (c * |y|) / (1 + R ^ 2) * |y - 0|) atTop (𝓝 0) := by
      have h2 : Tendsto (fun R : ℝ => 1 + R ^ 2) atTop atTop :=
        tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
      simpa using (Tendsto.div_atTop (tendsto_const_nhds (x := A * Real.exp (c * |y|))) h2).mul_const
        |y - 0|
    refine squeeze_zero_norm (fun R => ?_) h1
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
    refine (hb _).trans ?_
    have h3 : |v| ≤ |y| := by
      rcases le_total 0 y with h | h
      · rw [uIoc_of_le h] at hv; rw [abs_of_pos hv.1, abs_of_nonneg h]; exact hv.2
      · rw [uIoc_of_ge h] at hv
        rw [abs_of_nonpos hv.2, abs_of_nonpos h]; linarith [hv.1]
    have h4 : ((s R : ℂ) + v * Complex.I).im = v := by simp
    have h5 : ((s R : ℂ) + v * Complex.I).re = s R := by simp
    rw [h4, h5, hs]
    gcongr
  have hzero : ∀ R : ℝ, (∫ x in (-R)..R, H x) - (∫ x in (-R)..R, H (x + y * Complex.I))
      + Complex.I • (∫ v in (0 : ℝ)..y, H (R + v * Complex.I))
      - Complex.I • (∫ v in (0 : ℝ)..y, H ((-R : ℝ) + v * Complex.I)) = 0 := fun R => by
    have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H ((-R : ℝ) : ℂ)
      (R + y * Complex.I) hH.differentiableOn
    simpa using this
  have h0 : Tendsto (fun R : ℝ => ∫ x in (-R)..R, H x) atTop (𝓝 (∫ x : ℝ, H x)) := by
    have := hlim 0; simpa using this
  have hL := ((h0.sub (hlim y)).add ((hvert (fun R => R) fun R => rfl).const_smul Complex.I)).sub
    ((hvert (fun R => -R) fun R => by ring).const_smul Complex.I)
  have h1 := tendsto_nhds_unique (hL.congr hzero) tendsto_const_nhds
  simp only [smul_zero, add_zero, sub_zero] at h1
  exact (sub_eq_zero.1 h1).symm

/-- The Fourier transform of a decaying function of type `π` vanishes off `[-1/2, 1/2]`. -/
theorem fourier_eq_zero_of_decay {x : ℝ → ℝ} (hx : IsBernstein Real.pi x) {B : ℝ}
    (hB : ∀ t : ℝ, (1 + t ^ 2) * |x t| ≤ B) {ξ : ℝ} (hξ' : 1 / 2 < |ξ|) :
    𝓕 (fun t : ℝ => (x t : ℂ)) ξ = 0 := by
  have hxc := hx.continuous
  obtain ⟨G, hG, hGx, C, hC⟩ := hx
  have hB0 : 0 ≤ B := le_trans (by positivity) (hB 0)
  have hdec := decay_strip hG hC (B := B) fun t => by
    rw [hGx, Complex.norm_real]; exact hB t
  have hpi := Real.pi_pos
  set f : ℝ → ℂ := fun t => (x t : ℂ) with hf
  have hfc : Continuous f := Complex.continuous_ofReal.comp hxc
  have hfi : Integrable f := by
    refine (integrable_inv_one_add_sq.const_mul B).mono' hfc.aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [hf, Complex.norm_real, Real.norm_eq_abs, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
      mul_comm]
    exact hB t
  have hFeq : ∀ ξ : ℝ, 𝓕 f ξ = ∫ t : ℝ, G t * Complex.exp (-(2 * Real.pi * Complex.I * ξ) * t) :=
    fun ξ => by
      rw [Real.fourier_real_eq_integral_exp_smul]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [hf, hGx, smul_eq_mul]
      rw [mul_comm]; congr 2; push_cast; ring
  set H : ℂ → ℂ := fun z => G z * Complex.exp (-(2 * Real.pi * Complex.I * ξ) * z) with hH
  have hHd : Differentiable ℂ H := hG.mul (differentiable_id.const_mul _).cexp
  have hHn : ∀ z : ℂ, ‖H z‖ = ‖G z‖ * Real.exp (2 * Real.pi * ξ * z.im) := fun z => by
    rw [hH]; simp only [norm_mul, Complex.norm_exp]; congr 2; simp
  have hHb : ∀ z : ℂ, ‖H z‖ ≤ B * Real.exp ((Real.pi + 2 * Real.pi * |ξ|) * |z.im|)
      / (1 + z.re ^ 2) := fun z => by
    rw [hHn]
    have h1 : 2 * Real.pi * ξ * z.im ≤ 2 * Real.pi * |ξ| * |z.im| := by
      have : ξ * z.im ≤ |ξ| * |z.im| := by rw [← abs_mul]; exact le_abs_self _
      nlinarith
    calc _ ≤ B * Real.exp (Real.pi * |z.im|) / (1 + z.re ^ 2)
            * Real.exp (2 * Real.pi * |ξ| * |z.im|) := by gcongr; exact hdec z
      _ = B * (Real.exp (Real.pi * |z.im|) * Real.exp (2 * Real.pi * |ξ| * |z.im|))
            / (1 + z.re ^ 2) := by ring
      _ = _ := by rw [← Real.exp_add]; ring_nf
  have hsmall : ∀ v : ℝ, 0 ≤ v →
      ‖𝓕 f ξ‖ ≤ B * Real.pi * Real.exp (-(2 * Real.pi * (|ξ| - 1 / 2)) * v) := fun v hv => by
    obtain ⟨y, hy1, hy2⟩ : ∃ y : ℝ, |y| = v ∧ ξ * y = -(|ξ| * v) := by
      rcases le_total 0 ξ with h | h
      · exact ⟨-v, by rw [abs_neg, abs_of_nonneg hv], by rw [abs_of_nonneg h]; ring⟩
      · exact ⟨v, abs_of_nonneg hv, by rw [abs_of_nonpos h]; ring⟩
    rw [hFeq, show (∫ t : ℝ, G t * Complex.exp (-(2 * Real.pi * Complex.I * ξ) * t))
      = ∫ t : ℝ, H t from rfl, ← integral_shift hHd hB0 (by positivity) hHb y]
    have h2 : ∀ t : ℝ, ‖H (t + y * Complex.I)‖
        ≤ B * Real.exp (-(2 * Real.pi * (|ξ| - 1 / 2)) * v) * (1 + t ^ 2)⁻¹ := fun t => by
      rw [hHn]
      have h3 := hdec (t + y * Complex.I)
      have h4 : ((t : ℂ) + y * Complex.I).im = y := by simp
      have h5 : ((t : ℂ) + y * Complex.I).re = t := by simp
      rw [h4, h5, hy1] at h3
      rw [h4]
      have h6 : 2 * Real.pi * ξ * y = -(2 * Real.pi * |ξ| * v) := by
        rw [mul_assoc, hy2]; ring
      rw [h6]
      calc _ ≤ B * Real.exp (Real.pi * v) / (1 + t ^ 2)
              * Real.exp (-(2 * Real.pi * |ξ| * v)) := by gcongr
        _ = B * (Real.exp (Real.pi * v) * Real.exp (-(2 * Real.pi * |ξ| * v)))
              * (1 + t ^ 2)⁻¹ := by ring
        _ = _ := by rw [← Real.exp_add]; ring_nf
    refine (norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _)
      (Eventually.of_forall h2)).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_univ_inv_one_add_sq]; ring
  have hlim : Tendsto (fun v : ℝ => B * Real.pi
      * Real.exp (-(2 * Real.pi * (|ξ| - 1 / 2)) * v)) atTop (𝓝 0) := by
    have hneg : -(2 * Real.pi * (|ξ| - 1 / 2)) < 0 := by
      have : 0 < |ξ| - 1 / 2 := by linarith
      have : 0 < 2 * Real.pi * (|ξ| - 1 / 2) := by positivity
      linarith
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg hneg)).const_mul (B * Real.pi)
  exact norm_le_zero_iff.1 (ge_of_tendsto hlim ((eventually_ge_atTop 0).mono hsmall))

/-- **Paley--Wiener, decaying case.** A real function of exponential type `π` with quadratic decay
belongs to the Paley--Wiener space of band `[-1/2, 1/2]`. -/
theorem isPaleyWiener_of_decay {x : ℝ → ℝ} (hx : IsBernstein Real.pi x) {B : ℝ}
    (hB : ∀ t : ℝ, (1 + t ^ 2) * |x t| ≤ B) : IsPaleyWiener x := by
  have hxc := hx.continuous
  have hB0 : 0 ≤ B := le_trans (by positivity) (hB 0)
  set f : ℝ → ℂ := fun t => (x t : ℂ) with hf
  have hfc : Continuous f := Complex.continuous_ofReal.comp hxc
  have hfi : Integrable f := by
    refine (integrable_inv_one_add_sq.const_mul B).mono' hfc.aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [hf, Complex.norm_real, Real.norm_eq_abs, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
      mul_comm]
    exact hB t
  have hvan : ∀ ξ : ℝ, ξ ∉ Icc (-(1 / 2) : ℝ) (1 / 2) → 𝓕 f ξ = 0 := fun ξ hξ => by
    refine fourier_eq_zero_of_decay hx hB ?_
    by_contra hcon
    rw [not_lt, abs_le] at hcon
    exact hξ ⟨hcon.1, hcon.2⟩
  have hFc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) hfi
  have hFs : HasCompactSupport (𝓕 f) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun ξ hξ => by
      by_contra hc; exact hξ (hvan ξ hc)
  refine ⟨𝓕 f, hFc.memLp_of_hasCompactSupport hFs, hvan, fun t => ?_⟩
  have hinv := congrFun (hfc.fourierInv_fourier_eq hfi (hFc.integrable_of_hasCompactSupport hFs)) t
  rw [Real.fourierInv_eq'] at hinv
  rw [show ((x t : ℝ) : ℂ) = f t from rfl, ← hinv]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [smul_eq_mul]
  rw [mul_comm]; congr 2
  simp; ring

end InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics
