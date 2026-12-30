import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.Bernstein

/-! # A smooth monotone step of exponential type with polynomial tails -/

namespace InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics

open MeasureTheory Filter Set Metric
open scoped Topology

/-- Entire functions have entire primitives. -/
lemma exists_entire_primitive {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    ∃ F : ℂ → ℂ, F 0 = 0 ∧ ∀ z, HasDerivAt F (f z) z := by
  obtain ⟨F, h0, hF⟩ := (Complex.IsConservativeOn.isExactOn_univ hf.continuous
    hf.differentiableOn.isConservativeOn).with_val_at 0 0
  exact ⟨F, h0, fun z => hF z (mem_univ z)⟩

/-- The unnormalized kernel. -/
noncomputable def ker0 (t : ℝ) : ℝ := Real.sinc (Real.pi * t) ^ 10

lemma ker0_nonneg (t : ℝ) : 0 ≤ ker0 t := Even.pow_nonneg (by decide) _

lemma continuous_ker0 : Continuous ker0 :=
  (Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 10

lemma ker0_bernstein : ∃ τ : ℝ, 0 ≤ τ ∧ IsBernstein τ ker0 := by
  have h1 : IsBernstein Real.pi fun t => Real.sinc (Real.pi * t) := by
    have h0 : (fun t => Real.sinc (Real.pi * t)) = snc 0 := by funext t; simp [snc]
    rw [h0]; exact (snc_paleyWiener 0).isBernstein
  have h2 : ∀ n : ℕ, IsBernstein (n * Real.pi) fun t => Real.sinc (Real.pi * t) ^ n := fun n => by
    induction n with
    | zero => simpa using IsBernstein.const 1
    | succ n ih =>
      have := ih.mul h1
      have e1 : ((n + 1 : ℕ) : ℝ) * Real.pi = n * Real.pi + Real.pi := by push_cast; ring
      have e2 : (fun t => Real.sinc (Real.pi * t) ^ (n + 1))
          = fun t => Real.sinc (Real.pi * t) ^ n * Real.sinc (Real.pi * t) := by
        funext t; exact pow_succ _ _
      rw [e1, e2]; exact this
  exact ⟨(10 : ℕ) * Real.pi, by positivity, h2 10⟩

lemma ker0_weight (t : ℝ) : (1 + |t|) ^ 8 * ker0 t ≤ 512 * (1 + t ^ 2)⁻¹ := by
  have h1 : 0 < 1 + t ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ h1]
  have ha := abs_nonneg t
  have hsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
  have hk : ker0 t = |Real.sinc (Real.pi * t)| ^ 10 := by
    rw [← abs_pow]; exact (abs_of_nonneg (ker0_nonneg t)).symm
  have hs0 := abs_nonneg (Real.sinc (Real.pi * t))
  rcases le_total |t| 1 with h | h
  · have h2 : ker0 t ≤ 1 := by rw [hk]; exact pow_le_one₀ hs0 (Real.abs_sinc_le_one _)
    have h3 : (1 + |t|) ^ 8 ≤ 2 ^ 8 := by gcongr; linarith
    have h4 : 1 + t ^ 2 ≤ 2 := by rw [hsq]; nlinarith
    calc _ ≤ (2 : ℝ) ^ 8 * 1 * 2 :=
          mul_le_mul (mul_le_mul h3 h2 (ker0_nonneg t) (by positivity)) h4 h1.le (by positivity)
      _ = 512 := by norm_num
  · have hp : 0 < |t| := by linarith
    have ht : t ≠ 0 := abs_pos.1 hp
    have h2 : |Real.sinc (Real.pi * t)| ≤ |t|⁻¹ := by
      rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero ht), abs_div, abs_mul,
        abs_of_pos Real.pi_pos, div_le_iff₀ (by positivity)]
      have h5 : |t|⁻¹ * (Real.pi * |t|) = Real.pi := by field_simp
      rw [h5]
      exact (Real.abs_sin_le_one _).trans (by linarith [Real.pi_gt_three])
    have h3 : (1 + |t|) ^ 8 ≤ (2 * |t|) ^ 8 := by gcongr; linarith
    have h4 : 1 + t ^ 2 ≤ 2 * |t| ^ 2 := by rw [hsq]; nlinarith
    calc _ ≤ (2 * |t|) ^ 8 * (|t|⁻¹) ^ 10 * (2 * |t| ^ 2) := by rw [hk]; gcongr
      _ = 512 := by field_simp; norm_num

lemma integrable_weight_ker0 : Integrable fun t => (1 + |t|) ^ 8 * ker0 t :=
  (integrable_inv_one_add_sq.const_mul 512).mono'
    ((by fun_prop : Continuous fun t : ℝ => (1 + |t|) ^ 8).mul continuous_ker0).aestronglyMeasurable
    (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (ker0_nonneg t))]
      exact ker0_weight t)

lemma integrable_ker0 : Integrable ker0 :=
  integrable_weight_ker0.mono' continuous_ker0.aestronglyMeasurable (Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg (ker0_nonneg t)]
    exact le_mul_of_one_le_left (ker0_nonneg t) (one_le_pow₀ (by linarith [abs_nonneg t])))

lemma integral_ker0_pos : 0 < ∫ t, ker0 t := by
  rw [integral_pos_iff_support_of_nonneg ker0_nonneg integrable_ker0]
  refine (continuous_ker0.isOpen_support).measure_pos _ ⟨0, ?_⟩
  simp [ker0]

/-- A monotone step from `0` to `1`, of exponential type, with tails `O(|t|^{-8})`. -/
theorem exists_step : ∃ (w : ℝ → ℝ) (τ C : ℝ), 0 < τ ∧ 0 < C ∧ IsBernstein τ w ∧ Monotone w ∧
    (∀ t, 0 ≤ w t) ∧ (∀ t, w t ≤ 1) ∧ (∀ t ≤ 0, w t ≤ C / (1 + |t|) ^ 8) ∧
    ∀ t, 0 ≤ t → 1 - w t ≤ C / (1 + |t|) ^ 8 := by
  set I := ∫ t, ker0 t with hI
  have hIp : 0 < I := integral_ker0_pos
  set k : ℝ → ℝ := fun t => I⁻¹ * ker0 t with hk
  have hk0 : ∀ t, 0 ≤ k t := fun t => mul_nonneg (inv_nonneg.2 hIp.le) (ker0_nonneg t)
  have hki : Integrable k := integrable_ker0.const_mul _
  have hkc : Continuous k := continuous_const.mul continuous_ker0
  have hk1 : ∫ t, k t = 1 := by rw [hk, integral_const_mul]; exact inv_mul_cancel₀ hIp.ne'
  have hwi : Integrable fun t => (1 + |t|) ^ 8 * k t := by
    refine (integrable_weight_ker0.const_mul I⁻¹).congr (Eventually.of_forall fun t => ?_)
    simp only [hk]; ring
  set C := (∫ t, (1 + |t|) ^ 8 * k t) + 1 with hC
  have hC0 : 0 ≤ ∫ t, (1 + |t|) ^ 8 * k t :=
    integral_nonneg fun t => mul_nonneg (by positivity) (hk0 t)
  set w : ℝ → ℝ := fun t => ∫ s in Iic t, k s with hw
  obtain ⟨τ, hτ, hkB⟩ := ker0_bernstein
  obtain ⟨G, hG, hGg, B, hB⟩ := hkB.const_mul I⁻¹
  have htail : ∀ (A : Set ℝ) (t : ℝ), MeasurableSet A → (∀ s ∈ A, |t| ≤ |s|) →
      ∫ s in A, k s ≤ C / (1 + |t|) ^ 8 := fun A t hA hs => by
    rw [le_div_iff₀ (by positivity), mul_comm, ← integral_const_mul]
    calc _ ≤ ∫ s in A, (1 + |s|) ^ 8 * k s := by
          refine setIntegral_mono_on (hki.const_mul _).integrableOn hwi.integrableOn hA fun s hsA => ?_
          have := hs s hsA
          have := hk0 s
          gcongr
      _ ≤ ∫ s, (1 + |s|) ^ 8 * k s := setIntegral_le_integral hwi
          (Eventually.of_forall fun s => mul_nonneg (by positivity) (hk0 s))
      _ ≤ C := by rw [hC]; linarith
  have hcompl : ∀ t, 1 - w t = ∫ s in Ioi t, k s := fun t => by
    have := intervalIntegral.integral_Iic_add_Ioi (b := t) hki.integrableOn hki.integrableOn
    rw [hk1] at this; simp only [hw]; linarith
  refine ⟨w, τ + 1, C, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨F, hF0, hF⟩ := exists_entire_primitive hG
    have hFr : ∀ x : ℝ, F x = ((∫ s in (0 : ℝ)..x, k s : ℝ) : ℂ) := fun x => by
      have h1 : ∀ y : ℝ, HasDerivAt (fun y : ℝ => F y) ((k y : ℝ) : ℂ) y := fun y => by
        have := (hF y).comp_ofReal
        rwa [hGg] at this
      have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
        (fun y _ => h1 y) ((Complex.continuous_ofReal.comp hkc).intervalIntegrable _ _)
      rw [intervalIntegral.integral_ofReal] at h2
      rw [h2]; simp [hF0]
    have hwF : ∀ x : ℝ, F x + ((w 0 : ℝ) : ℂ) = ((w x : ℝ) : ℂ) := fun x => by
      rw [hFr, ← Complex.ofReal_add]
      congr 1
      have := intervalIntegral.integral_Iic_sub_Iic (a := 0) (b := x) hki.integrableOn
        hki.integrableOn
      simp only [hw]; linarith
    have hw1 : ∀ x, |w x| ≤ 1 := fun x => by
      have h0 : 0 ≤ w x := integral_nonneg fun _ => hk0 _
      have h0' : 0 ≤ ∫ s in Ioi x, k s := integral_nonneg fun _ => hk0 _
      rw [abs_of_nonneg h0]; have := hcompl x; linarith
    have hB0 : 0 ≤ B := by simpa using (norm_nonneg _).trans (hB 0)
    refine ⟨fun z => F z + ((w 0 : ℝ) : ℂ), fun z => (hF z).differentiableAt.add_const _, hwF,
      B + 1, fun z => ?_⟩
    have hseg : ∀ u ∈ segment ℝ (z.re : ℂ) z, |u.im| ≤ |z.im| := fun u hu => by
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hu
      have e : (a • (z.re : ℂ) + b • z).im = b * z.im := by
        simp [Complex.add_im, Complex.smul_im]
      rw [e, abs_mul, abs_of_nonneg hb]
      have hb1 : b ≤ 1 := by linarith
      exact mul_le_of_le_one_left (abs_nonneg _) hb1
    have h3 := (convex_segment (z.re : ℂ) z).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := F) (f' := G) (C := B * Real.exp (τ * |z.im|)) (fun u _ => (hF u).hasDerivWithinAt)
      (fun u hu => (hB u).trans (by have := hseg u hu; gcongr))
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    have h4 : ‖z - (z.re : ℂ)‖ = |z.im| := by
      have : z - (z.re : ℂ) = z.im * Complex.I := by
        nth_rewrite 1 [← Complex.re_add_im z]; ring
      rw [this]; simp
    rw [h4] at h3
    have h5 : |z.im| ≤ Real.exp |z.im| := by linarith [Real.add_one_le_exp |z.im|]
    have h6 : (1 : ℝ) ≤ Real.exp ((τ + 1) * |z.im|) := Real.one_le_exp (by positivity)
    calc ‖F z + ((w 0 : ℝ) : ℂ)‖ = ‖(F z - F z.re) + (F z.re + ((w 0 : ℝ) : ℂ))‖ := by
          congr 1; ring
      _ ≤ B * Real.exp (τ * |z.im|) * |z.im| + 1 := by
          refine (norm_add_le _ _).trans (add_le_add h3 ?_)
          rw [hwF, Complex.norm_real]; exact hw1 _
      _ ≤ B * Real.exp (τ * |z.im|) * Real.exp |z.im| + Real.exp ((τ + 1) * |z.im|) := by gcongr
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf
  · intro s t hst
    exact setIntegral_mono_set hki.integrableOn (Eventually.of_forall hk0)
      (Iic_subset_Iic.2 hst).eventuallySubset
  · intro t; exact integral_nonneg fun _ => hk0 _
  · intro t
    have h0' : 0 ≤ ∫ s in Ioi t, k s := integral_nonneg fun _ => hk0 _
    have := hcompl t; linarith
  · intro t ht
    exact htail _ t measurableSet_Iic fun s (hs : s ≤ t) => by
      rw [abs_of_nonpos ht, abs_of_nonpos (hs.trans ht)]; linarith
  · intro t ht
    rw [hcompl]
    exact htail _ t measurableSet_Ioi fun s (hs : t < s) => by
      rw [abs_of_nonneg ht, abs_of_nonneg (ht.trans hs.le)]; exact hs.le

end InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics
