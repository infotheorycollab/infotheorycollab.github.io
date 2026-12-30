import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.BinaryCurvature

/-! # Theorem 2(1): Exact Peak-Inactive Binary Plateau Criterion (H4)

Whenever `(x₁, p) ∈ (0, ∞) × (0, 1/2)` satisfies `h'_{x₁, p}(x₁) = 0` and `h''_{x₁, p}(x₁) < 0`,
with `E = p * x₁`:
- `h_{x₁, p}(x) < 0` on `(0, x₁)`
- There is a unique `x₂ > x₁` such that `h < 0` on `(x₁, x₂)`, `h(x₂) = 0`, `h'(x₂) > 0`, and
  `h > 0` on `(x₂, ∞)`.
- For every `A ∈ [x₁, x₂]`, `twoLevel x₁ p` is the unique Model B optimizer for `(A, E)`,
  so `capPeak A E = info (twoLevel x₁ p)` is constant on `[x₁, x₂]` and `A` carries zero mass
  for `A ∈ (x₁, x₂)`.
- For every `A > x₂`, `info (twoLevel x₁ p) < capPeak A E`, so `A ↦ (capPeak A E).toReal`
  fails concavity on `[2 E, ∞)`.
-/

noncomputable section
namespace InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology

lemma sechConv_tendsto_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (sechConv a) atTop (𝓝 0) := by
  unfold sechConv
  have hdom : Integrable (fun _ : ℝ => (1 : ℝ)) noise := integrable_const 1
  have hlim := tendsto_integral_filter_of_dominated_convergence (F := fun s z => sech (a * (s + z)) ^ 2)
    (fun _ : ℝ => (1 : ℝ))
    (Eventually.of_forall fun s =>
      ((continuous_sech.comp (continuous_const.mul (continuous_const.add continuous_id))).pow 2).aestronglyMeasurable)
    (Eventually.of_forall fun s => ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sech_sq_le_one _)
    hdom
    (ae_of_all _ fun z => by
      have harg : Tendsto (fun s : ℝ => a * (s + z)) atTop atTop :=
        (tendsto_atTop_add_const_right _ z tendsto_id).const_mul_atTop ha
      have hcosh : Tendsto (fun s : ℝ => Real.cosh (a * (s + z))) atTop atTop := by
        refine tendsto_atTop_mono (f := fun s => Real.exp (a * (s + z)) / 2) (fun s => ?_) ?_
        · rw [Real.cosh_eq]; linarith [Real.exp_pos (-(a * (s + z)))]
        · exact (Real.tendsto_exp_atTop.comp harg).atTop_div_const two_pos
      have hsech : Tendsto (fun s : ℝ => sech (a * (s + z))) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hcosh
      simpa using hsech.pow 2)
  simpa using hlim

lemma binExcessDeriv2_tendsto_one {x₁ : ℝ} (hx₁ : 0 < x₁) (p : ℝ) :
    Tendsto (binExcessDeriv2 x₁ p) atTop (𝓝 1) := by
  have hshift : Tendsto (fun x : ℝ => x - binCenter x₁ p) atTop atTop :=
    tendsto_atTop_add_const_right _ (-binCenter x₁ p) tendsto_id
  have h0 : Tendsto (fun x => sechConv (x₁ / 2) (x - binCenter x₁ p)) atTop (𝓝 0) :=
    (sechConv_tendsto_zero (by linarith)).comp hshift
  have h : Tendsto (fun x => 1 - (x₁ ^ 2 / 4) * sechConv (x₁ / 2) (x - binCenter x₁ p)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (h0.const_mul (x₁ ^ 2 / 4))
  exact h

lemma binExcessDeriv2_continuous (x₁ p : ℝ) : Continuous (binExcessDeriv2 x₁ p) := by
  unfold binExcessDeriv2
  refine continuous_const.sub (continuous_const.mul ?_)
  refine continuous_of_dominated (bound := fun _ => (1 : ℝ))
    (fun x => ((continuous_sech.comp (continuous_const.mul (continuous_const.add continuous_id))).pow 2).aestronglyMeasurable)
    (fun x => ae_of_all _ fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sech_sq_le_one _)
    (integrable_const 1) (ae_of_all _ fun z =>
      (continuous_sech.comp (continuous_const.mul ((continuous_id.sub continuous_const).add continuous_const))).pow 2)

/-- **Theorem 2(1) (Sign structure of `h_{x₁, p}` at a negative-curvature stationary point).** -/
theorem plateau_excess_sign {x₁ p : ℝ} (hx₁ : 0 < x₁) (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hd1 : binExcessDeriv x₁ p x₁ = 0) (hd2 : binExcessDeriv2 x₁ p x₁ < 0) :
    (∀ x ∈ Ioo 0 x₁, binExcess x₁ p x < 0) ∧
    ∃ x₂ > x₁,
      (∀ x ∈ Ioo x₁ x₂, binExcess x₁ p x < 0) ∧
      binExcess x₁ p x₂ = 0 ∧
      0 < binExcessDeriv x₁ p x₂ ∧
      (∀ x > x₂, 0 < binExcess x₁ p x) := by
  have hp_lt1 : p < 1 := by linarith
  have h1 : ∀ x, HasDerivAt (binExcess x₁ p) (binExcessDeriv x₁ p x) x :=
    fun x => hasDerivAt_binExcess hx₁ hp0 hp_lt1 x
  have h2 : ∀ x, HasDerivAt (binExcessDeriv x₁ p) (binExcessDeriv2 x₁ p x) x :=
    fun x => hasDerivAt_binExcessDeriv hx₁ x
  have hcont2 := binExcessDeriv2_continuous x₁ p
  -- Part A: `h < 0` on `(0, x₁)`.
  -- We already know `h ≤ 0` on `[0, x₁]` from `binExcess_nonpos_of_deriv2_nonpos`!
  -- To get strict `< 0` on `(0, x₁)`: find `c - r` and `c + r` where `h'' = 0`.
  have hlt_c : binExcessDeriv2 x₁ p (binCenter x₁ p) < 0 := by
    have := binExcessDeriv2_ge_at_center hx₁ p x₁
    rw [← binExcessDeriv2_at_center hx₁ p] at this
    linarith
  have hlim1 := binExcessDeriv2_tendsto_one hx₁ p
  obtain ⟨M, hM⟩ := (eventually_atTop.mp (hlim1.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))))
  set R := max (max x₁ (binCenter x₁ p) + 1) M
  have hRc : binCenter x₁ p < R := lt_of_lt_of_le (by linarith [le_max_right x₁ (binCenter x₁ p)]) (le_max_left _ _)
  have hRx1 : x₁ < R := lt_of_lt_of_le (by linarith [le_max_left x₁ (binCenter x₁ p)]) (le_max_left _ _)
  have hRpos : 0 < binExcessDeriv2 x₁ p R := lt_trans (by norm_num) (hM R (le_max_right _ _))
  -- Unique right zero `b > c` of `h''`:
  obtain ⟨b, ⟨hcb, hbR⟩, hb_eq⟩ := intermediate_value_Icc hRc.le hcont2.continuousOn ⟨hlt_c.le, hRpos.le⟩
  have hcb_lt : binCenter x₁ p < b := lt_of_le_of_ne hcb (fun h => by rw [← h] at hb_eq; linarith)
  -- Since `h''(x₁) < 0` and `h''(b) = 0`, we have `x₁ < b`!
  have hx1_lt_b : x₁ < b := by
    by_contra hle; push Not at hle
    have := (binExcessDeriv2_strictMono_right hx₁ p).monotoneOn (mem_Ici.mpr hcb) (mem_Ici.mpr (hcb.trans hle)) hle
    linarith
  -- Symmetric left zero `a = 2c - b < c`:
  set a := 2 * binCenter x₁ p - b
  have ha_lt_c : a < binCenter x₁ p := by simp only [a]; linarith
  have ha_eq : binExcessDeriv2 x₁ p a = 0 := by
    have hsym := binExcessDeriv2_symm x₁ p (b - binCenter x₁ p)
    have e1 : binCenter x₁ p - (b - binCenter x₁ p) = a := by simp only [a]; ring
    have e2 : binCenter x₁ p + (b - binCenter x₁ p) = b := by ring
    rw [e1, e2] at hsym
    rw [hsym, hb_eq]
  have ha_lt_x1 : a < x₁ := by
    by_contra hle; push Not at hle
    have := (binExcessDeriv2_strictAnti_left hx₁ p).antitoneOn
      (mem_Iic.mpr (hle.trans ha_lt_c.le)) (mem_Iic.mpr ha_lt_c.le) hle
    linarith
  -- On `(a, b)`, `h'' < 0`!
  have hneg_ab : ∀ x ∈ Ioo a b, binExcessDeriv2 x₁ p x < 0 := by
    intro x hx
    rcases le_total x (binCenter x₁ p) with hxc | hxc
    · rw [← ha_eq]
      exact binExcessDeriv2_strictAnti_left hx₁ p (mem_Iic.mpr ha_lt_c.le) (mem_Iic.mpr hxc) hx.1
    · rw [← hb_eq]
      exact binExcessDeriv2_strictMono_right hx₁ p (mem_Ici.mpr hxc) (mem_Ici.mpr hcb) hx.2
  -- Therefore `h'` is strictly decreasing on `[a, b]`!
  have hanti_ab : StrictAntiOn (binExcessDeriv x₁ p) (Icc a b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc a b)
      (fun x _ => (h2 x).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    rw [(h2 x).deriv]
    exact hneg_ab x hx
  -- Hence `h' > 0` on `[a, x₁)` and `h' < 0` on `(x₁, b]`!
  have hd_pos_left : ∀ x ∈ Ico a x₁, 0 < binExcessDeriv x₁ p x := fun x hx => by
    rw [← hd1]; exact hanti_ab ⟨hx.1, hx.2.le.trans hx1_lt_b.le⟩ ⟨ha_lt_x1.le, hx1_lt_b.le⟩ hx.2
  have hd_neg_right : ∀ x ∈ Ioc x₁ b, binExcessDeriv x₁ p x < 0 := fun x hx => by
    rw [← hd1]; exact hanti_ab ⟨ha_lt_x1.le, hx1_lt_b.le⟩ ⟨ha_lt_x1.le.trans hx.1.le, hx.2⟩ hx.1
  -- Strict monotonicity of `h` on `[a, x₁]` gives `h < 0` on `[a, x₁)`!
  have hmono_ax1 : StrictMonoOn (binExcess x₁ p) (Icc a x₁) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a x₁)
      (fun x _ => (h1 x).continuousAt.continuousWithinAt)
    intro x hx; rw [interior_Icc] at hx; rw [(h1 x).deriv]
    exact hd_pos_left x ⟨hx.1.le, hx.2⟩
  -- Prove `0 < a` (otherwise `0 ∈ [a, x₁)` implies `0 = h(0) < h(x₁) = 0`, contradiction!)
  have ha_pos : 0 < a := by
    by_contra hle; push Not at hle
    have hlt := hmono_ax1 ⟨hle, hx₁.le⟩ ⟨ha_lt_x1.le, le_rfl⟩ hx₁
    rw [binExcess_zero, binExcess_at_x₁ hx₁.ne'] at hlt
    linarith
  have hneg_ax1 : ∀ x ∈ Ico a x₁, binExcess x₁ p x < 0 := fun x hx => by
    have := hmono_ax1 ⟨hx.1, hx.2.le⟩ ⟨ha_lt_x1.le, le_rfl⟩ hx.2
    rwa [binExcess_at_x₁ hx₁.ne'] at this
  have ha_val_neg : binExcess x₁ p a < 0 := hneg_ax1 a ⟨le_rfl, ha_lt_x1⟩
  -- On `[0, a]`, `h'' ≥ 0` so `h` is convex with `h(0) = 0` and `h(a) < 0`, hence `h < 0` on `(0, a]`!
  have hconv_0a : ConvexOn ℝ (Icc 0 a) (binExcess x₁ p) :=
    binExcess_convexOn_of_deriv2_nonneg hx₁ hp0 hp_lt1 fun x hx => by
      have := (binExcessDeriv2_strictAnti_left hx₁ p).antitoneOn
        (mem_Iic.mpr (hx.2.trans ha_lt_c.le)) (mem_Iic.mpr ha_lt_c.le) hx.2
      linarith
  have hneg_0x1 : ∀ x ∈ Ioo 0 x₁, binExcess x₁ p x < 0 := by
    intro x hx
    rcases lt_or_ge x a with hxa | hax
    · set t := x / a
      have ht0 : 0 < t := div_pos hx.1 ha_pos
      have ht1 : t < 1 := (div_lt_one ha_pos).mpr hxa
      have hcx : (1 - t) * 0 + t * a = x := by simp only [t]; field_simp [ha_pos.ne']; ring
      have hc := hconv_0a.2 ⟨le_rfl, ha_pos.le⟩ ⟨ha_pos.le, le_rfl⟩ (sub_nonneg.mpr ht1.le) ht0.le (by ring)
      simp only [smul_eq_mul] at hc
      rw [hcx, binExcess_zero] at hc
      have : t * binExcess x₁ p a < 0 := mul_neg_of_pos_of_neg ht0 ha_val_neg
      linarith
    · exact hneg_ax1 x ⟨hax, hx.2⟩
  -- Part B: On `(x₁, b]`, `h' < 0` so `h` is strictly decreasing and `< 0`.
  have hanti_x1b : StrictAntiOn (binExcess x₁ p) (Icc x₁ b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc x₁ b)
      (fun x _ => (h1 x).continuousAt.continuousWithinAt)
    intro x hx; rw [interior_Icc] at hx; rw [(h1 x).deriv]
    exact hd_neg_right x ⟨hx.1, hx.2.le⟩
  have hneg_x1b : ∀ x ∈ Ioc x₁ b, binExcess x₁ p x < 0 := fun x hx => by
    have := hanti_x1b ⟨le_rfl, hx1_lt_b.le⟩ ⟨hx.1.le, hx.2⟩ hx.1
    rwa [binExcess_at_x₁ hx₁.ne'] at this
  have hdb_neg : binExcessDeriv x₁ p b < 0 := hd_neg_right b ⟨hx1_lt_b, le_rfl⟩
  -- Part C: On `[b, ∞)`, `h'' > 0` on `(b, ∞)` and `h''(x) ≥ 1/2` for `x ≥ R`,
  -- so `h'` is strictly increasing on `[b, ∞)` and `h'(x) → +∞`, hence `h(x) → +∞`.
  have hpos_gt_b : ∀ x > b, 0 < binExcessDeriv2 x₁ p x := fun x hx => by
    rw [← hb_eq]
    exact binExcessDeriv2_strictMono_right hx₁ p (mem_Ici.mpr hcb) (mem_Ici.mpr (hcb.trans hx.le)) hx
  have hmono_d_b : StrictMonoOn (binExcessDeriv x₁ p) (Ici b) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici b)
      (fun x _ => (h2 x).continuousAt.continuousWithinAt)
    intro x hx; rw [interior_Ici] at hx; rw [(h2 x).deriv]
    exact hpos_gt_b x hx
  -- `h'(x) → +∞` as `x → ∞` because `h'(x) = x - x₁ E[σ(...)] - λ ≥ x - x₁ - λ`!
  have hd_atTop : Tendsto (binExcessDeriv x₁ p) atTop atTop := by
    refine tendsto_atTop_mono (f := fun x => x - x₁ - binLambda x₁ p) (fun x => ?_) ?_
    · unfold binExcessDeriv
      have hsig : ∫ z, sigmoid (x₁ * (x - binCenter x₁ p + z)) ∂noise ≤ 1 := by
        have hint : Integrable (fun z => sigmoid (x₁ * (x - binCenter x₁ p + z))) noise :=
          Integrable.mono' (integrable_const (1 : ℝ))
            (continuous_sigmoid.comp (continuous_const.mul (continuous_const.add continuous_id))).aestronglyMeasurable
            (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (sigmoid_pos _).le]; exact sigmoid_le_one _)
        have := integral_mono hint (integrable_const (1 : ℝ)) (fun z => sigmoid_le_one _)
        simpa using this
      nlinarith
    · exact tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_id)
  -- Find `x_min > b` with `h'(x_min) = 0`!
  obtain ⟨U, hU⟩ := eventually_atTop.mp (hd_atTop.eventually (eventually_gt_atTop (1 : ℝ)))
  set U' := max (b + 1) U
  have hU'_gt_b : b < U' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hdU'_pos : 1 < binExcessDeriv x₁ p U' := hU U' (le_max_right _ _)
  have hcont1 : Continuous (binExcessDeriv x₁ p) :=
    continuous_iff_continuousAt.mpr fun x => (h2 x).continuousAt
  obtain ⟨xmin, ⟨hb_xmin, hxmin_U⟩, hxmin_eq⟩ := intermediate_value_Icc hU'_gt_b.le hcont1.continuousOn
    ⟨hdb_neg.le, by linarith⟩
  have hb_lt_xmin : b < xmin := lt_of_le_of_ne hb_xmin (fun h => by rw [← h] at hxmin_eq; linarith)
  -- On `[b, xmin]`, `h' ≤ 0` (strictly `< 0` on `[b, xmin)`), so `h` decreases strictly and `< 0`!
  have hanti_b_xmin : StrictAntiOn (binExcess x₁ p) (Icc b xmin) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc b xmin)
      (fun x _ => (h1 x).continuousAt.continuousWithinAt)
    intro x hx; rw [interior_Icc] at hx; rw [(h1 x).deriv, ← hxmin_eq]
    exact hmono_d_b (mem_Ici.mpr hx.1.le) (mem_Ici.mpr hb_xmin) hx.2
  have hneg_b_xmin : ∀ x ∈ Icc b xmin, binExcess x₁ p x < 0 := fun x hx => by
    rcases eq_or_lt_of_le hx.1 with rfl | hgt
    · exact hneg_x1b b ⟨hx1_lt_b, le_rfl⟩
    · exact (hanti_b_xmin ⟨le_rfl, hb_xmin⟩ hx hgt).trans (hneg_x1b b ⟨hx1_lt_b, le_rfl⟩)
  -- On `[xmin, ∞)`, `h' > 0` on `(xmin, ∞)`, so `h` is strictly increasing, and `h(x) ≥ h(U') + (x - U') → +∞`!
  have hmono_xmin : StrictMonoOn (binExcess x₁ p) (Ici xmin) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici xmin)
      (fun x _ => (h1 x).continuousAt.continuousWithinAt)
    intro x hx; rw [interior_Ici] at hx; rw [(h1 x).deriv, ← hxmin_eq]
    exact hmono_d_b (mem_Ici.mpr hb_xmin) (mem_Ici.mpr (hb_xmin.trans (mem_Ioi.mp hx).le)) (mem_Ioi.mp hx)
  -- For `x ≥ U'`, `h'(t) ≥ h'(U') > 1`, so `h(x) - h(U') ≥ 1 * (x - U')`!
  have h_large : ∃ V > U', 0 < binExcess x₁ p V := by
    set V := U' + max 1 (|binExcess x₁ p U'| + 1)
    have hV_gt : U' < V := by
      have : 1 ≤ max 1 (|binExcess x₁ p U'| + 1) := le_max_left _ _
      linarith
    refine ⟨V, hV_gt, ?_⟩
    obtain ⟨ξ, ⟨hξ1, hξ2⟩, hξeq⟩ := exists_deriv_eq_slope (binExcess x₁ p) hV_gt
      (fun x _ => (h1 x).continuousAt.continuousWithinAt)
      (fun x _ => (h1 x).differentiableAt.differentiableWithinAt)
    rw [(h1 ξ).deriv] at hξeq
    have hdξ : 1 ≤ binExcessDeriv x₁ p ξ :=
      hdU'_pos.le.trans ((hmono_d_b.monotoneOn (mem_Ici.mpr hU'_gt_b.le)
        (mem_Ici.mpr (hU'_gt_b.le.trans hξ1.le)) hξ1.le))
    have hdiff : binExcess x₁ p V - binExcess x₁ p U' = binExcessDeriv x₁ p ξ * (V - U') := by
      rw [hξeq, div_mul_cancel₀ _ (by linarith)]
    have hVU : |binExcess x₁ p U'| + 1 ≤ V - U' := by
      have := le_max_right (1 : ℝ) (|binExcess x₁ p U'| + 1); linarith
    have hprod : |binExcess x₁ p U'| + 1 ≤ binExcessDeriv x₁ p ξ * (V - U') := by
      nlinarith [abs_nonneg (binExcess x₁ p U')]
    linarith [neg_abs_le (binExcess x₁ p U')]
  obtain ⟨V, hV_gt_U, hV_pos⟩ := h_large
  have hxmin_lt_V : xmin < V := hxmin_U.trans_lt hV_gt_U
  have hcont0 : Continuous (binExcess x₁ p) :=
    continuous_iff_continuousAt.mpr fun x => (h1 x).continuousAt
  obtain ⟨x₂, ⟨hxmin_x2, hx2_V⟩, hx2_eq⟩ := intermediate_value_Icc hxmin_lt_V.le hcont0.continuousOn
    ⟨(hneg_b_xmin xmin ⟨hb_xmin, le_rfl⟩).le, hV_pos.le⟩
  have hxmin_lt_x2 : xmin < x₂ :=
    lt_of_le_of_ne hxmin_x2 (fun h => by rw [← h] at hx2_eq; linarith [hneg_b_xmin xmin ⟨hb_xmin, le_rfl⟩])
  have hx1_lt_x2 : x₁ < x₂ := hx1_lt_b.trans (hb_lt_xmin.trans hxmin_lt_x2)
  refine ⟨hneg_0x1, x₂, hx1_lt_x2, ?_, hx2_eq, ?_, ?_⟩
  · intro x hx
    rcases le_or_gt x b with hxb | hbx
    · exact hneg_x1b x ⟨hx.1, hxb⟩
    · rcases le_or_gt x xmin with hxm | hmx
      · exact hneg_b_xmin x ⟨hbx.le, hxm⟩
      · rw [← hx2_eq]
        exact hmono_xmin (mem_Ici.mpr hmx.le) (mem_Ici.mpr hxmin_x2) hx.2
  · rw [← hxmin_eq]
    exact hmono_d_b (mem_Ici.mpr hb_xmin) (mem_Ici.mpr (hb_xmin.trans hxmin_x2)) hxmin_lt_x2
  · intro x hx
    rw [← hx2_eq]
    exact hmono_xmin (mem_Ici.mpr hxmin_x2) (mem_Ici.mpr (hxmin_x2.trans hx.le)) hx

/-- **Theorem 2(1) (Peak-inactive binary plateau and non-concavity of capacity in `A`).** -/
theorem plateau_criterion {x₁ p : ℝ} (hx₁ : 0 < x₁) (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hd1 : binExcessDeriv x₁ p x₁ = 0) (hd2 : binExcessDeriv2 x₁ p x₁ < 0) :
    ∃ x₂ > x₁,
      (∀ A ∈ Icc x₁ x₂, IsUniqueOptimal (Icc 0 A) (p * x₁) (twoLevel x₁ p)) ∧
      (∀ A ∈ Ioo x₁ x₂, twoLevel x₁ p {A} = 0) ∧
      (∀ A > x₂, info (twoLevel x₁ p) < capPeak A (p * x₁)) ∧
      ¬ ConcaveOn ℝ (Ici (2 * (p * x₁))) (fun A => (capPeak A (p * x₁)).toReal) := by
  have hp_lt1 : p < 1 := by linarith
  obtain ⟨hneg_0x1, x₂, hx1_lt_x2, hneg_x1x2, hx2_eq, _, hpos_gt_x2⟩ :=
    plateau_excess_sign hx₁ hp0 hp1 hd1 hd2
  have ha : 0 ≤ binInfoDens x₁ p 0 := binInfoDens_nonneg hp0.le hp_lt1 0
  have hl : 0 < binLambda x₁ p := binLambda_pos hx₁ hp0 hp1
  have hdens : dens (twoLevel x₁ p) = twoDensity x₁ p := funext (dens_twoLevel hp0.le hp_lt1.le)
  have huniq : ∀ A ∈ Icc x₁ x₂, IsUniqueOptimal (Icc 0 A) (p * x₁) (twoLevel x₁ p) := by
    intro A hA
    have hfeas : Feasible (Icc 0 A) (p * x₁) (twoLevel x₁ p) :=
      twoLevel_feasible hp0.le hp_lt1.le ⟨le_rfl, hx₁.le.trans hA.1⟩ ⟨hx₁.le, hA.1⟩ le_rfl
    have hle : ∀ x ∈ Icc 0 A, divergence (dens (twoLevel x₁ p)) x ≤
        binInfoDens x₁ p 0 + binLambda x₁ p * x := by
      intro x hx
      rw [hdens]
      have hex : binExcess x₁ p x ≤ 0 := by
        rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
        · rw [binExcess_zero]
        · rcases lt_trichotomy x x₁ with hlt | rfl | hgt
          · exact (hneg_0x1 x ⟨hx_pos, hlt⟩).le
          · rw [binExcess_at_x₁ hx₁.ne']
          · rcases lt_or_eq_of_le (hx.2.trans hA.2) with hlt2 | heq2
            · exact (hneg_x1x2 x ⟨hgt, hlt2⟩).le
            · rw [heq2, hx2_eq]
      have h1 : binInfoDens x₁ p x - binLambda x₁ p * x - binInfoDens x₁ p 0 ≤ 0 := hex
      change binInfoDens x₁ p x ≤ binInfoDens x₁ p 0 + binLambda x₁ p * x
      linarith
    exact unique_optimal_of_affine (S := Icc 0 A) (fun _ hx => hx.1) hfeas ha hl.le hle
      (info_twoLevel_eq_affine hx₁ hp0.le hp_lt1)
  have hzero_mass : ∀ A ∈ Ioo x₁ x₂, twoLevel x₁ p {A} = 0 := by
    intro A hA
    unfold twoLevel
    simp only [Measure.coe_add, Pi.add_apply, Measure.coe_smul, Pi.smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton A),
      indicator_of_notMem (show (0 : ℝ) ∉ ({A} : Set ℝ) by simp; linarith [hA.1]),
      indicator_of_notMem (show x₁ ∉ ({A} : Set ℝ) by simp; linarith [hA.1]), smul_zero, add_zero]
  have hstrict_gt : ∀ A > x₂, info (twoLevel x₁ p) < capPeak A (p * x₁) := by
    intro A hA
    have hfeasA : Feasible (Icc 0 A) (p * x₁) (twoLevel x₁ p) :=
      twoLevel_feasible hp0.le hp_lt1.le ⟨le_rfl, hx₁.le.trans (hx1_lt_x2.le.trans hA.le)⟩
        ⟨hx₁.le, hx1_lt_x2.le.trans hA.le⟩ le_rfl
    have hle : info (twoLevel x₁ p) ≤ capPeak A (p * x₁) := info_le_capacityOn hfeasA
    refine lt_of_le_of_ne hle fun heq => ?_
    -- Contradict `kkt_necessary` using `Q = twoLevel A (p * x₁ / A)`!
    have hA0 : 0 < A := hx₁.trans (hx1_lt_x2.trans hA)
    set q := p * x₁ / A
    have hq0 : 0 < q := div_pos (mul_pos hp0 hx₁) hA0
    have hq1 : q < 1 := (div_lt_one hA0).mpr (by nlinarith [hx1_lt_x2, hA])
    have hQfeas : Feasible (Icc 0 A) (p * x₁) (twoLevel A q) :=
      twoLevel_feasible hq0.le hq1.le ⟨le_rfl, hA0.le⟩ ⟨hA0.le, le_rfl⟩
        (by simp only [q]; rw [div_mul_cancel₀ _ hA0.ne'])
    have hkkt := kkt_necessary hfeasA hQfeas heq.ge
      (by rw [heq]; exact capPeak_ne_top A (p * x₁))
    rw [twoLevel_lintegral, hdens, info_twoLevel_eq_affine hx₁ hp0.le hp_lt1] at hkkt
    have h0 : 0 ≤ divergence (twoDensity x₁ p) 0 := binInfoDens_nonneg hp0.le hp_lt1 0
    have hA_nn : 0 ≤ divergence (twoDensity x₁ p) A := binInfoDens_nonneg hp0.le hp_lt1 A
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hq0.le,
      ← ENNReal.ofReal_add (mul_nonneg (by linarith) h0) (mul_nonneg hq0.le hA_nn)] at hkkt
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by
      have h0' : 0 ≤ binInfoDens x₁ p 0 := h0
      nlinarith [mul_pos hp0 hx₁])).mp hkkt
    have hqA : q * A = p * x₁ := div_mul_cancel₀ _ hA0.ne'
    have hposA : 0 < binExcess x₁ p A := hpos_gt_x2 A hA
    have hdiff : q * binExcess x₁ p A ≤ 0 := by
      unfold binExcess binInfoDens at *
      have h1 : (1 - q) * divergence (twoDensity x₁ p) 0 + q * divergence (twoDensity x₁ p) A ≤
          divergence (twoDensity x₁ p) 0 + binLambda x₁ p * (q * A) := by rw [hqA]; exact hreal
      nlinarith
    linarith [mul_pos hq0 hposA]
  have hnot_conc : ¬ ConcaveOn ℝ (Ici (2 * (p * x₁))) (fun A => (capPeak A (p * x₁)).toReal) := by
    intro hconc
    have hx1_ge : 2 * (p * x₁) ≤ x₁ := by nlinarith
    have hx1_mem : x₁ ∈ Ici (2 * (p * x₁)) := hx1_ge
    have hA3_mem : x₂ + 1 ∈ Ici (2 * (p * x₁)) := by
      show 2 * (p * x₁) ≤ x₂ + 1; linarith [hx1_ge, hx1_lt_x2]
    set t := (x₂ - x₁) / (x₂ + 1 - x₁)
    have hden_pos : 0 < x₂ + 1 - x₁ := by linarith
    have ht0 : 0 < t := div_pos (by linarith) hden_pos
    have ht1 : t < 1 := (div_lt_one hden_pos).mpr (by linarith)
    have hcomb : (1 - t) * x₁ + t * (x₂ + 1) = x₂ := by
      simp only [t]; field_simp [hden_pos.ne']; ring
    have hineq := hconc.2 hx1_mem hA3_mem (sub_nonneg.mpr ht1.le) ht0.le (by ring)
    simp only [smul_eq_mul] at hineq
    rw [hcomb] at hineq
    have hc1 : capPeak x₁ (p * x₁) = info (twoLevel x₁ p) := (huniq x₁ ⟨le_rfl, hx1_lt_x2.le⟩).2.1.symm
    have hc2 : capPeak x₂ (p * x₁) = info (twoLevel x₁ p) := (huniq x₂ ⟨hx1_lt_x2.le, le_rfl⟩).2.1.symm
    have hlt3 : (info (twoLevel x₁ p)).toReal < (capPeak (x₂ + 1) (p * x₁)).toReal :=
      ENNReal.toReal_strict_mono (capPeak_ne_top (x₂ + 1) (p * x₁)) (hstrict_gt (x₂ + 1) (by linarith))
    rw [hc1, hc2] at hineq
    nlinarith
  exact ⟨x₂, hx1_lt_x2, huniq, hzero_mass, hstrict_gt, hnot_conc⟩

end InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
