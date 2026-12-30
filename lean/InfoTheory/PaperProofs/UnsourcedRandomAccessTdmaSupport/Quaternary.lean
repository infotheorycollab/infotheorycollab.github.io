import InfoTheory.PaperProofs.UnsourcedRandomAccessTdmaSupport.Lifted

/-! Four points in a plane are never optimal: exact critical densities for up to four messages. -/

namespace InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
open MeasureTheory ProbabilityTheory Real InnerProductSpace Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

local notation "φ" => gaussianPDFReal 0 1

lemma pdf_eq (x : ℝ) : φ x = φ 0 * exp (-(x ^ 2 / 2)) := by
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]; rw [mul_assoc, ← exp_add]; congr 2; ring

lemma continuous_pdf : Continuous φ := by
  have : φ = fun x => φ 0 * exp (-(x ^ 2 / 2)) := funext pdf_eq
  rw [this]; fun_prop

lemma Phi_upper {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : Phi y - Phi x ≤ φ x * (y - x) := by
  rw [Phi_sub h]
  calc _ ≤ ∫ _t in Set.Ioc x y, φ x := setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
        (integrableOn_const (by simp)) measurableSet_Ioc fun t ht => by
          rw [pdf_eq t, pdf_eq x]
          have := (pdf_pos 0).le
          gcongr; exact ht.1.le
    _ = _ := by rw [setIntegral_const, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]; simp [mul_comm]

/-- Rescaled gain density. -/
noncomputable def rs (b h : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  φ (h * p.1) * (exp (b * |h * p.1| + b * |p.2.1| + h * p.2.2 - (b ^ 2 + h ^ 2 / 2)) *
    if |h * p.1| < |p.2.1| then max 0 (-(2 * b * |p.1|) - 2 * p.2.2) else 0)

lemma measurable_rs (b h : ℝ) : Measurable (rs b h) := by
  unfold rs
  refine (continuous_pdf.measurable.comp (by fun_prop)).mul (Measurable.mul (by fun_prop) ?_)
  exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const

lemma gk_scale (b : ℝ) {h : ℝ} (hh : 0 < h) (s : ℝ) (q : ℝ × ℝ) :
    φ (h * s) * gk b h (h * s) q.1 q.2 = h * rs b h (s, q) := by
  have e : max 0 (-(2 * b * |h * s|) - 2 * h * q.2) = h * max 0 (-(2 * b * |s|) - 2 * q.2) := by
    rw [mul_max_of_nonneg _ _ hh.le, mul_zero, abs_mul, abs_of_pos hh]; congr 1; ring
  simp only [gk, rs]
  split_ifs
  · rw [e]; ring
  · ring

/-- Gaussian integral in one coordinate after rescaling it. -/
lemma lintegral_scale {h : ℝ} (hh : 0 < h) {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G x ∂g₁ = ENNReal.ofReal h * ∫⁻ s, ENNReal.ofReal (φ (h * s)) * G (h * s) := by
  have hm : Measurable fun x => gaussianPDF 0 1 x * G x := (measurable_gaussianPDF 0 1).mul hG
  have h1 : ∫⁻ x, G x ∂g₁ = ∫⁻ x, gaussianPDF 0 1 x * G x := by
    rw [g₁, gaussianReal_of_var_ne_zero _ one_ne_zero, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hG]
    rfl
  rw [h1]
  conv_lhs => rw [← Real.smul_map_volume_mul_left hh.ne', lintegral_smul_measure, lintegral_map hm (measurable_const_mul h),
    abs_of_pos hh, smul_eq_mul]
  rfl

attribute [local irreducible] gk rs gaussianPDFReal

lemma gain_scale (b : ℝ) {h : ℝ} (hh : 0 < h) :
    gain b h = ENNReal.ofReal (h ^ 2) * ∫⁻ p, ENNReal.ofReal (rs b h p) ∂(volume : Measure ℝ).prod (g₁.prod g₁) := by
  have hg : Measurable fun p : ℝ × ℝ × ℝ => ENNReal.ofReal (gk b h p.1 p.2.1 p.2.2) := (measurable_gk b h).ennreal_ofReal
  have hr : Measurable fun p => ENNReal.ofReal (rs b h p) := (measurable_rs b h).ennreal_ofReal
  have hG : Measurable fun x => ∫⁻ q, ENNReal.ofReal (gk b h x q.1 q.2) ∂g₁.prod g₁ := Measurable.lintegral_prod_right' hg
  rw [gain, lintegral_prod _ hg.aemeasurable, lintegral_scale hh hG, lintegral_prod _ hr.aemeasurable, sq,
    ENNReal.ofReal_mul hh.le, mul_assoc]
  congr 1
  rw [← lintegral_const_mul _ (Measurable.lintegral_prod_right' hr)]
  refine lintegral_congr fun s => ?_
  have ms : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (gk b h (h * s) q.1 q.2) :=
    hg.comp (show Measurable fun q : ℝ × ℝ => (h * s, q.1, q.2) by fun_prop)
  have ms' : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (rs b h (s, q)) := hr.comp measurable_prodMk_left
  rw [← lintegral_const_mul _ ms, ← lintegral_const_mul _ ms']
  refine lintegral_congr fun q => ?_
  rw [← ENNReal.ofReal_mul (pdf_pos _).le, ← ENNReal.ofReal_mul hh.le, gk_scale b hh]

attribute [local semireducible] gk rs

/-- Limit profile of the gain. -/
noncomputable def prof (r : ℝ) (p : ℝ × ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (φ r) * ((if p.2.1 = 0 then 0 else ENNReal.ofReal (exp (r * |p.2.1| - r ^ 2 / 2))) *
    ENNReal.ofReal (max 0 (-(2 * r * |p.1|) - 2 * p.2.2)))

lemma meas_y (r : ℝ) : Measurable fun y : ℝ => if y = 0 then (0:ℝ≥0∞) else ENNReal.ofReal (exp (r * |y| - r ^ 2 / 2)) :=
  Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

lemma int_y {r : ℝ} (hr : 0 < r) :
    ∫⁻ y, (if y = 0 then (0:ℝ≥0∞) else ENNReal.ofReal (exp (r * |y| - r ^ 2 / 2))) ∂g₁ = ENNReal.ofReal (2 * Phi r) := by
  rw [← lintegral_fold hr.le]
  haveI : NullSingletonClass g₁ := nullSingletonClass_gaussianReal one_ne_zero
  refine lintegral_congr_ae ?_
  have : ∀ᵐ y ∂g₁, y ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [this] with y hy
  rw [if_neg hy]

lemma meas_t (r : ℝ) : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (max 0 (-(2 * r * |q.1|) - 2 * q.2)) := by fun_prop

lemma int_t {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (1 / r) ≤ ∫⁻ s : ℝ, ∫⁻ t, ENNReal.ofReal (max 0 (-(2 * r * |s|) - 2 * t)) ∂g₁ := by
  have h := lintegral_lintegral_swap (μ := (volume : Measure ℝ)) (ν := g₁)
    (f := fun s t => ENNReal.ofReal (max 0 (-(2 * r * |s|) - 2 * t))) (meas_t r).aemeasurable
  rw [h, ← lintegral_half_sq hr]
  exact lintegral_mono fun t => lintegral_tent hr t

/-- Splitting of the profile integral. -/
lemma int_split (c : ℝ≥0∞) {a : ℝ → ℝ≥0∞} (ha : Measurable a) {T : ℝ × ℝ → ℝ≥0∞} (hT : Measurable T) :
    ∫⁻ p, c * (a p.2.1 * T (p.1, p.2.2)) ∂(volume : Measure ℝ).prod (g₁.prod g₁) = c * ((∫⁻ y, a y ∂g₁) * ∫⁻ s : ℝ, ∫⁻ t, T (s, t) ∂g₁) := by
  have hp : Measurable fun p : ℝ × ℝ × ℝ => a p.2.1 * T (p.1, p.2.2) := (ha.comp (by fun_prop)).mul
    (hT.comp (show Measurable fun p : ℝ × ℝ × ℝ => (p.1, p.2.2) by fun_prop))
  rw [lintegral_const_mul _ hp, lintegral_prod _ hp.aemeasurable, ← lintegral_const_mul _ (Measurable.lintegral_prod_right' hT)]
  congr 1
  refine lintegral_congr fun s => ?_
  exact lintegral_prod_mul ha.aemeasurable (hT.comp measurable_prodMk_left).aemeasurable

lemma prof_total {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (2 * Phi r * φ r / r) ≤ ∫⁻ p, prof r p ∂(volume : Measure ℝ).prod (g₁.prod g₁) := by
  have h := int_split (ENNReal.ofReal (φ r)) (meas_y r) (meas_t r)
  rw [int_y hr] at h
  have e : ∫⁻ p, prof r p ∂(volume : Measure ℝ).prod (g₁.prod g₁) = _ := h
  rw [e]
  calc ENNReal.ofReal (2 * Phi r * φ r / r) = ENNReal.ofReal (φ r) * (ENNReal.ofReal (2 * Phi r) * ENNReal.ofReal (1 / r)) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg two_pos.le (Phi_nonneg r)), ← ENNReal.ofReal_mul (pdf_pos r).le]; congr 1; ring
    _ ≤ _ := by gcongr; exact int_t hr

/-- **Lifting alternate vertices of the square out of its plane strictly helps.** -/
theorem lift_beats {r : ℝ} (hr : 0 < r) : ∃ b h, 2 * b ^ 2 + h ^ 2 = 2 * r ^ 2 ∧ Phi r ^ 2 < Pc (lift4 b h) := by
  by_contra H; push Not at H
  let β : ℝ → ℝ := fun h => √(r ^ 2 - h ^ 2 / 2)
  have hβc : Continuous β := by simp only [β]; fun_prop
  have hβ0 : β 0 = r := by simp only [β]; rw [show r ^ 2 - 0 ^ 2 / 2 = r ^ 2 by ring, sqrt_sq hr.le]
  let K : ℝ → ℝ := fun h => 2 * Phi r * φ (β h) / (r + β h)
  have hΦ : 0 < Phi r := by
    have h1 := Phi_lower le_rfl hr.le le_rfl
    have h2 := mul_pos (pdf_pos r) (sub_pos.2 hr)
    linarith [Phi_nonneg 0]
  have hu : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h ∧ h < r := Ioo_mem_nhdsGT hr
  have hup : ∀ᶠ h in 𝓝[>] (0:ℝ), ∫⁻ p, ENNReal.ofReal (rs (β h) h p) ∂(volume : Measure ℝ).prod (g₁.prod g₁) ≤ ENNReal.ofReal (K h) := by
    filter_upwards [hu] with h ⟨h0, h1⟩
    have hpos : 0 ≤ r ^ 2 - h ^ 2 / 2 := by nlinarith
    have hb2 : β h ^ 2 = r ^ 2 - h ^ 2 / 2 := sq_sqrt hpos
    have hb : 0 ≤ β h := sqrt_nonneg _
    have hbr : β h ≤ r := abs_le_of_sq_le_sq' (by rw [hb2]; nlinarith) hr.le |>.2
    have a1 := (lifted_lower hb h).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (H (β h) h (by rw [hb2]; ring)) four_pos.le))
    have a2 : 2 * gain (β h) h ≤ ENNReal.ofReal (4 * Phi r ^ 2 - (2 * Phi (β h)) ^ 2) := by
      rw [ENNReal.ofReal_sub _ (sq_nonneg _)]
      exact ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top a1
    have a3 : 4 * Phi r ^ 2 - (2 * Phi (β h)) ^ 2 ≤ 2 * h ^ 2 * K h := by
      have b1 := Phi_upper hb hbr
      have b2 := Phi_mono hbr
      have b3 := Phi_nonneg (β h)
      have b4 : r - β h = h ^ 2 / 2 / (r + β h) := by
        rw [eq_div_iff (by linarith)]; nlinarith
      calc 4 * Phi r ^ 2 - (2 * Phi (β h)) ^ 2 = 4 * (Phi r - Phi (β h)) * (Phi r + Phi (β h)) := by ring
        _ ≤ 4 * (φ (β h) * (r - β h)) * (2 * Phi r) := by
          have := (pdf_pos (β h)).le
          have : 0 ≤ r - β h := by linarith
          gcongr
          linarith
        _ = 2 * h ^ 2 * K h := by rw [b4]; simp only [K]; ring
    have a4 := a2.trans (ENNReal.ofReal_le_ofReal a3)
    rw [gain_scale _ h0, mul_assoc 2, ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_mul (sq_nonneg h), ENNReal.ofReal_ofNat,
      ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top] at a4
    exact a4
  have hK : Tendsto K (𝓝[>] 0) (𝓝 (Phi r * φ r / r)) := by
    have c1 : Continuous fun h => 2 * Phi r * φ (β h) := continuous_const.mul (continuous_pdf.comp hβc)
    have c2 : Continuous fun h => r + β h := continuous_const.add hβc
    have hne : r + β 0 ≠ 0 := by rw [hβ0]; linarith
    have hc : ContinuousAt K 0 := ContinuousAt.div (f := fun h => 2 * Phi r * φ (β h)) (g := fun h => r + β h)
      c1.continuousAt c2.continuousAt hne
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have e : K 0 = Phi r * φ r / r := by simp only [K]; rw [hβ0]; field_simp; ring
    rwa [e] at this
  have hfat := lintegral_liminf_le (μ := (volume : Measure ℝ).prod (g₁.prod g₁)) (u := 𝓝[>] (0:ℝ))
    (f := fun h p => ENNReal.ofReal (rs (β h) h p)) fun h => (measurable_rs _ _).ennreal_ofReal
  have hle : ∫⁻ p, prof r p ∂(volume : Measure ℝ).prod (g₁.prod g₁) ≤ ENNReal.ofReal (Phi r * φ r / r) := by
    refine (lintegral_mono fun p => ?_).trans (hfat.trans ((liminf_le_liminf hup).trans_eq
      ((ENNReal.continuous_ofReal.tendsto _).comp hK).liminf_eq))
    obtain ⟨s, y, t⟩ := p
    by_cases hy : y = 0
    · simp [prof, hy]
    have h1 : Tendsto (fun h => φ (h * s) * (exp (β h * |h * s| + β h * |y| + h * t - (β h ^ 2 + h ^ 2 / 2)) *
        max 0 (-(2 * β h * |s|) - 2 * t))) (𝓝[>] 0) (𝓝 (φ r * (exp (r * |y| - r ^ 2 / 2) * max 0 (-(2 * r * |s|) - 2 * t)))) := by
      have hc : Continuous fun h => φ (h * s) * (exp (β h * |h * s| + β h * |y| + h * t - (β h ^ 2 + h ^ 2 / 2)) *
          max 0 (-(2 * β h * |s|) - 2 * t)) := (continuous_pdf.comp (by fun_prop)).mul (by fun_prop)
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      convert this using 2
      simp only [hβ0, zero_mul, abs_zero, mul_zero, zero_add, add_zero]
      rw [pdf_eq r, mul_assoc, ← mul_assoc (exp (-(r ^ 2 / 2))), ← exp_add]
      congr 3; ring
    have h2 : ∀ᶠ h in 𝓝[>] (0:ℝ), |h * s| < |y| := by
      have hc : Continuous fun h : ℝ => |h * s| := by fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      exact this.eventually_lt_const (by simpa using hy)
    have h3 : Tendsto (fun h => ENNReal.ofReal (rs (β h) h (s, y, t))) (𝓝[>] 0) (𝓝 (prof r (s, y, t))) := by
      have e : prof r (s, y, t) = ENNReal.ofReal (φ r * (exp (r * |y| - r ^ 2 / 2) * max 0 (-(2 * r * |s|) - 2 * t))) := by
        simp only [prof]
        rw [if_neg hy, ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (pdf_pos r).le]
      rw [e]
      refine ((ENNReal.continuous_ofReal.tendsto _).comp h1).congr' ?_
      filter_upwards [h2] with h hh
      simp only [Function.comp, rs, if_pos hh]
    exact h3.liminf_eq.ge
  have hfin := (prof_total hr).trans hle
  have hp : 0 < Phi r * φ r / r := by have := pdf_pos r; positivity
  rw [ENNReal.ofReal_le_ofReal_iff hp.le] at hfin
  have : 2 * Phi r * φ r / r = 2 * (Phi r * φ r / r) := by ring
  linarith

/-- Four optimal points span three dimensions. -/
theorem R1_four {A : ℝ} (hA : 0 < A) : R1 4 A = 3 := by
  refine le_antisymm (R1_le hA.le) ?_
  by_contra hlt; push Not at hlt
  obtain ⟨D, hinj, hD, hP⟩ := exists_low (M := 4) hA (by norm_num) (d := 2) (by norm_num) (by omega)
  have h := full_energy (M := 4) (by norm_num) (by norm_num) hinj hD hP.le
  set r := √(A / 2)
  have hr : 0 < r := sqrt_pos.2 (by linarith)
  have hr2 : 2 * r ^ 2 = A := by rw [sq_sqrt (by linarith)]; ring
  have h1 := (planar_le hr (D := D) fun m => (h m).trans hr2.symm).trans (Pc_sq4 hr.le)
  obtain ⟨b, t, hbt, h2⟩ := lift_beats hr
  have h3 : lift4 b t ∈ Ball 4 A := fun m => by
    show ‖lift4 b t m‖ ^ 2 ≤ A
    rw [norm_lift4, hbt, hr2]
  linarith [Pc_le_PcStar h3]

/-- **Exact critical densities `1`, `1/2`, `1/3` for two, three and four messages**, no cited input. -/
theorem threshold_small {M : ℕ} [NeZero M] (hM : 2 ≤ M) (hM4 : M ≤ 4) {ε A₀ : ℝ} (hε : 0 < ε) (hA₀ : 0 < A₀)
    (hP : PcStar M A₀ = 1 - ε) : ∀ μ > 0, limitEnergy M μ ε = ENNReal.ofReal A₀ ↔ μ ≤ 1 / ((M:ℝ) - 1) := by
  intro μ hμ
  have h := (threshold hM hε hA₀ hP).2 μ hμ
  have hR : R1 M A₀ = M - 1 := by
    interval_cases M
    · exact le_antisymm (R1_le hA₀.le) (one_le_R1 le_rfl hA₀)
    · exact R1_three hA₀
    · exact R1_four hA₀
  have hM1 : (0:ℝ) < M - 1 := by have : (2:ℝ) ≤ M := by exact_mod_cast hM
                                 linarith
  rw [hR, Nat.cast_sub (by omega), Nat.cast_one] at h
  rw [h, le_div_iff₀ hM1]

/-- For three or more messages a penalty is unavoidable above half a user per dimension. -/
theorem threshold_half {M : ℕ} [NeZero M] (hM : 3 ≤ M) {ε A₀ μ : ℝ} (hε : 0 < ε) (hA₀ : 0 < A₀)
    (hP : PcStar M A₀ = 1 - ε) (hμ : 1 / 2 < μ) : ENNReal.ofReal A₀ < limitEnergy M μ ε := by
  have h := threshold (by omega) hε hA₀ hP
  refine lt_of_le_of_ne (h.1 μ (by linarith)) fun e => ?_
  have h1 := (h.2 μ (by linarith)).1 e.symm
  have h2 : (2:ℝ) ≤ R1 M A₀ := by exact_mod_cast two_le_R1 hM hA₀
  nlinarith

end InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
