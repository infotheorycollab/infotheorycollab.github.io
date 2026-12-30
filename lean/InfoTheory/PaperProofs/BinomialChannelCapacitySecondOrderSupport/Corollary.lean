import InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrderSupport.Layer
import InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrderSupport.Kkt

/-! # Corollary 1: endpoint structure of the optimal prior, given the certified facts -/

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators Nat

namespace InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder

/-- The facts about the Poisson minimizer `σ` certified by interval arithmetic
(Proposition 3(b),(c)). They are numerical inputs, not proved in Lean. -/
structure CertifiedFacts (σ : Measure ℝ) (x₁ : ℝ) : Prop where
  mem : x₁ ∈ Ioo (2.4285 : ℝ) 2.4575
  pos : ∀ x : ℝ, 0 < x → x ≤ 5.6 → x ≠ x₁ → 0 < Gst σ x
  convex : ∀ x ∈ Icc (1.9 : ℝ) 2.9, 0 < iteratedDeriv 2 (Gst σ) x
  atom : 0 < σ {x₁}
  zero_mass : σ.real {0} ∈ Icc (0.947470 : ℝ) 0.948078

variable {π : ℕ → Measure ℝ} {σ : Measure ℝ}

/-- Every sequence of capacity-achieving priors has `σ_*` as its limit at both endpoints. -/
theorem exists_isLim :
    ∃ σs : Measure ℝ, MemM σs ∧ FF σs = BB ∧ ∀ π : ℕ → Measure ℝ,
      (∀ n : ℕ, 1 ≤ n → IsCapAch n (π n)) → IsLim π σs ∧ IsLim (fun n => refl (π n)) σs := by
  obtain ⟨_, hB1, σs, hσs, hF, _, hall⟩ := poisson_boundary_layer
  have hfin : FF σs ≠ ⊤ := by rw [hF]; exact (hB1.trans ENNReal.one_lt_top).ne
  refine ⟨σs, hσs, hF, fun π hπ => ?_⟩
  obtain ⟨hL, hR, ho, ho', _⟩ := hall π hπ
  refine ⟨⟨hπ, hσs, hfin, hL, ho⟩, ⟨fun n hn => isCapAch_refl hn (hπ n hn), hσs, hfin, ?_, ?_⟩⟩
  · simpa only [nuStar_refl, ← imR_eq] using hR
  · intro s
    refine (ho' s).congr' ?_
    filter_upwards [eventually_ge_atTop s] with n hn
    exact (aa_refl n (π n) hn).symm

/-! ### Localizing the support of the endpoint image -/

lemma imL_ae_support {n : ℕ} (hn : 1 ≤ n) (ν : Measure ℝ) {P : ℝ → Prop}
    (h : ∀ p ∈ ν.support, P (n * p)) : ∀ᵐ y ∂(imL n (nuStar n ν)), P y := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have he : MeasurableEmbedding fun p : ℝ => (n : ℝ) * p :=
    (Homeomorph.mulLeft₀ (n : ℝ) hn0).measurableEmbedding
  unfold imL nuStar
  rw [he.ae_map_iff]
  apply Measure.ae_smul_measure
  filter_upwards [ν.support_mem_ae] with p hp using h p hp

lemma imL_real_singleton {n : ℕ} (hn : 1 ≤ n) (ν : Measure ℝ) (p : ℝ) :
    (imL n (nuStar n ν)).real {(n : ℝ) * p} = Real.exp (Cap n) * ν.real {p} := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  unfold imL nuStar
  rw [measureReal_def, Measure.map_apply (measurable_scale n) (measurableSet_singleton _)]
  have : (fun p : ℝ => (n : ℝ) * p) ⁻¹' {(n : ℝ) * p} = {p} := by
    ext q; simp [hn0]
  rw [this, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]; rfl

/-- If `ψ` vanishes `ν`-almost everywhere off the point `a`, then `∫ ψ dν = ψ(a) ν{a}`. -/
lemma integral_eq_point {ν : Measure ℝ} {ψ : ℝ → ℝ} {a : ℝ}
    (h : ∀ᵐ y ∂ν, y ≠ a → ψ y = 0) : ∫ y, ψ y ∂ν = ν.real {a} * ψ a := by
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s := {a})
    (h.mono fun y hy hne => hy hne), integral_singleton, smul_eq_mul]

/-- Plateau function: `1` within `η` of `a`, `0` beyond `2η`. -/
noncomputable def plat (a η y : ℝ) : ℝ := max 0 (min 1 (2 - |y - a| / η))

lemma continuous_plat (a η : ℝ) : Continuous (plat a η) := by unfold plat; fun_prop

lemma plat_self (a η : ℝ) : plat a η a = 1 := by simp [plat]

lemma plat_eq_zero {a η y : ℝ} (hη : 0 < η) (h : 2 * η ≤ |y - a|) : plat a η y = 0 := by
  have : 2 ≤ |y - a| / η := by rw [le_div_iff₀ hη]; exact h
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

lemma plat_nonneg (a η y : ℝ) : 0 ≤ plat a η y := le_max_left _ _

lemma hasCompactSupport_plat {a η : ℝ} (hη : 0 < η) : HasCompactSupport (plat a η) := by
  refine HasCompactSupport.intro (isCompact_closedBall a (2 * η)) fun y hy => ?_
  rw [Metric.mem_closedBall, Real.dist_eq, not_le] at hy
  exact plat_eq_zero hη hy.le

lemma IsLim.support_near_zero (h : IsLim π σ) {x : ℝ}
    (hx : x ∈ σ.support) (h1 : x < c0) : x = 0 := by
  rcases (h.mem.support_nonneg hx).eq_or_lt with h0 | h0
  · exact h0.symm
  · exact absurd (h.Gst_eq_zero hx) (h.Gst_pos_near h0 h1).ne'

/-- `e^{C_n} π_n({0}) → σ_*({0})`. -/
theorem IsLim.zero_mass (h : IsLim π σ) :
    Tendsto (fun n => Real.exp (Cap n) * (π n).real {0}) atTop (𝓝 (σ.real {0})) := by
  have hc := c0_pos
  have hη : 0 < c0 / 2 := by positivity
  have h1 := h.left _ (continuous_plat 0 (c0 / 2)) (hasCompactSupport_plat hη)
  have e1 : ∫ y, plat 0 (c0 / 2) y ∂σ = σ.real {0} := by
    rw [integral_eq_point (a := 0), plat_self, mul_one]
    filter_upwards [σ.support_mem_ae] with y hy hne
    refine plat_eq_zero hη ?_
    rw [sub_zero, abs_of_nonneg (h.mem.support_nonneg hy)]
    by_contra hcon
    exact hne (h.support_near_zero hy (by linarith [not_le.1 hcon]))
  rw [e1] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [integral_eq_point (a := (n : ℝ) * 0), imL_real_singleton hn, mul_zero, plat_self, mul_one]
  refine imL_ae_support hn (π n) fun p hp hne => plat_eq_zero hη ?_
  have hp01 := (Gn_eq_zero hn (h.cap n hn) hp).1
  have h0 : 0 ≤ (n : ℝ) * p := mul_nonneg hn0.le hp01.1
  rw [sub_zero, abs_of_nonneg h0]
  by_contra hcon
  refine exclusion_left hn (h.cap n hn) hp ⟨lt_of_le_of_ne h0 fun h2 => hne ?_, ?_⟩
  · rw [← h2, mul_zero]
  · linarith [not_le.1 hcon]

/-- `√n π_n({0}) → σ_*({0}) √(2e/π)`. -/
theorem IsLim.zero_mass_sqrt (h : IsLim π σ) :
    Tendsto (fun n : ℕ => √(n : ℝ) * (π n).real {0}) atTop
      (𝓝 (σ.real {0} * √(2 * Real.exp 1 / Real.pi))) := by
  have hpi := Real.pi_pos
  set b := √(Real.pi / (2 * Real.exp 1)) with hb
  have hb0 : 0 < b := Real.sqrt_pos.2 (by positivity)
  have hsq : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => Real.exp (Cap n) / √(n : ℝ)) atTop (𝓝 b) := by
    have h2 := (exp_Cap_expansion.div_atTop hsq).add_const b
    rw [zero_add] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    rw [← hb]; field_simp; ring
  have h3 := h.zero_mass.div h1 hb0.ne'
  have e : σ.real {0} / b = σ.real {0} * √(2 * Real.exp 1 / Real.pi) := by
    have : √(2 * Real.exp 1 / Real.pi) = b⁻¹ := by
      rw [hb, ← Real.sqrt_inv]; congr 1; rw [inv_div]
    rw [this, div_eq_mul_inv]
  rw [e] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have := Real.exp_pos (Cap n)
  simp only [Pi.div_apply]
  field_simp

/-! ### The first positive support point -/

/-- For large `n` every rescaled support point in `(0,5.6]` is within `η` of `x₁`. -/
lemma IsLim.localize (h : IsLim π σ) {x₁ : ℝ}
    (hc : CertifiedFacts σ x₁) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ (π n).support, 0 < n * p → n * p ≤ 5.6 → |n * p - x₁| < η := by
  set K : Set ℝ := Icc c0 5.6 ∩ {x | η ≤ |x - x₁|} with hK
  have hKc : IsCompact K := isCompact_Icc.inter_right (isClosed_le (by fun_prop) (by fun_prop))
  have hKpos : ∀ x ∈ K, 0 < Gst σ x := by
    intro x hx
    refine hc.pos x (c0_pos.trans_le hx.1.1) hx.1.2 fun h0 => ?_
    have : η ≤ |x - x₁| := hx.2
    rw [h0, sub_self, abs_zero] at this; linarith
  obtain ⟨ε, hε, hKε⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, ε ≤ Gst σ x := by
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx => absurd hx (by rw [he]; exact notMem_empty x)⟩
    · obtain ⟨z, hz, hmin⟩ := hKc.exists_isMinOn hne
        (h.continuousOn_Gst.mono fun x hx => c0_pos.le.trans hx.1.1)
      exact ⟨Gst σ z, hKpos z hz, fun x hx => hmin hx⟩
  have hu := h.slack_unif (by norm_num : (0 : ℝ) ≤ 5.6)
  rw [Metric.tendstoUniformlyOn_iff] at hu
  filter_upwards [hu ε hε, eventually_ge_atTop 1] with n h1 hn p hp h2 h3
  by_contra hcon
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h4 : c0 ≤ n * p := by
    by_contra h5; exact exclusion_left hn (h.cap n hn) hp ⟨h2, not_le.1 h5⟩
  obtain ⟨hp01, hG⟩ := Gn_eq_zero hn (h.cap n hn) hp
  have h5 := h1 (n * p) ⟨h2.le, h3⟩
  rw [mul_div_cancel_left₀ _ hn0.ne', Cap_sub_kl hn (h.cap n hn) hp01, hG, Real.dist_eq,
    sub_zero] at h5
  have h6 := hKε (n * p) ⟨⟨h4, h3⟩, not_lt.1 hcon⟩
  linarith [le_abs_self (Gst σ (n * p))]

/-- For large `n` the slack is strictly convex on `[1.9,2.9]`, so it has at most one zero there. -/
lemma IsLim.unique_near (h : IsLim π σ) {x₁ : ℝ}
    (hc : CertifiedFacts σ x₁) : ∀ᶠ n : ℕ in atTop, ∀ p ∈ (π n).support, ∀ q ∈ (π n).support,
      n * p ∈ Icc (1.9 : ℝ) 2.9 → n * q ∈ Icc (1.9 : ℝ) 2.9 → p = q := by
  have hcont : ContinuousOn (iteratedDeriv 2 (Gst σ)) (Icc (1.9 : ℝ) 2.9) := by
    have h1 : AnalyticOnNhd ℝ (iteratedDeriv 2 (Gst σ)) (Ioi 0) := by
      rw [iteratedDeriv_eq_iterate]; exact h.analytic_Gst.iterated_deriv 2
    exact h1.continuousOn.mono fun x hx => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1.9) hx.1
  obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by norm_num)) hcont
  have hm := hc.convex z hz
  have hu := h.slack_deriv_unif 2 (a := 1.9) (b := 2.9) (by norm_num)
  rw [Metric.tendstoUniformlyOn_iff] at hu
  filter_upwards [hu _ hm, eventually_ge_atTop 6] with n h1 hn6 p hp q hq hpI hqI
  have hn : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn6' : (6 : ℝ) ≤ n := by exact_mod_cast hn6
  set slk : ℝ → ℝ := fun x => Cap n - kl n (x / n) (out n (π n)) with hsl
  have hslG : ∀ x ∈ Ioo (0 : ℝ) n, slk x = Gst σ x + (ern π σ n (x : ℂ)).re := fun x hx =>
    h.slack_eq hn hx.1.le hx.2
  have hsla : ∀ x ∈ Icc (1.9 : ℝ) 2.9, AnalyticAt ℝ slk x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1.9) hx.1
    have hxn : x < n := by linarith [hx.2]
    have hU : IsOpen (Metric.ball (0 : ℂ) n) := Metric.isOpen_ball
    have h2 := ((ern_differentiableOn h hn le_rfl).analyticOnNhd hU (x : ℂ) (by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hx0.le]; exact hxn)).re_ofReal
    refine ((h.analytic_Gst x hx0).add h2).congr ?_
    filter_upwards [Ioo_mem_nhds hx0 hxn] with y hy
    exact (hslG y hy).symm
  have hconv : StrictConvexOn ℝ (Icc (1.9 : ℝ) 2.9) slk := by
    refine strictConvexOn_of_deriv2_pos (convex_Icc _ _)
      (fun x hx => (hsla x hx).continuousAt.continuousWithinAt) fun x hx => ?_
    have hx' := interior_subset hx
    have h2 := h1 x hx'
    rw [Real.dist_eq] at h2
    have h3 := hmin hx'
    have h4 := (abs_lt.1 h2).2
    rw [← iteratedDeriv_eq_iterate]
    have h3' : iteratedDeriv 2 (Gst σ) z ≤ iteratedDeriv 2 (Gst σ) x := h3
    linarith
  have hzero : ∀ r ∈ (π n).support, slk (n * r) = 0 := by
    intro r hr
    obtain ⟨hr01, hG⟩ := Gn_eq_zero hn (h.cap n hn) hr
    simp only [hsl]
    rw [mul_div_cancel_left₀ _ hn0.ne', Cap_sub_kl hn (h.cap n hn) hr01, hG]
  have hnonneg : ∀ x ∈ Icc (1.9 : ℝ) 2.9, 0 ≤ slk x := by
    intro x hx
    have hx01 : x / n ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [hx.1]) hn0.le, (div_le_one hn0).2 (by linarith [hx.2])⟩
    simp only [hsl]
    rw [Cap_sub_kl hn (h.cap n hn) hx01]; exact Gn_nonneg hn (h.cap n hn) hx01
  by_contra hne
  have hne' : (n : ℝ) * p ≠ n * q := fun h0 => hne (mul_left_cancel₀ hn0.ne' h0)
  have h5 := hconv.2 hpI hqI hne' (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  rw [hzero p hp, hzero q hq] at h5
  have h6 := hnonneg _ ((convex_Icc (1.9 : ℝ) 2.9) hpI hqI (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  simp only [smul_eq_mul, mul_zero, add_zero] at h5 h6
  linarith

/-- Vague convergence sees atoms: near an atom of `σ` there are rescaled support points. -/
lemma IsLim.exists_near (h : IsLim π σ) {x₁ : ℝ} (ha : 0 < σ {x₁}) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ p ∈ (π n).support, |n * p - x₁| < 2 * η := by
  have hfin := h.mem.finite
  have h1 := h.left _ (continuous_plat x₁ η) (hasCompactSupport_plat hη)
  have h2 : 0 < ∫ y, plat x₁ η y ∂σ := by
    have hi : Integrable (plat x₁ η) σ :=
      (continuous_plat x₁ η).integrable_of_hasCompactSupport (hasCompactSupport_plat hη)
    rw [integral_pos_iff_support_of_nonneg (fun y => plat_nonneg _ _ y) hi]
    refine ha.trans_le (measure_mono ?_)
    rintro y rfl
    rw [Function.mem_support, plat_self]; exact one_ne_zero
  filter_upwards [h1.eventually (lt_mem_nhds h2), eventually_ge_atTop 1] with n h3 hn
  by_contra hcon
  push Not at hcon
  have : ∫ y, plat x₁ η y ∂(imL n (nuStar n (π n))) = 0 :=
    integral_eq_zero_of_ae (imL_ae_support hn (π n) fun p hp => plat_eq_zero hη (hcon p hp))
  linarith

/-- **Corollary 1**, left endpoint, given the certified facts. -/
theorem IsLim.first_atom (h : IsLim π σ) {x₁ : ℝ}
    (hc : CertifiedFacts σ x₁) :
    ∃ p : ℕ → ℝ,
      (∀ᶠ n : ℕ in atTop, p n ∈ (π n).support ∧ 0 < p n ∧ p n ≤ 5.6 / n ∧ 0 < (π n).real {p n} ∧
        ∀ q ∈ (π n).support, 0 < q → q ≤ 5.6 / n → q = p n) ∧
      Tendsto (fun n : ℕ => n * p n) atTop (𝓝 x₁) ∧
      Tendsto (fun n : ℕ => Real.exp (Cap n) * (π n).real {p n}) atTop (𝓝 (σ.real {x₁})) := by
  have hx1 := hc.mem.1
  have hx2 := hc.mem.2
  have hev : ∀ᶠ n : ℕ in atTop, ∃ p ∈ (π n).support, |n * p - x₁| < 0.1 := by
    have := h.exists_near hc.atom (η := 0.05) (by norm_num)
    exact this.mono fun n ⟨p, h1, h2⟩ => ⟨p, h1, by norm_num at h2 ⊢; exact h2⟩
  have hex : ∀ n : ℕ, ∃ p : ℝ, (∃ q ∈ (π n).support, |n * q - x₁| < 0.1) →
      p ∈ (π n).support ∧ |n * p - x₁| < 0.1 := by
    intro n
    by_cases hq : ∃ q ∈ (π n).support, |n * q - x₁| < 0.1
    · obtain ⟨q, h1, h2⟩ := hq; exact ⟨q, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose p hp using hex
  have hloc := h.localize hc (η := 0.1) (by norm_num)
  -- `p n` is the only support point in `(0, 5.6/n]`
  have hmain : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ p n ∈ (π n).support ∧ 0 < (n : ℝ) * p n ∧
      (n : ℝ) * p n ≤ 5.6 ∧ ∀ q ∈ (π n).support, 0 < (n : ℝ) * q → (n : ℝ) * q ≤ 5.6 → q = p n := by
    filter_upwards [hev, hloc, h.unique_near hc, eventually_ge_atTop 1] with n h1 h2 h3 hn
    obtain ⟨h4, h5⟩ := hp n h1
    have h6 := abs_lt.1 h5
    norm_num at h6
    refine ⟨hn, h4, by linarith [h6.1], by linarith [h6.2], fun q hq hq0 hq1 => ?_⟩
    have h7 := abs_lt.1 (h2 q hq hq0 hq1)
    norm_num at h7
    refine h3 q hq (p n) h4 ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> norm_num <;> linarith [h6.1, h6.2, h7.1, h7.2]
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 x₁) := by
    rw [Metric.tendsto_atTop']
    intro ε hε
    have := (hmain.and (h.localize hc hε))
    obtain ⟨N, hN⟩ := eventually_atTop.1 this
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨⟨_, a, b, c, _⟩, d⟩ := hN n hn.le
    rw [Real.dist_eq]; exact d _ a b c
  have hmass : Tendsto (fun n : ℕ => Real.exp (Cap n) * (π n).real {p n}) atTop
      (𝓝 (σ.real {x₁})) := by
    have hη : (0 : ℝ) < 1 := one_pos
    have h1 := h.left _ (continuous_plat x₁ 1) (hasCompactSupport_plat hη)
    have e1 : ∫ y, plat x₁ 1 y ∂σ = σ.real {x₁} := by
      rw [integral_eq_point (a := x₁), plat_self, mul_one]
      filter_upwards [σ.support_mem_ae] with y hy hne
      refine plat_eq_zero hη ?_
      by_contra hcon
      have h2 := abs_lt.1 (not_le.1 hcon)
      exact (hc.pos y (by linarith [h2.1]) (by norm_num; linarith [h2.2]) hne).ne'
        (h.Gst_eq_zero hy)
    rw [e1] at h1
    have h2 : Tendsto (fun n : ℕ => plat x₁ 1 (n * p n)) atTop (𝓝 1) := by
      have := ((continuous_plat x₁ 1).tendsto x₁).comp hlim
      rwa [plat_self] at this
    have h3 := h1.div h2 one_ne_zero
    rw [div_one] at h3
    refine h3.congr' ?_
    filter_upwards [hmain, h2.eventually (lt_mem_nhds zero_lt_one)] with n h4 h5
    obtain ⟨hn, _, _, _, huniq⟩ := h4
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h6 : ∫ y, plat x₁ 1 y ∂(imL n (nuStar n (π n))) =
        Real.exp (Cap n) * (π n).real {p n} * plat x₁ 1 (n * p n) := by
      rw [integral_eq_point (a := (n : ℝ) * p n), imL_real_singleton hn]
      refine imL_ae_support hn (π n) fun q hq hne => plat_eq_zero hη ?_
      by_contra hcon
      have h7 := abs_lt.1 (not_le.1 hcon)
      exact hne (by rw [huniq q hq (by linarith [h7.1]) (by norm_num; linarith [h7.2])])
    simp only [Pi.div_apply]
    rw [h6, mul_div_cancel_right₀ _ h5.ne']
  refine ⟨p, ?_, hlim, hmass⟩
  have hfin := h.mem.finite
  have hatom : 0 < σ.real {x₁} := ENNReal.toReal_pos hc.atom.ne' isCompact_singleton.measure_lt_top.ne
  filter_upwards [hmain, hmass.eventually (lt_mem_nhds hatom)] with n h1 h2
  obtain ⟨hn, a, b, c, d⟩ := h1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨a, (mul_pos_iff_of_pos_left hn0).1 b, by rw [le_div_iff₀ hn0]; linarith,
    (mul_pos_iff_of_pos_left (Real.exp_pos _)).1 h2, fun q hq h3 h4 =>
    d q hq (mul_pos hn0 h3) ?_⟩
  rw [le_div_iff₀ hn0] at h4; linarith

lemma sqrt_two_e_div_pi : (1.315489 : ℝ) ≤ √(2 * Real.exp 1 / Real.pi) ∧
    √(2 * Real.exp 1 / Real.pi) ≤ 1.31549 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have h3 := Real.pi_gt_d6
  have h4 := Real.pi_lt_d6
  have hpi := Real.pi_pos
  constructor
  · apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hpi]; nlinarith
  · rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ hpi]; nlinarith

/-- **Corollary 1 (endpoint structure)**, given the certified facts of Proposition 3 for the
minimizer `σ_*`. The conclusion holds for every sequence of capacity-achieving priors and, applied
to the reflected priors, at both endpoints. -/
theorem endpoint_structure
    (hcert : ∃ x₁ : ℝ, ∀ σ : Measure ℝ, MemM σ → FF σ = BB → CertifiedFacts σ x₁) :
    ∃ σs : Measure ℝ, MemM σs ∧ FF σs = BB ∧ ∃ x₁ ∈ Ioo (2.4285 : ℝ) 2.4575,
      0 < σs.real {x₁} ∧ σs.real {0} ∈ Icc (0.947470 : ℝ) 0.948078 ∧
      σs.real {0} * √(2 * Real.exp 1 / Real.pi) ∈ Icc (1.24638 : ℝ) 1.24719 ∧
      ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ π : ℕ → Measure ℝ, (∀ n : ℕ, 1 ≤ n → IsCapAch n (π n)) →
        ∀ π' : ℕ → Measure ℝ, (π' = π ∨ π' = fun n => refl (π n)) →
          (∀ n : ℕ, 1 ≤ n → ∀ p ∈ (π' n).support, ¬(0 < p ∧ p < c₀ / n)) ∧
          (∃ p : ℕ → ℝ,
            (∀ᶠ n : ℕ in atTop, p n ∈ (π' n).support ∧ 0 < p n ∧ p n ≤ 5.6 / n ∧
              0 < (π' n).real {p n} ∧
              ∀ q ∈ (π' n).support, 0 < q → q ≤ 5.6 / n → q = p n) ∧
            Tendsto (fun n : ℕ => n * p n) atTop (𝓝 x₁) ∧
            Tendsto (fun n : ℕ => Real.exp (Cap n) * (π' n).real {p n}) atTop
              (𝓝 (σs.real {x₁}))) ∧
          Tendsto (fun n => Real.exp (Cap n) * (π' n).real {0}) atTop (𝓝 (σs.real {0})) ∧
          Tendsto (fun n : ℕ => √(n : ℝ) * (π' n).real {0}) atTop
            (𝓝 (σs.real {0} * √(2 * Real.exp 1 / Real.pi))) := by
  obtain ⟨σs, hσs, hF, hall⟩ := exists_isLim
  obtain ⟨x₁, hx₁⟩ := hcert
  have hc := hx₁ σs hσs hF
  have hfin := hσs.finite
  have hw := hc.zero_mass
  obtain ⟨hs1, hs2⟩ := sqrt_two_e_div_pi
  refine ⟨σs, hσs, hF, x₁, hc.mem,
    ENNReal.toReal_pos hc.atom.ne' isCompact_singleton.measure_lt_top.ne, hw, ⟨?_, ?_⟩,
    c0, c0_pos, fun π hπ π' hπ' => ?_⟩
  · have := hw.1; norm_num at this hs1 ⊢; nlinarith
  · have := hw.2; have h0 := hw.1; norm_num at this h0 hs2 hs1 ⊢; nlinarith
  · have key : ∀ π' : ℕ → Measure ℝ, IsLim π' σs → _ := fun π' h =>
      (⟨fun n hn p hp hpc => exclusion_left hn (h.cap n hn) hp (by
          have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
          exact ⟨mul_pos hn0 hpc.1, by have := (lt_div_iff₀ hn0).1 hpc.2; linarith⟩),
        h.first_atom hc, h.zero_mass, h.zero_mass_sqrt⟩ :
        (∀ n : ℕ, 1 ≤ n → ∀ p ∈ (π' n).support, ¬(0 < p ∧ p < c0 / n)) ∧ _ ∧ _ ∧ _)
    obtain ⟨h1, h2⟩ := hall π hπ
    rcases hπ' with rfl | rfl
    · exact key _ h1
    · exact key _ h2

/-! ### Enclosure of `κ` -/

/-- Theorem 1, numerical part: the certified enclosures of `B` and `∑_s (d_s - q_s)` give the
printed enclosure of `κ`. -/
theorem kappa_enclosure (hB : BB.toReal ∈ Icc (0.057634956761 : ℝ) 0.057635058971)
    (hE : ∑' s : ℕ, (dd s - qq s) ∈ Icc (0.54761038488 : ℝ) 0.54761038631) :
    kappa ∈ Icc (1.289114545 : ℝ) 1.289114818 := by
  obtain ⟨h1, h2⟩ := abs_le.1 Real.exp_one_near_20
  have h3 := Real.pi_gt_d20
  have h4 := Real.pi_lt_d20
  have hpi := Real.pi_pos
  have a : (2.6309784939 : ℝ) ≤ √(8 * Real.exp 1 / Real.pi) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hpi]; norm_num at h1 h3 h4 ⊢; linarith
  have b : √(8 * Real.exp 1 / Real.pi) ≤ (2.6309784940 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ hpi]; norm_num at h2 h3 h4 ⊢; linarith
  obtain ⟨b1, b2⟩ := hB
  obtain ⟨e1, e2⟩ := hE
  unfold kappa
  set s := √(8 * Real.exp 1 / Real.pi)
  set y := ∑' s : ℕ, (dd s - qq s) - BB.toReal with hy
  have y1 : (0.54761038488 - 0.057635058971 : ℝ) ≤ y := by rw [hy]; linarith
  have y2 : y ≤ (0.54761038631 - 0.057634956761 : ℝ) := by rw [hy]; linarith
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  constructor
  · calc (1.289114545 : ℝ) ≤ 2.6309784939 * (0.54761038488 - 0.057635058971) := by norm_num
      _ ≤ s * y := mul_le_mul a y1 (by norm_num) s0
  · calc s * y ≤ 2.6309784940 * (0.54761038631 - 0.057634956761) :=
          mul_le_mul b y2 (le_trans (by norm_num) y1) (by norm_num)
      _ ≤ 1.289114818 := by norm_num

end InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder
