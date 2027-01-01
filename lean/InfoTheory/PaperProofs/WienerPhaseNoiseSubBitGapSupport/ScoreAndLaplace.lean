import InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGapSupport.CitedInputs

/-!
# Score-Projected MMSE Lower Bounds, Laplace Endpoint Principle, and Sharp `erfcx`

Formalizes:
- **Lemma 3** (`lemma3a_laplace_endpoint`, `lemma3b_shifted_geom_mean`, `lemma3c_erfcx_sharp`):
  (a) Laplace endpoint principle for `h(s) = ℓ_b(s) - ln(s + a)` (`a > b ≥ 0`),
  (b) strict monotonicity and strict concavity of `f(b) = exp(ℓ_b(0)) = b exp(e^b E_1(b))`,
  (c) sharp `erfcx` inequality `erfcx(x) ≤ (1 + k x)⁻¹` for all `x ≥ 0` (proved from first
      principles via the Gaussian integral and calculus).
- **Proposition 1** (`proposition1a_score_projection`, `proposition1b_uniform_phase`,
  `proposition1c_circular_comparison`):
  (a) exact Schur-complement identity, `wt_den t z > 0`, `0 < w_t(z) ≤ 1/2`, and
      `K_t'(s) ≥ z + z² w_t(z)`,
  (b) uniform-phase `J'(s) ≥ (1+2s)/(4s²+3s+1) ≥ 1/(1+2s)` and
      `J(s) ≥ ½ ln(1+2s) ≥ ½ ℓ_0(s) + γ/2`,
  (c) monotonicity of `K_t(s)` in `t`, `K_v(s) - K_t(s) ≤ ½ ln(v/t)`, and
      `K_t(s) ≥ J(s) - D_KL(g_t ‖ Unif(𝕋))`.
-/

noncomputable section

open MeasureTheory Filter Topology Real
open scoped BigOperators

namespace InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGap

/-! ### Lemma 3(c): Sharp `erfcx` Inequality (First-Principles Proof) -/

/-- `∫_{t > 0} exp(-t²) dt = √π / 2`. -/
lemma integral_Ioi_zero_exp_neg_sq :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2)) = Real.sqrt Real.pi / 2 := by
  have h := integral_gaussian_Ioi (1 : ℝ)
  simpa using h

/-- `erfc 0 = 1`. -/
theorem erfc_zero : erfc 0 = 1 := by
  unfold erfc
  rw [integral_Ioi_zero_exp_neg_sq]
  have hsq : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  field_simp [hsq]

/-- `erfc x > 0` for all `x : ℝ`. -/
theorem erfc_pos (x : ℝ) : 0 < erfc x := by
  unfold erfc
  refine mul_pos (by positivity) ?_
  have hint_all : Integrable (fun t : ℝ => Real.exp (-(t ^ 2))) volume := by
    simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  let M : ℝ := max (|x|) (|x + 1|)
  have hsub : Set.Ioc x (x + 1) ⊆ Set.Ioi x := fun t ht => ht.1
  have h1 : ∫ t in Set.Ioc x (x + 1), Real.exp (-(M ^ 2)) ≤
      ∫ t in Set.Ioc x (x + 1), Real.exp (-(t ^ 2)) := by
    refine setIntegral_mono_on (integrableOn_const (hs := by simp)) hint_all.integrableOn
      measurableSet_Ioc fun t ht => ?_
    apply Real.exp_le_exp.mpr
    have habs : |t| ≤ M := by
      rw [abs_le]
      have hM1 : |x| ≤ M := le_max_left _ _
      have hM2 : |x + 1| ≤ M := le_max_right _ _
      rw [abs_le] at hM1 hM2
      constructor <;> linarith [ht.1, ht.2]
    have hsq : t ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) habs 2
    linarith
  have h2 : ∫ t in Set.Ioc x (x + 1), Real.exp (-(t ^ 2)) ≤
      ∫ t in Set.Ioi x, Real.exp (-(t ^ 2)) :=
    setIntegral_mono_set hint_all.integrableOn
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Eventually.of_forall hsub)
  have h3 : ∫ t in Set.Ioc x (x + 1), Real.exp (-(M ^ 2)) = Real.exp (-(M ^ 2)) := by
    simp
  linarith [Real.exp_pos (-(M ^ 2))]

/-- Derivative of `erfc`: `HasDerivAt erfc (-k_erfcx * exp(-x²)) x`. -/
theorem hasDerivAt_erfc (x : ℝ) :
    HasDerivAt erfc (-k_erfcx * Real.exp (-(x ^ 2))) x := by
  have hint_all : Integrable (fun t : ℝ => Real.exp (-(t ^ 2))) volume := by
    simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  have h_split : ∀ y : ℝ,
      ∫ t in Set.Ioi y, Real.exp (-(t ^ 2)) =
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2))) - ∫ t in (0 : ℝ)..y, Real.exp (-(t ^ 2)) := by
    intro y
    -- Split by `y ≥ 0` vs `y < 0`
    by_cases hy : 0 ≤ y
    · have := intervalIntegral.integral_of_le hy (f := fun t => Real.exp (-(t ^ 2))) (μ := volume)
      rw [this]
      have hU : Set.Ioc (0 : ℝ) y ∪ Set.Ioi y = Set.Ioi (0 : ℝ) := Set.Ioc_union_Ioi_eq_Ioi hy
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) y) (Set.Ioi y) := Set.Ioc_disjoint_Ioi_same
      have hsum := MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
        hint_all.integrableOn hint_all.integrableOn
      rw [hU] at hsum
      linarith
    · push Not at hy
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hy.le]
      have hU : Set.Ioc y (0 : ℝ) ∪ Set.Ioi (0 : ℝ) = Set.Ioi y := Set.Ioc_union_Ioi_eq_Ioi hy.le
      have hdisj : Disjoint (Set.Ioc y (0 : ℝ)) (Set.Ioi (0 : ℝ)) := Set.Ioc_disjoint_Ioi_same
      have hsum := MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
        hint_all.integrableOn hint_all.integrableOn
      rw [hU] at hsum
      linarith
  have h_eq : erfc = fun y =>
      k_erfcx * ((∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2))) -
        ∫ t in (0 : ℝ)..y, Real.exp (-(t ^ 2))) := by
    ext y
    unfold erfc k_erfcx
    rw [h_split y]
  rw [h_eq]
  have hcont : Continuous (fun t : ℝ => Real.exp (-(t ^ 2))) :=
    Real.continuous_exp.comp ((continuous_pow 2).neg)
  have hd_int : HasDerivAt (fun y => ∫ t in (0 : ℝ)..y, Real.exp (-(t ^ 2)))
      (Real.exp (-(x ^ 2))) x :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have h1 := ((hasDerivAt_const x (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2)))).fun_sub hd_int).const_mul k_erfcx
  convert h1 using 1
  ring

/-- `erfc x → 0` as `x → ∞`. -/
theorem tendsto_erfc_atTop : Tendsto erfc atTop (𝓝 0) := by
  have hint_all : Integrable (fun t : ℝ => Real.exp (-(t ^ 2))) volume := by
    simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  have htail : Tendsto (fun x : ℝ => ∫ t in Set.Ioi x, Real.exp (-(t ^ 2))) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (show Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) from
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    · filter_upwards with x
      exact setIntegral_nonneg measurableSet_Ioi (fun t _ => (Real.exp_pos _).le)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hle : ∀ t ∈ Set.Ioi x, Real.exp (-(t ^ 2)) ≤ Real.exp (-t) := by
        intro t ht
        have ht1 : 1 ≤ t := le_trans hx (Set.mem_Ioi.mp ht).le
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hint_exp : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi x) volume :=
        (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) x).congr_fun
          (fun t _ => by ring_nf) measurableSet_Ioi
      calc ∫ t in Set.Ioi x, Real.exp (-(t ^ 2))
          ≤ ∫ t in Set.Ioi x, Real.exp (-t) :=
            setIntegral_mono_on hint_all.integrableOn hint_exp measurableSet_Ioi hle
        _ = Real.exp (-x) := by
            have h := integral_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) x
            simpa [neg_one_mul] using h
  unfold erfc
  simpa using htail.const_mul (2 / Real.sqrt Real.pi)

/-- **Lemma 3(c)** (`lem:laplace`): Sharp `erfcx` inequality:
    for all `x ≥ 0`, `erfcx(x) ≤ (1 + k x)⁻¹` where `k = 2/√π`. -/
theorem lemma3c_erfcx_sharp {x : ℝ} (hx : 0 ≤ x) :
    erfcx x ≤ (1 + k_erfcx * x)⁻¹ := by
  let φ : ℝ → ℝ := fun t => (1 + k_erfcx * t)⁻¹ * Real.exp (-(t ^ 2)) - erfc t
  have hk_pos : 0 < k_erfcx := k_erfcx_pos
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hc1_pos : 0 < 4 / Real.pi - 1 := by
    rw [sub_pos, one_lt_div Real.pi_pos]; linarith
  have hc2_pos : 0 < (2 / Real.sqrt Real.pi) * (1 - 2 / Real.pi) := by
    have : 0 < 1 - 2 / Real.pi := by rw [sub_pos, div_lt_one Real.pi_pos]; linarith
    positivity
  let xstar : ℝ := (4 / Real.pi - 1) / ((2 / Real.sqrt Real.pi) * (1 - 2 / Real.pi))
  have hxstar_pos : 0 < xstar := div_pos hc1_pos hc2_pos
  have hderiv : ∀ t ≥ 0,
      HasDerivAt φ
        ((1 + k_erfcx * t)⁻¹ ^ 2 * Real.exp (-(t ^ 2)) *
          (2 * t * ((4 / Real.pi - 1) - (2 / Real.sqrt Real.pi) * (1 - 2 / Real.pi) * t))) t := by
    intro t ht
    have hden_pos : 0 < 1 + k_erfcx * t := by positivity
    have h1 : HasDerivAt (fun u => 1 + k_erfcx * u) k_erfcx t := by
      have ha := (hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id' t).const_mul k_erfcx)
      convert ha using 1; ring
    have h2 : HasDerivAt (fun u => (1 + k_erfcx * u)⁻¹)
        (-k_erfcx / (1 + k_erfcx * t) ^ 2) t := by
      have hb := h1.fun_inv (ne_of_gt hden_pos)
      convert hb using 1
    have h3 : HasDerivAt (fun u => Real.exp (-(u ^ 2)))
        (Real.exp (-(t ^ 2)) * (-(2 * t))) t := by
      have hp : HasDerivAt (fun u => -(u ^ 2)) (-(2 * t)) t := by
        have := (hasDerivAt_pow 2 t).fun_neg
        convert this using 1; ring
      exact hp.exp
    have hprod := (h2.fun_mul h3).fun_sub (hasDerivAt_erfc t)
    convert hprod using 1
    have hk_sq : k_erfcx ^ 2 = 4 / Real.pi := by
      unfold k_erfcx
      rw [div_pow, Real.sq_sqrt Real.pi_pos.le]
      norm_num
    have hden_ne : 1 + k_erfcx * t ≠ 0 := ne_of_gt hden_pos
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hsqpi_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
    unfold k_erfcx at *
    field_simp [hden_ne, hpi_ne, hsqpi_ne]
    nlinarith [Real.sq_sqrt Real.pi_pos.le]
  have hphi_zero : φ 0 = 0 := by
    simp [φ, erfc_zero]
  have hphi_cont : ContinuousOn φ (Set.Ici 0) := by
    intro t ht
    exact (hderiv t ht).continuousAt.continuousWithinAt
  have hphi_nonneg : 0 ≤ φ x := by
    by_cases hle : x ≤ xstar
    · -- On `[0, x*]`, `φ' ≥ 0` so `φ x ≥ φ 0 = 0`
      have hmono : MonotoneOn φ (Set.Icc 0 xstar) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 xstar)
          (hphi_cont.mono (fun t ht => ht.1))
        · intro t ht
          rw [interior_Icc] at ht
          exact (hderiv t ht.1.le).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' : t ∈ Set.Ioo 0 xstar := by simpa [interior_Icc] using ht
          rw [(hderiv t ht'.1.le).deriv]
          have hq : 0 ≤ (4 / Real.pi - 1) - (2 / Real.sqrt Real.pi) * (1 - 2 / Real.pi) * t := by
            have : t ≤ xstar := ht'.2.le
            have h1 := (le_div_iff₀ hc2_pos).mp this
            linarith
          have ht0 : 0 ≤ t := ht'.1.le
          have hden_nn : 0 ≤ (1 + k_erfcx * t)⁻¹ ^ 2 := sq_nonneg _
          have hexp_nn : 0 ≤ Real.exp (-(t ^ 2)) := (Real.exp_pos _).le
          exact mul_nonneg (mul_nonneg hden_nn hexp_nn) (mul_nonneg (by linarith) hq)
      have := hmono (Set.left_mem_Icc.mpr hxstar_pos.le) ⟨hx, hle⟩ hx
      linarith [hphi_zero]
    · -- On `[x*, ∞)`, `φ' ≤ 0` so `φ x ≥ lim_{y → ∞} φ y = 0`
      push Not at hle
      have hanti : AntitoneOn φ (Set.Ici xstar) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici xstar)
          (hphi_cont.mono (fun t ht => le_trans hxstar_pos.le ht))
        · intro t ht
          rw [interior_Ici] at ht
          exact (hderiv t (le_trans hxstar_pos.le ht.le)).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' : xstar < t := by simpa [interior_Ici] using ht
          rw [(hderiv t (le_trans hxstar_pos.le ht'.le)).deriv]
          have hq : (4 / Real.pi - 1) - (2 / Real.sqrt Real.pi) * (1 - 2 / Real.pi) * t ≤ 0 := by
            have h1 := (div_le_iff₀ hc2_pos).mp ht'.le
            linarith
          have hfac : 0 ≤ (1 + k_erfcx * t)⁻¹ ^ 2 * Real.exp (-(t ^ 2)) * (2 * t) := by
            have : 0 ≤ t := le_trans hxstar_pos.le ht'.le
            positivity
          nlinarith
      have hlim : Tendsto φ atTop (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ => (1 + k_erfcx * t)⁻¹ * Real.exp (-(t ^ 2))) atTop (𝓝 0) := by
          refine squeeze_zero' ?_ ?_ (show Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) from
            Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
          · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
            positivity
          · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
            have hinv : (1 + k_erfcx * t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
            have hexp : Real.exp (-(t ^ 2)) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by nlinarith)
            calc (1 + k_erfcx * t)⁻¹ * Real.exp (-(t ^ 2))
                ≤ 1 * Real.exp (-t) := mul_le_mul hinv hexp (Real.exp_pos _).le zero_le_one
              _ = Real.exp (-t) := one_mul _
        simpa using h1.sub tendsto_erfc_atTop
      exact le_of_tendsto hlim (by
        filter_upwards [eventually_ge_atTop x] with y hy
        exact hanti hle.le (le_trans hle.le hy) hy)
  -- Multiply `0 ≤ φ x` by `exp(x²) > 0`
  have hmul := mul_nonneg (Real.exp_pos (x ^ 2)).le hphi_nonneg
  unfold erfcx
  have hcancel : Real.exp (x ^ 2) * ((1 + k_erfcx * x)⁻¹ * Real.exp (-(x ^ 2))) =
      (1 + k_erfcx * x)⁻¹ := by
    rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  linarith [show Real.exp (x ^ 2) * φ x =
    (1 + k_erfcx * x)⁻¹ - Real.exp (x ^ 2) * erfc x by simp only [φ, mul_sub, hcancel]]

/-! ### Lemma 3(a)–(b): Laplace Endpoint Principle and Shifted Geometric Mean -/

/-- Helper: `∫_{x > 0} exp(-(s + a) x) dx = 1 / (s + a)` for `s + a > 0`. -/
lemma integral_Ioi_zero_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(c * x)) = 1 / c := by
  have h := integral_exp_mul_Ioi (a := -c) (by linarith) (0 : ℝ)
  simpa [neg_mul, mul_zero, Real.exp_zero, div_neg, neg_div] using h

/-- **Lemma 3(a)** (`lem:laplace`): Laplace endpoint principle:
    for `a > b ≥ 0`, `h(s) = ℓ_b(s) - ln(s + a)` attains its maximum on every compact
    interval `[s₁, s₂] ⊆ [0, ∞)` at `{s₁, s₂}`, satisfies `h(s) ≤ max(ℓ_b(0) - ln a, 0)` on `[0, ∞)`,
    converges to `0` as `s → ∞`, and achieves the exact supremum
    `(⨆ s : {s : ℝ // 0 ≤ s}, ℓ_b(s) - ln(s + a)) = max(ℓ_b(0) - ln a, 0)`. -/
theorem lemma3a_laplace_endpoint {W : WienerChannelData} (H : ChannelInputs W)
    {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    (∀ s1 s2 s : ℝ, 0 ≤ s1 → s1 ≤ s → s ≤ s2 →
      W.ell_b b s - Real.log (s + a) ≤
        max (W.ell_b b s1 - Real.log (s1 + a)) (W.ell_b b s2 - Real.log (s2 + a))) ∧
    (∀ s ≥ 0, W.ell_b b s - Real.log (s + a) ≤ max (W.ell_b b 0 - Real.log a) 0) ∧
    Tendsto (fun s => W.ell_b b s - Real.log (s + a)) atTop (𝓝 0) ∧
    (⨆ s : {s : ℝ // 0 ≤ s}, W.ell_b b s.val - Real.log (s.val + a)) =
      max (W.ell_b b 0 - Real.log a) 0 := by
  have ha : 0 < a := lt_of_le_of_lt hb hba
  let h : ℝ → ℝ := fun s => W.ell_b b s - Real.log (s + a)
  let x0 : ℝ := 1 - b / a
  have hx0_pos : 0 < x0 := by
    simp only [x0, sub_pos, div_lt_one ha]; exact hba
  have hx0_le : x0 ≤ 1 := by
    simp only [x0, sub_le_self_iff]; exact div_nonneg hb ha.le
  -- Derivative of `h` at `s ≥ 0`
  have h_hasDeriv : ∀ s ≥ 0,
      HasDerivWithinAt h
        ((∫ x in Set.Ioo (0 : ℝ) 1, Real.exp (-(s * x) - b * x / (1 - x))) - 1 / (s + a))
        (Set.Ici 0) s := by
    intro s hs
    have hsa : 0 < s + a := by linarith
    have hd_log : HasDerivAt (fun u => Real.log (u + a)) (1 / (s + a)) s := by
      simpa using ((hasDerivAt_id s).add (hasDerivAt_const s a)).log (ne_of_gt hsa)
    exact (H.ell_b_hasDerivAt hb hs).sub hd_log.hasDerivWithinAt
  -- Strict single-crossing property of `h'`: if `0 ≤ h'(s₁)` and `s₁ < s₂`, then `0 < h'(s₂)`
  have h_cross : ∀ s1 s2 : ℝ, 0 ≤ s1 → s1 < s2 →
      0 ≤ (∫ x in Set.Ioo (0 : ℝ) 1, Real.exp (-(s1 * x) - b * x / (1 - x))) - 1 / (s1 + a) →
      0 < (∫ x in Set.Ioo (0 : ℝ) 1, Real.exp (-(s2 * x) - b * x / (1 - x))) - 1 / (s2 + a) := by
    intro s1 s2 hs1 hs12 hge
    -- Rewrite `h'(s) = ∫_{Ioo 0 1} exp(-sx) (exp(-bx/(1-x)) - exp(-ax)) - ∫_{Ioi 1} exp(-(s+a)x)`
    have h_rewrite : ∀ s ≥ 0,
        (∫ x in Set.Ioo (0 : ℝ) 1, Real.exp (-(s * x) - b * x / (1 - x))) - 1 / (s + a) =
        (∫ x in Set.Ioo (0 : ℝ) x0, Real.exp (-(s * x)) * (Real.exp (-(b * x / (1 - x))) - Real.exp (-(a * x)))) -
        (∫ x in Set.Ioo x0 1, Real.exp (-(s * x)) * (Real.exp (-(a * x)) - Real.exp (-(b * x / (1 - x))))) -
        (∫ x in Set.Ioi (1 : ℝ), Real.exp (-(s * x)) * Real.exp (-(a * x))) := by
      intro s hs
      have hsa : 0 < s + a := by linarith
      -- First split `1/(s+a) = ∫_{Ioi 0} exp(-(s+a)x)` into `Ioo 0 x0`, `Ioo x0 1`, `Ioi 1`
      have hint_sa : IntegrableOn (fun x : ℝ => Real.exp (-((s + a) * x))) (Set.Ioi (0 : ℝ)) volume :=
        (integrableOn_exp_mul_Ioi (a := -(s + a)) (by linarith) 0).congr_fun
          (fun x _ => by ring_nf) measurableSet_Ioi
      have hint_b : IntegrableOn (fun x : ℝ => Real.exp (-(s * x) - b * x / (1 - x)))
          (Set.Ioo (0 : ℝ) 1) volume := by
        refine MeasureTheory.Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := by simp)) ?_ ?_
        · refine (Measurable.aestronglyMeasurable ?_)
          exact Real.continuous_exp.measurable.comp
            (((measurable_const.mul measurable_id).neg).sub
              ((measurable_const.mul measurable_id).div (measurable_const.sub measurable_id)))
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          have h1x : 0 < 1 - x := sub_pos.mpr hx.2
          have harg : -(s * x) - b * x / (1 - x) ≤ 0 := by
            have : 0 ≤ s * x := mul_nonneg hs hx.1.le
            have : 0 ≤ b * x / (1 - x) := div_nonneg (mul_nonneg hb hx.1.le) h1x.le
            linarith
          exact Real.exp_le_one_iff.mpr harg
      -- Split `Ioo 0 1` at `x0` (up to null set `{x0}`)
      have h_ae_01 : (Set.Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Set.Ioo 0 x0 ∪ Set.Ioo x0 1 := by
        have hsub : Set.Ioo (0 : ℝ) x0 ∪ Set.Ioo x0 1 ⊆ Set.Ioo 0 1 :=
          Set.union_subset (Set.Ioo_subset_Ioo_right hx0_le) (Set.Ioo_subset_Ioo_left hx0_pos.le)
        rw [ae_eq_set]
        refine ⟨measure_mono_null (fun x hx => ?_) (measure_singleton x0),
          measure_mono_null (fun x hx => absurd (hsub hx.1) hx.2) measure_empty⟩
        by_contra hne
        have hmem : x ∈ Set.Ioo (0 : ℝ) x0 ∪ Set.Ioo x0 1 := by
          rcases lt_or_gt_of_ne (Set.mem_singleton_iff.not.mp hne) with hlt | hgt
          · exact Or.inl ⟨hx.1.1, hlt⟩
          · exact Or.inr ⟨hgt, hx.1.2⟩
        exact hx.2 hmem
      have h_ae_0inf : (Set.Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] (Set.Ioo 0 1) ∪ Set.Ioi 1 := by
        have hsub : Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi 1 ⊆ Set.Ioi 0 :=
          Set.union_subset (fun x hx => Set.mem_Ioi.mpr hx.1)
            (fun x hx => Set.mem_Ioi.mpr (lt_trans zero_lt_one (Set.mem_Ioi.mp hx)))
        rw [ae_eq_set]
        refine ⟨measure_mono_null (fun x hx => ?_) (measure_singleton (1 : ℝ)),
          measure_mono_null (fun x hx => absurd (hsub hx.1) hx.2) measure_empty⟩
        by_contra hne
        have hmem : x ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi 1 := by
          rcases lt_or_gt_of_ne (Set.mem_singleton_iff.not.mp hne) with hlt | hgt
          · exact Or.inl ⟨hx.1, hlt⟩
          · exact Or.inr hgt
        exact hx.2 hmem
      have hdisj_01 : Disjoint (Set.Ioo (0 : ℝ) x0) (Set.Ioo x0 1) :=
        Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2, h2.1]
      have hdisj_1inf : Disjoint (Set.Ioo (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) :=
        Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2, Set.mem_Ioi.mp h2]
      have hsplit_b :
          ∫ x in Set.Ioo (0 : ℝ) 1, Real.exp (-(s * x) - b * x / (1 - x)) =
          (∫ x in Set.Ioo (0 : ℝ) x0, Real.exp (-(s * x) - b * x / (1 - x))) +
          (∫ x in Set.Ioo x0 1, Real.exp (-(s * x) - b * x / (1 - x))) := by
        rw [setIntegral_congr_set h_ae_01,
            setIntegral_union hdisj_01 measurableSet_Ioo
              (hint_b.mono_set (Set.Ioo_subset_Ioo_right hx0_le))
              (hint_b.mono_set (Set.Ioo_subset_Ioo_left hx0_pos.le))]
      have hsub_0x0 : Set.Ioo (0 : ℝ) x0 ⊆ Set.Ioi 0 := fun x hx => Set.mem_Ioi.mpr hx.1
      have hsub_x01 : Set.Ioo x0 (1 : ℝ) ⊆ Set.Ioi 0 := fun x hx => Set.mem_Ioi.mpr (lt_trans hx0_pos hx.1)
      have hsub_01 : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioi 0 := fun x hx => Set.mem_Ioi.mpr hx.1
      have hsub_1inf : Set.Ioi (1 : ℝ) ⊆ Set.Ioi 0 := fun x hx => Set.mem_Ioi.mpr (lt_trans zero_lt_one (Set.mem_Ioi.mp hx))
      have hsplit_a :
          1 / (s + a) =
          (∫ x in Set.Ioo (0 : ℝ) x0, Real.exp (-((s + a) * x))) +
          (∫ x in Set.Ioo x0 1, Real.exp (-((s + a) * x))) +
          (∫ x in Set.Ioi (1 : ℝ), Real.exp (-((s + a) * x))) := by
        rw [← integral_Ioi_zero_exp_neg_mul hsa,
            setIntegral_congr_set h_ae_0inf,
            setIntegral_union hdisj_1inf measurableSet_Ioi
              (hint_sa.mono_set hsub_01)
              (hint_sa.mono_set hsub_1inf),
            setIntegral_congr_set h_ae_01,
            setIntegral_union hdisj_01 measurableSet_Ioo
              (hint_sa.mono_set hsub_0x0)
              (hint_sa.mono_set hsub_x01)]
      rw [hsplit_b, hsplit_a]
      have he1 : (∫ x in Set.Ioo (0 : ℝ) x0, Real.exp (-(s * x) - b * x / (1 - x))) -
          (∫ x in Set.Ioo (0 : ℝ) x0, Real.exp (-((s + a) * x))) =
          ∫ x in Set.Ioo (0 : ℝ) x0, Real.exp (-(s * x)) * (Real.exp (-(b * x / (1 - x))) - Real.exp (-(a * x))) := by
        rw [← integral_sub (hint_b.mono_set (Set.Ioo_subset_Ioo_right hx0_le))
              (hint_sa.mono_set hsub_0x0)]
        refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
        rw [mul_sub, ← Real.exp_add, ← Real.exp_add]; ring_nf
      have he2 : (∫ x in Set.Ioo x0 1, Real.exp (-((s + a) * x))) -
          (∫ x in Set.Ioo x0 1, Real.exp (-(s * x) - b * x / (1 - x))) =
          ∫ x in Set.Ioo x0 1, Real.exp (-(s * x)) * (Real.exp (-(a * x)) - Real.exp (-(b * x / (1 - x)))) := by
        rw [← integral_sub (hint_sa.mono_set hsub_x01)
              (hint_b.mono_set (Set.Ioo_subset_Ioo_left hx0_pos.le))]
        refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
        rw [mul_sub, ← Real.exp_add, ← Real.exp_add]; ring_nf
      have he3 : (∫ x in Set.Ioi (1 : ℝ), Real.exp (-((s + a) * x))) =
          ∫ x in Set.Ioi (1 : ℝ), Real.exp (-(s * x)) * Real.exp (-(a * x)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
        rw [← Real.exp_add]; ring_nf
      linarith [he1, he2, he3]
    rw [h_rewrite s1 hs1] at hge
    rw [h_rewrite s2 (le_trans hs1 hs12.le)]
    -- Multiply by `E := exp((s2 - s1) * x0) > 0`
    let E := Real.exp ((s2 - s1) * x0)
    have hE_pos : 0 < E := Real.exp_pos _
    suffices hmul : 0 < E * ((∫ x in Set.Ioo (0 : ℝ) x0, Real.exp (-(s2 * x)) * (Real.exp (-(b * x / (1 - x))) - Real.exp (-(a * x)))) -
        (∫ x in Set.Ioo x0 1, Real.exp (-(s2 * x)) * (Real.exp (-(a * x)) - Real.exp (-(b * x / (1 - x))))) -
        (∫ x in Set.Ioi (1 : ℝ), Real.exp (-(s2 * x)) * Real.exp (-(a * x)))) by
      exact pos_of_mul_pos_right hmul hE_pos.le
    -- Compare the three integrals term-by-term (third is STRICT!)
    have h_int_pos_1 : ∀ x ∈ Set.Ioo (0 : ℝ) x0,
        0 ≤ Real.exp (-(b * x / (1 - x))) - Real.exp (-(a * x)) := by
      intro x hx
      rw [sub_nonneg, Real.exp_le_exp]
      have h1x : 0 < 1 - x := by linarith [hx.2, hx0_le]
      have hx_lt : x < 1 - b / a := hx.2
      have hba_le : b / (1 - x) ≤ a := by
        rw [div_le_iff₀ h1x]
        have : b / a < 1 - x := by linarith
        have := (div_lt_iff₀ ha).mp this
        linarith
      have : b * x / (1 - x) ≤ a * x := by
        rw [mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right hba_le hx.1.le
      linarith
    have h_int_pos_2 : ∀ x ∈ Set.Ioo x0 1,
        0 ≤ Real.exp (-(a * x)) - Real.exp (-(b * x / (1 - x))) := by
      intro x hx
      rw [sub_nonneg, Real.exp_le_exp]
      have h1x : 0 < 1 - x := sub_pos.mpr hx.2
      have hba_ge : a ≤ b / (1 - x) := by
        rw [le_div_iff₀ h1x]
        have : 1 - x < b / a := by linarith [hx.1]
        have := (lt_div_iff₀ ha).mp this
        linarith
      have : a * x ≤ b * x / (1 - x) := by
        rw [mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right hba_ge (lt_trans hx0_pos hx.1).le
      linarith
    -- Helper integrability on `Ioo 0 x0`, `Ioo x0 1`, `Ioi 1`
    have hint1 : ∀ s ≥ 0, IntegrableOn
        (fun x : ℝ => Real.exp (-(s * x)) * (Real.exp (-(b * x / (1 - x))) - Real.exp (-(a * x))))
        (Set.Ioo (0 : ℝ) x0) volume := by
      intro s hs
      refine MeasureTheory.Integrable.mono' (integrableOn_const (C := (2 : ℝ)) (hs := by simp)) ?_ ?_
      · refine Measurable.aestronglyMeasurable ?_
        exact (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id).neg).mul
          ((Real.continuous_exp.measurable.comp ((measurable_const.mul measurable_id).div (measurable_const.sub measurable_id)).neg).sub
           (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id).neg))
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (h_int_pos_1 x hx))]
        have h1 : Real.exp (-(s * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hx.1])
        have h2 : Real.exp (-(b * x / (1 - x))) ≤ 1 := by
          apply Real.exp_le_one_iff.mpr
          have h1x : 0 < 1 - x := by linarith [hx.2, hx0_le]
          have hnn : 0 ≤ b * x / (1 - x) := div_nonneg (mul_nonneg hb hx.1.le) h1x.le
          linarith
        have h3 : 0 < Real.exp (-(a * x)) := Real.exp_pos _
        have hdiff_le : Real.exp (-(b * x / (1 - x))) - Real.exp (-(a * x)) ≤ 1 := by linarith
        nlinarith [Real.exp_pos (-(s * x)), h_int_pos_1 x hx]
    have hint2 : ∀ s ≥ 0, IntegrableOn
        (fun x : ℝ => Real.exp (-(s * x)) * (Real.exp (-(a * x)) - Real.exp (-(b * x / (1 - x)))))
        (Set.Ioo x0 1) volume := by
      intro s hs
      refine MeasureTheory.Integrable.mono' (integrableOn_const (C := (2 : ℝ)) (hs := by simp)) ?_ ?_
      · refine Measurable.aestronglyMeasurable ?_
        exact (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id).neg).mul
          ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id).neg).sub
           (Real.continuous_exp.measurable.comp ((measurable_const.mul measurable_id).div (measurable_const.sub measurable_id)).neg))
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (h_int_pos_2 x hx))]
        have hx_pos : 0 < x := lt_trans hx0_pos hx.1
        have h1 : Real.exp (-(s * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have h2 : Real.exp (-(a * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have h3 : 0 < Real.exp (-(b * x / (1 - x))) := Real.exp_pos _
        nlinarith [Real.exp_pos (-(s * x)), h_int_pos_2 x hx]
    have hI1 : (∫ x in Set.Ioo (0 : ℝ) x0, Real.exp (-(s1 * x)) * (Real.exp (-(b * x / (1 - x))) - Real.exp (-(a * x)))) ≤
        E * (∫ x in Set.Ioo (0 : ℝ) x0, Real.exp (-(s2 * x)) * (Real.exp (-(b * x / (1 - x))) - Real.exp (-(a * x)))) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hint1 s1 hs1) ((hint1 s2 (le_trans hs1 hs12.le)).const_mul E) measurableSet_Ioo fun x hx => ?_
      have hfactor : Real.exp (-(s1 * x)) ≤ E * Real.exp (-(s2 * x)) := by
        rw [show E * Real.exp (-(s2 * x)) = Real.exp ((s2 - s1) * x0 - s2 * x) by
          simp only [E, ← Real.exp_add]; ring_nf]
        exact Real.exp_le_exp.mpr (by nlinarith [hx.2])
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hfactor (h_int_pos_1 x hx)
    have hI2 : E * (∫ x in Set.Ioo x0 1, Real.exp (-(s2 * x)) * (Real.exp (-(a * x)) - Real.exp (-(b * x / (1 - x))))) ≤
        (∫ x in Set.Ioo x0 1, Real.exp (-(s1 * x)) * (Real.exp (-(a * x)) - Real.exp (-(b * x / (1 - x))))) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on ((hint2 s2 (le_trans hs1 hs12.le)).const_mul E) (hint2 s1 hs1) measurableSet_Ioo fun x hx => ?_
      have hfactor : E * Real.exp (-(s2 * x)) ≤ Real.exp (-(s1 * x)) := by
        rw [show E * Real.exp (-(s2 * x)) = Real.exp ((s2 - s1) * x0 - s2 * x) by
          simp only [E, ← Real.exp_add]; ring_nf]
        exact Real.exp_le_exp.mpr (by nlinarith [hx.1])
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hfactor (h_int_pos_2 x hx)
    -- Third integral: exact closed form! `∫_{x > 1} exp(-(s+a)x) = exp(-(s+a))/(s+a)`
    have hI3_eval : ∀ s ≥ 0,
        (∫ x in Set.Ioi (1 : ℝ), Real.exp (-(s * x)) * Real.exp (-(a * x))) =
        Real.exp (-(s + a)) / (s + a) := by
      intro s hs
      have heq : ∀ x, Real.exp (-(s * x)) * Real.exp (-(a * x)) = Real.exp ((-(s + a)) * x) := by
        intro x; rw [← Real.exp_add]; ring_nf
      simp_rw [heq]
      have h := integral_exp_mul_Ioi (a := -(s + a)) (by linarith) (1 : ℝ)
      rw [h, mul_one, neg_div_neg_eq]
    have hI3 : E * (∫ x in Set.Ioi (1 : ℝ), Real.exp (-(s2 * x)) * Real.exp (-(a * x))) <
        (∫ x in Set.Ioi (1 : ℝ), Real.exp (-(s1 * x)) * Real.exp (-(a * x))) := by
      rw [hI3_eval s2 (le_trans hs1 hs12.le), hI3_eval s1 hs1]
      have h1 : E * Real.exp (-(s2 + a)) ≤ Real.exp (-(s1 + a)) := by
        rw [show E * Real.exp (-(s2 + a)) = Real.exp ((s2 - s1) * x0 - (s2 + a)) by
          simp only [E, ← Real.exp_add]; ring_nf]
        exact Real.exp_le_exp.mpr (by nlinarith [hx0_le])
      have h2 : (s2 + a)⁻¹ < (s1 + a)⁻¹ :=
        inv_strictAnti₀ (by linarith) (by linarith)
      rw [mul_div_assoc', div_eq_mul_inv, div_eq_mul_inv]
      calc E * Real.exp (-(s2 + a)) * (s2 + a)⁻¹
          ≤ Real.exp (-(s1 + a)) * (s2 + a)⁻¹ :=
            mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (by linarith))
        _ < Real.exp (-(s1 + a)) * (s1 + a)⁻¹ :=
            mul_lt_mul_of_pos_left h2 (Real.exp_pos _)
    linarith
  -- Part 1: Compact interval `[s1, s2]` endpoint maximum
  have h_compact : ∀ s1 s2 s : ℝ, 0 ≤ s1 → s1 ≤ s → s ≤ s2 →
      h s ≤ max (h s1) (h s2) := by
    intro s1 s2 s hs1 hs1s hss2
    by_contra hgt
    push Not at hgt
    have hcont : ContinuousOn h (Set.Icc s1 s2) := fun u hu =>
      (h_hasDeriv u (le_trans hs1 hu.1)).continuousWithinAt.mono
        (fun _ hx => hs1.trans hx.1)
    obtain ⟨smax, hsmax_mem, hsmax_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨s, hs1s, hss2⟩ hcont
    have hsmax_gt1 : h s1 < h smax := lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hgt)
      (hsmax_max ⟨hs1s, hss2⟩)
    have hsmax_gt2 : h s2 < h smax := lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hgt)
      (hsmax_max ⟨hs1s, hss2⟩)
    have hsmax_gt_s1 : s1 < smax := lt_of_le_of_ne hsmax_mem.1 (by rintro rfl; linarith)
    have hsmax_lt_s2 : smax < s2 := lt_of_le_of_ne hsmax_mem.2 (by rintro rfl; linarith)
    -- Fermat's theorem: `h'(smax) = 0`
    have hfermat : deriv h smax = 0 :=
      (hsmax_max.isLocalMax (Icc_mem_nhds hsmax_gt_s1 hsmax_lt_s2)).deriv_eq_zero
    have hd0 : (∫ x in Set.Ioo (0 : ℝ) 1, Real.exp (-(smax * x) - b * x / (1 - x))) - 1 / (smax + a) = 0 := by
      have hsmax_pos := hs1.trans_lt hsmax_gt_s1
      rw [← ((h_hasDeriv smax hsmax_pos.le).hasDerivAt (Ici_mem_nhds hsmax_pos)).deriv, hfermat]
    -- Hence `h'(u) > 0` for all `u ∈ (smax, s2]`, so `h` is strictly increasing on `[smax, s2]`
    have hmono : StrictMonoOn h (Set.Icc smax s2) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc smax s2)
        (hcont.mono (Set.Icc_subset_Icc_left hsmax_mem.1))
      intro u hu
      have hu' : u ∈ Set.Ioo smax s2 := by simpa [interior_Icc] using hu
      have hu_pos := (hs1.trans hsmax_mem.1).trans_lt hu'.1
      rw [((h_hasDeriv u hu_pos.le).hasDerivAt (Ici_mem_nhds hu_pos)).deriv]
      exact h_cross smax u (le_trans hs1 hsmax_mem.1) hu'.1 hd0.ge
    have := hmono (Set.left_mem_Icc.mpr hsmax_lt_s2.le) (Set.right_mem_Icc.mpr hsmax_lt_s2.le) hsmax_lt_s2
    linarith
  have h_global : ∀ s ≥ 0, W.ell_b b s - Real.log (s + a) ≤ max (W.ell_b b 0 - Real.log a) 0 := by
    intro s hs
    have hlim_le : Tendsto (fun M : ℝ => Real.log ((1 + b + M) / (M + a))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun M : ℝ => (1 + b + M) / (M + a)) atTop (𝓝 1) := by
        have heq : ∀ᶠ M : ℝ in atTop, (1 + b + M) / (M + a) = 1 + (1 + b - a) / (M + a) := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
          field_simp [ne_of_gt (by linarith : 0 < M + a)]
          ring
        rw [tendsto_congr' heq]
        have h0 : Tendsto (fun M : ℝ => (1 + b - a) / (M + a)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.add h0
      have hlog : Tendsto (fun M : ℝ => Real.log ((1 + b + M) / (M + a))) atTop (𝓝 (Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).tendsto.comp h1
      simpa [Real.log_one] using hlog
    have h_ev : ∀ᶠ M : ℝ in atTop, h s ≤ max (h 0) (Real.log ((1 + b + M) / (M + a))) := by
      filter_upwards [eventually_ge_atTop s] with M hM
      have hM0 : 0 ≤ M := le_trans hs hM
      have hle1 := h_compact 0 M s le_rfl hs hM
      have hle2 : h M ≤ Real.log ((1 + b + M) / (M + a)) := by
        have h1 := H.ell_b_le_log_jensen hb hM0
        have hpos1 : 0 < 1 + b + M := by linarith
        have hpos2 : 0 < M + a := by linarith
        simp only [h]
        rw [Real.log_div (ne_of_gt hpos1) (ne_of_gt hpos2)]
        linarith
      exact le_trans hle1 (max_le_max_left _ hle2)
    have h_tendsto_max : Tendsto (fun M : ℝ => max (h 0) (Real.log ((1 + b + M) / (M + a))))
        atTop (𝓝 (max (h 0) 0)) := tendsto_const_nhds.max hlim_le
    have hres := ge_of_tendsto h_tendsto_max h_ev
    simpa [h, zero_add] using hres
  have h_end := EndpointClosure.endpoint hb hba
    (fun s hs => by
      have h1 := H.ell_b_mono_b hb hs
      have h2 := H.ell_0_eq hs
      have h3 := E1_fun_pos hs
      linarith)
    (fun s hs => H.ell_b_le_log_jensen hb hs)
    h_global
  exact ⟨h_compact, h_global, h_end.1, h_end.2⟩

/-- **Lemma 3(b)** (`lem:laplace`): Concavity and strict monotonicity of the shifted
    geometric mean `f(b) = exp(ℓ_b(0)) = b exp(e^b E_1(b))` on `(0, ∞)`. -/
theorem lemma3b_shifted_geom_mean {W : WienerChannelData} (H : ChannelInputs W) :
    let f : ℝ → ℝ := fun b => Real.exp (W.ell_b b 0)
    (∀ b > 0, f b = b * Real.exp (Real.exp b * E1_fun b)) ∧
    (∀ b > 0, HasDerivAt f (f b * (Real.exp b * E1_fun b)) b) ∧
    StrictMonoOn f (Set.Ioi 0) ∧
    StrictConcaveOn ℝ (Set.Ioi 0) f := by
  intro f
  have hf_eq : ∀ b > 0, f b = b * Real.exp (Real.exp b * E1_fun b) := by
    intro b hb
    simp only [f, H.ell_b_zero_def hb, ell_b_zero_fun_eq hb, Real.exp_add, Real.exp_log hb]
  have hf_deriv : ∀ b > 0, HasDerivAt f (f b * (Real.exp b * E1_fun b)) b := by
    intro b hb
    have hcongr : (fun x => W.ell_b x 0) =ᶠ[𝓝 b] ell_b_zero_fun := by
      filter_upwards [Ioi_mem_nhds hb] with x hx
      exact H.ell_b_zero_def (Set.mem_Ioi.mp hx)
    have hd := (hasDerivAt_ell_b_zero_fun hb).congr_of_eventuallyEq hcongr
    exact hd.exp
  have hf_mono : StrictMonoOn f (Set.Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    · exact fun b hb => (hf_deriv b hb).continuousAt.continuousWithinAt
    · intro b hb
      have hb_pos : 0 < b := by simpa [interior_Ioi] using hb
      rw [(hf_deriv b hb_pos).deriv]
      have hE : 0 < E1_fun b := E1_fun_pos hb_pos
      have hf_pos : 0 < f b := Real.exp_pos _
      positivity
  have hf_conc : StrictConcaveOn ℝ (Set.Ioi 0) f := by
    apply strictConcaveOn_of_deriv2_neg (convex_Ioi 0)
    · exact fun b hb => (hf_deriv b hb).continuousAt.continuousWithinAt
    · intro b hb
      have hb_pos : 0 < b := by simpa [interior_Ioi] using hb
      obtain ⟨d2, hd2, hd2_neg⟩ := hasDerivAt_exp_mul_E1_fun_and_neg hb_pos
      have hprod := (hf_deriv b hb_pos).fun_mul hd2
      have heq_nhds : deriv f =ᶠ[𝓝 b] fun x => f x * (Real.exp x * E1_fun x) := by
        filter_upwards [Ioi_mem_nhds hb_pos] with x hx
        exact (hf_deriv x hx).deriv
      have hd_f' := hprod.congr_of_eventuallyEq heq_nhds
      rw [Function.iterate_succ_apply', Function.iterate_one, hd_f'.deriv]
      have hf_pos : 0 < f b := Real.exp_pos _
      have halg : f b * (Real.exp b * E1_fun b) * (Real.exp b * E1_fun b) + f b * d2 =
          f b * (d2 + (Real.exp b * E1_fun b) ^ 2) := by ring
      rw [halg]
      exact mul_neg_of_pos_of_neg hf_pos hd2_neg
  exact ⟨hf_eq, hf_deriv, hf_mono, hf_conc⟩

/-! ### Proposition 1: Two-Derivative Unwrapped Score Projection and Circular Comparison -/

/-- Exact Schur-complement algebraic identity in Proposition 1(a):
    for `t > 0`, `s ≥ 0`, `F = 1/t + 2s`, `z = (1 + F)⁻¹`:
    `2 + 2s/F² + 1/(F(1+F)) = wt_den t z / wt_num z`. -/
theorem schur_complement_identity {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) :
    let F := 1 / t + 2 * s
    let z := (1 + F)⁻¹
    2 + 2 * s / F ^ 2 + 1 / (F * (1 + F)) = wt_den t z / wt_num z := by
  intro F z
  have hF_pos : 0 < F := by positivity
  have h1F_pos : 0 < 1 + F := by positivity
  have hz_pos : 0 < z := inv_pos.mpr h1F_pos
  have h1z_pos : 0 < 1 - z := by
    have : z < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  have hF_eq : F = (1 - z) / z := by
    simp only [z]
    field_simp [ne_of_gt h1F_pos]
    ring
  have h2s_eq : 2 * s = F - 1 / t := by simp only [F]; ring
  unfold wt_den wt_num
  rw [h2s_eq, hF_eq]
  field_simp [ne_of_gt ht, ne_of_gt hz_pos, ne_of_gt h1z_pos]
  ring

/-- **Proposition 1(a)** (`prop:score`): Denominator positivity `0 < wt_den t z`,
    `0 < w_t(z) ≤ 1/2`, and `K_t'(s) ≥ z + z² w_t(z)` for all `t > 0` and `s ≥ 0`. -/
theorem proposition1a_score_projection {W : WienerChannelData} (H : ChannelInputs W)
    {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) :
    let F := 1 / t + 2 * s
    let z := (1 + F)⁻¹
    0 < wt_den t z ∧ 0 < w_t t z ∧ w_t t z ≤ 1 / 2 ∧
    ∃ d : ℝ, HasDerivWithinAt (W.K_t t) d (Set.Ici 0) s ∧ z + z ^ 2 * w_t t z ≤ d := by
  intro F z
  have hF_pos : 0 < F := by positivity
  have h1F_pos : 0 < 1 + F := by positivity
  have hz_pos : 0 < z := inv_pos.mpr h1F_pos
  have h1z_pos : 0 < 1 - z := by
    have : z < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  have hnum_pos : 0 < wt_num z := sq_pos_of_pos h1z_pos
  have hschur := schur_complement_identity ht hs
  have hge2 : (2 : ℝ) ≤ wt_den t z / wt_num z := by
    rw [← hschur]
    have h1 : 0 ≤ 2 * s / F ^ 2 := by positivity
    have h2 : 0 ≤ 1 / (F * (1 + F)) := by positivity
    linarith
  have hden_pos : 0 < wt_den t z := by
    have := (le_div_iff₀ hnum_pos).mp hge2
    linarith
  have hwt_pos : 0 < w_t t z := div_pos hnum_pos hden_pos
  have hwt_le : w_t t z ≤ 1 / 2 := by
    unfold w_t
    rw [div_le_iff₀ hden_pos]
    have := (le_div_iff₀ hnum_pos).mp hge2
    linarith
  obtain ⟨d, hd, hd_ge⟩ := H.Kt_hasDerivAt ht hs
  refine ⟨hden_pos, hwt_pos, hwt_le, d, hd, ?_⟩
  have hinv_eq : (2 + 2 * s / F ^ 2 + 1 / (F * (1 + F)))⁻¹ = w_t t z := by
    rw [hschur]; unfold w_t; rw [inv_div]
  have h1F_eq : 1 / (1 + F) = z := one_div _
  have h1F2_eq : 1 / (1 + F) ^ 2 = z ^ 2 := by rw [one_div, inv_pow]
  dsimp only at hd_ge
  change 1 / (1 + F) + 1 / (1 + F) ^ 2 * (2 + 2 * s / F ^ 2 + 1 / (F * (1 + F)))⁻¹ ≤ d at hd_ge
  rw [h1F_eq, h1F2_eq, hinv_eq] at hd_ge
  exact hd_ge

/-- **Proposition 1(b)** (`prop:score`): Uniform-phase score projection:
    for all `s ≥ 0`, `J'(s) ≥ (1+2s)/(4s²+3s+1) ≥ 1/(1+2s)` and
    `J(s) ≥ ½ ln(1+2s) ≥ ½ ℓ_0(s) + γ/2`. -/
theorem proposition1b_uniform_phase {W : WienerChannelData} (H : ChannelInputs W)
    {s : ℝ} (hs : 0 ≤ s) :
    (1 / (1 + 2 * s) ≤ (1 + 2 * s) / (4 * s ^ 2 + 3 * s + 1)) ∧
    (∃ d : ℝ, HasDerivWithinAt W.J d (Set.Ici 0) s ∧ (1 + 2 * s) / (4 * s ^ 2 + 3 * s + 1) ≤ d) ∧
    (1 / 2 : ℝ) * W.ell_b 0 s + gammaEM / 2 ≤ (1 / 2 : ℝ) * Real.log (1 + 2 * s) ∧
    (1 / 2 : ℝ) * Real.log (1 + 2 * s) ≤ W.J s := by
  have hrat : ∀ u : ℝ, 0 ≤ u → 1 / (1 + 2 * u) ≤ (1 + 2 * u) / (4 * u ^ 2 + 3 * u + 1) := by
    intro u hu
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  -- `½ ln(1 + 2s) ≤ J(s)` via monotonicity of `J(u) - ½ ln(1 + 2u)` on `[0, s]`
  have hJ_ge : (1 / 2 : ℝ) * Real.log (1 + 2 * s) ≤ W.J s := by
    let g : ℝ → ℝ := fun u => W.J u - (1 / 2 : ℝ) * Real.log (1 + 2 * u)
    have hdiff : ∀ u ≥ 0, ∃ dg : ℝ, HasDerivWithinAt g dg (Set.Ici 0) u ∧ 0 ≤ dg := by
      intro u hu
      obtain ⟨d, hd, hd_ge⟩ := H.J_hasDerivAt hu
      have hlog : HasDerivAt (fun x => (1 / 2 : ℝ) * Real.log (1 + 2 * x))
          (1 / (1 + 2 * u)) u := by
        have h1 : HasDerivAt (fun x => 1 + 2 * x) 2 u := by
          have ha := (hasDerivAt_const u (1 : ℝ)).fun_add ((hasDerivAt_id' u).const_mul (2 : ℝ))
          convert ha using 1; ring
        have h2 := (h1.log (by positivity)).const_mul (1 / 2 : ℝ)
        convert h2 using 1; ring
      refine ⟨d - 1 / (1 + 2 * u), hd.fun_sub hlog.hasDerivWithinAt, ?_⟩
      linarith [hrat u hu]
    have hmono : MonotoneOn g (Set.Icc 0 s) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
      · exact fun u hu => (hdiff u hu.1).choose_spec.1.continuousWithinAt.mono Set.Icc_subset_Ici_self
      · intro u hu
        rw [interior_Icc] at hu
        exact ((hdiff u hu.1.le).choose_spec.1.hasDerivAt
          (Ici_mem_nhds hu.1)).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        obtain ⟨dg, hdg, hdg_nn⟩ := hdiff u hu.1.le
        rw [(hdg.hasDerivAt (Ici_mem_nhds hu.1)).deriv]
        exact hdg_nn
    have h0s := hmono (Set.left_mem_Icc.mpr hs) (Set.right_mem_Icc.mpr hs) hs
    simp only [g, H.J_zero, mul_zero, add_zero, Real.log_one, sub_zero] at h0s
    linarith
  -- `½ ℓ_0(s) + γ/2 ≤ ½ ln(1 + 2s)` from Lemma 3(a) with `b = 0`, `a = 1/2`
  have hell_le : (1 / 2 : ℝ) * W.ell_b 0 s + gammaEM / 2 ≤ (1 / 2 : ℝ) * Real.log (1 + 2 * s) := by
    have hlap := (lemma3a_laplace_endpoint H le_rfl (by norm_num : (0 : ℝ) < 1 / 2)).2.1 s hs
    rw [H.ell_0_zero] at hlap
    have hmax : max (-gammaEM - Real.log (1 / 2)) 0 = Real.log 2 - gammaEM := by
      rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub, sub_neg_eq_add]
      have h1 : gammaEM < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
      have h2 : (0.69314718 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
      rw [max_eq_left (by linarith)]
      ring
    rw [hmax] at hlap
    have hlog_eq : Real.log (1 + 2 * s) = Real.log (s + 1 / 2) + Real.log 2 := by
      rw [← Real.log_mul (by linarith) (by norm_num)]
      congr 1; ring
    linarith
  exact ⟨hrat s hs, H.J_hasDerivAt hs, hell_le, hJ_ge⟩

/-- **Proposition 1(c)** (`prop:score`): Circular comparison for `K_t(s)`:
    for all `s ≥ 0` and `0 < t ≤ v`, `K_t(s) ≤ K_v(s)`, `K_v(s) - K_t(s) ≤ ½ ln(v/t)`,
    and `K_t(s) ≥ J(s) - D_KL(g_t ‖ Unif(𝕋)) = J(s) - (ln(2π) - h(W_t mod 2π))`. -/
theorem proposition1c_circular_comparison {W : WienerChannelData} (H : ChannelInputs W)
    {s t v : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (htv : t ≤ v) :
    W.K_t t s ≤ W.K_t v s ∧
    W.K_t v s - W.K_t t s ≤ (1 / 2 : ℝ) * Real.log (v / t) ∧
    W.J s - (Real.log (2 * Real.pi) - W.h_W t) ≤ W.K_t t s := by
  have hmono : MonotoneOn (fun u => W.K_t u s) (Set.Icc t v) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc t v)
    · exact fun u hu => (H.Kt_hasDerivAt_t hs (lt_of_lt_of_le ht hu.1)).choose_spec.1.continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      exact (H.Kt_hasDerivAt_t hs (lt_trans ht hu.1)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      obtain ⟨du, hdu, hdu_nn, _⟩ := H.Kt_hasDerivAt_t hs (lt_trans ht hu.1)
      rw [hdu.deriv]; exact hdu_nn
  have hdiff_mono : MonotoneOn (fun u => (1 / 2 : ℝ) * Real.log u - W.K_t u s) (Set.Icc t v) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc t v)
    · intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le ht hu.1
      have h1 : ContinuousAt (fun x => (1 / 2 : ℝ) * Real.log x) u :=
        (Real.continuousAt_log (ne_of_gt hu_pos)).const_mul _
      exact (h1.sub (H.Kt_hasDerivAt_t hs hu_pos).choose_spec.1.continuousAt).continuousWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hu_pos : 0 < u := lt_trans ht hu.1
      have h1 : HasDerivAt (fun x => (1 / 2 : ℝ) * Real.log x) (1 / (2 * u)) u := by
        have := (Real.hasDerivAt_log (ne_of_gt hu_pos)).const_mul (1 / 2 : ℝ)
        convert this using 1; ring
      exact (h1.fun_sub (H.Kt_hasDerivAt_t hs hu_pos).choose_spec.1).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hu_pos : 0 < u := lt_trans ht hu.1
      have h1 : HasDerivAt (fun x => (1 / 2 : ℝ) * Real.log x) (1 / (2 * u)) u := by
        have := (Real.hasDerivAt_log (ne_of_gt hu_pos)).const_mul (1 / 2 : ℝ)
        convert this using 1; ring
      obtain ⟨du, hdu, _, hdu_le⟩ := H.Kt_hasDerivAt_t hs hu_pos
      rw [(h1.fun_sub hdu).deriv]
      linarith
  have h1 := hmono (Set.left_mem_Icc.mpr htv) (Set.right_mem_Icc.mpr htv) htv
  have h2 := hdiff_mono (Set.left_mem_Icc.mpr htv) (Set.right_mem_Icc.mpr htv) htv
  have hlog : (1 / 2 : ℝ) * Real.log v - (1 / 2 : ℝ) * Real.log t = (1 / 2 : ℝ) * Real.log (v / t) := by
    rw [← mul_sub, ← Real.log_div (ne_of_gt (lt_of_lt_of_le ht htv)) (ne_of_gt ht)]
  have h3 := H.Kt_ge_J_sub_DKL ht hs
  exact ⟨h1, by linarith, h3⟩

end InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGap
