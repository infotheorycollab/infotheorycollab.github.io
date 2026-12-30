import InfoTheory.PaperProofs.StandardSimplexDecoupledSecantSupport.AnalyticRange

/-!
# Lemma 6(a) (`lem:Dasymp`) & Proposition 3 (`prop:tail`): Exponential Diagonal Asymptotics and Globally Convergent Monomial Tail

This module formalizes:
1. **Gaussian-Laplace Kernel `Φ(s)`** (`phiKernel`):
   `Φ(s) = 4 ∫_0^∞ y e^{-y² + 2 s y} dy = 2 + 4 s e^{s²} ∫_{-s}^∞ e^{-u²} du`,
   with the exact lower bound `4 √π s e^{s²} ≤ Φ(s)` for all `s > 0` (via Mills' ratio),
   upper bound `Φ(s) ≤ 2 + 4 √π s e^{s²}` for `s ≥ 0`, and `0 < Φ(s) ≤ 2` for `s ≤ 0`.
2. **Lemma 6(a) (`lem:Dasymp`)**: `4/5 * exp(z²) ≤ radialDiagKernel z` for all `z ≥ 3`.
3. **Proposition 3 (`prop:tail`)**: given `0 < ρ_L ≤ ρ ≤ ρ_U < 1`, even `N ≥ 2` with
   `2 / (ρ_L * (N + 1)) < 1`, `tau_N_hi ≥ tauCoeff N`, and `(1/2) e^{z²} ≤ radialDiagKernel z`
   for `z ≥ 1`, the monomial tail `k ≥ N` is bounded by `epsTail ρ_L ρ_U N tau_N_hi * ∫ D_sec f² dμ`.
-/

namespace InfoTheory.PaperProofs.StandardSimplexDecoupledSecant

open Real Set MeasureTheory Filter
open scoped BigOperators Topology

/-! ### Section 1: The Kernel `Φ(s)` and Exact Mills' Ratio Bounds -/

/-- `Φ(s) = 4 ∫_0^∞ y e^{-y² + 2 s y} dy`. -/
noncomputable def phiKernel (s : ℝ) : ℝ :=
  4 * ∫ y in Ioi (0 : ℝ), y * exp (-y ^ 2 + 2 * s * y)

theorem integrableOn_phiKernel (s : ℝ) :
    IntegrableOn (fun y : ℝ => y * exp (-y ^ 2 + 2 * s * y)) (Ioi 0) volume := by
  have heq : (fun y : ℝ => y * exp (-y ^ 2 + 2 * s * y)) =
      fun y => exp (s ^ 2) * ((y - s) * exp (-(y - s) ^ 2) + s * exp (-(y - s) ^ 2)) := by
    ext y
    have h1 : exp (-y ^ 2 + 2 * s * y) = exp (s ^ 2) * exp (-(y - s) ^ 2) := by
      rw [← exp_add]; congr 1; ring
    rw [h1]; ring
  rw [heq]
  have h1 : Integrable (fun y : ℝ => (y - s) * exp (-(y - s) ^ 2)) volume := by
    have h0 : Integrable (fun u : ℝ => u * exp (-u ^ 2)) volume := by
      simpa [neg_mul] using integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
    exact h0.comp_sub_right s
  have h2 : Integrable (fun y : ℝ => s * exp (-(y - s) ^ 2)) volume := by
    have h0 : Integrable (fun u : ℝ => exp (-u ^ 2)) volume := by
      simpa [neg_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
    exact (h0.comp_sub_right s).const_mul s
  exact ((h1.add h2).const_mul (exp (s ^ 2))).integrableOn

/-- Exact identity `Φ(s) = 2 + 4 s e^{s²} ∫_{-s}^∞ e^{-u²} du`. -/
theorem phiKernel_eq (s : ℝ) :
    phiKernel s = 2 + 4 * s * exp (s ^ 2) * ∫ u in Ioi (-s), exp (-u ^ 2) := by
  unfold phiKernel
  have heq : (fun y : ℝ => y * exp (-y ^ 2 + 2 * s * y)) =
      fun y => exp (s ^ 2) * ((y - s) * exp (-(y - s) ^ 2) + s * exp (-(y - s) ^ 2)) := by
    ext y
    have h1 : exp (-y ^ 2 + 2 * s * y) = exp (s ^ 2) * exp (-(y - s) ^ 2) := by
      rw [← exp_add]; congr 1; ring
    rw [h1]; ring
  rw [heq, integral_const_mul]
  have h1 : IntegrableOn (fun y : ℝ => (y - s) * exp (-(y - s) ^ 2)) (Ioi 0) volume := by
    have h0 : Integrable (fun u : ℝ => u * exp (-u ^ 2)) volume := by
      simpa [neg_mul] using integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
    exact (h0.comp_sub_right s).integrableOn
  have h2 : IntegrableOn (fun y : ℝ => s * exp (-(y - s) ^ 2)) (Ioi 0) volume := by
    have h0 : Integrable (fun u : ℝ => exp (-u ^ 2)) volume := by
      simpa [neg_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
    exact ((h0.comp_sub_right s).const_mul s).integrableOn
  rw [integral_add h1 h2, integral_const_mul]
  -- Shift `u = y - s` on `Ioi 0` → `Ioi (-s)`:
  have hshift_Ioi : ∀ F : ℝ → ℝ, ∫ y in Ioi (0 : ℝ), F (y - s) = ∫ u in Ioi (-s), F u := by
    intro F
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
    have h1 := MeasureTheory.integral_sub_right_eq_self (μ := volume) (fun u : ℝ => (Ioi (-s)).indicator F u) s
    rw [← h1]
    congr 1; ext y
    by_cases hy : (0 : ℝ) < y
    · have hys : -s < y - s := by linarith
      simp [Set.indicator, Set.mem_Ioi, hy, hys]
    · have hys : ¬ (-s < y - s) := by linarith
      simp [Set.indicator, Set.mem_Ioi, hy, hys]
  have hshift1 := hshift_Ioi (fun u : ℝ => u * exp (-u ^ 2))
  have hshift2 := hshift_Ioi (fun u : ℝ => exp (-u ^ 2))
  rw [hshift1, hshift2]
  -- Evaluate `∫_{-s}^∞ u e^{-u²} du = (1/2) e^{-s²}` by FTC:
  have hint_u : ∫ u in Ioi (-s), u * exp (-u ^ 2) = (1 / 2 : ℝ) * exp (-s ^ 2) := by
    have hderiv : ∀ x ∈ Ici (-s),
        HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * exp (-t ^ 2)) (x * exp (-x ^ 2)) x := by
      intro x _
      have hsq : HasDerivAt (fun t : ℝ => -t ^ 2) (-2 * x) x := by
        convert (hasDerivAt_pow 2 x).neg using 1; ring
      convert hsq.exp.const_mul (-(1 / 2 : ℝ)) using 1; ring
    have hlim : Tendsto (fun t : ℝ => -(1 / 2 : ℝ) * exp (-t ^ 2)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun t : ℝ => -t ^ 2) atTop atBot := by
        have hpow : Tendsto (fun t : ℝ => t ^ 2) atTop atTop :=
          tendsto_pow_atTop (by norm_num : 2 ≠ 0)
        simpa using Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr zero_lt_one) hpow
      simpa using (Real.tendsto_exp_atBot.comp hsq).const_mul (-(1 / 2 : ℝ))
    have hu_int : IntegrableOn (fun u : ℝ => u * exp (-u ^ 2)) (Ioi (-s)) volume := by
      simpa [neg_mul] using (integrable_mul_exp_neg_mul_sq zero_lt_one).integrableOn
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hu_int hlim
    simp only [neg_sq] at hftc
    linarith
  rw [hint_u]
  have hexp : exp (s ^ 2) * exp (-s ^ 2) = 1 := by rw [← exp_add]; simp
  linear_combination 2 * hexp

/-- Mills' ratio: for `s > 0`, `∫_s^∞ e^{-u²} du ≤ e^{-s²} / (2 s)`. -/
theorem mills_ratio_le {s : ℝ} (hs : 0 < s) :
    ∫ u in Ioi s, exp (-u ^ 2) ≤ exp (-s ^ 2) / (2 * s) := by
  have hint1 : IntegrableOn (fun u : ℝ => exp (-u ^ 2)) (Ioi s) volume := by
    simpa [neg_mul] using (integrable_exp_neg_mul_sq zero_lt_one).integrableOn
  have hint2 : IntegrableOn (fun u : ℝ => (1 / s) * (u * exp (-u ^ 2))) (Ioi s) volume := by
    simpa [neg_mul] using ((integrable_mul_exp_neg_mul_sq zero_lt_one).const_mul (1 / s)).integrableOn
  have hmono : ∫ u in Ioi s, exp (-u ^ 2) ≤ ∫ u in Ioi s, (1 / s) * (u * exp (-u ^ 2)) := by
    apply setIntegral_mono_on hint1 hint2 measurableSet_Ioi
    intro u hu
    have : s ≤ u := hu.le
    have h1 : 1 ≤ (1 / s) * u := by rw [one_div_mul_eq_div, one_le_div hs]; exact this
    have := mul_le_mul_of_nonneg_right h1 (exp_pos (-u ^ 2)).le
    linarith
  have heval : ∫ u in Ioi s, u * exp (-u ^ 2) = (1 / 2 : ℝ) * exp (-s ^ 2) := by
    have hderiv : ∀ x ∈ Ici s,
        HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * exp (-t ^ 2)) (x * exp (-x ^ 2)) x := by
      intro x _
      have hsq : HasDerivAt (fun t : ℝ => -t ^ 2) (-2 * x) x := by
        convert (hasDerivAt_pow 2 x).neg using 1; ring
      convert hsq.exp.const_mul (-(1 / 2 : ℝ)) using 1; ring
    have hlim : Tendsto (fun t : ℝ => -(1 / 2 : ℝ) * exp (-t ^ 2)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun t : ℝ => -t ^ 2) atTop atBot := by
        have hpow : Tendsto (fun t : ℝ => t ^ 2) atTop atTop :=
          tendsto_pow_atTop (by norm_num : 2 ≠ 0)
        simpa using Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr zero_lt_one) hpow
      simpa using (Real.tendsto_exp_atBot.comp hsq).const_mul (-(1 / 2 : ℝ))
    have hu_int : IntegrableOn (fun u : ℝ => u * exp (-u ^ 2)) (Ioi s) volume := by
      simpa [neg_mul] using (integrable_mul_exp_neg_mul_sq zero_lt_one).integrableOn
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hu_int hlim
    linarith
  have hcm : ∫ u in Ioi s, (1 / s) * (u * exp (-u ^ 2)) = (1 / s) * ∫ u in Ioi s, u * exp (-u ^ 2) :=
    MeasureTheory.integral_const_mul (μ := volume.restrict (Ioi s)) (1 / s) (fun u : ℝ => u * exp (-u ^ 2))
  rw [hcm, heval] at hmono
  calc ∫ u in Ioi s, exp (-u ^ 2) ≤ 1 / s * (1 / 2 * exp (-s ^ 2)) := hmono
    _ = exp (-s ^ 2) / (2 * s) := by ring

/-- Exact lower bound: for ALL `s > 0`, `4 √π s e^{s²} ≤ Φ(s)`! -/
theorem phiKernel_ge_of_pos {s : ℝ} (hs : 0 < s) :
    4 * sqrt π * s * exp (s ^ 2) ≤ phiKernel s := by
  rw [phiKernel_eq]
  have hint_all : Integrable (fun u : ℝ => exp (-u ^ 2)) volume := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq zero_lt_one
  have hsplit : (∫ u in Iic (-s), exp (-u ^ 2)) + (∫ u in Ioi (-s), exp (-u ^ 2)) =
      ∫ u : ℝ, exp (-u ^ 2) := by
    rw [← setIntegral_union (Iic_disjoint_Ioi (le_refl (-s))) measurableSet_Ioi
      hint_all.integrableOn hint_all.integrableOn, Iic_union_Ioi, setIntegral_univ]
  have hfull : ∫ u : ℝ, exp (-u ^ 2) = sqrt π := by simpa using integral_gaussian (1 : ℝ)
  have hsym : ∫ u in Iic (-s), exp (-u ^ 2) = ∫ u in Ioi s, exp (-u ^ 2) := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic.symm,
      ← MeasureTheory.integral_indicator measurableSet_Iio,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
    have hneg := MeasureTheory.integral_neg_eq_self (fun u : ℝ => (Ioi s).indicator (fun x : ℝ => exp (-x ^ 2)) u) volume
    rw [← hneg]
    congr 1; ext u
    by_cases hu : u < -s
    · have hu' : s < -u := by linarith
      simp [Set.indicator, Set.mem_Iio, Set.mem_Ioi, hu, hu', neg_sq]
    · have hu' : ¬ (s < -u) := by linarith
      simp [Set.indicator, Set.mem_Iio, Set.mem_Ioi, hu, hu']
  have hge : sqrt π - exp (-s ^ 2) / (2 * s) ≤ ∫ u in Ioi (-s), exp (-u ^ 2) := by
    linarith [hsplit, hfull, hsym, mills_ratio_le hs]
  have hmul := mul_le_mul_of_nonneg_left hge (by positivity : 0 ≤ 4 * s * exp (s ^ 2))
  have hexp : exp (s ^ 2) * exp (-s ^ 2) = 1 := by rw [← exp_add]; simp
  have hcancel : 4 * s * exp (s ^ 2) * (exp (-s ^ 2) / (2 * s)) = 2 := by
    have : 4 * s * exp (s ^ 2) * (exp (-s ^ 2) / (2 * s)) = 2 * (exp (s ^ 2) * exp (-s ^ 2)) := by
      field_simp [hs.ne']; ring
    rw [this, hexp, mul_one]
  linarith

/-- Upper bound for `s ≥ 0`: `Φ(s) ≤ 2 + 4 √π s e^{s²}`. -/
theorem phiKernel_le_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    phiKernel s ≤ 2 + 4 * sqrt π * s * exp (s ^ 2) := by
  rw [phiKernel_eq]
  have hint_all : Integrable (fun u : ℝ => exp (-u ^ 2)) volume := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq zero_lt_one
  have hle : ∫ u in Ioi (-s), exp (-u ^ 2) ≤ sqrt π := by
    have h1 : ∫ u in Ioi (-s), exp (-u ^ 2) ≤ ∫ u : ℝ, exp (-u ^ 2) :=
      setIntegral_le_integral hint_all (Eventually.of_forall fun u => (exp_pos _).le)
    have hfull : ∫ u : ℝ, exp (-u ^ 2) = sqrt π := by simpa using integral_gaussian (1 : ℝ)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 4 * s * exp (s ^ 2))
  linarith

/-- Bounds for `s ≤ 0`: `0 ≤ Φ(s) ≤ 2`. -/
theorem phiKernel_le_two_of_nonpos {s : ℝ} (hs : s ≤ 0) : phiKernel s ≤ 2 := by
  rw [phiKernel_eq]
  have hint_nn : 0 ≤ ∫ u in Ioi (-s), exp (-u ^ 2) :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ => (exp_pos _).le
  have hterm : 4 * s * exp (s ^ 2) * ∫ u in Ioi (-s), exp (-u ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (exp_pos _).le) hint_nn
  linarith

theorem phiKernel_nonneg (s : ℝ) : 0 ≤ phiKernel s := by
  unfold phiKernel
  have : 0 ≤ ∫ y in Ioi (0 : ℝ), y * exp (-y ^ 2 + 2 * s * y) :=
    setIntegral_nonneg measurableSet_Ioi fun y hy => mul_nonneg hy.le (exp_pos _).le
  linarith

/-! ### Section 2: Exact Representation `(eq:Dtilde-Phi)` and Lemma 6(a) (`z ≥ 3`) -/

/-- Exact Fubini representation `(eq:Dtilde-Phi)`:
`4 D_tilde(z) = ∫_0^{2/3} (2 - 5 w) Φ(z cos(π w)) dw + 2 ∫_{2/3}^1 (1 - w) Φ(z cos(π w)) dw
                 - (1/3 - 2 C_sec) Φ(-z) - 2 C_sec Φ(-z/2)`. -/
theorem four_mul_radialDiagKernel_eq (z : ℝ) :
    4 * radialDiagKernel z =
      (∫ w in (0 : ℝ)..(2 / 3), (2 - 5 * w) * phiKernel (z * cosineKernel w)) +
      2 * (∫ w in (2 / 3 : ℝ)..(1 : ℝ), (1 - w) * phiKernel (z * cosineKernel w)) -
      (1 / 3 - 2 * secantConstant) * phiKernel (-z) -
      2 * secantConstant * phiKernel (-z / 2) := by
  -- Helper Fubini swap: `4 ∫_0^∞ y e^{-y²} (∫_u^v g(w) e^{2 z y cos(π w)} dw) dy = ∫_u^v g(w) Φ(z cos(π w)) dw`
  have hfubini : ∀ (u v : ℝ), u ≤ v → ∀ (g : ℝ → ℝ), Continuous g →
      4 * ∫ y in Ioi (0 : ℝ), y * exp (-y ^ 2) * (∫ w in u..v, g w * exponentialKernel (2 * z * y) w) =
      ∫ w in u..v, g w * phiKernel (z * cosineKernel w) := by
    intro u v huv g hg
    have hstep1 : ∀ y : ℝ,
        y * exp (-y ^ 2) * (∫ w in u..v, g w * exponentialKernel (2 * z * y) w) =
        ∫ w in Ioc u v, g w * (y * exp (-y ^ 2 + 2 * (z * cosineKernel w) * y)) := by
      intro y
      rw [intervalIntegral.integral_of_le huv, ← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun w _ => ?_
      unfold exponentialKernel
      have : exp (-y ^ 2) * exp (2 * z * y * cosineKernel w) =
          exp (-y ^ 2 + 2 * (z * cosineKernel w) * y) := by
        rw [← exp_add]; congr 1; ring
      linear_combination g w * y * this
    simp_rw [hstep1]
    -- Product integrability on `Ioi 0 × Ioc u v`:
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM u ⟨le_refl u, huv⟩)
    have hprod_int : Integrable
        (Function.uncurry fun y w : ℝ => g w * (y * exp (-y ^ 2 + 2 * (z * cosineKernel w) * y)))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc u v))) := by
      have hdom_y : Integrable (fun y : ℝ => M * (y * exp (-y ^ 2 + 2 * |z| * y))) (volume.restrict (Ioi (0 : ℝ))) :=
        (integrableOn_phiKernel |z|).const_mul M
      have hdom_w : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc u v)) :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      have hdom_prod := hdom_y.mul_prod hdom_w
      refine hdom_prod.mono' ?_ ?_
      · have hcont : Continuous (fun p : ℝ × ℝ =>
            g p.2 * (p.1 * exp (-p.1 ^ 2 + 2 * (z * cosineKernel p.2) * p.1))) := by
          unfold cosineKernel; fun_prop
        exact hcont.aestronglyMeasurable
      · have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc u v))),
            p.1 ∈ Ioi (0 : ℝ) ∧ p.2 ∈ Ioc u v := by
          rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)
        filter_upwards [hae] with p ⟨hy, hw⟩
        have hy' : 0 < p.1 := hy
        simp only [Function.uncurry, Real.norm_eq_abs, abs_mul, abs_of_pos hy', abs_of_pos (exp_pos _), mul_one]
        have hgw : |g p.2| ≤ M := by simpa [Real.norm_eq_abs] using hM p.2 ⟨hw.1.le, hw.2⟩
        have hcos : z * cosineKernel p.2 ≤ |z| := by
          calc z * cosineKernel p.2 ≤ |z * cosineKernel p.2| := le_abs_self _
            _ = |z| * |cosineKernel p.2| := abs_mul _ _
            _ ≤ |z| * 1 := mul_le_mul_of_nonneg_left (by unfold cosineKernel; exact abs_cos_le_one _) (abs_nonneg _)
            _ = |z| := mul_one _
        have hexp : exp (-p.1 ^ 2 + 2 * (z * cosineKernel p.2) * p.1) ≤ exp (-p.1 ^ 2 + 2 * |z| * p.1) :=
          exp_le_exp.mpr (by nlinarith)
        have h1 : p.1 * exp (-p.1 ^ 2 + 2 * (z * cosineKernel p.2) * p.1) ≤
            p.1 * exp (-p.1 ^ 2 + 2 * |z| * p.1) :=
          mul_le_mul_of_nonneg_left hexp hy'.le
        exact mul_le_mul hgw h1 (mul_nonneg hy'.le (exp_pos _).le) hM0
    rw [MeasureTheory.integral_integral_swap hprod_int, intervalIntegral.integral_of_le huv,
      ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun w _ => ?_
    rw [MeasureTheory.integral_const_mul]
    unfold phiKernel; ring
  -- Now expand `4 * radialDiagKernel z = 16 * ∫_0^∞ y e^{-y²} W_sec(2 z y) dy`:
  unfold radialDiagKernel
  have hW_expand : ∀ y : ℝ,
      y * exp (-y ^ 2) * diagCoefficient (2 * z * y) =
      (1 / 4 : ℝ) * (
        y * exp (-y ^ 2) * (∫ w in (0 : ℝ)..(2 / 3), (2 - 5 * w) * exponentialKernel (2 * z * y) w) +
        2 * (y * exp (-y ^ 2) * (∫ w in (2 / 3 : ℝ)..(1 : ℝ), (1 - w) * exponentialKernel (2 * z * y) w)) -
        (1 / 3 - 2 * secantConstant) * (y * exp (-y ^ 2 + 2 * (-z) * y)) -
        2 * secantConstant * (y * exp (-y ^ 2 + 2 * (-z / 2) * y))) := by
    intro y
    unfold diagCoefficient differenceCoefficient secantCoefficient
    have hcont_B : Continuous (fun w => (1 - w) * exponentialKernel (2 * z * y) w) := by
      unfold exponentialKernel cosineKernel; fun_prop
    have hcont_A : Continuous (fun w => w * exponentialKernel (2 * z * y) w) := by
      unfold exponentialKernel cosineKernel; fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_B.intervalIntegrable 0 (2 / 3)) (hcont_B.intervalIntegrable (2 / 3) 1)]
    have hcomb : 2 * (∫ w in (0 : ℝ)..(2 / 3), (1 - w) * exponentialKernel (2 * z * y) w) -
        3 * (∫ w in (0 : ℝ)..(2 / 3), w * exponentialKernel (2 * z * y) w) =
        ∫ w in (0 : ℝ)..(2 / 3), (2 - 5 * w) * exponentialKernel (2 * z * y) w := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub
          ((hcont_B.intervalIntegrable _ _).const_mul 2)
          ((hcont_A.intervalIntegrable _ _).const_mul 3)]
      exact intervalIntegral.integral_congr fun w _ => by ring
    have he1 : exp (-y ^ 2) * exp (-(2 * z * y)) = exp (-y ^ 2 + 2 * (-z) * y) := by
      rw [← exp_add]; congr 1; ring
    have he2 : exp (-y ^ 2) * exp (-(2 * z * y) / 2) = exp (-y ^ 2 + 2 * (-z / 2) * y) := by
      rw [← exp_add]; congr 1; ring
    linear_combination (1 / 4 : ℝ) * y * exp (-y ^ 2) * hcomb -
      (1 / 4 : ℝ) * (1 / 3 - 2 * secantConstant) * y * he1 -
      (1 / 2 : ℝ) * secantConstant * y * he2
  -- Integrability of each of the 4 terms on `Ioi 0`:
  have hint_piece : ∀ (u v : ℝ), u ≤ v → ∀ (g : ℝ → ℝ), Continuous g →
      IntegrableOn (fun y : ℝ => y * exp (-y ^ 2) * ∫ w in u..v, g w * exponentialKernel (2 * z * y) w) (Ioi 0) volume := by
    intro u v huv g hg
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM u ⟨le_refl u, huv⟩)
    have hdom : IntegrableOn (fun y : ℝ => (M * (v - u)) * (y * exp (-y ^ 2 + 2 * |z| * y))) (Ioi 0) volume :=
      (integrableOn_phiKernel |z|).const_mul _
    refine hdom.mono' ?_ ?_
    · have hcont : Continuous (fun y : ℝ => y * exp (-y ^ 2) * ∫ w in u..v, g w * exponentialKernel (2 * z * y) w) := by
        have hI : Continuous (fun y : ℝ => ∫ w in u..v, g w * exponentialKernel (2 * z * y) w) := by
          apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          unfold exponentialKernel cosineKernel; fun_prop
        exact (continuous_id.mul (Real.continuous_exp.comp (continuous_id.pow 2).neg)).mul hI
      exact hcont.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy' : 0 < y := hy
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hy', abs_of_pos (exp_pos _)]
      have hint_b : |∫ w in u..v, g w * exponentialKernel (2 * z * y) w| ≤ M * exp (2 * |z| * y) * (v - u) := by
        calc |∫ w in u..v, g w * exponentialKernel (2 * z * y) w|
            ≤ ∫ w in u..v, |g w * exponentialKernel (2 * z * y) w| :=
              intervalIntegral.abs_integral_le_integral_abs huv
          _ ≤ ∫ _ in u..v, M * exp (2 * |z| * y) := by
              apply intervalIntegral.integral_mono_on huv
                ((hg.mul (by unfold exponentialKernel cosineKernel; fun_prop)).abs.intervalIntegrable _ _)
                intervalIntegrable_const
              intro w hw
              dsimp only [Pi.mul_apply]
              unfold exponentialKernel
              rw [abs_mul, abs_of_pos (exp_pos _)]
              have hgw : |g w| ≤ M := by simpa [Real.norm_eq_abs] using hM w hw
              have hexp : exp (2 * z * y * cosineKernel w) ≤ exp (2 * |z| * y) := by
                apply exp_le_exp.mpr
                have hcos : z * cosineKernel w ≤ |z| := by
                  calc z * cosineKernel w ≤ |z * cosineKernel w| := le_abs_self _
                    _ = |z| * |cosineKernel w| := abs_mul _ _
                    _ ≤ |z| * 1 := mul_le_mul_of_nonneg_left (by unfold cosineKernel; exact abs_cos_le_one _) (abs_nonneg _)
                    _ = |z| := mul_one _
                nlinarith
              exact mul_le_mul hgw hexp (exp_pos _).le hM0
          _ = M * exp (2 * |z| * y) * (v - u) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hexp_eq : exp (-y ^ 2) * exp (2 * |z| * y) = exp (-y ^ 2 + 2 * |z| * y) := (exp_add _ _).symm
      calc y * exp (-y ^ 2) * |∫ w in u..v, g w * exponentialKernel (2 * z * y) w|
          ≤ y * exp (-y ^ 2) * (M * exp (2 * |z| * y) * (v - u)) :=
            mul_le_mul_of_nonneg_left hint_b (mul_nonneg hy'.le (exp_pos _).le)
        _ = M * (v - u) * (y * (exp (-y ^ 2) * exp (2 * |z| * y))) := by ring
        _ = M * (v - u) * (y * exp (-y ^ 2 + 2 * |z| * y)) := by rw [hexp_eq]
  have hi1 : Integrable (fun y : ℝ => y * exp (-y ^ 2) * ∫ w in (0 : ℝ)..(2 / 3), (2 - 5 * w) * exponentialKernel (2 * z * y) w) (volume.restrict (Ioi 0)) :=
    hint_piece 0 (2 / 3) (by norm_num) (fun w => 2 - 5 * w) (by fun_prop)
  have hi2 : Integrable (fun y : ℝ => 2 * (y * exp (-y ^ 2) * ∫ w in (2 / 3 : ℝ)..(1 : ℝ), (1 - w) * exponentialKernel (2 * z * y) w)) (volume.restrict (Ioi 0)) :=
    (hint_piece (2 / 3) 1 (by norm_num) (fun w => 1 - w) (by fun_prop)).const_mul 2
  have hi3 : Integrable (fun y : ℝ => (1 / 3 - 2 * secantConstant) * (y * exp (-y ^ 2 + 2 * (-z) * y))) (volume.restrict (Ioi 0)) :=
    (integrableOn_phiKernel (-z)).const_mul (1 / 3 - 2 * secantConstant)
  have hi4 : Integrable (fun y : ℝ => 2 * secantConstant * (y * exp (-y ^ 2 + 2 * (-z / 2) * y))) (volume.restrict (Ioi 0)) :=
    (integrableOn_phiKernel (-z / 2)).const_mul (2 * secantConstant)
  have hset : ∫ y in Ioi (0 : ℝ), y * exp (-y ^ 2) * diagCoefficient (2 * z * y) =
      (1 / 4 : ℝ) * (
        (∫ y in Ioi (0 : ℝ), y * exp (-y ^ 2) * ∫ w in (0 : ℝ)..(2 / 3), (2 - 5 * w) * exponentialKernel (2 * z * y) w) +
        2 * (∫ y in Ioi (0 : ℝ), y * exp (-y ^ 2) * ∫ w in (2 / 3 : ℝ)..(1 : ℝ), (1 - w) * exponentialKernel (2 * z * y) w) -
        (1 / 3 - 2 * secantConstant) * (∫ y in Ioi (0 : ℝ), y * exp (-y ^ 2 + 2 * (-z) * y)) -
        2 * secantConstant * (∫ y in Ioi (0 : ℝ), y * exp (-y ^ 2 + 2 * (-z / 2) * y))) := by
    simp_rw [hW_expand]
    have hs1 := integral_sub (μ := volume.restrict (Ioi (0 : ℝ)))
      (f := fun y => (y * exp (-y ^ 2) * ∫ w in (0 : ℝ)..(2 / 3), (2 - 5 * w) * exponentialKernel (2 * z * y) w) +
        2 * (y * exp (-y ^ 2) * ∫ w in (2 / 3 : ℝ)..(1 : ℝ), (1 - w) * exponentialKernel (2 * z * y) w) -
        (1 / 3 - 2 * secantConstant) * (y * exp (-y ^ 2 + 2 * (-z) * y)))
      (g := fun y => 2 * secantConstant * (y * exp (-y ^ 2 + 2 * (-z / 2) * y))) ((hi1.add hi2).sub hi3) hi4
    have hs2 := integral_sub (μ := volume.restrict (Ioi (0 : ℝ)))
      (f := fun y => (y * exp (-y ^ 2) * ∫ w in (0 : ℝ)..(2 / 3), (2 - 5 * w) * exponentialKernel (2 * z * y) w) +
        2 * (y * exp (-y ^ 2) * ∫ w in (2 / 3 : ℝ)..(1 : ℝ), (1 - w) * exponentialKernel (2 * z * y) w))
      (g := fun y => (1 / 3 - 2 * secantConstant) * (y * exp (-y ^ 2 + 2 * (-z) * y))) (hi1.add hi2) hi3
    have ha1 := integral_add (μ := volume.restrict (Ioi (0 : ℝ)))
      (f := fun y => y * exp (-y ^ 2) * ∫ w in (0 : ℝ)..(2 / 3), (2 - 5 * w) * exponentialKernel (2 * z * y) w)
      (g := fun y => 2 * (y * exp (-y ^ 2) * ∫ w in (2 / 3 : ℝ)..(1 : ℝ), (1 - w) * exponentialKernel (2 * z * y) w)) hi1 hi2
    rw [integral_const_mul, hs1, hs2, ha1,
      MeasureTheory.integral_const_mul (μ := volume.restrict (Ioi (0 : ℝ))) 2,
      MeasureTheory.integral_const_mul (μ := volume.restrict (Ioi (0 : ℝ))) (1 / 3 - 2 * secantConstant),
      MeasureTheory.integral_const_mul (μ := volume.restrict (Ioi (0 : ℝ))) (2 * secantConstant)]
  rw [hset]
  have hf1 := hfubini 0 (2 / 3) (by norm_num) (fun w => 2 - 5 * w) (by fun_prop)
  have hf2 := hfubini (2 / 3) 1 (by norm_num) (fun w => 1 - w) (by fun_prop)
  have hp1 : phiKernel (-z) = 4 * ∫ y in Ioi (0 : ℝ), y * exp (-y ^ 2 + 2 * (-z) * y) := rfl
  have hp2 : phiKernel (-z / 2) = 4 * ∫ y in Ioi (0 : ℝ), y * exp (-y ^ 2 + 2 * (-z / 2) * y) := rfl
  rw [hp1, hp2]
  linarith

/-- Continuity of `phiKernel`. -/
private lemma continuous_phiKernel : Continuous phiKernel := by
  have heq : phiKernel = fun s => 2 + 4 * s * exp (s ^ 2) * (sqrt π - ∫ u in Iic (-s), exp (-u ^ 2)) := by
    ext s
    rw [phiKernel_eq]
    have hint_all : Integrable (fun u : ℝ => exp (-u ^ 2)) volume := by
      simpa [neg_mul] using integrable_exp_neg_mul_sq zero_lt_one
    have hfull : ∫ u : ℝ, exp (-u ^ 2) = sqrt π := by simpa using integral_gaussian (1 : ℝ)
    have hunion : (∫ u in Iic (-s), exp (-u ^ 2)) + (∫ u in Ioi (-s), exp (-u ^ 2)) =
        ∫ u : ℝ, exp (-u ^ 2) := by
      rw [← setIntegral_union (Iic_disjoint_Ioi (le_refl (-s))) measurableSet_Ioi
        hint_all.integrableOn hint_all.integrableOn, Iic_union_Ioi, setIntegral_univ]
    have : ∫ u in Ioi (-s), exp (-u ^ 2) = sqrt π - ∫ u in Iic (-s), exp (-u ^ 2) := by linarith
    rw [this]
  rw [heq]
  have hIic : (fun s : ℝ => ∫ u in Iic (-s), exp (-u ^ 2)) =
      fun s => (∫ u in Iic (0 : ℝ), exp (-u ^ 2)) + ∫ u in (0 : ℝ)..(-s), exp (-u ^ 2) := by
    ext s
    have hint_all : Integrable (fun u : ℝ => exp (-u ^ 2)) volume := by
      simpa [neg_mul] using integrable_exp_neg_mul_sq zero_lt_one
    rcases le_total (-s) 0 with hle | hge
    · rw [intervalIntegral.integral_of_ge hle]
      have hdisj : Disjoint (Iic (-s)) (Ioc (-s) 0) :=
        Set.disjoint_left.mpr fun x hx1 hx2 => not_lt_of_ge hx1 hx2.1
      have hunion : Iic (-s) ∪ Ioc (-s) 0 = Iic 0 := Iic_union_Ioc_eq_Iic hle
      have hsum := setIntegral_union hdisj measurableSet_Ioc hint_all.integrableOn hint_all.integrableOn
      rw [hunion] at hsum; linarith
    · rw [intervalIntegral.integral_of_le hge]
      have hdisj : Disjoint (Iic (0 : ℝ)) (Ioc 0 (-s)) :=
        Set.disjoint_left.mpr fun x hx1 hx2 => not_lt_of_ge hx1 hx2.1
      have hunion : Iic (0 : ℝ) ∪ Ioc 0 (-s) = Iic (-s) := Iic_union_Ioc_eq_Iic hge
      have hsum := setIntegral_union hdisj measurableSet_Ioc hint_all.integrableOn hint_all.integrableOn
      rw [hunion] at hsum; linarith
  have hcont_int : Continuous (fun t : ℝ => ∫ u in (0 : ℝ)..t, exp (-u ^ 2)) :=
    intervalIntegral.continuous_primitive (fun a b => (Real.continuous_exp.comp (continuous_id.pow 2).neg).intervalIntegrable a b) 0
  have hcont_Iic : Continuous (fun s : ℝ => ∫ u in Iic (-s), exp (-u ^ 2)) := by
    rw [hIic]; exact continuous_const.add (hcont_int.comp continuous_neg)
  exact continuous_const.add (((continuous_const.mul continuous_id).mul
    (Real.continuous_exp.comp (continuous_id.pow 2))).mul (continuous_const.sub hcont_Iic))

set_option maxHeartbeats 800000 in
/-- **Lemma 6(a) (`lem:Dasymp`) — Analytic Asymptotic Exponential Lower Bound:**
for every `z ≥ 3`, `(4 / 5) * exp (z ^ 2) ≤ radialDiagKernel z`. -/
theorem radialDiagKernel_ge_asymptotic {z : ℝ} (hz : 3 ≤ z) :
    (4 / 5 : ℝ) * exp (z ^ 2) ≤ radialDiagKernel z := by
  have hz0 : 0 < z := by linarith
  have hpi_lo : (31415 / 10000 : ℝ) < π := by linarith [pi_gt_d4]
  have hpi_hi : π < (31416 / 10000 : ℝ) := by linarith [pi_lt_d4]
  have hspi_lo : (17724 / 10000 : ℝ) < sqrt π := by
    have : (17724 / 10000 : ℝ) ^ 2 < π := by linarith [show (17724 / 10000 : ℝ) ^ 2 < 31415 / 10000 by norm_num]
    nlinarith [sq_sqrt pi_pos.le, sqrt_nonneg π]
  have hspi_hi : sqrt π < (17725 / 10000 : ℝ) := by
    have : π < (17725 / 10000 : ℝ) ^ 2 := by linarith [show (31416 / 10000 : ℝ) < (17725 / 10000 : ℝ) ^ 2 by norm_num]
    nlinarith [sq_sqrt pi_pos.le, sqrt_nonneg π]
  -- Lower bound `e ≥ 8/3` from `1 + 1 + 1/2 + 1/6 ≤ exp 1`:
  have hexp1_ge : (8 / 3 : ℝ) ≤ exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h; linarith
  have hexp5_ge : (134 : ℝ) ≤ exp 5 := by
    have h1 : (8 / 3 : ℝ) ^ 5 ≤ (exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) hexp1_ge 5
    rw [← exp_nat_mul] at h1; norm_num at h1; linarith
  have hexp8_ge : (2557 : ℝ) ≤ exp 8 := by
    have h1 : (8 / 3 : ℝ) ^ 8 ≤ (exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) hexp1_ge 8
    rw [← exp_nat_mul] at h1; norm_num at h1; linarith
  have hphi_cont : Continuous phiKernel := continuous_phiKernel
  -- Start from `four_mul_radialDiagKernel_eq z`:
  have h4 := four_mul_radialDiagKernel_eq z
  have htail_nn : 0 ≤ ∫ w in (2 / 3 : ℝ)..(1 : ℝ), (1 - w) * phiKernel (z * cosineKernel w) :=
    intervalIntegral.integral_nonneg (by norm_num) fun w hw =>
      mul_nonneg (by linarith [hw.2]) (phiKernel_nonneg _)
  have hexp_sub_le : (1 / 3 - 2 * secantConstant) * phiKernel (-z) +
      2 * secantConstant * phiKernel (-z / 2) ≤ 2 / 3 := by
    have hc1 := one_third_sub_two_secantConstant_pos
    have hc2 := secantConstant_pos
    have h1 := phiKernel_le_two_of_nonpos (show -z ≤ 0 by linarith)
    have h2 := phiKernel_le_two_of_nonpos (show -z / 2 ≤ 0 by linarith)
    nlinarith
  -- Split `∫_0^{2/3} (2 - 5 w) Φ(z cos(π w)) dw` at `1/4` and `2/5`:
  have hcont_main : Continuous (fun w => (2 - 5 * w) * phiKernel (z * cosineKernel w)) := by
    unfold cosineKernel
    exact (continuous_const.sub (continuous_const.mul continuous_id)).mul
      (hphi_cont.comp (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))))
  have hsplit : ∫ w in (0 : ℝ)..(2 / 3), (2 - 5 * w) * phiKernel (z * cosineKernel w) =
      (∫ w in (0 : ℝ)..(1 / 4), (2 - 5 * w) * phiKernel (z * cosineKernel w)) +
      (∫ w in (1 / 4 : ℝ)..(2 / 5), (2 - 5 * w) * phiKernel (z * cosineKernel w)) +
      (∫ w in (2 / 5 : ℝ)..(2 / 3), (2 - 5 * w) * phiKernel (z * cosineKernel w)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hcont_main.intervalIntegrable 0 (1 / 4)) (hcont_main.intervalIntegrable (1 / 4) (2 / 5)),
      intervalIntegral.integral_add_adjacent_intervals
      (hcont_main.intervalIntegrable 0 (2 / 5)) (hcont_main.intervalIntegrable (2 / 5) (2 / 3))]
  have hmid_nn : 0 ≤ ∫ w in (1 / 4 : ℝ)..(2 / 5), (2 - 5 * w) * phiKernel (z * cosineKernel w) :=
    intervalIntegral.integral_nonneg (by norm_num) fun w hw =>
      mul_nonneg (by linarith [hw.2]) (phiKernel_nonneg _)
  -- Bound negative part on `[2/5, 2/3]`: `-(∫_{2/5}^{2/3} (2 - 5 w) Φ) ≤ (1/100) * exp (z²)`:
  have hneg_part : -(∫ w in (2 / 5 : ℝ)..(2 / 3), (2 - 5 * w) * phiKernel (z * cosineKernel w)) ≤
      (1 / 100 : ℝ) * exp (z ^ 2) := by
    have hcos_25 : cos (2 * π / 5) ≤ 32 / 100 := by
      have h1 : cos (2 * π / 5) = sin (π / 10) := by
        rw [← Real.sin_pi_div_two_sub]; congr 1; ring
      rw [h1]
      have h2 := Real.sin_le (show (0 : ℝ) ≤ π / 10 by positivity)
      linarith
    have hphi_ub : ∀ w ∈ Icc (2 / 5 : ℝ) (2 / 3),
        phiKernel (z * cosineKernel w) ≤ 2 + 4 * sqrt π * ((32 / 100 : ℝ) * z) * exp (((32 / 100 : ℝ) * z) ^ 2) := by
      intro w hw
      have hcw : cosineKernel w ≤ 32 / 100 := by
        unfold cosineKernel
        have h1 : cos (π * w) ≤ cos (2 * π / 5) := by
          rw [show 2 * π / 5 = π * (2 / 5) by ring]
          exact antitoneOn_cos ⟨by positivity, by nlinarith [pi_pos]⟩
            ⟨by nlinarith [pi_pos, hw.1], by nlinarith [pi_pos, hw.2]⟩
            (mul_le_mul_of_nonneg_left hw.1 pi_pos.le)
        linarith
      rcases le_total (z * cosineKernel w) 0 with hle | hge
      · have := phiKernel_le_two_of_nonpos hle
        have : 0 ≤ 4 * sqrt π * ((32 / 100 : ℝ) * z) * exp (((32 / 100 : ℝ) * z) ^ 2) := by positivity
        linarith
      · have h1 := phiKernel_le_of_nonneg hge
        have hzc : z * cosineKernel w ≤ (32 / 100 : ℝ) * z := by nlinarith
        have hexp : exp ((z * cosineKernel w) ^ 2) ≤ exp (((32 / 100 : ℝ) * z) ^ 2) :=
          exp_le_exp.mpr (sq_le_sq' (by linarith) hzc)
        have hmul : (z * cosineKernel w) * exp ((z * cosineKernel w) ^ 2) ≤
            ((32 / 100 : ℝ) * z) * exp (((32 / 100 : ℝ) * z) ^ 2) :=
          mul_le_mul hzc hexp (exp_pos _).le (by positivity)
        nlinarith [sqrt_nonneg π]
    have hint_neg : -(∫ w in (2 / 5 : ℝ)..(2 / 3), (2 - 5 * w) * phiKernel (z * cosineKernel w)) ≤
        (8 / 45 : ℝ) * (2 + 4 * sqrt π * ((32 / 100 : ℝ) * z) * exp (((32 / 100 : ℝ) * z) ^ 2)) := by
      rw [← intervalIntegral.integral_neg]
      have hle : ∫ w in (2 / 5 : ℝ)..(2 / 3), -((2 - 5 * w) * phiKernel (z * cosineKernel w)) ≤
          ∫ w in (2 / 5 : ℝ)..(2 / 3), (5 * w - 2) *
            (2 + 4 * sqrt π * ((32 / 100 : ℝ) * z) * exp (((32 / 100 : ℝ) * z) ^ 2)) := by
        apply intervalIntegral.integral_mono_on (by norm_num)
          (hcont_main.neg.intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
        intro w hw
        have h5w : 0 ≤ 5 * w - 2 := by linarith [hw.1]
        have hub := hphi_ub w hw
        have heq_neg : -((2 - 5 * w) * phiKernel (z * cosineKernel w)) =
            (5 * w - 2) * phiKernel (z * cosineKernel w) := by ring
        change -((2 - 5 * w) * phiKernel (z * cosineKernel w)) ≤ _
        rw [heq_neg]
        exact mul_le_mul_of_nonneg_left hub h5w
      have h845 : ∫ w in (2 / 5 : ℝ)..(2 / 3), (5 * w - 2) = 8 / 45 := by
        rw [intervalIntegral.integral_sub (f := fun w => 5 * w) (g := fun _ => (2 : ℝ))
          ((continuous_const.mul continuous_id).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
          integral_id, intervalIntegral.integral_const]
        norm_num
      rw [intervalIntegral.integral_mul_const, h845] at hle
      exact hle
    -- Show `2 + 4 √π * (0.32 z) * exp(0.1024 z²) ≤ (1 / 20) * exp (z²)` for `z ≥ 3`:
    have hexp_z2 : (2557 : ℝ) ≤ exp (z ^ 2) := hexp8_ge.trans (exp_le_exp.mpr (by nlinarith))
    have hexp_gap : 2557 * z ≤ 3 * exp ((1 - (32 / 100 : ℝ) ^ 2) * z ^ 2) := by
      -- Since `z ≥ 3`, `(1 - 0.1024) z² = 0.8976 z² ≥ 8 + (z - 3)`:
      have hquad : 8 + (z - 3) ≤ (1 - (32 / 100 : ℝ) ^ 2) * z ^ 2 := by nlinarith
      have h1 : exp 8 * exp (z - 3) ≤ exp ((1 - (32 / 100 : ℝ) ^ 2) * z ^ 2) := by
        rw [← exp_add]; exact exp_le_exp.mpr hquad
      have h2 : z / 3 ≤ exp (z - 3) := by
        have := Real.add_one_le_exp (z - 3)
        linarith
      have h3 : (2557 : ℝ) * (z / 3) ≤ exp 8 * exp (z - 3) :=
        mul_le_mul hexp8_ge h2 (by positivity) (by positivity)
      linarith
    have hexp_split : exp (z ^ 2) = exp (((32 / 100 : ℝ) * z) ^ 2) * exp ((1 - (32 / 100 : ℝ) ^ 2) * z ^ 2) := by
      rw [← exp_add]; congr 1; ring
    have hprod_bound : z * exp (((32 / 100 : ℝ) * z) ^ 2) ≤ (3 / 2557 : ℝ) * exp (z ^ 2) := by
      rw [hexp_split]
      have hmul := mul_le_mul_of_nonneg_left hexp_gap (exp_pos (((32 / 100 : ℝ) * z) ^ 2)).le
      linarith
    nlinarith [exp_pos (z ^ 2)]
  -- Bound positive part on `[0, 1/4]`: `∫_0^{1/4} (2 - 5 w) Φ(z cos(π w)) dw ≥ (325 / 100) * exp (z²)`:
  have hpos_part : (325 / 100 : ℝ) * exp (z ^ 2) ≤
      ∫ w in (0 : ℝ)..(1 / 4), (2 - 5 * w) * phiKernel (z * cosineKernel w) := by
    have hpt : ∀ w ∈ Icc (0 : ℝ) (1 / 4),
        (4 * sqrt π * z * exp (z ^ 2)) * ((2 - 5 * w - π ^ 2 * w ^ 2) * exp (-(π * z * w) ^ 2)) ≤
        (2 - 5 * w) * phiKernel (z * cosineKernel w) := by
      intro w hw
      have hcos_pos : 0 < cosineKernel w := by
        unfold cosineKernel
        exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos, hw.1], by nlinarith [pi_pos, hw.2]⟩
      have hphi_lb := phiKernel_ge_of_pos (mul_pos hz0 hcos_pos)
      have h25 : 0 ≤ 2 - 5 * w := by linarith [hw.2]
      have hcos_lb : 1 - (π * w) ^ 2 / 2 ≤ cosineKernel w := by
        unfold cosineKernel; exact Real.one_sub_sq_div_two_le_cos
      have hlin_lb : 2 - 5 * w - π ^ 2 * w ^ 2 ≤ (2 - 5 * w) * cosineKernel w := by
        have h1 : (2 - 5 * w) * (1 - (π * w) ^ 2 / 2) ≤ (2 - 5 * w) * cosineKernel w :=
          mul_le_mul_of_nonneg_left hcos_lb h25
        have h2 : (2 - 5 * w) * (1 - (π * w) ^ 2 / 2) =
            2 - 5 * w - π ^ 2 * w ^ 2 + (5 / 2) * π ^ 2 * w ^ 3 := by ring
        have h3 : 0 ≤ (5 / 2 : ℝ) * π ^ 2 * w ^ 3 :=
          mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg π)) (pow_nonneg hw.1 3)
        linarith
      have hcos2_lb : 1 - (π * w) ^ 2 ≤ (cosineKernel w) ^ 2 := by
        unfold cosineKernel
        have hsin_le : sin (π * w) ≤ π * w := Real.sin_le (mul_nonneg pi_pos.le hw.1)
        have hsin_nn : 0 ≤ sin (π * w) := Real.sin_nonneg_of_nonneg_of_le_pi
          (mul_nonneg pi_pos.le hw.1) (by nlinarith [pi_pos, hw.2])
        have hsq : sin (π * w) ^ 2 ≤ (π * w) ^ 2 := pow_le_pow_left₀ hsin_nn hsin_le 2
        linarith [Real.sin_sq_add_cos_sq (π * w)]
      have hexp_lb : exp (z ^ 2) * exp (-(π * z * w) ^ 2) ≤ exp ((z * cosineKernel w) ^ 2) := by
        rw [← exp_add]
        apply exp_le_exp.mpr
        have hmul_z : z ^ 2 * (1 - (π * w) ^ 2) ≤ z ^ 2 * (cosineKernel w) ^ 2 :=
          mul_le_mul_of_nonneg_left hcos2_lb (sq_nonneg z)
        have hl : z ^ 2 + -(π * z * w) ^ 2 = z ^ 2 * (1 - (π * w) ^ 2) := by ring
        have hr : (z * cosineKernel w) ^ 2 = z ^ 2 * (cosineKernel w) ^ 2 := by ring
        linarith
      have hpoly_nn : 0 ≤ 2 - 5 * w - π ^ 2 * w ^ 2 := by
        have hw2 : w ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hw.1 hw.2 2
        have hpi2 : π ^ 2 ≤ (31416 / 10000 : ℝ) ^ 2 := pow_le_pow_left₀ pi_pos.le hpi_hi.le 2
        have hprod : π ^ 2 * w ^ 2 ≤ (31416 / 10000 : ℝ) ^ 2 * (1 / 4 : ℝ) ^ 2 :=
          mul_le_mul hpi2 hw2 (sq_nonneg w) (by norm_num)
        linarith [hw.2]
      have hexp_nn : 0 ≤ exp (z ^ 2) * exp (-(π * z * w) ^ 2) := mul_nonneg (exp_pos _).le (exp_pos _).le
      calc (4 * sqrt π * z * exp (z ^ 2)) * ((2 - 5 * w - π ^ 2 * w ^ 2) * exp (-(π * z * w) ^ 2))
          = (4 * sqrt π * z) * ((2 - 5 * w - π ^ 2 * w ^ 2) * (exp (z ^ 2) * exp (-(π * z * w) ^ 2))) := by ring
        _ ≤ (4 * sqrt π * z) * (((2 - 5 * w) * cosineKernel w) * exp ((z * cosineKernel w) ^ 2)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul hlin_lb hexp_lb hexp_nn (mul_nonneg h25 hcos_pos.le)
        _ = (2 - 5 * w) * (4 * sqrt π * (z * cosineKernel w) * exp ((z * cosineKernel w) ^ 2)) := by ring
        _ ≤ (2 - 5 * w) * phiKernel (z * cosineKernel w) := mul_le_mul_of_nonneg_left hphi_lb h25
    have hmono : (4 * sqrt π * z * exp (z ^ 2)) *
        ∫ w in (0 : ℝ)..(1 / 4), (2 - 5 * w - π ^ 2 * w ^ 2) * exp (-(π * z * w) ^ 2) ≤
        ∫ w in (0 : ℝ)..(1 / 4), (2 - 5 * w) * phiKernel (z * cosineKernel w) := by
      rw [← intervalIntegral.integral_const_mul]
      have hcont_l : Continuous (fun w : ℝ => (4 * sqrt π * z * exp (z ^ 2)) *
          ((2 - 5 * w - π ^ 2 * w ^ 2) * exp (-(π * z * w) ^ 2))) :=
        continuous_const.mul (((continuous_const.sub (continuous_const.mul continuous_id)).sub
          (continuous_const.mul (continuous_id.pow 2))).mul
          (Real.continuous_exp.comp (((continuous_const.mul continuous_id).pow 2).neg)))
      exact intervalIntegral.integral_mono_on (by norm_num)
        (hcont_l.intervalIntegrable _ _)
        (hcont_main.intervalIntegrable _ _) hpt
    -- Change of variables `t = π z w`, upper limit `T = π z / 4`:
    set T := π * z / 4
    have hT_gt : (235 / 100 : ℝ) < T := by dsimp only [T]; nlinarith
    have hT_pos : 0 < T := by linarith
    have hsubst : ∫ w in (0 : ℝ)..(1 / 4), (2 - 5 * w - π ^ 2 * w ^ 2) * exp (-(π * z * w) ^ 2) =
        (1 / (π * z)) * ∫ t in (0 : ℝ)..T, (2 - 5 * t / (π * z) - t ^ 2 / z ^ 2) * exp (-t ^ 2) := by
      have hc : π * z ≠ 0 := (mul_pos pi_pos hz0).ne'
      have hcomp := intervalIntegral.integral_comp_mul_left
        (f := fun t => (2 - 5 * t / (π * z) - t ^ 2 / z ^ 2) * exp (-t ^ 2)) (a := (0 : ℝ)) (b := 1 / 4) hc
      simp only [mul_zero, smul_eq_mul] at hcomp
      have hT_eq : π * z * (1 / 4) = T := by dsimp only [T]; ring
      rw [hT_eq] at hcomp
      have hcongr : ∫ w in (0 : ℝ)..(1 / 4), (2 - 5 * w - π ^ 2 * w ^ 2) * exp (-(π * z * w) ^ 2) =
          ∫ w in (0 : ℝ)..(1 / 4), (2 - 5 * (π * z * w) / (π * z) - (π * z * w) ^ 2 / z ^ 2) * exp (-(π * z * w) ^ 2) := by
        refine intervalIntegral.integral_congr fun w _ => ?_
        have h1 : 5 * (π * z * w) / (π * z) = 5 * w := by field_simp [hc]
        have h2 : (π * z * w) ^ 2 / z ^ 2 = π ^ 2 * w ^ 2 := by field_simp [hz0.ne']
        rw [h1, h2]
      rw [hcongr, hcomp, inv_eq_one_div]
    -- Split the `t`-integral into `2 ∫_0^T e^{-t²} - (5/(π z)) ∫_0^T t e^{-t²} - (1/z²) ∫_0^T t² e^{-t²}`:
    have hi_e : IntervalIntegrable (fun t : ℝ => exp (-t ^ 2)) volume 0 T :=
      (Real.continuous_exp.comp (continuous_id.pow 2).neg).intervalIntegrable _ _
    have hi_te : IntervalIntegrable (fun t : ℝ => t * exp (-t ^ 2)) volume 0 T :=
      (continuous_id.mul (Real.continuous_exp.comp (continuous_id.pow 2).neg)).intervalIntegrable _ _
    have hi_t2e : IntervalIntegrable (fun t : ℝ => t ^ 2 * exp (-t ^ 2)) volume 0 T :=
      ((continuous_id.pow 2).mul (Real.continuous_exp.comp (continuous_id.pow 2).neg)).intervalIntegrable _ _
    have hsplit_t : ∫ t in (0 : ℝ)..T, (2 - 5 * t / (π * z) - t ^ 2 / z ^ 2) * exp (-t ^ 2) =
        2 * (∫ t in (0 : ℝ)..T, exp (-t ^ 2)) -
        (5 / (π * z)) * (∫ t in (0 : ℝ)..T, t * exp (-t ^ 2)) -
        (1 / z ^ 2) * (∫ t in (0 : ℝ)..T, t ^ 2 * exp (-t ^ 2)) := by
      have hrew : (fun t : ℝ => (2 - 5 * t / (π * z) - t ^ 2 / z ^ 2) * exp (-t ^ 2)) =
          fun t => 2 * exp (-t ^ 2) - (5 / (π * z)) * (t * exp (-t ^ 2)) - (1 / z ^ 2) * (t ^ 2 * exp (-t ^ 2)) := by
        ext t; ring
      rw [hrew, intervalIntegral.integral_sub ((hi_e.const_mul 2).sub (hi_te.const_mul _)) (hi_t2e.const_mul _),
        intervalIntegral.integral_sub (hi_e.const_mul 2) (hi_te.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    -- Bound the three `t`-integrals:
    have hI0 : sqrt π / 2 - 2 / 1000 ≤ ∫ t in (0 : ℝ)..T, exp (-t ^ 2) := by
      rw [intervalIntegral.integral_of_le hT_pos.le]
      have hint_all : Integrable (fun u : ℝ => exp (-u ^ 2)) volume := by
        simpa [neg_mul] using integrable_exp_neg_mul_sq zero_lt_one
      have hdisj : Disjoint (Ioc (0 : ℝ) T) (Ioi T) :=
        Set.disjoint_left.mpr fun x hx1 hx2 => not_lt_of_ge hx1.2 hx2
      have hunion : Ioc (0 : ℝ) T ∪ Ioi T = Ioi 0 := Ioc_union_Ioi_eq_Ioi hT_pos.le
      have hsum := setIntegral_union hdisj measurableSet_Ioi hint_all.integrableOn hint_all.integrableOn
      rw [hunion] at hsum
      have h0_eval : ∫ u in Ioi (0 : ℝ), exp (-u ^ 2) = sqrt π / 2 := by
        simpa using integral_exp_neg_mul_sq_Ioi zero_lt_one
      have hmills := mills_ratio_le hT_pos
      have hexpT : (134 : ℝ) ≤ exp (T ^ 2) := hexp5_ge.trans (exp_le_exp.mpr (by nlinarith))
      have hexp_inv : exp (-T ^ 2) = 1 / exp (T ^ 2) := by rw [exp_neg, one_div]
      have htail_le : exp (-T ^ 2) / (2 * T) ≤ 2 / 1000 := by
        rw [hexp_inv, div_div, div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    have hI1 : ∫ t in (0 : ℝ)..T, t * exp (-t ^ 2) ≤ 1 / 2 := by
      rw [intervalIntegral.integral_of_le hT_pos.le]
      have h1 : ∫ t in Ioc (0 : ℝ) T, t * exp (-t ^ 2) ≤ ∫ t in Ioi (0 : ℝ), t * exp (-t ^ 2) := by
        apply setIntegral_mono_set (by simpa [neg_mul] using (integrable_mul_exp_neg_mul_sq zero_lt_one).integrableOn)
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact mul_nonneg ht.le (exp_pos _).le
        · exact Eventually.of_forall fun t ht => ht.1
      have h2 : ∫ t in Ioi (0 : ℝ), t * exp (-t ^ 2) = 1 / 2 := by
        simpa using integral_mul_exp_neg_mul_sq_Ioi zero_lt_one
      linarith
    have hI2 : ∫ t in (0 : ℝ)..T, t ^ 2 * exp (-t ^ 2) ≤ sqrt π / 4 := by
      rw [intervalIntegral.integral_of_le hT_pos.le]
      have h2_int : IntegrableOn (fun t : ℝ => t ^ 2 * exp (-t ^ 2)) (Ioi 0) volume := by
        have h := integrable_rpow_mul_exp_neg_mul_sq zero_lt_one (s := (2 : ℝ)) (by norm_num)
        exact (by simpa [Real.rpow_two, neg_mul] using h : Integrable _ volume).integrableOn
      have h1 : ∫ t in Ioc (0 : ℝ) T, t ^ 2 * exp (-t ^ 2) ≤ ∫ t in Ioi (0 : ℝ), t ^ 2 * exp (-t ^ 2) := by
        apply setIntegral_mono_set h2_int
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _; exact mul_nonneg (sq_nonneg t) (exp_pos _).le
        · exact Eventually.of_forall fun t ht => ht.1
      rw [integral_sq_mul_exp_neg_sq_Ioi] at h1
      exact h1
    have h5pz : 5 / (π * z) ≤ 5 / (3 * (31415 / 10000 : ℝ)) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith
    have h1z2 : 1 / z ^ 2 ≤ 1 / 9 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      nlinarith
    have hI1_nn : 0 ≤ ∫ t in (0 : ℝ)..T, t * exp (-t ^ 2) :=
      intervalIntegral.integral_nonneg hT_pos.le fun t ht => mul_nonneg ht.1 (exp_pos _).le
    have hI2_nn : 0 ≤ ∫ t in (0 : ℝ)..T, t ^ 2 * exp (-t ^ 2) :=
      intervalIntegral.integral_nonneg hT_pos.le fun t _ => mul_nonneg (sq_nonneg t) (exp_pos _).le
    have hinner_ge : (145 / 100 : ℝ) ≤
        ∫ t in (0 : ℝ)..T, (2 - 5 * t / (π * z) - t ^ 2 / z ^ 2) * exp (-t ^ 2) := by
      rw [hsplit_t]
      have h_t1 : (5 / (π * z)) * ∫ t in (0 : ℝ)..T, t * exp (-t ^ 2) ≤ 5 / (3 * (31415 / 10000 : ℝ)) * (1 / 2) :=
        mul_le_mul h5pz hI1 hI1_nn (by positivity)
      have h_t2 : (1 / z ^ 2) * ∫ t in (0 : ℝ)..T, t ^ 2 * exp (-t ^ 2) ≤ (1 / 9) * (sqrt π / 4) :=
        mul_le_mul h1z2 hI2 hI2_nn (by positivity)
      linarith
    have hpref : 4 * sqrt π * z * exp (z ^ 2) * (1 / (π * z)) = (4 / sqrt π) * exp (z ^ 2) := by
      have hsp2 : sqrt π * sqrt π = π := mul_self_sqrt pi_pos.le
      have hspi_ne : sqrt π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
      field_simp [hspi_ne, pi_ne_zero, hz0.ne']
      nlinarith [hsp2]
    rw [hsubst, ← mul_assoc, hpref] at hmono
    have h4spi : (325 / 100 : ℝ) ≤ (4 / sqrt π) * (145 / 100 : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (sqrt_pos.mpr pi_pos)]
      nlinarith
    have hstep : (325 / 100 : ℝ) * exp (z ^ 2) ≤
        (4 / sqrt π) * exp (z ^ 2) * ∫ t in (0 : ℝ)..T, (2 - 5 * t / (π * z) - t ^ 2 / z ^ 2) * exp (-t ^ 2) := by
      have h1 : (4 / sqrt π) * (145 / 100 : ℝ) * exp (z ^ 2) ≤
          (4 / sqrt π) * exp (z ^ 2) * ∫ t in (0 : ℝ)..T, (2 - 5 * t / (π * z) - t ^ 2 / z ^ 2) * exp (-t ^ 2) := by
        have hpos_f : 0 ≤ (4 / sqrt π) * exp (z ^ 2) := by positivity
        nlinarith
      nlinarith [exp_pos (z ^ 2)]
    exact hstep.trans hmono
  -- Combine all pieces: `4 D_tilde(z) ≥ (3.25 - 0.01) e^{z²} - 2/3 ≥ 3.20 e^{z²} = 4 * (4/5) e^{z²}`!
  have hexp_z2 : (2557 : ℝ) ≤ exp (z ^ 2) := hexp8_ge.trans (exp_le_exp.mpr (by nlinarith))
  linarith

/-! ### Section 3: Proposition 3 (`prop:tail`) — Globally Convergent Monomial Tail -/

/-- The geometric decay ratio `q(ρ) = 2 ρ / (1 + ρ²) ∈ (0, 1)`. -/
noncomputable def tailRatio (ρ : ℝ) : ℝ := 2 * ρ / (1 + ρ ^ 2)

/-- The explicit globally convergent tail bound `ε_tail(ρ_L, ρ_U, N, τ_N^{hi})`. -/
noncomputable def epsTail (ρ_L ρ_U : ℝ) (N : ℕ) (tau_N_hi : ℝ) : ℝ :=
  tau_N_hi * (
    (200 / (49 * (2 * N + 1 : ℝ) * ρ_L ^ 2)) *
      (((2 / ρ_L) ^ N / (N.factorial : ℝ)) / (1 - 2 / (ρ_L * (N + 1 : ℝ)))) +
    (2 / (1 + ρ_L ^ 2)) * (tailRatio ρ_U ^ N / (1 - tailRatio ρ_U)))

theorem tailRatio_pos {ρ : ℝ} (hρ0 : 0 < ρ) : 0 < tailRatio ρ := by
  unfold tailRatio; positivity

theorem tailRatio_lt_one {ρ : ℝ} (hρ1 : ρ < 1) : tailRatio ρ < 1 := by
  unfold tailRatio
  rw [div_lt_one (by positivity)]
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_lt hρ1))]

theorem tailRatio_mono {ρ₁ ρ₂ : ℝ} (h1 : 0 ≤ ρ₁) (h12 : ρ₁ ≤ ρ₂) (h2 : ρ₂ ≤ 1) :
    tailRatio ρ₁ ≤ tailRatio ρ₂ := by
  unfold tailRatio
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 2 * ρ₂ * (1 + ρ₁ ^ 2) - 2 * ρ₁ * (1 + ρ₂ ^ 2) = 2 * (ρ₂ - ρ₁) * (1 - ρ₁ * ρ₂) := by ring
  have hprod : ρ₁ * ρ₂ ≤ 1 := by nlinarith
  nlinarith

/-- Exact Gamma-type odd moment: `∫_0^∞ x^{2k+1} e^{-a x²} dx = k! / (2 a^{k+1})` for `a > 0`. -/
theorem integral_pow_odd_mul_exp_neg_mul_sq_Ioi {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∫ x in Ioi (0 : ℝ), x ^ (2 * k + 1) * exp (-a * x ^ 2) =
      (k.factorial : ℝ) / (2 * a ^ (k + 1)) := by
  induction k with
  | zero =>
    simp only [mul_zero, zero_add, pow_one, Nat.factorial_zero, Nat.cast_one]
    exact integral_mul_exp_neg_mul_sq_Ioi ha
  | succ k ih =>
    have hint_k : IntegrableOn (fun x : ℝ => x ^ (2 * k + 1) * exp (-a * x ^ 2)) (Ioi 0) volume :=
      integrableOn_pow_mul_exp_neg_mul_sq ha (2 * k + 1)
    have hint_succ : IntegrableOn (fun x : ℝ => x ^ (2 * (k + 1) + 1) * exp (-a * x ^ 2)) (Ioi 0) volume :=
      integrableOn_pow_mul_exp_neg_mul_sq ha (2 * (k + 1) + 1)
    have hderiv : ∀ x ∈ Ici (0 : ℝ),
        HasDerivAt (fun t : ℝ => -(1 / (2 * a)) * t ^ (2 * k + 2) * exp (-a * t ^ 2))
          (x ^ (2 * (k + 1) + 1) * exp (-a * x ^ 2) -
            ((k + 1 : ℝ) / a) * (x ^ (2 * k + 1) * exp (-a * x ^ 2))) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => -(1 / (2 * a)) * t ^ (2 * k + 2))
          (-(1 / (2 * a)) * ((2 * k + 2 : ℝ) * x ^ (2 * k + 1))) x := by
        have := (hasDerivAt_pow (2 * k + 2) x).const_mul (-(1 / (2 * a)))
        simpa [Nat.cast_add, Nat.cast_mul] using this
      have h2 : HasDerivAt (fun t : ℝ => exp (-a * t ^ 2)) ((-2 * a * x) * exp (-a * x ^ 2)) x := by
        have hsq : HasDerivAt (fun t : ℝ => -a * t ^ 2) (-2 * a * x) x := by
          convert (hasDerivAt_pow 2 x).const_mul (-a) using 1; ring
        convert hsq.exp using 1; ring
      convert h1.fun_mul h2 using 1
      have hp : x ^ (2 * (k + 1) + 1) = x ^ (2 * k + 2) * x := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, pow_succ]
      rw [hp]; field_simp [ha.ne']; ring
    have hlim : Tendsto (fun t : ℝ => -(1 / (2 * a)) * t ^ (2 * k + 2) * exp (-a * t ^ 2)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ => t ^ (2 * k + 2) * exp (-a * t ^ 2)) atTop (𝓝 0) := by
        have hpow : Tendsto (fun t : ℝ => t ^ (2 * k + 2) * exp (-(a * t))) atTop (𝓝 0) := by
          have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * k + 2)
          have h2 : Tendsto (fun t : ℝ => (a * t) ^ (2 * k + 2) * exp (-(a * t))) atTop (𝓝 0) :=
            h1.comp (Tendsto.const_mul_atTop ha tendsto_id)
          have h3 : (fun t : ℝ => t ^ (2 * k + 2) * exp (-(a * t))) =
              fun t => (1 / a ^ (2 * k + 2)) * ((a * t) ^ (2 * k + 2) * exp (-(a * t))) := by
            ext t; rw [mul_pow]; field_simp [ha.ne']
          rw [h3]; simpa using h2.const_mul (1 / a ^ (2 * k + 2))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow ?_ ?_
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht; positivity
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
          have hle_t : t ≤ t ^ 2 := by nlinarith
          have hle_a : a * t ≤ a * t ^ 2 := mul_le_mul_of_nonneg_left hle_t ha.le
          apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)
      simpa [mul_assoc] using h0.const_mul (-(1 / (2 * a)))
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      (hint_succ.sub (hint_k.const_mul _)) hlim
    simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, zero_mul, sub_zero] at hftc
    rw [integral_sub hint_succ (hint_k.const_mul _), integral_const_mul] at hftc
    have hstep : ∫ x in Ioi (0 : ℝ), x ^ (2 * (k + 1) + 1) * exp (-a * x ^ 2) =
        ((k + 1 : ℝ) / a) * ∫ x in Ioi (0 : ℝ), x ^ (2 * k + 1) * exp (-a * x ^ 2) := by linarith
    rw [hstep, ih, Nat.factorial_succ, pow_succ]
    push_cast; field_simp [ha.ne']; ring

/-- Ratio-test geometric bound for factorial tail:
if `0 ≤ c` and `r := c / (N + 1) < 1`, then `∑' j, c^(j + N) / (j + N)! ≤ (c^N / N!) / (1 - r)`. -/
theorem tsum_pow_div_factorial_tail_le {c : ℝ} (hc : 0 ≤ c) {N : ℕ}
    (hr : c / (N + 1 : ℝ) < 1) :
    Summable (fun j : ℕ => c ^ (j + N) / ((j + N).factorial : ℝ)) ∧
    ∑' j : ℕ, c ^ (j + N) / ((j + N).factorial : ℝ) ≤
      (c ^ N / (N.factorial : ℝ)) / (1 - c / (N + 1 : ℝ)) := by
  set r := c / (N + 1 : ℝ)
  have hr0 : 0 ≤ r := by positivity
  have hterm : ∀ j : ℕ, c ^ (j + N) / ((j + N).factorial : ℝ) ≤
      (c ^ N / (N.factorial : ℝ)) * r ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hpow : c ^ (j + 1 + N) = c * c ^ (j + N) := by
        rw [show j + 1 + N = (j + N) + 1 by omega, pow_succ, mul_comm]
      have hfac : ((j + 1 + N).factorial : ℝ) = ((j + N + 1 : ℝ)) * ((j + N).factorial : ℝ) := by
        rw [show j + 1 + N = (j + N) + 1 by omega, Nat.factorial_succ]; push_cast; ring
      rw [hpow, hfac, pow_succ]
      have hdiv : c / (j + N + 1 : ℝ) ≤ r := by
        dsimp only [r]
        exact div_le_div_of_nonneg_left hc (by positivity) (by linarith)
      have hrew : c * c ^ (j + N) / ((j + N + 1 : ℝ) * ((j + N).factorial : ℝ)) =
          (c ^ (j + N) / ((j + N).factorial : ℝ)) * (c / (j + N + 1 : ℝ)) := by
        have hfac_ne : ((j + N).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hjn_ne : (j + N + 1 : ℝ) ≠ 0 := by positivity
        field_simp [hfac_ne, hjn_ne]
      rw [hrew]
      have h1 : (c ^ (j + N) / ((j + N).factorial : ℝ)) * (c / (j + N + 1 : ℝ)) ≤
          ((c ^ N / (N.factorial : ℝ)) * r ^ j) * r :=
        mul_le_mul ih hdiv (by positivity) (by positivity)
      linarith
  have hgeom : Summable (fun j : ℕ => (c ^ N / (N.factorial : ℝ)) * r ^ j) :=
    (summable_geometric_of_lt_one hr0 hr).mul_left _
  have hsum : Summable (fun j : ℕ => c ^ (j + N) / ((j + N).factorial : ℝ)) :=
    Summable.of_nonneg_of_le (fun j => by positivity) hterm hgeom
  refine ⟨hsum, ?_⟩
  calc ∑' j : ℕ, c ^ (j + N) / ((j + N).factorial : ℝ)
      ≤ ∑' j : ℕ, (c ^ N / (N.factorial : ℝ)) * r ^ j := Summable.tsum_le_tsum hterm hsum hgeom
    _ = (c ^ N / (N.factorial : ℝ)) * (1 - r)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr]
    _ = (c ^ N / (N.factorial : ℝ)) / (1 - r) := div_eq_mul_inv _ _ |>.symm

/-- Constant lower bound `49/100 ≤ 2 √π W_1`. -/
theorem two_sqrt_pi_wCoeff_one_gt : (49 / 100 : ℝ) < 2 * sqrt π * wCoeff 1 := by
  rw [wCoeff_one]
  have hpi_hi : π < (31416 / 10000 : ℝ) := by linarith [pi_lt_d4]
  have hpi_lo : (31415 / 10000 : ℝ) < π := by linarith [pi_gt_d4]
  have hspi_lo : (17724 / 10000 : ℝ) < sqrt π := by
    have : (17724 / 10000 : ℝ) ^ 2 < π := by linarith [show (17724 / 10000 : ℝ) ^ 2 < 31415 / 10000 by norm_num]
    nlinarith [sq_sqrt pi_pos.le, sqrt_nonneg π]
  have hW1 := wCoeff_one_gt
  rw [wCoeff_one] at hW1
  nlinarith

/-- **Proposition 3 (`prop:tail`) — Globally Convergent Monomial Tail Bound:**
given `0 < ρ_L ≤ ρ ≤ ρ_U < 1`, even `N ≥ 2` with `2 / (ρ_L * (N + 1)) < 1`, `tau_N_hi ≥ tauCoeff N`,
and `(1/2) e^{z²} ≤ D_tilde(z)` for all `z ≥ 1`, then for every bounded measurable `f`:
`∑'_{k ≥ N} τ_k^+ (2ρ)^k / k! (∫_0^∞ x^k f(x) 2 x e^{-x²} dx)² ≤ epsTail ρ_L ρ_U N tau_N_hi * ∫_0^∞ D_sec(ρ, x) f(x)² 2 x e^{-x²} dx`. -/
theorem monomial_tail_bound
    {ρ_L ρ ρ_U tau_N_hi : ℝ} {N : ℕ}
    (hρL0 : 0 < ρ_L) (hρL : ρ_L ≤ ρ) (hρU : ρ ≤ ρ_U) (hρU1 : ρ_U < 1)
    (hN_even : Even N) (hN2 : 2 ≤ N)
    (hratio : 2 / (ρ_L * (N + 1 : ℝ)) < 1)
    (htau_hi : tauCoeff N ≤ tau_N_hi) (htau_nn : 0 ≤ tau_N_hi)
    (hD_exp : ∀ z : ℝ, 1 ≤ z → (1 / 2 : ℝ) * exp (z ^ 2) ≤ radialDiagKernel z)
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))))
    {M : ℝ} (hf_bdd : ∀ x ∈ Ioi (0 : ℝ), |f x| ≤ M)
    (hDf2_int : IntegrableOn (fun x => radialDiagWeight ρ x * (f x) ^ 2 * (2 * x * exp (-x ^ 2))) (Ioi 0) volume) :
    Summable (fun j : ℕ =>
      max (tauCoeff (j + N)) 0 * ((2 * ρ) ^ (j + N) / ((j + N).factorial : ℝ)) *
        (∫ x in Ioi (0 : ℝ), x ^ (j + N) * f x * (2 * x * exp (-x ^ 2))) ^ 2) ∧
    ∑' j : ℕ, max (tauCoeff (j + N)) 0 * ((2 * ρ) ^ (j + N) / ((j + N).factorial : ℝ)) *
        (∫ x in Ioi (0 : ℝ), x ^ (j + N) * f x * (2 * x * exp (-x ^ 2))) ^ 2 ≤
      epsTail ρ_L ρ_U N tau_N_hi *
        ∫ x in Ioi (0 : ℝ), radialDiagWeight ρ x * (f x) ^ 2 * (2 * x * exp (-x ^ 2)) := by
  have hρ0 : 0 < ρ := hρL0.trans_le hρL
  have hρ1 : ρ < 1 := hρU.trans_lt hρU1
  have hM0 : 0 ≤ M := (abs_nonneg (f 1)).trans (hf_bdd 1 (mem_Ioi.mpr one_pos))
  set ID := ∫ x in Ioi (0 : ℝ), radialDiagWeight ρ x * (f x) ^ 2 * (2 * x * exp (-x ^ 2))
  have hD_pos : ∀ x ∈ Ioi (0 : ℝ), 0 < radialDiagWeight ρ x := fun x hx => by
    have hx' : 0 < x := hx
    have hW1 : 0 < wCoeff 1 := by linarith [wCoeff_one_gt]
    have h1 := radialDiagKernel_ge_linear (z := ρ * x) (mul_nonneg hρ0.le hx'.le)
    have h2 : 0 < 2 * sqrt π * wCoeff 1 * (ρ * x) :=
      mul_pos (mul_pos (mul_pos (by norm_num) (sqrt_pos.mpr pi_pos)) hW1) (mul_pos hρ0 hx')
    exact h2.trans_le h1
  have hID_nn : 0 ≤ ID := setIntegral_nonneg measurableSet_Ioi fun x hx => by
    have hx' : 0 < x := hx
    exact mul_nonneg (mul_nonneg (hD_pos x hx).le (sq_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) hx'.le) (exp_pos _).le)
  -- Explicit piecewise lower bound `D_lo(x) ≤ radialDiagWeight ρ x` on `(0, ∞)`:
  let D_lo : ℝ → ℝ := fun x => if x ≤ 1 / ρ then (49 / 100 : ℝ) * ρ * x else (1 / 2 : ℝ) * exp (ρ ^ 2 * x ^ 2)
  have hDlo_pos : ∀ x ∈ Ioi (0 : ℝ), 0 < D_lo x := fun x hx => by
    dsimp only [D_lo]; split_ifs
    · have hx' : 0 < x := hx; positivity
    · positivity
  have hDlo_le : ∀ x ∈ Ioi (0 : ℝ), D_lo x ≤ radialDiagWeight ρ x := fun x hx => by
    have hx' : 0 < x := hx
    dsimp only [D_lo]; split_ifs with hle
    · have h1 := radialDiagKernel_ge_linear (z := ρ * x) (mul_nonneg hρ0.le hx'.le)
      have h2 := two_sqrt_pi_wCoeff_one_gt
      have hρx : 0 < ρ * x := mul_pos hρ0 hx'
      have hmul : (49 / 100 : ℝ) * (ρ * x) ≤ (2 * sqrt π * wCoeff 1) * (ρ * x) :=
        mul_le_mul_of_nonneg_right h2.le hρx.le
      have hrad : radialDiagWeight ρ x = radialDiagKernel (ρ * x) := rfl
      rw [hrad]; linarith
    · push Not at hle
      have h1 : 1 ≤ ρ * x := by
        have := (div_lt_iff₀ hρ0).mp hle; linarith
      have h2 := hD_exp (ρ * x) h1
      have hsq : (ρ * x) ^ 2 = ρ ^ 2 * x ^ 2 := mul_pow ρ x 2
      rw [hsq] at h2
      exact h2
  have hDlo_meas : Measurable D_lo := by
    refine Measurable.ite (measurableSet_Iic) ?_ ?_
    · exact measurable_const.mul measurable_id
    · exact measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_id.pow_const 2)))
  have hDlo_f2_int : IntegrableOn (fun x => D_lo x * (f x) ^ 2 * (2 * x * exp (-x ^ 2))) (Ioi 0) volume := by
    refine hDf2_int.mono' ?_ ?_
    · exact ((hDlo_meas.aestronglyMeasurable.mul (hf_meas.pow 2)).mul
        ((continuous_const.mul continuous_id).mul (Real.continuous_exp.comp (continuous_id.pow 2).neg)).aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx' : 0 < x := hx
      have h2x : 0 ≤ 2 * x * exp (-x ^ 2) := mul_nonneg (mul_nonneg (by norm_num) hx'.le) (exp_pos _).le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hDlo_pos x hx).le (sq_nonneg _)) h2x)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hDlo_le x hx) (sq_nonneg _)) h2x
  set IDlo := ∫ x in Ioi (0 : ℝ), D_lo x * (f x) ^ 2 * (2 * x * exp (-x ^ 2))
  have hIDlo_le_ID : IDlo ≤ ID := setIntegral_mono_on hDlo_f2_int hDf2_int measurableSet_Ioi fun x hx => by
    have hx' : 0 < x := hx
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hDlo_le x hx) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) hx'.le) (exp_pos _).le)
  have hIDlo_nn : 0 ≤ IDlo := setIntegral_nonneg measurableSet_Ioi fun x hx => by
    have hx' : 0 < x := hx
    exact mul_nonneg (mul_nonneg (hDlo_pos x hx).le (sq_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) hx'.le) (exp_pos _).le)
  -- Per-mode Cauchy-Schwarz against `D_lo` + split integral at `1 / ρ`:
  have hmode : ∀ k : ℕ, N ≤ k →
      ((2 * ρ) ^ k / (k.factorial : ℝ)) *
        (∫ x in Ioi (0 : ℝ), x ^ k * f x * (2 * x * exp (-x ^ 2))) ^ 2 ≤
      ((200 / (49 * (2 * N + 1 : ℝ) * ρ_L ^ 2)) * ((2 / ρ_L) ^ k / (k.factorial : ℝ)) +
        (2 / (1 + ρ_L ^ 2)) * tailRatio ρ_U ^ k) * IDlo := by
    intro k hk
    have hu_int : IntegrableOn (fun x : ℝ => (x ^ k) ^ 2 / D_lo x * (2 * x * exp (-x ^ 2))) (Ioi 0) volume := by
      have hdom : IntegrableOn (fun x : ℝ => (200 / (49 * ρ) + 4) * (x ^ (2 * k) * exp (-x ^ 2) + x ^ (2 * k + 1) * exp (-x ^ 2))) (Ioi 0) volume := by
        have hi1 : IntegrableOn (fun x : ℝ => x ^ (2 * k) * exp (-x ^ 2)) (Ioi 0) volume := by
          simpa using integrableOn_pow_mul_exp_neg_mul_sq zero_lt_one (2 * k)
        have hi2 : IntegrableOn (fun x : ℝ => x ^ (2 * k + 1) * exp (-x ^ 2)) (Ioi 0) volume := by
          simpa using integrableOn_pow_mul_exp_neg_mul_sq zero_lt_one (2 * k + 1)
        exact (hi1.add hi2).const_mul _
      refine hdom.mono' ?_ ?_
      · exact (((((continuous_id.pow k).pow 2).measurable.div hDlo_meas).aestronglyMeasurable).mul
          ((continuous_const.mul continuous_id).mul (Real.continuous_exp.comp (continuous_id.pow 2).neg)).aestronglyMeasurable)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx' : 0 < x := hx
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (hDlo_pos x hx).le) (by positivity))]
        have hsq : (x ^ k) ^ 2 = x ^ (2 * k) := by rw [← pow_mul, mul_comm]
        rw [hsq]
        dsimp only [D_lo]; split_ifs
        · have heq : x ^ (2 * k) / ((49 / 100 : ℝ) * ρ * x) * (2 * x * exp (-x ^ 2)) =
              (200 / (49 * ρ)) * (x ^ (2 * k) * exp (-x ^ 2)) := by
            field_simp [hρ0.ne', hx'.ne']; ring
          rw [heq]
          have hnn1 : 0 ≤ x ^ (2 * k) * exp (-x ^ 2) := by positivity
          have hnn2 : 0 ≤ x ^ (2 * k + 1) * exp (-x ^ 2) := by positivity
          have hpos_c : 0 ≤ 200 / (49 * ρ) := by positivity
          nlinarith
        · have hexp_ge1 : (1 : ℝ) ≤ exp (ρ ^ 2 * x ^ 2) := one_le_exp (by positivity)
          have hle : x ^ (2 * k) / ((1 / 2 : ℝ) * exp (ρ ^ 2 * x ^ 2)) * (2 * x * exp (-x ^ 2)) ≤
              4 * (x ^ (2 * k + 1) * exp (-x ^ 2)) := by
            have h1 : x ^ (2 * k) / ((1 / 2 : ℝ) * exp (ρ ^ 2 * x ^ 2)) * (2 * x * exp (-x ^ 2)) =
                4 * (x ^ (2 * k + 1) * exp (-x ^ 2)) / exp (ρ ^ 2 * x ^ 2) := by
              rw [pow_succ]; field_simp [(exp_pos _).ne']; ring
            rw [h1]
            exact div_le_self (by positivity) hexp_ge1
          have hnn1 : 0 ≤ x ^ (2 * k) * exp (-x ^ 2) := by positivity
          have hnn2 : 0 ≤ x ^ (2 * k + 1) * exp (-x ^ 2) := by positivity
          have hpos_c : 0 ≤ 200 / (49 * ρ) := by positivity
          nlinarith
    have hxf_int : IntegrableOn (fun x : ℝ => x ^ k * f x * (2 * x * exp (-x ^ 2))) (Ioi 0) volume := by
      have hdom : IntegrableOn (fun x : ℝ => (2 * M) * (x ^ (k + 1) * exp (-x ^ 2))) (Ioi 0) volume :=
        (by simpa using integrableOn_pow_mul_exp_neg_mul_sq zero_lt_one (k + 1) :
          IntegrableOn (fun x : ℝ => x ^ (k + 1) * exp (-x ^ 2)) (Ioi 0) volume).const_mul (2 * M)
      refine hdom.mono' ?_ ?_
      · exact (((continuous_id.pow k).aestronglyMeasurable.mul hf_meas).mul
          ((continuous_const.mul continuous_id).mul (Real.continuous_exp.comp (continuous_id.pow 2).neg)).aestronglyMeasurable)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx' : 0 < x := hx
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hx'.le k),
          abs_of_nonneg (by positivity : 0 ≤ 2 * x * exp (-x ^ 2))]
        have hf := hf_bdd x hx
        calc x ^ k * |f x| * (2 * x * exp (-x ^ 2))
            = |f x| * (2 * (x ^ k * x * exp (-x ^ 2))) := by ring
          _ ≤ M * (2 * (x ^ k * x * exp (-x ^ 2))) :=
              mul_le_mul_of_nonneg_right hf (by positivity)
          _ = 2 * M * (x ^ (k + 1) * exp (-x ^ 2)) := by rw [pow_succ]; ring
    -- Cauchy-Schwarz `(∫ x^k f (2 x e^{-x²}))² ≤ (∫ (x^k)² / D_lo (2 x e^{-x²})) * IDlo`:
    have hcs : (∫ x in Ioi (0 : ℝ), x ^ k * f x * (2 * x * exp (-x ^ 2))) ^ 2 ≤
        (∫ x in Ioi (0 : ℝ), (x ^ k) ^ 2 / D_lo x * (2 * x * exp (-x ^ 2))) * IDlo := by
      set B := ∫ x in Ioi (0 : ℝ), x ^ k * f x * (2 * x * exp (-x ^ 2))
      set C := ∫ x in Ioi (0 : ℝ), (x ^ k) ^ 2 / D_lo x * (2 * x * exp (-x ^ 2))
      have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * IDlo - 2 * t * B + C := by
        intro t
        have hnn : ∀ x ∈ Ioi (0 : ℝ),
            0 ≤ t ^ 2 * (D_lo x * (f x) ^ 2 * (2 * x * exp (-x ^ 2))) -
                2 * t * (x ^ k * f x * (2 * x * exp (-x ^ 2))) +
                (x ^ k) ^ 2 / D_lo x * (2 * x * exp (-x ^ 2)) := by
          intro x hx
          have hDx := hDlo_pos x hx
          have hx' : 0 < x := hx
          have hid : t ^ 2 * (D_lo x * (f x) ^ 2 * (2 * x * exp (-x ^ 2))) -
              2 * t * (x ^ k * f x * (2 * x * exp (-x ^ 2))) +
              (x ^ k) ^ 2 / D_lo x * (2 * x * exp (-x ^ 2)) =
              (t * D_lo x * f x - x ^ k) ^ 2 / D_lo x * (2 * x * exp (-x ^ 2)) := by
            field_simp [hDx.ne']; ring
          rw [hid]; positivity
        have h0 : 0 ≤ ∫ x in Ioi (0 : ℝ),
            (t ^ 2 * (D_lo x * (f x) ^ 2 * (2 * x * exp (-x ^ 2))) -
             2 * t * (x ^ k * f x * (2 * x * exp (-x ^ 2))) +
             (x ^ k) ^ 2 / D_lo x * (2 * x * exp (-x ^ 2))) :=
          setIntegral_nonneg measurableSet_Ioi hnn
        have hadd := integral_add (μ := volume.restrict (Ioi (0 : ℝ)))
          (f := fun x => t ^ 2 * (D_lo x * (f x) ^ 2 * (2 * x * exp (-x ^ 2))) -
            2 * t * (x ^ k * f x * (2 * x * exp (-x ^ 2))))
          (g := fun x => (x ^ k) ^ 2 / D_lo x * (2 * x * exp (-x ^ 2)))
          ((hDlo_f2_int.const_mul _).sub (hxf_int.const_mul _)) hu_int
        have hsub := integral_sub (μ := volume.restrict (Ioi (0 : ℝ)))
          (f := fun x => t ^ 2 * (D_lo x * (f x) ^ 2 * (2 * x * exp (-x ^ 2))))
          (g := fun x => 2 * t * (x ^ k * f x * (2 * x * exp (-x ^ 2))))
          (hDlo_f2_int.const_mul _) (hxf_int.const_mul _)
        rw [hadd, hsub, integral_const_mul, integral_const_mul] at h0
        exact h0
      by_cases hA0 : IDlo = 0
      · have hB0 : B = 0 := by
          by_contra hBne
          have h1 := hquad ((C + 1) / (2 * B))
          rw [hA0] at h1
          have : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hBne]
          linarith
        rw [hB0, hA0]; norm_num
      · have hA_pos : 0 < IDlo := lt_of_le_of_ne hIDlo_nn (Ne.symm hA0)
        have h1 := hquad (B / IDlo)
        have hid : (B / IDlo) ^ 2 * IDlo - 2 * (B / IDlo) * B + C = C - B ^ 2 / IDlo := by
          field_simp [hA_pos.ne']; ring
        rw [hid] at h1
        have := (div_le_iff₀ hA_pos).mp (by linarith : B ^ 2 / IDlo ≤ C)
        linarith
    -- Split `∫_0^∞ (x^k)² / D_lo (2 x e^{-x²})` at `1 / ρ`:
    have hdisj : Disjoint (Ioc (0 : ℝ) (1 / ρ)) (Ioi (1 / ρ)) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => not_lt_of_ge hx1.2 hx2
    have hunion : Ioc (0 : ℝ) (1 / ρ) ∪ Ioi (1 / ρ) = Ioi 0 :=
      Ioc_union_Ioi_eq_Ioi (by positivity)
    have hsub_hi : Ioi (1 / ρ) ⊆ Ioi (0 : ℝ) := fun x hx => (by positivity : (0 : ℝ) < 1 / ρ).trans hx
    have hsub_lo : Ioc (0 : ℝ) (1 / ρ) ⊆ Ioi (0 : ℝ) := fun _ hx => hx.1
    have hsplit_u : ∫ x in Ioi (0 : ℝ), (x ^ k) ^ 2 / D_lo x * (2 * x * exp (-x ^ 2)) =
        (∫ x in Ioc (0 : ℝ) (1 / ρ), (x ^ k) ^ 2 / D_lo x * (2 * x * exp (-x ^ 2))) +
        (∫ x in Ioi (1 / ρ), (x ^ k) ^ 2 / D_lo x * (2 * x * exp (-x ^ 2))) := by
      rw [← hunion, setIntegral_union hdisj measurableSet_Ioi (hu_int.mono_set hsub_lo) (hu_int.mono_set hsub_hi)]
    -- Bound part 1 on `(0, 1/ρ]`: `≤ 200 / (49 * (2k+1) * ρ^{2k+2})`:
    have hpart1 : ∫ x in Ioc (0 : ℝ) (1 / ρ), (x ^ k) ^ 2 / D_lo x * (2 * x * exp (-x ^ 2)) ≤
        200 / (49 * (2 * k + 1 : ℝ) * ρ ^ (2 * k + 2)) := by
      have hdom1 : IntegrableOn (fun x : ℝ => (200 / (49 * ρ)) * x ^ (2 * k)) (Ioc 0 (1 / ρ)) volume :=
        ((continuous_const.mul (continuous_id.pow (2 * k))).intervalIntegrable 0 (1 / ρ)).1
      have hle : ∫ x in Ioc (0 : ℝ) (1 / ρ), (x ^ k) ^ 2 / D_lo x * (2 * x * exp (-x ^ 2)) ≤
          ∫ x in Ioc (0 : ℝ) (1 / ρ), (200 / (49 * ρ)) * x ^ (2 * k) := by
        apply setIntegral_mono_on (hu_int.mono_set hsub_lo) hdom1 measurableSet_Ioc
        intro x hx
        have hx' : 0 < x := hx.1
        dsimp only [D_lo]; rw [if_pos hx.2]
        have hsq : (x ^ k) ^ 2 = x ^ (2 * k) := by rw [← pow_mul, mul_comm]
        rw [hsq]
        have heq : x ^ (2 * k) / ((49 / 100 : ℝ) * ρ * x) * (2 * x * exp (-x ^ 2)) =
            ((200 / (49 * ρ)) * x ^ (2 * k)) * exp (-x ^ 2) := by
          field_simp [hρ0.ne', hx'.ne']; ring
        rw [heq]
        have he1 : exp (-x ^ 2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
        have hnn : 0 ≤ (200 / (49 * ρ)) * x ^ (2 * k) := by positivity
        nlinarith
      have heval1 : ∫ x in Ioc (0 : ℝ) (1 / ρ), (200 / (49 * ρ)) * x ^ (2 * k) =
          200 / (49 * (2 * k + 1 : ℝ) * ρ ^ (2 * k + 2)) := by
        rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 1 / ρ),
          intervalIntegral.integral_const_mul, integral_pow]
        simp only [zero_pow (Nat.succ_ne_zero _), sub_zero, one_div, inv_pow,
          Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        have h2k : ρ ^ (2 * k + 2) = ρ * ρ ^ (2 * k + 1) := by rw [pow_succ, mul_comm]
        rw [h2k]
        have h2k1_ne : (2 * k + 1 : ℝ) ≠ 0 := by positivity
        have hρp_ne : ρ ^ (2 * k + 1) ≠ 0 := by positivity
        field_simp [hρ0.ne', h2k1_ne, hρp_ne]
      linarith
    -- Bound part 2 on `(1/ρ, ∞)`: `≤ 2 * k! / (1 + ρ²)^{k+1}`:
    have hpart2 : ∫ x in Ioi (1 / ρ), (x ^ k) ^ 2 / D_lo x * (2 * x * exp (-x ^ 2)) ≤
        2 * (k.factorial : ℝ) / (1 + ρ ^ 2) ^ (k + 1) := by
      have hdom2 : IntegrableOn (fun x : ℝ => 4 * (x ^ (2 * k + 1) * exp (-(1 + ρ ^ 2) * x ^ 2))) (Ioi 0) volume :=
        (integrableOn_pow_mul_exp_neg_mul_sq (by positivity : 0 < 1 + ρ ^ 2) (2 * k + 1)).const_mul 4
      have hle1 : ∫ x in Ioi (1 / ρ), (x ^ k) ^ 2 / D_lo x * (2 * x * exp (-x ^ 2)) ≤
          ∫ x in Ioi (1 / ρ), 4 * (x ^ (2 * k + 1) * exp (-(1 + ρ ^ 2) * x ^ 2)) := by
        apply setIntegral_mono_on (hu_int.mono_set hsub_hi) (hdom2.mono_set hsub_hi) measurableSet_Ioi
        intro x hx
        have hnot : ¬ (x ≤ 1 / ρ) := not_le_of_gt hx
        dsimp only [D_lo]; rw [if_neg hnot]
        have hsq : (x ^ k) ^ 2 * x = x ^ (2 * k + 1) := by rw [← pow_mul, mul_comm k 2, pow_succ]
        have hexp : exp (-x ^ 2) / exp (ρ ^ 2 * x ^ 2) = exp (-(1 + ρ ^ 2) * x ^ 2) := by
          rw [← exp_sub]; congr 1; ring
        have heq : (x ^ k) ^ 2 / ((1 / 2 : ℝ) * exp (ρ ^ 2 * x ^ 2)) * (2 * x * exp (-x ^ 2)) =
            4 * (((x ^ k) ^ 2 * x) * (exp (-x ^ 2) / exp (ρ ^ 2 * x ^ 2))) := by
          field_simp [(exp_pos _).ne']; ring
        rw [heq, hsq, hexp]
      have hle2 : ∫ x in Ioi (1 / ρ), 4 * (x ^ (2 * k + 1) * exp (-(1 + ρ ^ 2) * x ^ 2)) ≤
          ∫ x in Ioi (0 : ℝ), 4 * (x ^ (2 * k + 1) * exp (-(1 + ρ ^ 2) * x ^ 2)) := by
        apply setIntegral_mono_set hdom2
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; have hx' : 0 < x := hx; positivity
        · exact Eventually.of_forall hsub_hi
      have heval2 : ∫ x in Ioi (0 : ℝ), 4 * (x ^ (2 * k + 1) * exp (-(1 + ρ ^ 2) * x ^ 2)) =
          2 * (k.factorial : ℝ) / (1 + ρ ^ 2) ^ (k + 1) := by
        rw [MeasureTheory.integral_const_mul (μ := volume.restrict (Ioi (0 : ℝ))) 4,
          integral_pow_odd_mul_exp_neg_mul_sq_Ioi (by positivity) k]
        field_simp [(by positivity : (1 + ρ ^ 2) ^ (k + 1) ≠ 0)]
        ring
      linarith
    -- Multiply by `(2 ρ)^k / k!` and bound by `ρ_L, ρ_U`:
    have hcoeff1 : ((2 * ρ) ^ k / (k.factorial : ℝ)) * (200 / (49 * (2 * k + 1 : ℝ) * ρ ^ (2 * k + 2))) ≤
        (200 / (49 * (2 * N + 1 : ℝ) * ρ_L ^ 2)) * ((2 / ρ_L) ^ k / (k.factorial : ℝ)) := by
      have hid : ((2 * ρ) ^ k / (k.factorial : ℝ)) * (200 / (49 * (2 * k + 1 : ℝ) * ρ ^ (2 * k + 2))) =
          (200 / (49 * (2 * k + 1 : ℝ) * ρ ^ 2)) * ((2 / ρ) ^ k / (k.factorial : ℝ)) := by
        have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have h2k1 : (2 * k + 1 : ℝ) ≠ 0 := by positivity
        have hρp : ρ ^ (2 * k + 2) = ρ ^ 2 * ρ ^ k * ρ ^ k := by
          rw [show 2 * k + 2 = 2 + k + k by omega, pow_add, pow_add]
        rw [hρp, mul_pow, div_pow]
        field_simp [hρ0.ne', hfac, h2k1]
      rw [hid]
      have h1 : 200 / (49 * (2 * k + 1 : ℝ) * ρ ^ 2) ≤ 200 / (49 * (2 * N + 1 : ℝ) * ρ_L ^ 2) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        have hkN : (2 * N + 1 : ℝ) ≤ (2 * k + 1 : ℝ) := by exact_mod_cast (by omega : 2 * N + 1 ≤ 2 * k + 1)
        have hρsq : ρ_L ^ 2 ≤ ρ ^ 2 := sq_le_sq' (by linarith) hρL
        have : (2 * N + 1 : ℝ) * ρ_L ^ 2 ≤ (2 * k + 1 : ℝ) * ρ ^ 2 :=
          mul_le_mul hkN hρsq (sq_nonneg ρ_L) (by positivity)
        linarith
      have h2 : (2 / ρ) ^ k / (k.factorial : ℝ) ≤ (2 / ρ_L) ^ k / (k.factorial : ℝ) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by norm_num) hρL0 hρL) k
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hcoeff2 : ((2 * ρ) ^ k / (k.factorial : ℝ)) * (2 * (k.factorial : ℝ) / (1 + ρ ^ 2) ^ (k + 1)) ≤
        (2 / (1 + ρ_L ^ 2)) * tailRatio ρ_U ^ k := by
      have hid : ((2 * ρ) ^ k / (k.factorial : ℝ)) * (2 * (k.factorial : ℝ) / (1 + ρ ^ 2) ^ (k + 1)) =
          (2 / (1 + ρ ^ 2)) * tailRatio ρ ^ k := by
        unfold tailRatio
        have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        rw [div_pow, pow_succ]
        field_simp [hfac, (by positivity : (1 + ρ ^ 2) ≠ 0), (by positivity : (1 + ρ ^ 2) ^ k ≠ 0)]
      rw [hid]
      have h1 : 2 / (1 + ρ ^ 2) ≤ 2 / (1 + ρ_L ^ 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      have h2 : tailRatio ρ ^ k ≤ tailRatio ρ_U ^ k :=
        pow_le_pow_left₀ (tailRatio_pos hρ0).le (tailRatio_mono hρ0.le hρU hρU1.le) k
      exact mul_le_mul h1 h2 (pow_nonneg (tailRatio_pos hρ0).le k) (by positivity)
    have hmul_cs : ((2 * ρ) ^ k / (k.factorial : ℝ)) *
        (∫ x in Ioi (0 : ℝ), x ^ k * f x * (2 * x * exp (-x ^ 2))) ^ 2 ≤
        (((2 * ρ) ^ k / (k.factorial : ℝ)) *
          (∫ x in Ioi (0 : ℝ), (x ^ k) ^ 2 / D_lo x * (2 * x * exp (-x ^ 2)))) * IDlo := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcs (by positivity)
    have hcomb_c : ((2 * ρ) ^ k / (k.factorial : ℝ)) *
        (∫ x in Ioi (0 : ℝ), (x ^ k) ^ 2 / D_lo x * (2 * x * exp (-x ^ 2))) ≤
        (200 / (49 * (2 * N + 1 : ℝ) * ρ_L ^ 2)) * ((2 / ρ_L) ^ k / (k.factorial : ℝ)) +
          (2 / (1 + ρ_L ^ 2)) * tailRatio ρ_U ^ k := by
      rw [hsplit_u, mul_add]
      have hp_nn : 0 ≤ (2 * ρ) ^ k / (k.factorial : ℝ) := by positivity
      linarith [mul_le_mul_of_nonneg_left hpart1 hp_nn, mul_le_mul_of_nonneg_left hpart2 hp_nn]
    exact hmul_cs.trans (mul_le_mul_of_nonneg_right hcomb_c hIDlo_nn)
  -- Sum over `j : ℕ` (`k = j + N`):
  set a : ℕ → ℝ := fun j =>
    max (tauCoeff (j + N)) 0 * ((2 * ρ) ^ (j + N) / ((j + N).factorial : ℝ)) *
      (∫ x in Ioi (0 : ℝ), x ^ (j + N) * f x * (2 * x * exp (-x ^ 2))) ^ 2
  set b1 : ℕ → ℝ := fun j =>
    (tau_N_hi * (200 / (49 * (2 * N + 1 : ℝ) * ρ_L ^ 2)) * IDlo) * ((2 / ρ_L) ^ (j + N) / ((j + N).factorial : ℝ))
  set b2 : ℕ → ℝ := fun j =>
    (tau_N_hi * (2 / (1 + ρ_L ^ 2)) * IDlo * tailRatio ρ_U ^ N) * tailRatio ρ_U ^ j
  have hle_b : ∀ j : ℕ, a j ≤ b1 j + b2 j := by
    intro j
    dsimp only [a, b1, b2]
    have htau_le : max (tauCoeff (j + N)) 0 ≤ tau_N_hi :=
      max_le ((tauCoeff_le_of_even hN_even (by omega)).trans htau_hi) htau_nn
    have hm := hmode (j + N) (by omega)
    have hpow_q : tailRatio ρ_U ^ (j + N) = tailRatio ρ_U ^ N * tailRatio ρ_U ^ j := by
      rw [add_comm, pow_add]
    rw [mul_assoc]
    calc max (tauCoeff (j + N)) 0 * (((2 * ρ) ^ (j + N) / ((j + N).factorial : ℝ)) *
            (∫ x in Ioi (0 : ℝ), x ^ (j + N) * f x * (2 * x * exp (-x ^ 2))) ^ 2)
        ≤ tau_N_hi * (((200 / (49 * (2 * N + 1 : ℝ) * ρ_L ^ 2)) * ((2 / ρ_L) ^ (j + N) / ((j + N).factorial : ℝ)) +
            (2 / (1 + ρ_L ^ 2)) * tailRatio ρ_U ^ (j + N)) * IDlo) :=
          mul_le_mul htau_le hm (by positivity) htau_nn
      _ = (tau_N_hi * (200 / (49 * (2 * N + 1 : ℝ) * ρ_L ^ 2)) * IDlo) * ((2 / ρ_L) ^ (j + N) / ((j + N).factorial : ℝ)) +
          (tau_N_hi * (2 / (1 + ρ_L ^ 2)) * IDlo * tailRatio ρ_U ^ N) * tailRatio ρ_U ^ j := by
        rw [hpow_q]; ring
  have hfact := tsum_pow_div_factorial_tail_le (c := 2 / ρ_L) (by positivity) (N := N) (by
    rw [div_div]; exact hratio)
  have hb1_sum : Summable b1 := hfact.1.mul_left _
  have hq0 : 0 ≤ tailRatio ρ_U := (tailRatio_pos (hρL0.trans_le (hρL.trans hρU))).le
  have hq1 : tailRatio ρ_U < 1 := tailRatio_lt_one hρU1
  have hb2_sum : Summable b2 := (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have ha_sum : Summable a :=
    Summable.of_nonneg_of_le (fun j => by dsimp only [a]; positivity) hle_b (hb1_sum.add hb2_sum)
  refine ⟨ha_sum, ?_⟩
  calc ∑' j : ℕ, a j
      ≤ ∑' j : ℕ, (b1 j + b2 j) := Summable.tsum_le_tsum hle_b ha_sum (hb1_sum.add hb2_sum)
    _ = (∑' j : ℕ, b1 j) + (∑' j : ℕ, b2 j) := hb1_sum.tsum_add hb2_sum
    _ = (tau_N_hi * (200 / (49 * (2 * N + 1 : ℝ) * ρ_L ^ 2)) * IDlo) *
          (∑' j : ℕ, (2 / ρ_L) ^ (j + N) / ((j + N).factorial : ℝ)) +
        (tau_N_hi * (2 / (1 + ρ_L ^ 2)) * IDlo * tailRatio ρ_U ^ N) * (1 - tailRatio ρ_U)⁻¹ := by
        rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    _ ≤ (tau_N_hi * (200 / (49 * (2 * N + 1 : ℝ) * ρ_L ^ 2)) * IDlo) *
          (((2 / ρ_L) ^ N / (N.factorial : ℝ)) / (1 - (2 / ρ_L) / (N + 1 : ℝ))) +
        (tau_N_hi * (2 / (1 + ρ_L ^ 2)) * IDlo * tailRatio ρ_U ^ N) * (1 - tailRatio ρ_U)⁻¹ := by
        have hc1 : 0 ≤ tau_N_hi * (200 / (49 * (2 * N + 1 : ℝ) * ρ_L ^ 2)) * IDlo := by positivity
        have hmul1 := mul_le_mul_of_nonneg_left hfact.2 hc1
        linarith
    _ = epsTail ρ_L ρ_U N tau_N_hi * IDlo := by
        unfold epsTail
        have h1 : (2 / ρ_L) / (N + 1 : ℝ) = 2 / (ρ_L * (N + 1 : ℝ)) := div_div _ _ _
        rw [h1, ← div_eq_mul_inv]; ring
    _ ≤ epsTail ρ_L ρ_U N tau_N_hi * ID := by
        have heps_nn : 0 ≤ epsTail ρ_L ρ_U N tau_N_hi := by
          unfold epsTail
          have h1 : 0 < 1 - 2 / (ρ_L * (N + 1 : ℝ)) := by linarith
          have h2 : 0 < 1 - tailRatio ρ_U := by linarith
          positivity
        exact mul_le_mul_of_nonneg_left hIDlo_le_ID heps_nn

end InfoTheory.PaperProofs.StandardSimplexDecoupledSecant
