import Mathlib

/-!
# The Airy Function `Ai`: Shifted-Contour Definition, ODE, Decay, and WKB Bounds

Defines the entire Airy function `AiC : ℂ → ℂ` via the globally absolutely convergent
shifted-contour integral
`AiC z = (2π)⁻¹ ∫_ℝ exp(i (z (t + i) + (t + i)^3 / 3)) dt`
and its real restriction `Ai x = (AiC x).re`.

Establishes:
1. Entireness (`Differentiable ℂ AiC`) and real-valuedness on `ℝ` (`(Ai x : ℂ) = AiC x`).
2. Contour-shift invariance for all `c > 0` (via differentiation in `c`).
3. The Airy ODE `AiC'' z = z * AiC z` and `Ai'' x = x * Ai x`.
4. Super-exponential decay on `[0, ∞)`:
   `|Ai x| ≤ (2 √π)⁻¹ x^{-1/4} exp(-(2/3) x^{3/2})`.
5. Liouville–Green (WKB) decay on `(-∞, -1]`:
   `Ai (-r)^2 ≤ C r^{-1/2}` and `Ai' (-r)^2 ≤ C r^{1/2}` for all `r ≥ 1`.
-/

namespace InfoTheory.PaperProofs.DelsarteLpAirySecondOrder

open MeasureTheory Complex Real Filter Topology

/-- Shifted-contour Airy integrand `exp(i (z (t + i c) + (t + i c)^3 / 3))`. -/
noncomputable def airyIntegrand (c : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (z * ((t : ℂ) + (c : ℂ) * Complex.I) +
    ((t : ℂ) + (c : ℂ) * Complex.I) ^ 3 / 3))

/-- Entire Airy function `AiC : ℂ → ℂ` defined via the `c = 1` shifted contour. -/
noncomputable def AiC (z : ℂ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, airyIntegrand 1 z t

/-- Real Airy function `Ai : ℝ → ℝ`. -/
noncomputable def Ai (x : ℝ) : ℝ := (AiC x).re

/-- Elementary Gaussian-polynomial integrability: `t^2 * exp(-a t^2)` is integrable. -/
lemma integrable_sq_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ => t ^ 2 * Real.exp (-a * t ^ 2)) volume := by
  refine ((integrable_exp_neg_mul_sq (by linarith : 0 < a / 2)).const_mul (2 / a)).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 : (a / 2) * t ^ 2 ≤ Real.exp ((a / 2) * t ^ 2) := by
    linarith [Real.add_one_le_exp ((a / 2) * t ^ 2)]
  have h2 : t ^ 2 * Real.exp (-(a / 2) * t ^ 2) ≤ 2 / a := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / a)
    have hsimp : 2 / a * (a / 2 * t ^ 2) = t ^ 2 := by field_simp [ha.ne']
    linarith
  have hsplit : Real.exp (-a * t ^ 2) = Real.exp (-(a / 2) * t ^ 2) * Real.exp (-(a / 2) * t ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

/-- Elementary Gaussian-polynomial integrability: `|t| * exp(-a t^2)` is integrable. -/
lemma integrable_abs_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ => |t| * Real.exp (-a * t ^ 2)) volume := by
  refine ((integrable_exp_neg_mul_sq ha).add (integrable_sq_mul_exp_neg_mul_sq ha)).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hle : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (|t| - 1), sq_abs t]
  have hexp : 0 ≤ Real.exp (-a * t ^ 2) := (Real.exp_pos _).le
  change |t| * Real.exp (-a * t ^ 2) ≤ Real.exp (-a * t ^ 2) + t ^ 2 * Real.exp (-a * t ^ 2)
  nlinarith

/-- Quadratic exponential decay at `±∞`: `exp(-a t^2 - b t + c) → 0` as `t → ±∞`. -/
lemma tendsto_exp_neg_quad_zero {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    Tendsto (fun t : ℝ => Real.exp (-a * t ^ 2 - b * t + c)) atTop (nhds 0) ∧
    Tendsto (fun t : ℝ => Real.exp (-a * t ^ 2 - b * t + c)) atBot (nhds 0) := by
  have hbd : ∀ t : ℝ, Real.exp (-a * t ^ 2 - b * t + c) ≤
      Real.exp (c + b ^ 2 / (2 * a)) * Real.exp (-(a / 2) * t ^ 2) := by
    intro t
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : 0 ≤ (Real.sqrt (a / 2) * t + b / (2 * Real.sqrt (a / 2))) ^ 2 := sq_nonneg _
    have ha2 : 0 < a / 2 := by linarith
    have hne : Real.sqrt (a / 2) ≠ 0 := (Real.sqrt_pos.mpr ha2).ne'
    have hsq2 : Real.sqrt (a / 2) ^ 2 = a / 2 := Real.sq_sqrt ha2.le
    have hexp : (Real.sqrt (a / 2) * t + b / (2 * Real.sqrt (a / 2))) ^ 2 =
        (a / 2) * t ^ 2 + b * t + b ^ 2 / (2 * a) := by
      field_simp [hne]; rw [hsq2]; ring
    linarith
  have hsq_top : Tendsto (fun t : ℝ => t ^ 2) atTop atTop := by
    simpa using tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have hsq_bot : Tendsto (fun t : ℝ => t ^ 2) atBot atTop := by
    have h := hsq_top.comp tendsto_neg_atBot_atTop
    simpa [Function.comp_def] using h
  have h1 : Tendsto (fun t : ℝ => Real.exp (c + b ^ 2 / (2 * a)) * Real.exp (-(a / 2) * t ^ 2))
      atTop (nhds 0) := by
    have ht : Tendsto (fun t : ℝ => -(a / 2) * t ^ 2) atTop atBot :=
      hsq_top.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp ht).const_mul (Real.exp (c + b ^ 2 / (2 * a)))
  have h2 : Tendsto (fun t : ℝ => Real.exp (c + b ^ 2 / (2 * a)) * Real.exp (-(a / 2) * t ^ 2))
      atBot (nhds 0) := by
    have ht : Tendsto (fun t : ℝ => -(a / 2) * t ^ 2) atBot atBot :=
      hsq_bot.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp ht).const_mul (Real.exp (c + b ^ 2 / (2 * a)))
  exact ⟨squeeze_zero (fun t => (Real.exp_pos _).le) hbd h1,
    squeeze_zero (fun t => (Real.exp_pos _).le) hbd h2⟩

/-- Real part of the shifted-contour Airy exponent. -/
lemma airyExponent_re (c : ℝ) (z : ℂ) (t : ℝ) :
    (Complex.I * (z * ((t : ℂ) + (c : ℂ) * Complex.I) +
      ((t : ℂ) + (c : ℂ) * Complex.I) ^ 3 / 3)).re =
    -c * t ^ 2 - z.im * t + (c ^ 3 / 3 - c * z.re) := by
  simp [pow_three]
  ring

lemma norm_airyIntegrand (c : ℝ) (z : ℂ) (t : ℝ) :
    ‖airyIntegrand c z t‖ = Real.exp (-c * t ^ 2 - z.im * t + (c ^ 3 / 3 - c * z.re)) := by
  unfold airyIntegrand
  rw [Complex.norm_exp, airyExponent_re]

lemma integrable_airyIntegrand {c : ℝ} (hc : 0 < c) (z : ℂ) :
    Integrable (airyIntegrand c z) volume := by
  have hcont : Continuous (airyIntegrand c z) := by unfold airyIntegrand; fun_prop
  have hdom : Integrable (fun t : ℝ =>
      Real.exp (c ^ 3 / 3 - c * z.re + z.im ^ 2 / (2 * c)) * Real.exp (-(c / 2) * t ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by linarith : 0 < c / 2)).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_airyIntegrand, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : 0 ≤ (Real.sqrt (c / 2) * t + z.im / (2 * Real.sqrt (c / 2))) ^ 2 := sq_nonneg _
  have hc2 : 0 < c / 2 := by linarith
  have hsq2 : Real.sqrt (c / 2) ^ 2 = c / 2 := Real.sq_sqrt hc2.le
  have hne : Real.sqrt (c / 2) ≠ 0 := (Real.sqrt_pos.mpr hc2).ne'
  have hexp : (Real.sqrt (c / 2) * t + z.im / (2 * Real.sqrt (c / 2))) ^ 2 =
      (c / 2) * t ^ 2 + z.im * t + z.im ^ 2 / (2 * c) := by
    field_simp [hne]; rw [hsq2]; ring
  linarith

/-- For real `x`, `AiC x` is real, so `(Ai x : ℂ) = AiC x`. -/
lemma AiC_ofReal_im (x : ℝ) : (AiC (x : ℂ)).im = 0 := by
  unfold AiC
  have hconj : starRingEnd ℂ (∫ t : ℝ, airyIntegrand 1 (x : ℂ) t) =
      ∫ t : ℝ, airyIntegrand 1 (x : ℂ) t := by
    rw [← integral_conj]
    have hsym : ∀ t : ℝ, starRingEnd ℂ (airyIntegrand 1 (x : ℂ) t) =
        airyIntegrand 1 (x : ℂ) (-t) := by
      intro t
      unfold airyIntegrand
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_add, map_div₀, map_pow, Complex.conj_I, Complex.conj_ofReal,
        map_ofNat]
      push_cast
      ring
    simp_rw [hsym]
    exact MeasureTheory.integral_neg_eq_self (airyIntegrand 1 (x : ℂ)) volume
  have him : (∫ t : ℝ, airyIntegrand 1 (x : ℂ) t).im = 0 := by
    have h := congrArg Complex.im hconj
    simp only [Complex.conj_im] at h
    linarith
  have hreal_inv : ((2 * Real.pi : ℂ)⁻¹).im = 0 := by
    have : (2 * Real.pi : ℂ)⁻¹ = (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_im]
  rw [Complex.mul_im, hreal_inv, him]
  ring

lemma ofReal_Ai (x : ℝ) : (Ai x : ℂ) = AiC (x : ℂ) := by
  apply Complex.ext
  · simp [Ai]
  · simp [AiC_ofReal_im]

private lemma hasDerivAt_airyIntegrand_c (z : ℂ) (t u : ℝ) :
    HasDerivAt (fun v : ℝ => airyIntegrand v z t)
      (-(z + ((t : ℂ) + (u : ℂ) * Complex.I) ^ 2) * airyIntegrand u z t) u := by
  unfold airyIntegrand
  have hlin : HasDerivAt (fun v : ℝ => (t : ℂ) + (v : ℂ) * Complex.I) Complex.I u := by
    have h1 : HasDerivAt (fun v : ℝ => (v : ℂ) * Complex.I) Complex.I u := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
    simpa using h1.const_add (t : ℂ)
  have hcube : HasDerivAt (fun v : ℝ => ((t : ℂ) + (v : ℂ) * Complex.I) ^ 3 / 3)
      (((t : ℂ) + (u : ℂ) * Complex.I) ^ 2 * Complex.I) u := by
    have h3 := (hlin.pow 3).div_const (3 : ℂ)
    convert h3 using 1; ring
  have hexp_in : HasDerivAt (fun v : ℝ =>
      Complex.I * (z * ((t : ℂ) + (v : ℂ) * Complex.I) +
        ((t : ℂ) + (v : ℂ) * Complex.I) ^ 3 / 3))
      (-(z + ((t : ℂ) + (u : ℂ) * Complex.I) ^ 2)) u := by
    have h := ((hlin.const_mul z).add hcube).const_mul Complex.I
    convert h using 1
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      -(z + ((t : ℂ) + (u : ℂ) * Complex.I) ^ 2)
          = Complex.I * Complex.I * (z + ((t : ℂ) + (u : ℂ) * Complex.I) ^ 2) := by rw [hI2]; ring
      _ = Complex.I * (z * Complex.I + ((t : ℂ) + (u : ℂ) * Complex.I) ^ 2 * Complex.I) := by ring
  simpa [mul_comm] using hexp_in.cexp

private lemma hasDerivAt_airyIntegrand_t (z : ℂ) (s t : ℝ) :
    HasDerivAt (fun τ : ℝ => Complex.I * airyIntegrand s z τ)
      (-(z + ((t : ℂ) + (s : ℂ) * Complex.I) ^ 2) * airyIntegrand s z t) t := by
  unfold airyIntegrand
  have hlin : HasDerivAt (fun τ : ℝ => (τ : ℂ) + (s : ℂ) * Complex.I) 1 t := by
    simpa using Complex.ofRealCLM.hasDerivAt.add_const ((s : ℂ) * Complex.I)
  have hcube : HasDerivAt (fun τ : ℝ => ((τ : ℂ) + (s : ℂ) * Complex.I) ^ 3 / 3)
      (((t : ℂ) + (s : ℂ) * Complex.I) ^ 2) t := by
    have h3 := (hlin.pow 3).div_const (3 : ℂ)
    convert h3 using 1; ring
  have hexp_in : HasDerivAt (fun τ : ℝ =>
      Complex.I * (z * ((τ : ℂ) + (s : ℂ) * Complex.I) +
        ((τ : ℂ) + (s : ℂ) * Complex.I) ^ 3 / 3))
      (Complex.I * (z + ((t : ℂ) + (s : ℂ) * Complex.I) ^ 2)) t := by
    have h := ((hlin.const_mul z).add hcube).const_mul Complex.I
    convert h using 1; ring
  have hfull := (hexp_in.cexp).const_mul Complex.I
  convert hfull using 1
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc
    -(z + ((t : ℂ) + (s : ℂ) * Complex.I) ^ 2) *
        Complex.exp (Complex.I * (z * ((t : ℂ) + (s : ℂ) * Complex.I) +
          ((t : ℂ) + (s : ℂ) * Complex.I) ^ 3 / 3))
        = (Complex.I * Complex.I) * (z + ((t : ℂ) + (s : ℂ) * Complex.I) ^ 2) *
            Complex.exp (Complex.I * (z * ((t : ℂ) + (s : ℂ) * Complex.I) +
              ((t : ℂ) + (s : ℂ) * Complex.I) ^ 3 / 3)) := by rw [hI2]; ring
    _ = Complex.I * (Complex.exp (Complex.I * (z * ((t : ℂ) + (s : ℂ) * Complex.I) +
          ((t : ℂ) + (s : ℂ) * Complex.I) ^ 3 / 3)) *
          (Complex.I * (z + ((t : ℂ) + (s : ℂ) * Complex.I) ^ 2))) := by ring

/-- Helper: derivative of `s ↦ ∫ t, airyIntegrand s z t` is `0` on `(0, ∞)`. -/
private lemma hasDerivAt_shifted_airy (z : ℂ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun u : ℝ => ∫ t : ℝ, airyIntegrand u z t) 0 s := by
  set δ : ℝ := s / 2
  have hδ : 0 < δ := by unfold δ; linarith
  let C : ℝ := Real.exp ((3 * s / 2) ^ 3 / 3 + (3 * s / 2) * |z.re| + z.im ^ 2 / s)
  let bound : ℝ → ℝ := fun t => (‖z‖ + (|t| + 3 * s / 2) ^ 2) * (C * Real.exp (-(s / 4) * t ^ 2))
  let F' : ℝ → ℝ → ℂ := fun u t =>
    -(z + ((t : ℂ) + (u : ℂ) * Complex.I) ^ 2) * airyIntegrand u z t
  have hbound_int : Integrable bound volume := by
    have h1 := integrable_exp_neg_mul_sq (by linarith : 0 < s / 4)
    have h2 := integrable_sq_mul_exp_neg_mul_sq (by linarith : 0 < s / 4)
    have h3 := integrable_abs_mul_exp_neg_mul_sq (by linarith : 0 < s / 4)
    have heq : bound = fun t : ℝ =>
        (‖z‖ + (3 * s / 2) ^ 2) * C * Real.exp (-(s / 4) * t ^ 2) +
        (3 * s * C) * (|t| * Real.exp (-(s / 4) * t ^ 2)) +
        C * (t ^ 2 * Real.exp (-(s / 4) * t ^ 2)) := by
      ext t; unfold bound; rw [← sq_abs t]; ring
    rw [heq]
    exact ((h1.const_mul _).add (h3.const_mul _)).add (h2.const_mul _)
  have hnorm_le : ∀ t u, u ∈ Metric.ball s δ → ‖F' u t‖ ≤ bound t := by
    intro t u hu
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu
    have hu_lo : s / 2 < u := by unfold δ at hu; linarith
    have hu_hi : u < 3 * s / 2 := by unfold δ at hu; linarith
    have hu_pos : 0 < u := by linarith
    unfold F' bound
    rw [norm_mul, norm_neg, norm_airyIntegrand]
    have hpoly : ‖z + ((t : ℂ) + (u : ℂ) * Complex.I) ^ 2‖ ≤ ‖z‖ + (|t| + 3 * s / 2) ^ 2 := by
      calc
        ‖z + ((t : ℂ) + (u : ℂ) * Complex.I) ^ 2‖
            ≤ ‖z‖ + ‖((t : ℂ) + (u : ℂ) * Complex.I) ^ 2‖ := norm_add_le _ _
        _ = ‖z‖ + ‖(t : ℂ) + (u : ℂ) * Complex.I‖ ^ 2 := by rw [norm_pow]
        _ ≤ ‖z‖ + (|t| + 3 * s / 2) ^ 2 := by
          gcongr
          calc
            ‖(t : ℂ) + (u : ℂ) * Complex.I‖ ≤ ‖(t : ℂ)‖ + ‖(u : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = |t| + u := by simp [abs_of_pos hu_pos]
            _ ≤ |t| + 3 * s / 2 := by linarith
    have hexp : Real.exp (-u * t ^ 2 - z.im * t + (u ^ 3 / 3 - u * z.re)) ≤
        C * Real.exp (-(s / 4) * t ^ 2) := by
      unfold C
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : u ^ 3 / 3 ≤ (3 * s / 2) ^ 3 / 3 := by
        have : u ^ 3 ≤ (3 * s / 2) ^ 3 := pow_le_pow_left₀ hu_pos.le hu_hi.le 3
        linarith
      have h2 : -(u * z.re) ≤ (3 * s / 2) * |z.re| := by
        have hzr : -z.re ≤ |z.re| := neg_le_abs z.re
        nlinarith [abs_nonneg z.re]
      have h3 : -(u * t ^ 2) - z.im * t ≤ -(s / 4) * t ^ 2 + z.im ^ 2 / s := by
        have hsq : 0 ≤ (Real.sqrt (s / 4) * t + z.im / (2 * Real.sqrt (s / 4))) ^ 2 := sq_nonneg _
        have hs4 : 0 < s / 4 := by linarith
        have hne : Real.sqrt (s / 4) ≠ 0 := (Real.sqrt_pos.mpr hs4).ne'
        have hsq2 : Real.sqrt (s / 4) ^ 2 = s / 4 := Real.sq_sqrt hs4.le
        have hcalc : (Real.sqrt (s / 4) * t + z.im / (2 * Real.sqrt (s / 4))) ^ 2 =
            (s / 4) * t ^ 2 + z.im * t + z.im ^ 2 / s := by
          field_simp [hne]; rw [hsq2]; ring
        nlinarith [sq_nonneg t]
      linarith
    exact mul_le_mul hpoly hexp (Real.exp_pos _).le (by positivity)
  have hD := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s hδ)
    (F := fun u t => airyIntegrand u z t) (F' := F') (bound := bound) (x₀ := s)
    (Filter.Eventually.of_forall fun u => by unfold airyIntegrand; exact (by fun_prop : Continuous _).aestronglyMeasurable)
    (integrable_airyIntegrand hs z)
    (by unfold F' airyIntegrand; exact (by fun_prop : Continuous _).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t u hu => hnorm_le t u hu)
    hbound_int
    (Filter.Eventually.of_forall fun t u _ => hasDerivAt_airyIntegrand_c z t u)
  have hzero : ∫ t : ℝ, F' s t = 0 := by
    have hdecay := tendsto_exp_neg_quad_zero hs z.im (s ^ 3 / 3 - s * z.re)
    have htend_top : Tendsto (fun τ : ℝ => Complex.I * airyIntegrand s z τ) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp_rw [norm_mul, Complex.norm_I, one_mul, norm_airyIntegrand]
      exact hdecay.1
    have htend_bot : Tendsto (fun τ : ℝ => Complex.I * airyIntegrand s z τ) atBot (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp_rw [norm_mul, Complex.norm_I, one_mul, norm_airyIntegrand]
      exact hdecay.2
    have hintF' : Integrable (F' s) volume :=
      hbound_int.mono' (by unfold F' airyIntegrand; exact (by fun_prop : Continuous _).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun t => hnorm_le t s (Metric.mem_ball_self hδ))
    have hres := integral_of_hasDerivAt_of_tendsto (hasDerivAt_airyIntegrand_t z s) hintF' htend_bot htend_top
    simpa [F'] using hres
  rw [hzero] at hD
  exact hD.2

/-- Shifted-contour integral with parameter `c > 0` is independent of `c`. -/
theorem AiC_eq_shifted {c : ℝ} (hc : 0 < c) (z : ℂ) :
    AiC z = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, airyIntegrand c z t := by
  let Φ : ℝ → ℂ := fun u => ∫ t : ℝ, airyIntegrand u z t
  have hconst : Φ 1 = Φ c :=
    (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun s hs => (hasDerivAt_shifted_airy z hs).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        have hf : HasFDerivAt Φ (0 : ℝ →L[ℝ] ℂ) s := by
          simpa [Φ] using (hasDerivAt_shifted_airy z hs).hasFDerivAt
        rw [fderivWithin_of_isOpen isOpen_Ioi hs, hf.fderiv])
      (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr hc)
  change (2 * Real.pi : ℂ)⁻¹ * Φ 1 = (2 * Real.pi : ℂ)⁻¹ * Φ c
  rw [hconst]

/-- First derivative of `AiC`: `AiC'(z) = (2π)⁻¹ ∫_ℝ i (t + i) airyIntegrand 1 z t dt`. -/
noncomputable def AiC' (z : ℂ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ t : ℝ, Complex.I * ((t : ℂ) + Complex.I) * airyIntegrand 1 z t

/-- Second derivative of `AiC`: `AiC''(z) = (2π)⁻¹ ∫_ℝ -(t + i)^2 airyIntegrand 1 z t dt`. -/
noncomputable def AiC'' (z : ℂ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ t : ℝ, -((t : ℂ) + Complex.I) ^ 2 * airyIntegrand 1 z t

lemma hasDerivAt_AiC (z : ℂ) : HasDerivAt AiC (AiC' z) z := by
  unfold AiC AiC'
  refine HasDerivAt.const_mul (2 * Real.pi : ℂ)⁻¹ ?_
  let C : ℝ := Real.exp (1 / 3 + |z.re| + 1 + (|z.im| + 1) ^ 2 / 2)
  let bound : ℝ → ℝ := fun t => (|t| + 1) * (C * Real.exp (-(1 / 2 : ℝ) * t ^ 2))
  have hbound_int : Integrable bound volume := by
    have h1 := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    have h3 := integrable_abs_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    have heq : bound = fun t : ℝ =>
        C * (|t| * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) + C * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
      ext t; unfold bound; ring
    rw [heq]
    exact (h3.const_mul C).add (h1.const_mul C)
  have hD := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z one_pos)
    (F := fun w t => airyIntegrand 1 w t)
    (F' := fun w t => Complex.I * ((t : ℂ) + Complex.I) * airyIntegrand 1 w t)
    (bound := bound) (x₀ := z)
    (Filter.Eventually.of_forall fun w => by unfold airyIntegrand; exact (by fun_prop : Continuous _).aestronglyMeasurable)
    (integrable_airyIntegrand one_pos z)
    (by unfold airyIntegrand; exact (by fun_prop : Continuous _).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t w hw => by
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have hre : |w.re| ≤ |z.re| + 1 := by
        have h1 : |w.re - z.re| ≤ ‖w - z‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)
        linarith [abs_sub_abs_le_abs_sub w.re z.re]
      have him : |w.im| ≤ |z.im| + 1 := by
        have h1 : |w.im - z.im| ≤ ‖w - z‖ := by
          simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - z)
        linarith [abs_sub_abs_le_abs_sub w.im z.im]
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_airyIntegrand]
      have hlin : ‖(t : ℂ) + Complex.I‖ ≤ |t| + 1 := by
        calc
          ‖(t : ℂ) + Complex.I‖ ≤ ‖(t : ℂ)‖ + ‖Complex.I‖ := norm_add_le _ _
          _ = |t| + 1 := by simp
      have hexp : Real.exp (-1 * t ^ 2 - w.im * t + (1 ^ 3 / 3 - 1 * w.re)) ≤
          C * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
        unfold C
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h1 : -w.re ≤ |z.re| + 1 := le_trans (neg_le_abs w.re) hre
        have h2 : -w.im * t ≤ (1 / 2 : ℝ) * t ^ 2 + (|z.im| + 1) ^ 2 / 2 := by
          have : -w.im * t ≤ |w.im| * |t| := by
            simpa [abs_mul, abs_neg] using le_abs_self (-w.im * t)
          have hsq : 0 ≤ (|t| - (|z.im| + 1)) ^ 2 := sq_nonneg _
          have h3 : |w.im| * |t| ≤ (|z.im| + 1) * |t| :=
            mul_le_mul_of_nonneg_right him (abs_nonneg t)
          nlinarith [sq_abs t]
        linarith
      exact mul_le_mul hlin hexp (Real.exp_pos _).le (by positivity))
    hbound_int
    (Filter.Eventually.of_forall fun t w _ => by
      unfold airyIntegrand
      have h1 : HasDerivAt (fun ζ : ℂ =>
          Complex.I * (ζ * ((t : ℂ) + Complex.I) + ((t : ℂ) + Complex.I) ^ 3 / 3))
          (Complex.I * ((t : ℂ) + Complex.I)) w := by
        have hlin : HasDerivAt (fun ζ : ℂ => ζ * ((t : ℂ) + Complex.I)) ((t : ℂ) + Complex.I) w := by
          simpa using (hasDerivAt_id w).mul_const ((t : ℂ) + Complex.I)
        simpa using (hlin.add_const (((t : ℂ) + Complex.I) ^ 3 / 3)).const_mul Complex.I
      simpa [mul_comm] using h1.cexp)
  exact hD.2

lemma hasDerivAt_AiC' (z : ℂ) : HasDerivAt AiC' (AiC'' z) z := by
  unfold AiC' AiC''
  refine HasDerivAt.const_mul (2 * Real.pi : ℂ)⁻¹ ?_
  let C : ℝ := Real.exp (1 / 3 + |z.re| + 1 + (|z.im| + 1) ^ 2 / 2)
  let bound : ℝ → ℝ := fun t => (|t| + 1) ^ 2 * (C * Real.exp (-(1 / 2 : ℝ) * t ^ 2))
  have hbound_int : Integrable bound volume := by
    have h1 := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    have h2 := integrable_sq_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    have h3 := integrable_abs_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    have heq : bound = fun t : ℝ =>
        C * (t ^ 2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) +
        (2 * C) * (|t| * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) +
        C * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
      ext t; unfold bound; rw [← sq_abs t]; ring
    rw [heq]
    exact ((h2.const_mul C).add (h3.const_mul (2 * C))).add (h1.const_mul C)
  have hint_z : Integrable (fun t : ℝ => Complex.I * ((t : ℂ) + Complex.I) * airyIntegrand 1 z t) volume := by
    refine hbound_int.mono' (by unfold airyIntegrand; exact (by fun_prop : Continuous _).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_airyIntegrand]
    have hlin : ‖(t : ℂ) + Complex.I‖ ≤ (|t| + 1) ^ 2 := by
      have h1 : ‖(t : ℂ) + Complex.I‖ ≤ |t| + 1 := by
        calc
          ‖(t : ℂ) + Complex.I‖ ≤ ‖(t : ℂ)‖ + ‖Complex.I‖ := norm_add_le _ _
          _ = |t| + 1 := by simp
      nlinarith [abs_nonneg t]
    have hexp : Real.exp (-1 * t ^ 2 - z.im * t + (1 ^ 3 / 3 - 1 * z.re)) ≤
        C * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
      unfold C
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : -z.re ≤ |z.re| + 1 := by linarith [neg_le_abs z.re]
      have h2 : -z.im * t ≤ (1 / 2 : ℝ) * t ^ 2 + (|z.im| + 1) ^ 2 / 2 := by
        have : -z.im * t ≤ |z.im| * |t| := by simpa [abs_mul, abs_neg] using le_abs_self (-z.im * t)
        have hsq : 0 ≤ (|t| - (|z.im| + 1)) ^ 2 := sq_nonneg _
        nlinarith [sq_abs t, abs_nonneg t]
      linarith
    exact mul_le_mul hlin hexp (Real.exp_pos _).le (by positivity)
  have hD := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z one_pos)
    (F := fun w t => Complex.I * ((t : ℂ) + Complex.I) * airyIntegrand 1 w t)
    (F' := fun w t => -((t : ℂ) + Complex.I) ^ 2 * airyIntegrand 1 w t)
    (bound := bound) (x₀ := z)
    (Filter.Eventually.of_forall fun w => by unfold airyIntegrand; exact (by fun_prop : Continuous _).aestronglyMeasurable)
    hint_z
    (by unfold airyIntegrand; exact (by fun_prop : Continuous _).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t w hw => by
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have hre : |w.re| ≤ |z.re| + 1 := by
        have h1 : |w.re - z.re| ≤ ‖w - z‖ := by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)
        linarith [abs_sub_abs_le_abs_sub w.re z.re]
      have him : |w.im| ≤ |z.im| + 1 := by
        have h1 : |w.im - z.im| ≤ ‖w - z‖ := by simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - z)
        linarith [abs_sub_abs_le_abs_sub w.im z.im]
      rw [norm_mul, norm_neg, norm_pow, norm_airyIntegrand]
      have hlin : ‖(t : ℂ) + Complex.I‖ ^ 2 ≤ (|t| + 1) ^ 2 := by
        gcongr
        calc
          ‖(t : ℂ) + Complex.I‖ ≤ ‖(t : ℂ)‖ + ‖Complex.I‖ := norm_add_le _ _
          _ = |t| + 1 := by simp
      have hexp : Real.exp (-1 * t ^ 2 - w.im * t + (1 ^ 3 / 3 - 1 * w.re)) ≤
          C * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
        unfold C
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h1 : -w.re ≤ |z.re| + 1 := le_trans (neg_le_abs w.re) hre
        have h2 : -w.im * t ≤ (1 / 2 : ℝ) * t ^ 2 + (|z.im| + 1) ^ 2 / 2 := by
          have : -w.im * t ≤ |w.im| * |t| := by simpa [abs_mul, abs_neg] using le_abs_self (-w.im * t)
          have hsq : 0 ≤ (|t| - (|z.im| + 1)) ^ 2 := sq_nonneg _
          have h3 : |w.im| * |t| ≤ (|z.im| + 1) * |t| := mul_le_mul_of_nonneg_right him (abs_nonneg t)
          nlinarith [sq_abs t]
        linarith
      exact mul_le_mul hlin hexp (Real.exp_pos _).le (by positivity))
    hbound_int
    (Filter.Eventually.of_forall fun t w _ => by
      unfold airyIntegrand
      simp only [Complex.ofReal_one, one_mul]
      have h1 : HasDerivAt (fun ζ : ℂ =>
          Complex.I * (ζ * ((t : ℂ) + Complex.I) + ((t : ℂ) + Complex.I) ^ 3 / 3))
          (Complex.I * ((t : ℂ) + Complex.I)) w := by
        have hlin : HasDerivAt (fun ζ : ℂ => ζ * ((t : ℂ) + Complex.I)) ((t : ℂ) + Complex.I) w := by
          simpa using (hasDerivAt_id w).mul_const ((t : ℂ) + Complex.I)
        simpa using (hlin.add_const (((t : ℂ) + Complex.I) ^ 3 / 3)).const_mul Complex.I
      have h2 := (h1.cexp).const_mul (Complex.I * ((t : ℂ) + Complex.I))
      convert h2 using 1
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc
        -((t : ℂ) + Complex.I) ^ 2 *
            Complex.exp (Complex.I * (w * ((t : ℂ) + Complex.I) + ((t : ℂ) + Complex.I) ^ 3 / 3))
            = (Complex.I * Complex.I) * ((t : ℂ) + Complex.I) ^ 2 *
                Complex.exp (Complex.I * (w * ((t : ℂ) + Complex.I) + ((t : ℂ) + Complex.I) ^ 3 / 3)) := by
              rw [hI2]; ring
        _ = Complex.I * ((t : ℂ) + Complex.I) *
              (Complex.exp (Complex.I * (w * ((t : ℂ) + Complex.I) + ((t : ℂ) + Complex.I) ^ 3 / 3)) *
                (Complex.I * ((t : ℂ) + Complex.I))) := by ring)
  exact hD.2

lemma differentiable_AiC : Differentiable ℂ AiC := fun z => (hasDerivAt_AiC z).differentiableAt

/-- **Airy ODE (complex):** `AiC''(z) = z * AiC(z)` for all `z ∈ ℂ`. -/
theorem AiC_ode (z : ℂ) : AiC'' z = z * AiC z := by
  unfold AiC'' AiC
  have h1 : Integrable (fun t : ℝ => -((t : ℂ) + Complex.I) ^ 2 * airyIntegrand 1 z t) volume := by
    let C := Real.exp (1 / 3 - z.re + z.im ^ 2 / 2)
    have h1' := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    have h2' := integrable_sq_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    have h3' := integrable_abs_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    have hdom : Integrable (fun t : ℝ => (|t| + 1) ^ 2 * (C * Real.exp (-(1 / 2 : ℝ) * t ^ 2))) volume := by
      have heq : (fun t : ℝ => (|t| + 1) ^ 2 * (C * Real.exp (-(1 / 2 : ℝ) * t ^ 2))) =
          (fun t : ℝ => C * (t ^ 2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) +
            (2 * C) * (|t| * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) +
            C * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) := by ext t; rw [← sq_abs t]; ring
      rw [heq]; exact ((h2'.const_mul C).add (h3'.const_mul (2 * C))).add (h1'.const_mul C)
    refine hdom.mono' (by unfold airyIntegrand; exact (by fun_prop : Continuous _).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul, norm_neg, norm_pow, norm_airyIntegrand]
    have hlin : ‖(t : ℂ) + Complex.I‖ ^ 2 ≤ (|t| + 1) ^ 2 := by
      gcongr
      calc
        ‖(t : ℂ) + Complex.I‖ ≤ ‖(t : ℂ)‖ + ‖Complex.I‖ := norm_add_le _ _
        _ = |t| + 1 := by simp
    have hexp : Real.exp (-1 * t ^ 2 - z.im * t + (1 ^ 3 / 3 - 1 * z.re)) ≤
        C * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq : 0 ≤ (t + z.im) ^ 2 / 2 := by positivity
      linarith
    exact mul_le_mul hlin hexp (Real.exp_pos _).le (by positivity)
  have h2 : Integrable (fun t : ℝ => z * airyIntegrand 1 z t) volume :=
    (integrable_airyIntegrand one_pos z).const_mul z
  have hsub : ∫ t : ℝ, (-(t + Complex.I) ^ 2 - z) * airyIntegrand 1 z t = 0 := by
    have hderiv_t : ∀ t : ℝ, HasDerivAt (fun τ : ℝ => Complex.I * airyIntegrand 1 z τ)
        ((-(t + Complex.I) ^ 2 - z) * airyIntegrand 1 z t) t := by
      intro t
      have h := hasDerivAt_airyIntegrand_t z 1 t
      convert h using 1
      simp only [Complex.ofReal_one, one_mul]
      ring
    have hdecay := tendsto_exp_neg_quad_zero one_pos z.im (1 ^ 3 / 3 - 1 * z.re)
    have htend_top : Tendsto (fun τ : ℝ => Complex.I * airyIntegrand 1 z τ) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp_rw [norm_mul, Complex.norm_I, one_mul, norm_airyIntegrand]
      exact hdecay.1
    have htend_bot : Tendsto (fun τ : ℝ => Complex.I * airyIntegrand 1 z τ) atBot (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp_rw [norm_mul, Complex.norm_I, one_mul, norm_airyIntegrand]
      exact hdecay.2
    have hint_diff : Integrable (fun t : ℝ => (-(t + Complex.I) ^ 2 - z) * airyIntegrand 1 z t) volume := by
      have heq : (fun t : ℝ => (-(t + Complex.I) ^ 2 - z) * airyIntegrand 1 z t) =
          (fun t : ℝ => -((t : ℂ) + Complex.I) ^ 2 * airyIntegrand 1 z t - z * airyIntegrand 1 z t) := by
        ext t; ring
      rw [heq]; exact h1.sub h2
    simpa using integral_of_hasDerivAt_of_tendsto hderiv_t hint_diff htend_bot htend_top
  have hsplit : ∫ t : ℝ, (-(t + Complex.I) ^ 2 - z) * airyIntegrand 1 z t =
      (∫ t : ℝ, -((t : ℂ) + Complex.I) ^ 2 * airyIntegrand 1 z t) -
      (∫ t : ℝ, z * airyIntegrand 1 z t) := by
    rw [← integral_sub h1 h2]
    congr 1; ext t; ring
  rw [hsplit] at hsub
  have heq : ∫ t : ℝ, -((t : ℂ) + Complex.I) ^ 2 * airyIntegrand 1 z t =
      z * ∫ t : ℝ, airyIntegrand 1 z t := by
    rw [← integral_const_mul]
    exact sub_eq_zero.mp hsub
  rw [heq]
  ring

/-- Super-exponential decay of `Ai(x)` for `x > 0`:
`|Ai(x)| ≤ (2 √π)⁻¹ * x^{-1/4} * exp(-(2/3) x^{3/2})`. -/
theorem abs_Ai_le_superexp {x : ℝ} (hx : 0 < x) :
    |Ai x| ≤ (2 * Real.sqrt Real.pi)⁻¹ * (Real.sqrt x)⁻¹ ^ (1 / 2 : ℝ) *
      Real.exp (-(2 / 3 : ℝ) * x * Real.sqrt x) := by
  have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hAi : (Ai x : ℂ) = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, airyIntegrand (Real.sqrt x) (x : ℂ) t := by
    rw [ofReal_Ai, AiC_eq_shifted hsq (x : ℂ)]
  have hnorm : |Ai x| = ‖(Ai x : ℂ)‖ := by simp
  rw [hnorm, hAi, norm_mul]
  have hpi_norm : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  rw [hpi_norm]
  have hint_le : ‖∫ t : ℝ, airyIntegrand (Real.sqrt x) (x : ℂ) t‖ ≤
      ∫ t : ℝ, Real.exp (-(2 / 3 : ℝ) * x * Real.sqrt x) * Real.exp (-Real.sqrt x * t ^ 2) := by
    refine le_trans (norm_integral_le_integral_norm _) ?_
    refine le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_))
    dsimp only
    rw [norm_airyIntegrand, ← Real.exp_add]
    congr 1
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hsq3 : Real.sqrt x ^ 3 = x * Real.sqrt x := by
      rw [pow_succ, Real.sq_sqrt hx.le]
    rw [hsq3]
    ring
  rw [integral_const_mul, integral_gaussian (Real.sqrt x)] at hint_le
  calc
    (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, airyIntegrand (Real.sqrt x) (x : ℂ) t‖
        ≤ (2 * Real.pi)⁻¹ * (Real.exp (-(2 / 3 : ℝ) * x * Real.sqrt x) *
            Real.sqrt (Real.pi / Real.sqrt x)) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (2 * Real.sqrt Real.pi)⁻¹ * (Real.sqrt x)⁻¹ ^ (1 / 2 : ℝ) *
          Real.exp (-(2 / 3 : ℝ) * x * Real.sqrt x) := by
          rw [Real.sqrt_div Real.pi_pos.le, ← Real.sqrt_eq_rpow, Real.sqrt_inv]
          have hpi_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
            Real.mul_self_sqrt Real.pi_pos.le
          have hne1 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
          have hne2 : Real.sqrt (Real.sqrt x) ≠ 0 := (Real.sqrt_pos.mpr hsq).ne'
          field_simp [hne1, hne2]
          rw [Real.sq_sqrt Real.pi_pos.le]

/-- Real derivative `Ai'(x) = (AiC'(x)).re`. -/
noncomputable def Ai' (x : ℝ) : ℝ := (AiC' (x : ℂ)).re

lemma AiC'_ofReal_im (x : ℝ) : (AiC' (x : ℂ)).im = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => (Ai t : ℂ)) (AiC' (x : ℂ)) x := by
    have h := (hasDerivAt_AiC (x : ℂ)).comp_ofReal
    simpa [Function.comp_def, ofReal_Ai] using h
  have h2 : HasDerivAt Ai (AiC' (x : ℂ)).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h1
  have h3 : HasDerivAt (fun t : ℝ => (Ai t : ℂ)) ((AiC' (x : ℂ)).re : ℂ) x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x h2
  have heq := h1.unique h3
  have him := congrArg Complex.im heq
  simpa using him

lemma ofReal_Ai' (x : ℝ) : (Ai' x : ℂ) = AiC' (x : ℂ) := by
  apply Complex.ext
  · simp [Ai']
  · simp [AiC'_ofReal_im]

lemma hasDerivAt_Ai (x : ℝ) : HasDerivAt Ai (Ai' x) x := by
  have h1 : HasDerivAt (fun t : ℝ => (Ai t : ℂ)) (AiC' (x : ℂ)) x := by
    have h := (hasDerivAt_AiC (x : ℂ)).comp_ofReal
    simpa [Function.comp_def, ofReal_Ai] using h
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h1

/-- **Real Airy ODE:** `Ai''(x) = x * Ai(x)` for all `x ∈ ℝ`. -/
theorem hasDerivAt_Ai' (x : ℝ) : HasDerivAt Ai' (x * Ai x) x := by
  have h1 : HasDerivAt (fun t : ℝ => (Ai' t : ℂ)) (AiC'' (x : ℂ)) x := by
    have h := (hasDerivAt_AiC' (x : ℂ)).comp_ofReal
    simpa [Function.comp_def, ofReal_Ai'] using h
  rw [AiC_ode (x : ℂ), ← ofReal_Ai x] at h1
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h1
  simpa [Function.comp_def] using h2

/-- **Liouville–Green (WKB) energy bound on `(-∞, -1]`:**
`Ai(-r)^2 ≤ C * r^{-1/2}` and `Ai'(-r)^2 ≤ C * r^{1/2}` for all `r ≥ 1`. -/
theorem airy_wkb_bound :
    ∃ C > 0, ∀ r : ℝ, 1 ≤ r →
      Ai (-r) ^ 2 ≤ C * (Real.sqrt r)⁻¹ ∧ Ai' (-r) ^ 2 ≤ C * Real.sqrt r := by
  let E : ℝ → ℝ := fun r =>
    Real.sqrt r * Ai (-r) ^ 2 + (Real.sqrt r)⁻¹ * Ai' (-r) ^ 2 -
      (1 / 2 : ℝ) * (r * Real.sqrt r)⁻¹ * Ai (-r) * Ai' (-r)
  have hE_comp : ∀ r : ℝ, 1 ≤ r →
      (1 / 2 : ℝ) * (Real.sqrt r * Ai (-r) ^ 2 + (Real.sqrt r)⁻¹ * Ai' (-r) ^ 2) ≤ E r := by
    intro r hr
    have hr0 : 0 < r := by linarith
    have hsq : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
    have hamgm : |Ai (-r) * Ai' (-r)| ≤
        (1 / 2 : ℝ) * (Real.sqrt r * Ai (-r) ^ 2 + (Real.sqrt r)⁻¹ * Ai' (-r) ^ 2) := by
      have h1 : 0 ≤ (Real.sqrt (Real.sqrt r) * |Ai (-r)| - (Real.sqrt (Real.sqrt r))⁻¹ * |Ai' (-r)|) ^ 2 :=
        sq_nonneg _
      have hne : Real.sqrt (Real.sqrt r) ≠ 0 := (Real.sqrt_pos.mpr hsq).ne'
      have hsq2 : Real.sqrt (Real.sqrt r) ^ 2 = Real.sqrt r := Real.sq_sqrt hsq.le
      have hinv2 : ((Real.sqrt (Real.sqrt r))⁻¹) ^ 2 = (Real.sqrt r)⁻¹ := by rw [inv_pow, hsq2]
      have hprod : Real.sqrt (Real.sqrt r) * (Real.sqrt (Real.sqrt r))⁻¹ = 1 := mul_inv_cancel₀ hne
      have hexp : (Real.sqrt (Real.sqrt r) * |Ai (-r)| - (Real.sqrt (Real.sqrt r))⁻¹ * |Ai' (-r)|) ^ 2 =
          Real.sqrt r * Ai (-r) ^ 2 + (Real.sqrt r)⁻¹ * Ai' (-r) ^ 2 - 2 * |Ai (-r)| * |Ai' (-r)| := by
        calc
          (Real.sqrt (Real.sqrt r) * |Ai (-r)| - (Real.sqrt (Real.sqrt r))⁻¹ * |Ai' (-r)|) ^ 2
              = Real.sqrt (Real.sqrt r) ^ 2 * |Ai (-r)| ^ 2 +
                ((Real.sqrt (Real.sqrt r))⁻¹) ^ 2 * |Ai' (-r)| ^ 2 -
                2 * (Real.sqrt (Real.sqrt r) * (Real.sqrt (Real.sqrt r))⁻¹) * |Ai (-r)| * |Ai' (-r)| := by ring
          _ = Real.sqrt r * Ai (-r) ^ 2 + (Real.sqrt r)⁻¹ * Ai' (-r) ^ 2 - 2 * |Ai (-r)| * |Ai' (-r)| := by
              rw [hsq2, hinv2, hprod, sq_abs, sq_abs]; ring
      rw [abs_mul]
      linarith
    have hcoeff : (1 / 2 : ℝ) * (r * Real.sqrt r)⁻¹ ≤ 1 := by
      have hge1 : 1 ≤ r * Real.sqrt r := by
        have : 1 ≤ Real.sqrt r := by simpa using Real.sqrt_le_sqrt hr
        nlinarith
      have hinv : (r * Real.sqrt r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
      linarith
    have hterm : (1 / 2 : ℝ) * (r * Real.sqrt r)⁻¹ * (Ai (-r) * Ai' (-r)) ≤
        (1 / 2 : ℝ) * (Real.sqrt r * Ai (-r) ^ 2 + (Real.sqrt r)⁻¹ * Ai' (-r) ^ 2) := by
      calc
        (1 / 2 : ℝ) * (r * Real.sqrt r)⁻¹ * (Ai (-r) * Ai' (-r))
            ≤ (1 / 2 : ℝ) * (r * Real.sqrt r)⁻¹ * |Ai (-r) * Ai' (-r)| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
        _ ≤ 1 * ((1 / 2 : ℝ) * (Real.sqrt r * Ai (-r) ^ 2 + (Real.sqrt r)⁻¹ * Ai' (-r) ^ 2)) :=
              mul_le_mul hcoeff hamgm (abs_nonneg _) zero_le_one
        _ = (1 / 2 : ℝ) * (Real.sqrt r * Ai (-r) ^ 2 + (Real.sqrt r)⁻¹ * Ai' (-r) ^ 2) := one_mul _
    unfold E
    linarith
  have hE_nonneg : ∀ r : ℝ, 1 ≤ r → 0 ≤ E r := fun r hr => by
    have h := hE_comp r hr
    have hpos : 0 ≤ Real.sqrt r * Ai (-r) ^ 2 + (Real.sqrt r)⁻¹ * Ai' (-r) ^ 2 := by positivity
    linarith
  have hE_deriv : ∀ r : ℝ, 0 < r →
      HasDerivAt E ((3 / 4 : ℝ) * (r ^ 2 * Real.sqrt r)⁻¹ * Ai (-r) * Ai' (-r)) r := by
    intro r hr
    have hsq : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
    have hsq2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
    have hy : HasDerivAt (fun t : ℝ => Ai (-t)) (-Ai' (-r)) r := by
      have h := (hasDerivAt_Ai (-r)).comp r (hasDerivAt_neg r)
      simpa [Function.comp_def] using h
    have hy' : HasDerivAt (fun t : ℝ => Ai' (-t)) (r * Ai (-r)) r := by
      have h := (hasDerivAt_Ai' (-r)).comp r (hasDerivAt_neg r)
      simpa [Function.comp_def] using h
    have hsr : HasDerivAt Real.sqrt ((2 * Real.sqrt r)⁻¹) r := by
      simpa [one_div] using Real.hasDerivAt_sqrt hr.ne'
    have hsr_inv : HasDerivAt (fun t => (Real.sqrt t)⁻¹) (-(2 * r * Real.sqrt r)⁻¹) r := by
      have h := hsr.inv hsq.ne'
      convert h using 1
      field_simp [hr.ne', hsq.ne']
      rw [hsq2]
    have hrsr : HasDerivAt (fun t => t * Real.sqrt t) ((3 / 2 : ℝ) * Real.sqrt r) r := by
      have h : HasDerivAt (fun t => t * Real.sqrt t) (1 * Real.sqrt r + r * (2 * Real.sqrt r)⁻¹) r :=
        (hasDerivAt_id r).mul hsr
      convert h using 1
      field_simp [hsq.ne']
      rw [hsq2]; ring
    have hrsr_inv : HasDerivAt (fun t => (t * Real.sqrt t)⁻¹)
        (-(3 / 2 : ℝ) * (r ^ 2 * Real.sqrt r)⁻¹) r := by
      have h := hrsr.inv (mul_pos hr hsq).ne'
      convert h using 1
      field_simp [hr.ne', hsq.ne']
    have ht1 : HasDerivAt (fun t => Real.sqrt t * Ai (-t) ^ 2)
        ((2 * Real.sqrt r)⁻¹ * Ai (-r) ^ 2 + Real.sqrt r * (2 * Ai (-r) * (-Ai' (-r)))) r := by
      have hpow : HasDerivAt (fun t => Ai (-t) ^ 2) (2 * Ai (-r) * (-Ai' (-r))) r := by
        convert hy.pow 2 using 1; ring
      exact hsr.mul hpow
    have ht2 : HasDerivAt (fun t => (Real.sqrt t)⁻¹ * Ai' (-t) ^ 2)
        ((-(2 * r * Real.sqrt r)⁻¹) * Ai' (-r) ^ 2 + (Real.sqrt r)⁻¹ * (2 * Ai' (-r) * (r * Ai (-r)))) r := by
      have hpow : HasDerivAt (fun t => Ai' (-t) ^ 2) (2 * Ai' (-r) * (r * Ai (-r))) r := by
        convert hy'.pow 2 using 1; ring
      exact hsr_inv.mul hpow
    have ht3 : HasDerivAt (fun t => (1 / 2 : ℝ) * (t * Real.sqrt t)⁻¹ * Ai (-t) * Ai' (-t))
        (((1 / 2 : ℝ) * (-(3 / 2 : ℝ) * (r ^ 2 * Real.sqrt r)⁻¹) * Ai (-r) +
          (1 / 2 : ℝ) * (r * Real.sqrt r)⁻¹ * (-Ai' (-r))) * Ai' (-r) +
          ((1 / 2 : ℝ) * (r * Real.sqrt r)⁻¹ * Ai (-r)) * (r * Ai (-r))) r :=
      ((hrsr_inv.const_mul (1 / 2 : ℝ)).mul hy).mul hy'
    have htot := (ht1.add ht2).sub ht3
    convert htot using 1
    field_simp [hr.ne', hsq.ne']
    rw [hsq2]
    ring
  let G : ℝ → ℝ := fun r => E r * Real.exp ((2 / 3 : ℝ) * (r * Real.sqrt r)⁻¹)
  have hG_deriv : ∀ r : ℝ, 0 < r →
      HasDerivAt G
        ((3 / 4 : ℝ) * (r ^ 2 * Real.sqrt r)⁻¹ * Ai (-r) * Ai' (-r) *
          Real.exp ((2 / 3 : ℝ) * (r * Real.sqrt r)⁻¹) +
        E r * (-(r ^ 2 * Real.sqrt r)⁻¹ * Real.exp ((2 / 3 : ℝ) * (r * Real.sqrt r)⁻¹))) r := by
    intro r hr0
    have hsq : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
    have hsr : HasDerivAt Real.sqrt ((2 * Real.sqrt r)⁻¹) r := by
      simpa [one_div] using Real.hasDerivAt_sqrt hr0.ne'
    have hrsr : HasDerivAt (fun t => t * Real.sqrt t) ((3 / 2 : ℝ) * Real.sqrt r) r := by
      have h : HasDerivAt (fun t => t * Real.sqrt t) (1 * Real.sqrt r + r * (2 * Real.sqrt r)⁻¹) r :=
        (hasDerivAt_id r).mul hsr
      convert h using 1; field_simp [hsq.ne']; rw [Real.sq_sqrt hr0.le]; ring
    have hexp : HasDerivAt (fun t => Real.exp ((2 / 3 : ℝ) * (t * Real.sqrt t)⁻¹))
        (-(r ^ 2 * Real.sqrt r)⁻¹ * Real.exp ((2 / 3 : ℝ) * (r * Real.sqrt r)⁻¹)) r := by
      have h1 : HasDerivAt (fun t => (2 / 3 : ℝ) * (t * Real.sqrt t)⁻¹)
          ((2 / 3 : ℝ) * (-((3 / 2 : ℝ) * Real.sqrt r) / (r * Real.sqrt r) ^ 2)) r :=
        (hrsr.inv (mul_pos hr0 hsq).ne').const_mul (2 / 3 : ℝ)
      have h2 := h1.exp
      convert h2 using 1
      field_simp [hr0.ne', hsq.ne']
    exact (hE_deriv r hr0).mul hexp
  have hG_anti : AntitoneOn G (Set.Ici 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 1)
    · exact fun r hr => (hG_deriv r (lt_of_lt_of_le zero_lt_one hr)).continuousAt.continuousWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      exact (hG_deriv r (lt_trans zero_lt_one hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      have hr1 : 1 ≤ r := le_of_lt hr
      have hr0 : 0 < r := lt_trans zero_lt_one hr
      have hsq : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
      rw [(hG_deriv r hr0).deriv]
      have hfac : (3 / 4 : ℝ) * (r ^ 2 * Real.sqrt r)⁻¹ * Ai (-r) * Ai' (-r) *
            Real.exp ((2 / 3 : ℝ) * (r * Real.sqrt r)⁻¹) +
          E r * (-(r ^ 2 * Real.sqrt r)⁻¹ * Real.exp ((2 / 3 : ℝ) * (r * Real.sqrt r)⁻¹)) =
          ((3 / 4 : ℝ) * Ai (-r) * Ai' (-r) - E r) *
            ((r ^ 2 * Real.sqrt r)⁻¹ * Real.exp ((2 / 3 : ℝ) * (r * Real.sqrt r)⁻¹)) := by ring
      rw [hfac]
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
      have hamgm : Ai (-r) * Ai' (-r) ≤
          (1 / 2 : ℝ) * (Real.sqrt r * Ai (-r) ^ 2 + (Real.sqrt r)⁻¹ * Ai' (-r) ^ 2) := by
        have h1 : 0 ≤ (Real.sqrt (Real.sqrt r) * Ai (-r) - (Real.sqrt (Real.sqrt r))⁻¹ * Ai' (-r)) ^ 2 :=
          sq_nonneg _
        have hne : Real.sqrt (Real.sqrt r) ≠ 0 := (Real.sqrt_pos.mpr hsq).ne'
        have hsq2 : Real.sqrt (Real.sqrt r) ^ 2 = Real.sqrt r := Real.sq_sqrt hsq.le
        have hinv2 : ((Real.sqrt (Real.sqrt r))⁻¹) ^ 2 = (Real.sqrt r)⁻¹ := by rw [inv_pow, hsq2]
        have hprod : Real.sqrt (Real.sqrt r) * (Real.sqrt (Real.sqrt r))⁻¹ = 1 := mul_inv_cancel₀ hne
        have hexp : (Real.sqrt (Real.sqrt r) * Ai (-r) - (Real.sqrt (Real.sqrt r))⁻¹ * Ai' (-r)) ^ 2 =
            Real.sqrt r * Ai (-r) ^ 2 + (Real.sqrt r)⁻¹ * Ai' (-r) ^ 2 - 2 * Ai (-r) * Ai' (-r) := by
          calc
            (Real.sqrt (Real.sqrt r) * Ai (-r) - (Real.sqrt (Real.sqrt r))⁻¹ * Ai' (-r)) ^ 2
                = Real.sqrt (Real.sqrt r) ^ 2 * Ai (-r) ^ 2 +
                  ((Real.sqrt (Real.sqrt r))⁻¹) ^ 2 * Ai' (-r) ^ 2 -
                  2 * (Real.sqrt (Real.sqrt r) * (Real.sqrt (Real.sqrt r))⁻¹) * Ai (-r) * Ai' (-r) := by ring
            _ = Real.sqrt r * Ai (-r) ^ 2 + (Real.sqrt r)⁻¹ * Ai' (-r) ^ 2 - 2 * Ai (-r) * Ai' (-r) := by
                rw [hsq2, hinv2, hprod]; ring
        linarith
      have hElo := hE_comp r hr1
      have hpos : 0 ≤ Real.sqrt r * Ai (-r) ^ 2 + (Real.sqrt r)⁻¹ * Ai' (-r) ^ 2 := by positivity
      linarith
  refine ⟨2 * (G 1 + 1), by
    have : 0 ≤ G 1 := mul_nonneg (hE_nonneg 1 (le_refl 1)) (Real.exp_pos _).le
    linarith, fun r hr => ?_⟩
  have hGr : E r * Real.exp ((2 / 3 : ℝ) * (r * Real.sqrt r)⁻¹) ≤ G 1 :=
    hG_anti Set.self_mem_Ici hr hr
  have hexp_ge : 1 ≤ Real.exp ((2 / 3 : ℝ) * (r * Real.sqrt r)⁻¹) :=
    Real.one_le_exp (by positivity)
  have hEr : E r ≤ G 1 := by
    have hnn := hE_nonneg r hr
    nlinarith
  have hsum : Real.sqrt r * Ai (-r) ^ 2 + (Real.sqrt r)⁻¹ * Ai' (-r) ^ 2 ≤ 2 * G 1 := by
    linarith [hE_comp r hr]
  have hr0 : 0 < r := by linarith
  have hsq : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
  constructor
  · have h1 : Real.sqrt r * Ai (-r) ^ 2 ≤ 2 * (G 1 + 1) := by
      have : 0 ≤ (Real.sqrt r)⁻¹ * Ai' (-r) ^ 2 := by positivity
      linarith
    rw [← le_div_iff₀' hsq, div_eq_mul_inv] at h1
    exact h1
  · have h2 : (Real.sqrt r)⁻¹ * Ai' (-r) ^ 2 ≤ 2 * (G 1 + 1) := by
      have : 0 ≤ Real.sqrt r * Ai (-r) ^ 2 := by positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_right h2 hsq.le
    rw [mul_comm ((Real.sqrt r)⁻¹), mul_assoc, inv_mul_cancel₀ hsq.ne', mul_one] at hmul
    exact hmul

end InfoTheory.PaperProofs.DelsarteLpAirySecondOrder
