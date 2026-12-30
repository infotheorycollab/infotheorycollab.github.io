/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BinetDigamma
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lemma 3 (Binet Integral Representation and Global `w_y q(y) < c₀` Bound)

Completes the Binet integral representation and global digamma-weight inequality of
Lemma 3 (`lem:gram-unitary`) of `paper/poisson-channel-support-bounds/main.tex`:
1. Exact Laplace moments `∫_0^∞ v^k e^{-x v} dv = k! / x^{k+1}` and Frullani integral
   `∫_0^∞ (e^{-a v} - e^{-b v}) / v dv = log (b / a)`.
2. Binet's integral formula for the digamma function at positive integers `y ≥ 1`:
   `ψ(y) = log y - 1/(2y) - ∫_0^∞ h(v) e^{-yv} dv`.
3. Binet's integral formula for `log Γ(y + 1/2)` at integers `y ≥ 1`:
   `log Γ(y + 1/2) = y log(y + 1/2) - (y + 1/2) + (1/2) log(2π) + ∫_0^∞ (h(v)/v) e^{-(y+1/2)v} dv`.
4. Exact identity `w_y = √π y! / Γ(y + 1/2)` and exact Binet integral for `log(w_y q(y) / c₀)`.
5. Global strict inequality `w_y q(y) < c₀` for every `y : ℕ` and asymptotic bound
   `|w_y q(y) / c₀ - 1| ≤ C / (y + 1)`.
-/

open scoped BigOperators Topology
open Filter Real Set MeasureTheory

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-! ### Part 1: Exponential moments and Frullani integral on `(0, ∞)` -/

lemma integrableOn_exp_neg_mul_Ioi {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun v : ℝ => Real.exp (-x * v)) (Ioi 0) volume :=
  integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx) 0

lemma integral_exp_neg_mul_Ioi' {x : ℝ} (hx : 0 < x) :
    ∫ v in Ioi (0 : ℝ), Real.exp (-x * v) = 1 / x := by
  have h := integral_exp_mul_Ioi (neg_lt_zero.mpr hx) 0
  simp only [mul_zero, Real.exp_zero] at h
  rw [h]
  ring

lemma integrableOn_pow_mul_exp_neg_mul_Ioi {x : ℝ} (hx : 0 < x) (k : ℕ) :
    IntegrableOn (fun v : ℝ => v ^ k * Real.exp (-x * v)) (Ioi 0) volume := by
  -- Use `v^k ≤ (k! / (x/2)^k) * exp((x/2) * v)` for `v ≥ 0`
  have hx2 : 0 < x / 2 := half_pos hx
  have hdom : IntegrableOn (fun v : ℝ => ((k.factorial : ℝ) / (x / 2) ^ k) * Real.exp (-(x / 2) * v))
      (Ioi 0) volume :=
    (integrableOn_exp_neg_mul_Ioi hx2).const_mul _
  refine hdom.mono' (by fun_prop : Continuous (fun v : ℝ => v ^ k * Real.exp (-x * v))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv0 : 0 ≤ v := le_of_lt hv
  rw [Real.norm_of_nonneg (by positivity)]
  have hexp := Real.pow_div_factorial_le_exp ((x / 2) * v) (by positivity) k
  rw [mul_pow] at hexp
  have hvk : v ^ k ≤ ((k.factorial : ℝ) / (x / 2) ^ k) * Real.exp ((x / 2) * v) := by
    have hfac : 0 < (k.factorial : ℝ) := by positivity
    have hpow : 0 < (x / 2) ^ k := pow_pos hx2 k
    rw [div_le_iff₀ hfac] at hexp
    rw [div_mul_eq_mul_div, le_div_iff₀ hpow]
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right hvk (Real.exp_pos (-x * v)).le
  calc v ^ k * Real.exp (-x * v)
      ≤ ((k.factorial : ℝ) / (x / 2) ^ k) * Real.exp ((x / 2) * v) * Real.exp (-x * v) := hmul
    _ = ((k.factorial : ℝ) / (x / 2) ^ k) * Real.exp (-(x / 2) * v) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

lemma tendsto_pow_mul_exp_neg_mul_atTop {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Tendsto (fun v : ℝ => v ^ k * Real.exp (-x * v)) atTop (nhds 0) := by
  have h1 : Tendsto (fun t : ℝ => t ^ k * Real.exp (-t)) atTop (nhds 0) := by
    simpa [Real.exp_neg, div_eq_mul_inv] using
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  have h2 : Tendsto (fun v : ℝ => x * v) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hx tendsto_id
  have h3 := (h1.comp h2).const_mul (x ^ k)⁻¹
  simp only [mul_zero] at h3
  refine h3.congr' (Eventually.of_forall fun v => ?_)
  simp only [Function.comp_apply, mul_pow]
  have hxpow : x ^ k ≠ 0 := (pow_pos hx k).ne'
  rw [show -(x * v) = -x * v by ring]
  field_simp

theorem integral_pow_mul_exp_neg_mul_Ioi {x : ℝ} (hx : 0 < x) (k : ℕ) :
    ∫ v in Ioi (0 : ℝ), v ^ k * Real.exp (-x * v) = (k.factorial : ℝ) / x ^ (k + 1) := by
  induction k with
  | zero =>
    simpa [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, pow_one] using
      integral_exp_neg_mul_Ioi' hx
  | succ k ih =>
    -- Use FTC on `F(v) = - (v^{k+1} / x) * exp(-x * v)`
    -- `F'(v) = v^{k+1} exp(-x v) - ((k+1)/x) v^k exp(-x v)`
    let F : ℝ → ℝ := fun v => -(v ^ (k + 1) / x) * Real.exp (-x * v)
    let f : ℝ → ℝ := fun v => v ^ (k + 1) * Real.exp (-x * v) -
      (((k + 1 : ℕ) : ℝ) / x) * (v ^ k * Real.exp (-x * v))
    have hderiv : ∀ v ∈ Ici (0 : ℝ), HasDerivAt F (f v) v := by
      intro v _
      have h1 : HasDerivAt (fun t => -(t ^ (k + 1) / x))
          (-(((k + 1 : ℕ) : ℝ) * v ^ k / x)) v := by
        have := ((hasDerivAt_pow (k + 1) v).div_const x).neg
        convert this using 1
        push_cast; ring
      have h2 : HasDerivAt (fun t => Real.exp (-x * t)) (-x * Real.exp (-x * v)) v := by
        have := ((hasDerivAt_id' v).const_mul (-x)).exp
        convert this using 1; ring
      have h3 := h1.mul h2
      convert h3 using 1
      dsimp [f]
      have hxne : x ≠ 0 := hx.ne'
      field_simp
      ring
    have hf_int : IntegrableOn f (Ioi 0) volume :=
      (integrableOn_pow_mul_exp_neg_mul_Ioi hx (k + 1)).sub
        ((integrableOn_pow_mul_exp_neg_mul_Ioi hx k).const_mul _)
    have hF_top : Tendsto F atTop (nhds 0) := by
      have h := (tendsto_pow_mul_exp_neg_mul_atTop hx (k + 1)).const_mul (-(1 / x))
      simp only [mul_zero] at h
      refine h.congr fun v => ?_
      dsimp [F]; ring
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hf_int hF_top
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, sub_zero] at hftc
    have hsplit : ∫ v in Ioi (0 : ℝ), f v =
        (∫ v in Ioi (0 : ℝ), v ^ (k + 1) * Real.exp (-x * v)) -
        (((k + 1 : ℕ) : ℝ) / x) * (∫ v in Ioi (0 : ℝ), v ^ k * Real.exp (-x * v)) := by
      rw [integral_sub (integrableOn_pow_mul_exp_neg_mul_Ioi hx (k + 1))
        ((integrableOn_pow_mul_exp_neg_mul_Ioi hx k).const_mul _), integral_const_mul]
    rw [hsplit, ih] at hftc
    have heq : ∫ v in Ioi (0 : ℝ), v ^ (k + 1) * Real.exp (-x * v) =
        (((k + 1 : ℕ) : ℝ) / x) * ((k.factorial : ℝ) / x ^ (k + 1)) := by linarith
    rw [heq, Nat.factorial_succ, Nat.cast_mul, pow_succ, pow_succ]
    have hxne : x ≠ 0 := hx.ne'
    field_simp
    ring

/-- Frullani integral: for `0 < a ≤ b`, `∫_0^∞ (e^{-a v} - e^{-b v}) / v dv = log (b / a)`. -/
theorem integral_frullani_exp_Ioi_of_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ v in Ioi (0 : ℝ), (Real.exp (-a * v) - Real.exp (-b * v)) / v = Real.log (b / a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  -- Write `(exp(-a*v) - exp(-b*v)) / v = ∫ t in Ioc a b, exp(-t * v)` and apply Fubini on `Ioc a b × Ioi 0`.
  have hinner : ∀ v ∈ Ioi (0 : ℝ),
      ∫ t in Ioc a b, Real.exp (-t * v) = (Real.exp (-a * v) - Real.exp (-b * v)) / v := by
    intro v hv
    have hv_pos : 0 < v := hv
    rw [← intervalIntegral.integral_of_le hab]
    have hderiv : ∀ t ∈ uIcc a b, HasDerivAt (fun s => -Real.exp (-s * v) / v) (Real.exp (-t * v)) t := by
      intro t _
      have h1 : HasDerivAt (fun s => -s * v) (-v) t := by
        simpa using ((hasDerivAt_id' t).neg).mul_const v
      have h2 := (h1.exp.neg).div_const v
      convert h2 using 1
      have hvne : v ≠ 0 := hv_pos.ne'
      field_simp
    have hcont : ContinuousOn (fun t : ℝ => Real.exp (-t * v)) (uIcc a b) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
    ring
  have hprod_int : Integrable (fun p : ℝ × ℝ => Real.exp (-p.1 * p.2))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioi 0))) := by
    refine integrable_prod_iff (by fun_prop : Continuous (fun p : ℝ × ℝ => Real.exp (-p.1 * p.2))).aestronglyMeasurable |>.mpr ?_
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact integrableOn_exp_neg_mul_Ioi (lt_of_lt_of_le ha (le_of_lt ht.1))
    · have hnorm : ∀ t ∈ Ioc a b,
          ∫ v in Ioi (0 : ℝ), ‖Real.exp (-t * v)‖ = 1 / t := by
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le ha (le_of_lt ht.1)
        simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact integral_exp_neg_mul_Ioi' ht_pos
      have hint_inv : IntegrableOn (fun t : ℝ => 1 / t) (Ioc a b) volume := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
        exact ContinuousOn.intervalIntegrable (by
          intro t ht
          have ht_pos : 0 < t := lt_of_lt_of_le ha (by rw [uIcc_of_le hab] at ht; exact ht.1)
          exact (continuousAt_const.div continuousAt_id ht_pos.ne').continuousWithinAt)
      refine hint_inv.congr_fun (fun t ht => (hnorm t ht).symm) measurableSet_Ioc
  have hswap := integral_integral_swap (f := fun t v : ℝ => Real.exp (-t * v)) hprod_int
  have hLHS : ∫ v in Ioi (0 : ℝ), (Real.exp (-a * v) - Real.exp (-b * v)) / v =
      ∫ v in Ioi (0 : ℝ), ∫ t in Ioc a b, Real.exp (-t * v) :=
    setIntegral_congr_fun measurableSet_Ioi (fun v hv => (hinner v hv).symm)
  rw [hLHS, ← hswap]
  have hRHS : ∫ t in Ioc a b, ∫ v in Ioi (0 : ℝ), Real.exp (-t * v) = ∫ t in Ioc a b, (1 / t) :=
    setIntegral_congr_fun measurableSet_Ioc (fun t ht =>
      integral_exp_neg_mul_Ioi' (lt_of_lt_of_le ha (le_of_lt ht.1)))
  rw [hRHS, ← intervalIntegral.integral_of_le hab]
  simp_rw [one_div]
  exact integral_inv_of_pos ha hb

/-- Second Tonelli integral for Binet's `log Γ` recurrence:
    for `x > 0`, `∫_0^∞ (1 / v - (1 - e^{-v}) / v^2) e^{-x v} dv = (x + 1) log((x + 1) / x) - 1`. -/
theorem integral_binet_log_diff_Ioi {x : ℝ} (hx : 0 < x) :
    ∫ v in Ioi (0 : ℝ), (1 / v - (1 - Real.exp (-v)) / v ^ 2) * Real.exp (-x * v) =
      (x + 1) * Real.log ((x + 1) / x) - 1 := by
  have hx1 : 0 < x + 1 := by linarith
  -- Write `(1 / v - (1 - e^{-v}) / v^2) e^{-x v} = ∫ t in Ioc x (x + 1), (e^{-x v} - e^{-t v}) / v`.
  have hinner : ∀ v ∈ Ioi (0 : ℝ),
      ∫ t in Ioc x (x + 1), (Real.exp (-x * v) - Real.exp (-t * v)) / v =
        (1 / v - (1 - Real.exp (-v)) / v ^ 2) * Real.exp (-x * v) := by
    intro v hv
    have hv_pos : 0 < v := hv
    rw [← intervalIntegral.integral_of_le (by linarith : x ≤ x + 1)]
    have hderiv : ∀ t ∈ uIcc x (x + 1),
        HasDerivAt (fun s => (s * Real.exp (-x * v) + Real.exp (-s * v) / v) / v)
          ((Real.exp (-x * v) - Real.exp (-t * v)) / v) t := by
      intro t _
      have h1 : HasDerivAt (fun s => s * Real.exp (-x * v)) (Real.exp (-x * v)) t := by
        simpa using (hasDerivAt_id' t).mul_const (Real.exp (-x * v))
      have h2 : HasDerivAt (fun s => Real.exp (-s * v) / v) (-Real.exp (-t * v)) t := by
        have ha : HasDerivAt (fun s => -s * v) (-v) t := by
          simpa using ((hasDerivAt_id' t).neg).mul_const v
        have hb := ha.exp.div_const v
        convert hb using 1
        have hvne : v ≠ 0 := hv_pos.ne'
        field_simp
      have h3 := (h1.add h2).div_const v
      convert h3 using 1
    have hcont : ContinuousOn (fun t : ℝ => (Real.exp (-x * v) - Real.exp (-t * v)) / v) (uIcc x (x + 1)) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
    have hexp_split : Real.exp (-(x + 1) * v) = Real.exp (-x * v) * Real.exp (-v) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split]
    have hvne : v ≠ 0 := hv_pos.ne'
    field_simp
    ring
  -- Check integrability on `Ioc x (x + 1) × Ioi 0`
  have hprod_int : Integrable (fun p : ℝ × ℝ => (Real.exp (-x * p.2) - Real.exp (-p.1 * p.2)) / p.2)
      ((volume.restrict (Ioc x (x + 1))).prod (volume.restrict (Ioi 0))) := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => (Real.exp (-x * p.2) - Real.exp (-p.1 * p.2)) / p.2)
        ((volume.restrict (Ioc x (x + 1))).prod (volume.restrict (Ioi 0))) := by
      refine Measurable.aestronglyMeasurable ?_
      fun_prop
    refine (integrable_prod_iff hmeas).mpr ?_
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      -- On `v > 0`, `0 ≤ (e^{-x v} - e^{-t v}) / v ≤ (t - x) e^{-x v}`
      have hxt : x ≤ t := le_of_lt ht.1
      have hdom := (integrableOn_exp_neg_mul_Ioi hx).const_mul (t - x)
      refine hdom.mono' (by fun_prop : Measurable (fun v : ℝ => (Real.exp (-x * v) - Real.exp (-t * v)) / v)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv_pos : 0 < v := hv
      have hnn : 0 ≤ (Real.exp (-x * v) - Real.exp (-t * v)) / v := by
        apply div_nonneg _ hv_pos.le
        have : -t * v ≤ -x * v := by nlinarith
        linarith [Real.exp_le_exp.mpr this]
      rw [Real.norm_of_nonneg hnn]
      have hsub : Real.exp (-x * v) - Real.exp (-t * v) =
          Real.exp (-x * v) * (1 - Real.exp (-(t - x) * v)) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
      rw [hsub, div_le_iff₀ hv_pos]
      have hle : 1 - Real.exp (-(t - x) * v) ≤ (t - x) * v := by
        have := Real.add_one_le_exp (-(t - x) * v)
        linarith
      nlinarith [Real.exp_pos (-x * v)]
    · have hnorm : ∀ t ∈ Ioc x (x + 1),
          ∫ v in Ioi (0 : ℝ), ‖(Real.exp (-x * v) - Real.exp (-t * v)) / v‖ = Real.log (t / x) := by
        intro t ht
        have hxt : x ≤ t := le_of_lt ht.1
        have hcongr : ∫ v in Ioi (0 : ℝ), ‖(Real.exp (-x * v) - Real.exp (-t * v)) / v‖ =
            ∫ v in Ioi (0 : ℝ), (Real.exp (-x * v) - Real.exp (-t * v)) / v := by
          refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
          apply Real.norm_of_nonneg
          apply div_nonneg _ (le_of_lt hv)
          have : -t * v ≤ -x * v := by nlinarith [show (0 : ℝ) < v from hv]
          linarith [Real.exp_le_exp.mpr this]
        rw [hcongr]
        exact integral_frullani_exp_Ioi_of_le hx hxt
      have hint_log : IntegrableOn (fun t : ℝ => Real.log (t / x)) (Ioc x (x + 1)) volume := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : x ≤ x + 1)]
        refine ContinuousOn.intervalIntegrable ?_
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le hx (by rw [uIcc_of_le (by linarith)] at ht; exact ht.1)
        have hdiv : ContinuousAt (fun s => s / x) t := continuousAt_id.div_const x
        exact (ContinuousAt.comp (g := Real.log) (f := fun s => s / x)
          (Real.continuousAt_log (div_pos ht_pos hx).ne') hdiv).continuousWithinAt
      exact hint_log.congr_fun (fun t ht => (hnorm t ht).symm) measurableSet_Ioc
  have hswap := integral_integral_swap (f := fun t v : ℝ => (Real.exp (-x * v) - Real.exp (-t * v)) / v) hprod_int
  have hLHS : ∫ v in Ioi (0 : ℝ), (1 / v - (1 - Real.exp (-v)) / v ^ 2) * Real.exp (-x * v) =
      ∫ v in Ioi (0 : ℝ), ∫ t in Ioc x (x + 1), (Real.exp (-x * v) - Real.exp (-t * v)) / v :=
    setIntegral_congr_fun measurableSet_Ioi (fun v hv => (hinner v hv).symm)
  rw [hLHS, ← hswap]
  have hRHS : ∫ t in Ioc x (x + 1), ∫ v in Ioi (0 : ℝ), (Real.exp (-x * v) - Real.exp (-t * v)) / v =
      ∫ t in Ioc x (x + 1), Real.log (t / x) :=
    setIntegral_congr_fun measurableSet_Ioc (fun t ht =>
      integral_frullani_exp_Ioi_of_le hx (le_of_lt ht.1))
  rw [hRHS, ← intervalIntegral.integral_of_le (by linarith : x ≤ x + 1)]
  -- Integrate `log (t / x)` on `[x, x + 1]` by FTC with `F(t) = t * log (t / x) - t`
  have hderiv : ∀ t ∈ uIcc x (x + 1),
      HasDerivAt (fun s => s * Real.log (s / x) - s) (Real.log (t / x)) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hx (by rw [uIcc_of_le (by linarith)] at ht; exact ht.1)
    have hlog : HasDerivAt (fun s => Real.log (s / x)) (1 / t) t := by
      have h1 : HasDerivAt (fun s => s / x) (1 / x) t := by
        simpa using (hasDerivAt_id' t).div_const x
      have h2 := h1.log (div_pos ht_pos hx).ne'
      convert h2 using 1
      have hxne : x ≠ 0 := hx.ne'
      have htne : t ≠ 0 := ht_pos.ne'
      field_simp
    have hmul := ((hasDerivAt_id' t).mul hlog).sub (hasDerivAt_id' t)
    convert hmul using 1
    have htne : t ≠ 0 := ht_pos.ne'
    field_simp
    ring
  have hcont : ContinuousOn (fun t : ℝ => Real.log (t / x)) (uIcc x (x + 1)) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hx (by rw [uIcc_of_le (by linarith)] at ht; exact ht.1)
    exact (ContinuousAt.comp (g := Real.log) (f := fun s => s / x)
      (Real.continuousAt_log (div_pos ht_pos hx).ne') (continuousAt_id.div_const x)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  simp only [div_self hx.ne', Real.log_one, mul_zero, zero_sub]
  ring

/-! ### Part 2: Integrability of Binet kernels -/

lemma integrableOn_binetH_mul_exp {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun v : ℝ => binetH v * Real.exp (-x * v)) (Ioi 0) volume := by
  have hdom : IntegrableOn (fun v : ℝ => (1 / 12 : ℝ) * (v ^ 1 * Real.exp (-x * v))) (Ioi 0) volume :=
    (integrableOn_pow_mul_exp_neg_mul_Ioi hx 1).const_mul _
  have hmeas : AEStronglyMeasurable (fun v : ℝ => binetH v * Real.exp (-x * v))
      (volume.restrict (Ioi 0)) := by
    refine Measurable.aestronglyMeasurable ?_
    unfold binetH
    fun_prop
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv_pos : 0 < v := hv
  rw [Real.norm_of_nonneg (mul_nonneg (binetH_nonneg hv_pos) (Real.exp_pos _).le), pow_one]
  have hle := binetH_le hv_pos
  nlinarith [Real.exp_pos (-x * v)]

lemma integrableOn_binetH_div_mul_exp {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun v : ℝ => (binetH v / v) * Real.exp (-x * v)) (Ioi 0) volume := by
  have hdom : IntegrableOn (fun v : ℝ => (1 / 12 : ℝ) * Real.exp (-x * v)) (Ioi 0) volume :=
    (integrableOn_exp_neg_mul_Ioi hx).const_mul _
  have hmeas : AEStronglyMeasurable (fun v : ℝ => (binetH v / v) * Real.exp (-x * v))
      (volume.restrict (Ioi 0)) := by
    refine Measurable.aestronglyMeasurable ?_
    unfold binetH
    fun_prop
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv_pos : 0 < v := hv
  rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (binetH_nonneg hv_pos) hv_pos.le) (Real.exp_pos _).le)]
  have hle : binetH v / v ≤ 1 / 12 := by
    rw [div_le_iff₀ hv_pos]; linarith [binetH_le hv_pos]
  nlinarith [Real.exp_pos (-x * v)]

/-! ### Part 3: Binet's integral formula for `realDigamma y` (`y ≥ 1`) -/

/-- Exact recurrence for the Binet digamma integral: for `x > 0`,
    `(∫_0^∞ h(v) e^{-x v} dv) - (∫_0^∞ h(v) e^{-(x+1) v} dv) =
      1/x - log((x + 1)/x) - (1/(2x) - 1/(2(x+1)))`. -/
lemma binet_digamma_integral_step {x : ℝ} (hx : 0 < x) :
    (∫ v in Ioi (0 : ℝ), binetH v * Real.exp (-x * v)) -
      (∫ v in Ioi (0 : ℝ), binetH v * Real.exp (-(x + 1) * v)) =
      1 / x - Real.log ((x + 1) / x) - (1 / (2 * x) - 1 / (2 * (x + 1))) := by
  have hx1 : 0 < x + 1 := by linarith
  -- Pointwise identity on `v > 0`:
  -- `(1 - e^{-v}) h(v) e^{-x v} = e^{-x v} - (e^{-x v} - e^{-(x+1)v}) / v - (1/2) (e^{-x v} - e^{-(x+1)v})`
  have hpt : ∀ v ∈ Ioi (0 : ℝ),
      binetH v * Real.exp (-x * v) - binetH v * Real.exp (-(x + 1) * v) =
        Real.exp (-x * v) - (Real.exp (-x * v) - Real.exp (-(x + 1) * v)) / v -
          (1 / 2 : ℝ) * (Real.exp (-x * v) - Real.exp (-(x + 1) * v)) := by
    intro v hv
    have hv_pos : 0 < v := hv
    have hexp_pos : Real.exp v - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hv_pos)).ne'
    have hsplit : Real.exp (-(x + 1) * v) = Real.exp (-x * v) * Real.exp (-v) := by
      rw [← Real.exp_add]; congr 1; ring
    have hcancel : (1 - Real.exp (-v)) * (1 / (Real.exp v - 1)) = Real.exp (-v) := by
      have h1 : 1 - Real.exp (-v) = (Real.exp v - 1) * Real.exp (-v) := by
        rw [sub_mul, one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [h1, mul_one_div, mul_comm, mul_div_assoc, div_self hexp_pos, mul_one]
    unfold binetH
    rw [hsplit]
    have hvne : v ≠ 0 := hv_pos.ne'
    calc (1 / 2 - 1 / v + 1 / (Real.exp v - 1)) * Real.exp (-x * v) -
          (1 / 2 - 1 / v + 1 / (Real.exp v - 1)) * (Real.exp (-x * v) * Real.exp (-v))
        = Real.exp (-x * v) * ((1 - Real.exp (-v)) * (1 / 2 - 1 / v) +
            (1 - Real.exp (-v)) * (1 / (Real.exp v - 1))) := by ring
      _ = Real.exp (-x * v) * ((1 - Real.exp (-v)) * (1 / 2 - 1 / v) + Real.exp (-v)) := by
            rw [hcancel]
      _ = Real.exp (-x * v) - (Real.exp (-x * v) - Real.exp (-x * v) * Real.exp (-v)) / v -
            1 / 2 * (Real.exp (-x * v) - Real.exp (-x * v) * Real.exp (-v)) := by
            field_simp; ring
  have hint_frul : IntegrableOn (fun v : ℝ => (Real.exp (-x * v) - Real.exp (-(x + 1) * v)) / v)
      (Ioi 0) volume := by
    have hdom := integrableOn_exp_neg_mul_Ioi hx
    refine hdom.mono' (by fun_prop : Measurable (fun v : ℝ => (Real.exp (-x * v) - Real.exp (-(x + 1) * v)) / v)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv_pos : 0 < v := hv
    have hnn : 0 ≤ (Real.exp (-x * v) - Real.exp (-(x + 1) * v)) / v := by
      apply div_nonneg _ hv_pos.le
      have : -(x + 1) * v ≤ -x * v := by nlinarith
      linarith [Real.exp_le_exp.mpr this]
    rw [Real.norm_of_nonneg hnn]
    have hsub : Real.exp (-x * v) - Real.exp (-(x + 1) * v) =
        Real.exp (-x * v) * (1 - Real.exp (-v)) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    rw [hsub, div_le_iff₀ hv_pos]
    have hle : 1 - Real.exp (-v) ≤ v := by linarith [Real.add_one_le_exp (-v)]
    nlinarith [Real.exp_pos (-x * v)]
  have hint_half : IntegrableOn (fun v : ℝ => (1 / 2 : ℝ) * (Real.exp (-x * v) - Real.exp (-(x + 1) * v)))
      (Ioi 0) volume :=
    ((integrableOn_exp_neg_mul_Ioi hx).sub (integrableOn_exp_neg_mul_Ioi hx1)).const_mul _
  have hsplit1 : ∫ v in Ioi (0 : ℝ),
      (Real.exp (-x * v) - (Real.exp (-x * v) - Real.exp (-(x + 1) * v)) / v -
        (1 / 2 : ℝ) * (Real.exp (-x * v) - Real.exp (-(x + 1) * v))) =
      (∫ v in Ioi (0 : ℝ), (Real.exp (-x * v) - (Real.exp (-x * v) - Real.exp (-(x + 1) * v)) / v)) -
      (∫ v in Ioi (0 : ℝ), (1 / 2 : ℝ) * (Real.exp (-x * v) - Real.exp (-(x + 1) * v))) :=
    integral_sub ((integrableOn_exp_neg_mul_Ioi hx).sub hint_frul) hint_half
  have hsplit2 : ∫ v in Ioi (0 : ℝ),
      (Real.exp (-x * v) - (Real.exp (-x * v) - Real.exp (-(x + 1) * v)) / v) =
      (∫ v in Ioi (0 : ℝ), Real.exp (-x * v)) -
      (∫ v in Ioi (0 : ℝ), (Real.exp (-x * v) - Real.exp (-(x + 1) * v)) / v) :=
    integral_sub (integrableOn_exp_neg_mul_Ioi hx) hint_frul
  rw [← integral_sub (integrableOn_binetH_mul_exp hx) (integrableOn_binetH_mul_exp hx1),
    setIntegral_congr_fun measurableSet_Ioi hpt,
    hsplit1, hsplit2,
    integral_const_mul,
    integral_sub (integrableOn_exp_neg_mul_Ioi hx) (integrableOn_exp_neg_mul_Ioi hx1),
    integral_exp_neg_mul_Ioi' hx, integral_exp_neg_mul_Ioi' hx1,
    integral_frullani_exp_Ioi_of_le hx (by linarith)]
  have hxne : x ≠ 0 := hx.ne'
  have hx1ne : x + 1 ≠ 0 := hx1.ne'
  field_simp

/-- Real digamma recurrence: `realDigamma (x + 1) = realDigamma x + 1 / x` for `x > 0`. -/
lemma realDigamma_add_one {x : ℝ} (hx : 0 < x) :
    realDigamma (x + 1) = realDigamma x + 1 / x := by
  unfold realDigamma
  have hne : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := by
    intro m hm
    have hre := congr_arg Complex.re hm
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have h := Complex.digamma_apply_add_one (x : ℂ) hne
  rw [show ((x + 1 : ℝ) : ℂ) = (x : ℂ) + 1 by push_cast; ring, h]
  simp [one_div]

/-- **Binet's integral formula for the digamma function at positive integers `y ≥ 1`:**
    `realDigamma y = log y - 1 / (2 y) - ∫_0^∞ h(v) e^{-y v} dv`. -/
theorem binet_digamma_nat {y : ℕ} (hy : 1 ≤ y) :
    realDigamma (y : ℝ) =
      Real.log (y : ℝ) - 1 / (2 * (y : ℝ)) -
        ∫ v in Ioi (0 : ℝ), binetH v * Real.exp (-(y : ℝ) * v) := by
  let f : ℕ → ℝ := fun n =>
    realDigamma ((n + 1 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) +
      1 / (2 * ((n + 1 : ℕ) : ℝ)) +
      ∫ v in Ioi (0 : ℝ), binetH v * Real.exp (-((n + 1 : ℕ) : ℝ) * v)
  have hf_const : ∀ n : ℕ, f (n + 1) = f n := by
    intro n
    dsimp [f]
    have hx : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h1 : ((n + 1 + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [h1, realDigamma_add_one hx]
    have hstep := binet_digamma_integral_step hx
    have hlog : Real.log ((((n + 1 : ℕ) : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)) =
        Real.log (((n + 1 : ℕ) : ℝ) + 1) - Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_div (by positivity) hx.ne'
    rw [hlog] at hstep
    linarith
  have hf_eq_zero : ∀ n : ℕ, f n = 0 := by
    -- Every `f n = f 0`, and `f k → 0` as `k → ∞`
    have hf_all : ∀ k : ℕ, f k = f 0 := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [hf_const k, ih]
    -- Show `Tendsto f atTop (nhds 0)`
    have h1 : Tendsto (fun k : ℕ => realDigamma ((k + 1 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ))
        atTop (nhds 0) := by
      have hharm : ∀ k : ℕ, realDigamma ((k + 1 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) =
          ((harmonic k : ℝ) - Real.log ((k : ℝ) + 1)) - Real.eulerMascheroniConstant := by
        intro k
        unfold realDigamma
        have hd := Complex.digamma_nat_add_one k
        have hcast : (((k + 1 : ℕ) : ℝ) : ℂ) = (k : ℂ) + 1 := by push_cast; ring
        rw [hcast, hd]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.ratCast_re]
        push_cast
        ring
      simp_rw [hharm]
      have ht := Real.tendsto_harmonic_sub_log_add_one
      simpa using ht.sub_const Real.eulerMascheroniConstant
    have h2 : Tendsto (fun k : ℕ => 1 / (2 * ((k + 1 : ℕ) : ℝ))) atTop (nhds 0) := by
      have ht : Tendsto (fun k : ℕ => 2 * ((k + 1 : ℕ) : ℝ)) atTop atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num)
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      exact (tendsto_inv_atTop_zero.comp ht).congr fun k => by simp [one_div]
    have h3 : Tendsto (fun k : ℕ => ∫ v in Ioi (0 : ℝ), binetH v * Real.exp (-((k + 1 : ℕ) : ℝ) * v))
        atTop (nhds 0) := by
      refine squeeze_zero (fun k => ?_) (fun k => ?_) (show Tendsto (fun k : ℕ => 1 / (12 * ((k + 1 : ℕ) : ℝ) ^ 2)) atTop (nhds 0) by
        have ht : Tendsto (fun k : ℕ => 12 * ((k + 1 : ℕ) : ℝ) ^ 2) atTop atTop := by
          refine Filter.Tendsto.const_mul_atTop (by norm_num) ?_
          have hbase : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) atTop atTop :=
            tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
          simpa [sq] using hbase.atTop_mul_atTop₀ hbase
        exact (tendsto_inv_atTop_zero.comp ht).congr fun k => by simp [one_div])
      · exact setIntegral_nonneg measurableSet_Ioi fun v hv =>
          mul_nonneg (binetH_nonneg hv) (Real.exp_pos _).le
      · have hx : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hle := setIntegral_mono_on (integrableOn_binetH_mul_exp hx)
          ((integrableOn_pow_mul_exp_neg_mul_Ioi hx 1).const_mul (1 / 12 : ℝ))
          measurableSet_Ioi fun v hv => by
            rw [pow_one]
            nlinarith [binetH_le hv, Real.exp_pos (-((k + 1 : ℕ) : ℝ) * v)]
        rw [integral_const_mul, integral_pow_mul_exp_neg_mul_Ioi hx 1] at hle
        simp only [Nat.factorial_one, Nat.cast_one] at hle
        linarith [show (1 / 12 : ℝ) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) =
          1 / (12 * ((k + 1 : ℕ) : ℝ) ^ 2) by ring]
    have hft : Tendsto f atTop (nhds 0) := by
      have := (h1.add h2).add h3
      simpa [f] using this
    have hf0 : f 0 = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr (fun k => (hf_all k).symm)) hft
    intro n
    rw [hf_all n, hf0]
  have h := hf_eq_zero (y - 1)
  have hy_eq : y - 1 + 1 = y := by omega
  dsimp [f] at h
  rw [hy_eq] at h
  linarith

/-! ### Part 4: Binet's integral formula for `log Γ(y + 1/2)` and `w_y = √π y! / Γ(y + 1/2)` -/

/-- Exact identity `w_y = √π * y! / Γ(y + 1/2)` for all `y : ℕ`. -/
theorem centralBinomWeight_eq_gamma (y : ℕ) :
    centralBinomWeight y = Real.sqrt Real.pi * (y.factorial : ℝ) / Real.Gamma ((y : ℝ) + 1 / 2) := by
  induction y with
  | zero =>
    rw [centralBinomWeight_zero]
    simp only [Nat.factorial_zero, Nat.cast_zero, Nat.cast_one, mul_one, zero_add,
      Real.Gamma_one_half_eq]
    exact (div_self (Real.sqrt_pos.mpr Real.pi_pos).ne').symm
  | succ y ih =>
    rw [centralBinomWeight_succ, ih]
    have hgamma : Real.Gamma (((y + 1 : ℕ) : ℝ) + 1 / 2) =
        ((y : ℝ) + 1 / 2) * Real.Gamma ((y : ℝ) + 1 / 2) := by
      rw [show (((y + 1 : ℕ) : ℝ) + 1 / 2) = ((y : ℝ) + 1 / 2) + 1 by push_cast; ring]
      exact Real.Gamma_add_one (by positivity)
    rw [hgamma, Nat.factorial_succ, Nat.cast_mul]
    have hgp : Real.Gamma ((y : ℝ) + 1 / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have h2y1 : (2 * (y : ℝ) + 1) ≠ 0 := by positivity
    have hy12 : (y : ℝ) + 1 / 2 ≠ 0 := by positivity
    push_cast
    field_simp

/-- Recurrence for Binet's `log Γ` integral: for `x > 0`,
    `(∫_0^∞ (h(v)/v) e^{-x v} dv) - (∫_0^∞ (h(v)/v) e^{-(x+1) v} dv) = (x + 1/2) log((x+1)/x) - 1`. -/
lemma binet_gamma_integral_step {x : ℝ} (hx : 0 < x) :
    (∫ v in Ioi (0 : ℝ), (binetH v / v) * Real.exp (-x * v)) -
      (∫ v in Ioi (0 : ℝ), (binetH v / v) * Real.exp (-(x + 1) * v)) =
      (x + 1 / 2) * Real.log ((x + 1) / x) - 1 := by
  have hx1 : 0 < x + 1 := by linarith
  -- Pointwise identity on `v > 0`:
  -- `(h(v)/v) (1 - e^{-v}) e^{-x v} = (1/v - (1 - e^{-v})/v^2) e^{-x v} - (1/2) (e^{-x v} - e^{-(x+1)v}) / v`
  have hpt : ∀ v ∈ Ioi (0 : ℝ),
      (binetH v / v) * Real.exp (-x * v) - (binetH v / v) * Real.exp (-(x + 1) * v) =
        (1 / v - (1 - Real.exp (-v)) / v ^ 2) * Real.exp (-x * v) -
          (1 / 2 : ℝ) * ((Real.exp (-x * v) - Real.exp (-(x + 1) * v)) / v) := by
    intro v hv
    have hv_pos : 0 < v := hv
    have hexp_pos : Real.exp v - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hv_pos)).ne'
    have hsplit : Real.exp (-(x + 1) * v) = Real.exp (-x * v) * Real.exp (-v) := by
      rw [← Real.exp_add]; congr 1; ring
    have hcancel : (1 - Real.exp (-v)) * (1 / (Real.exp v - 1)) = Real.exp (-v) := by
      have h1 : 1 - Real.exp (-v) = (Real.exp v - 1) * Real.exp (-v) := by
        rw [sub_mul, one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [h1, mul_one_div, mul_comm, mul_div_assoc, div_self hexp_pos, mul_one]
    unfold binetH
    rw [hsplit]
    have hvne : v ≠ 0 := hv_pos.ne'
    have hstep1 : (1 / 2 - 1 / v + 1 / (Real.exp v - 1)) * (1 - Real.exp (-v)) =
        1 - (1 - Real.exp (-v)) / v - (1 / 2) * (1 - Real.exp (-v)) := by
      calc (1 / 2 - 1 / v + 1 / (Real.exp v - 1)) * (1 - Real.exp (-v))
          = (1 - Real.exp (-v)) * (1 / 2 - 1 / v) +
              (1 - Real.exp (-v)) * (1 / (Real.exp v - 1)) := by ring
        _ = (1 - Real.exp (-v)) * (1 / 2 - 1 / v) + Real.exp (-v) := by rw [hcancel]
        _ = 1 - (1 - Real.exp (-v)) / v - 1 / 2 * (1 - Real.exp (-v)) := by ring
    calc (1 / 2 - 1 / v + 1 / (Real.exp v - 1)) / v * Real.exp (-x * v) -
          (1 / 2 - 1 / v + 1 / (Real.exp v - 1)) / v * (Real.exp (-x * v) * Real.exp (-v))
        = ((1 / 2 - 1 / v + 1 / (Real.exp v - 1)) * (1 - Real.exp (-v))) / v * Real.exp (-x * v) := by
            ring
      _ = (1 - (1 - Real.exp (-v)) / v - 1 / 2 * (1 - Real.exp (-v))) / v * Real.exp (-x * v) := by
            rw [hstep1]
      _ = (1 / v - (1 - Real.exp (-v)) / v ^ 2) * Real.exp (-x * v) -
            1 / 2 * ((Real.exp (-x * v) - Real.exp (-x * v) * Real.exp (-v)) / v) := by
            field_simp
  have hint_frul : IntegrableOn (fun v : ℝ => (Real.exp (-x * v) - Real.exp (-(x + 1) * v)) / v)
      (Ioi 0) volume := by
    have hdom := integrableOn_exp_neg_mul_Ioi hx
    refine hdom.mono' (by fun_prop : Measurable (fun v : ℝ => (Real.exp (-x * v) - Real.exp (-(x + 1) * v)) / v)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv_pos : 0 < v := hv
    have hnn : 0 ≤ (Real.exp (-x * v) - Real.exp (-(x + 1) * v)) / v := by
      apply div_nonneg _ hv_pos.le
      have : -(x + 1) * v ≤ -x * v := by nlinarith
      linarith [Real.exp_le_exp.mpr this]
    rw [Real.norm_of_nonneg hnn]
    have hsub : Real.exp (-x * v) - Real.exp (-(x + 1) * v) =
        Real.exp (-x * v) * (1 - Real.exp (-v)) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    rw [hsub, div_le_iff₀ hv_pos]
    have hle : 1 - Real.exp (-v) ≤ v := by linarith [Real.add_one_le_exp (-v)]
    nlinarith [Real.exp_pos (-x * v)]
  have hint_diff : IntegrableOn (fun v : ℝ => (1 / v - (1 - Real.exp (-v)) / v ^ 2) * Real.exp (-x * v))
      (Ioi 0) volume := by
    have hsum : IntegrableOn (fun v : ℝ =>
        ((binetH v / v) * Real.exp (-x * v) - (binetH v / v) * Real.exp (-(x + 1) * v)) +
        (1 / 2 : ℝ) * ((Real.exp (-x * v) - Real.exp (-(x + 1) * v)) / v)) (Ioi 0) volume :=
      ((integrableOn_binetH_div_mul_exp hx).sub (integrableOn_binetH_div_mul_exp hx1)).add
        (hint_frul.const_mul _)
    refine hsum.congr_fun (fun v hv => ?_) measurableSet_Ioi
    dsimp only
    rw [hpt v hv]; ring
  rw [← integral_sub (integrableOn_binetH_div_mul_exp hx) (integrableOn_binetH_div_mul_exp hx1),
    setIntegral_congr_fun measurableSet_Ioi hpt,
    integral_sub hint_diff (hint_frul.const_mul _),
    integral_const_mul,
    integral_binet_log_diff_Ioi hx,
    integral_frullani_exp_Ioi_of_le hx (by linarith)]
  ring

/-- **Binet's integral formula for `log Γ(y + 1/2)` at integers `y ≥ 1`:**
    `log Γ(y + 1/2) = y log(y + 1/2) - (y + 1/2) + (1/2) log(2π) + ∫_0^∞ (h(v)/v) e^{-(y+1/2)v} dv`. -/
theorem binet_log_gamma_half_nat {y : ℕ} (hy : 1 ≤ y) :
    Real.log (Real.Gamma ((y : ℝ) + 1 / 2)) =
      (y : ℝ) * Real.log ((y : ℝ) + 1 / 2) - ((y : ℝ) + 1 / 2) +
        Real.log (2 * Real.pi) / 2 +
        ∫ v in Ioi (0 : ℝ), (binetH v / v) * Real.exp (-((y : ℝ) + 1 / 2) * v) := by
  let g : ℕ → ℝ := fun n =>
    Real.log (Real.Gamma (((n + 1 : ℕ) : ℝ) + 1 / 2)) -
      ((n + 1 : ℕ) : ℝ) * Real.log (((n + 1 : ℕ) : ℝ) + 1 / 2) +
      (((n + 1 : ℕ) : ℝ) + 1 / 2) - Real.log (2 * Real.pi) / 2 -
      ∫ v in Ioi (0 : ℝ), (binetH v / v) * Real.exp (-(((n + 1 : ℕ) : ℝ) + 1 / 2) * v)
  have hg_const : ∀ n : ℕ, g (n + 1) = g n := by
    intro n
    dsimp [g]
    set x : ℝ := ((n + 1 : ℕ) : ℝ) + 1 / 2
    have hx : 0 < x := by positivity
    have h1 : (((n + 1 + 1 : ℕ) : ℝ) + 1 / 2) = x + 1 := by dsimp [x]; push_cast; ring
    have h2 : ((n + 1 + 1 : ℕ) : ℝ) = x + 1 / 2 := by dsimp [x]; push_cast; ring
    have h3 : ((n + 1 : ℕ) : ℝ) = x - 1 / 2 := by dsimp [x]; push_cast; ring
    rw [h1, h2, h3, Real.Gamma_add_one hx.ne',
      Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne']
    have hstep := binet_gamma_integral_step hx
    have hlog : Real.log ((x + 1) / x) = Real.log (x + 1) - Real.log x :=
      Real.log_div (by positivity) hx.ne'
    rw [hlog] at hstep
    linarith
  have hg_all : ∀ k : ℕ, g k = g 0 := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [hg_const k, ih]
  -- Show `Tendsto g atTop (nhds 0)` via Stirling's formula applied to `2(k+1)` and `k+1`!
  -- Recall `Γ(m + 1/2) = √π * (2m)! / (4^m * m!)` (from `centralBinomWeight_eq_gamma`).
  have hstirling_log : Tendsto (fun m : ℕ =>
      Real.log (Real.Gamma ((m : ℝ) + 1 / 2)) - (m : ℝ) * Real.log ((m : ℝ) + 1 / 2) +
        ((m : ℝ) + 1 / 2) - Real.log (2 * Real.pi) / 2) atTop (nhds 0) := by
    -- Express via `stirlingSeq (2m) / stirlingSeq m`
    have hst := Stirling.tendsto_stirlingSeq_sqrt_pi
    have hst2 : Tendsto (fun m : ℕ => Stirling.stirlingSeq (2 * m)) atTop (nhds (Real.sqrt Real.pi)) :=
      hst.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
    have hlog_st1 : Tendsto (fun m : ℕ => Real.log (Stirling.stirlingSeq m)) atTop
        (nhds (Real.log (Real.sqrt Real.pi))) :=
      (Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp hst
    have hlog_st2 : Tendsto (fun m : ℕ => Real.log (Stirling.stirlingSeq (2 * m))) atTop
        (nhds (Real.log (Real.sqrt Real.pi))) :=
      (Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp hst2
    -- Also `m * log (1 + 1 / (2m)) → 1 / 2` as `m → ∞`
    have hlog_step : Tendsto (fun m : ℕ => (m : ℝ) * Real.log (1 + 1 / (2 * (m : ℝ)))) atTop (nhds (1 / 2)) := by
      rw [← tendsto_sub_nhds_zero_iff]
      refine squeeze_zero_norm' (a := fun m : ℕ => (1 : ℝ) / (8 * (m : ℝ))) ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with m hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have ht_pos : (0 : ℝ) < 1 / (2 * (m : ℝ)) := by positivity
        -- `t - t^2 / 2 ≤ log(1 + t) ≤ t` for `t > 0`
        have hup : Real.log (1 + 1 / (2 * (m : ℝ))) ≤ 1 / (2 * (m : ℝ)) := by
          linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (2 * (m : ℝ)))]
        have hlo : 1 / (2 * (m : ℝ)) - (1 / (2 * (m : ℝ))) ^ 2 / 2 ≤
            Real.log (1 + 1 / (2 * (m : ℝ))) := by
          -- Elementary: `log(1 + t) ≥ t - t^2 / 2` for `t ≥ 0`
          have hmono : MonotoneOn (fun s : ℝ => Real.log (1 + s) - s + s ^ 2 / 2) (Ici 0) := by
            apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
            · intro s hs
              have h1 : ContinuousAt (fun t : ℝ => Real.log (1 + t)) s :=
                (Real.continuousAt_log (by linarith [mem_Ici.mp hs])).comp (continuousAt_const.add continuousAt_id)
              have h2 : ContinuousAt (fun t : ℝ => t ^ 2 / 2) s := by fun_prop
              exact ((h1.sub continuousAt_id).add h2).continuousWithinAt
            · intro s hs
              have hs0 : 0 ≤ s := mem_Ici.mp (interior_subset hs)
              have hd : HasDerivAt (fun t : ℝ => Real.log (1 + t) - t + t ^ 2 / 2)
                  (s ^ 2 / (1 + s)) s := by
                have h1 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + s)) s := by
                  simpa using ((hasDerivAt_id' s).const_add 1).log (by linarith)
                have h2 := (h1.sub (hasDerivAt_id' s)).add ((hasDerivAt_pow 2 s).div_const 2)
                convert h2 using 1; field_simp; ring
              exact hd.differentiableAt.differentiableWithinAt
            · intro s hs
              have hs0 : 0 ≤ s := mem_Ici.mp (interior_subset hs)
              have hd : HasDerivAt (fun t : ℝ => Real.log (1 + t) - t + t ^ 2 / 2)
                  (s ^ 2 / (1 + s)) s := by
                have h1 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + s)) s := by
                  simpa using ((hasDerivAt_id' s).const_add 1).log (by linarith)
                have h2 := (h1.sub (hasDerivAt_id' s)).add ((hasDerivAt_pow 2 s).div_const 2)
                convert h2 using 1; field_simp; ring
              rw [hd.deriv]; positivity
          have h0 := hmono (Set.mem_Ici.mpr le_rfl) ht_pos.le ht_pos.le
          simp only [add_zero, Real.log_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, zero_div, add_zero] at h0
          linarith
        rw [Real.norm_eq_abs, abs_le]
        have h1 : (m : ℝ) * (1 / (2 * (m : ℝ))) = 1 / 2 := by field_simp
        have h2 : (m : ℝ) * ((1 / (2 * (m : ℝ))) ^ 2 / 2) = 1 / (8 * (m : ℝ)) := by field_simp; ring
        constructor
        · nlinarith
        · nlinarith
      · have ht : Tendsto (fun m : ℕ => 8 * (m : ℝ)) atTop atTop :=
          Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
        exact (tendsto_inv_atTop_zero.comp ht).congr fun m => by simp [one_div]
    have hcomb : Tendsto (fun m : ℕ =>
        (Real.log (Stirling.stirlingSeq (2 * m)) - Real.log (Stirling.stirlingSeq m)) -
        ((m : ℝ) * Real.log (1 + 1 / (2 * (m : ℝ))) - 1 / 2)) atTop (nhds 0) := by
      have hA := hlog_st2.sub hlog_st1
      have hB := hlog_step.sub_const (1 / 2 : ℝ)
      simpa using hA.sub hB
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    -- From `centralBinomWeight_eq_gamma`, `Γ(m + 1/2) = √π * (2m)! / (4^m * m!)`
    have hG_eq : Real.Gamma ((m : ℝ) + 1 / 2) =
        Real.sqrt Real.pi * ((2 * m).factorial : ℝ) / ((4 : ℝ) ^ m * (m.factorial : ℝ)) := by
      have hcw := centralBinomWeight_eq_gamma m
      unfold centralBinomWeight at hcw
      have hgp : Real.Gamma ((m : ℝ) + 1 / 2) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hfac1 : (m.factorial : ℝ) ≠ 0 := by positivity
      have hfac2 : ((2 * m).factorial : ℝ) ≠ 0 := by positivity
      have h4 : (4 : ℝ) ^ m ≠ 0 := by positivity
      field_simp at hcw ⊢
      nlinarith
    have hlogG : Real.log (Real.Gamma ((m : ℝ) + 1 / 2)) =
        Real.log (Real.sqrt Real.pi) + Real.log ((2 * m).factorial : ℝ) -
          (m : ℝ) * Real.log 4 - Real.log (m.factorial : ℝ) := by
      rw [hG_eq, Real.log_div (by positivity) (by positivity),
        Real.log_mul (Real.sqrt_pos.mpr Real.pi_pos).ne' (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow]
      ring
    have hst_m : Real.log (Stirling.stirlingSeq m) =
        Real.log (m.factorial : ℝ) - Real.log (Real.sqrt (2 * (m : ℝ))) -
          (m : ℝ) * (Real.log (m : ℝ) - 1) := by
      unfold Stirling.stirlingSeq
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_div hm_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
      ring
    have hst_2m : Real.log (Stirling.stirlingSeq (2 * m)) =
        Real.log ((2 * m).factorial : ℝ) - Real.log (Real.sqrt (2 * (2 * (m : ℝ)))) -
          (2 * (m : ℝ)) * (Real.log (2 * (m : ℝ)) - 1) := by
      unfold Stirling.stirlingSeq
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
      push_cast
      ring
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    have hlog2m : Real.log (2 * (m : ℝ)) = Real.log 2 + Real.log (m : ℝ) :=
      Real.log_mul (by norm_num) hm_pos.ne'
    have hlog_sqrt : Real.log (Real.sqrt (2 * (2 * (m : ℝ)))) - Real.log (Real.sqrt (2 * (m : ℝ))) =
        Real.log 2 / 2 := by
      rw [Real.log_sqrt (by positivity), Real.log_sqrt (by positivity),
        Real.log_mul (by norm_num) (by positivity)]
      ring
    have hlog_pi : Real.log (2 * Real.pi) / 2 - Real.log (Real.sqrt Real.pi) = Real.log 2 / 2 := by
      rw [Real.log_mul (by norm_num) Real.pi_pos.ne', Real.log_sqrt Real.pi_pos.le]
      ring
    have hlog_add : Real.log ((m : ℝ) + 1 / 2) = Real.log (m : ℝ) + Real.log (1 + 1 / (2 * (m : ℝ))) := by
      rw [show (m : ℝ) + 1 / 2 = (m : ℝ) * (1 + 1 / (2 * (m : ℝ))) by field_simp,
        Real.log_mul hm_pos.ne' (by positivity)]
    rw [hst_2m, hst_m, hlogG, hlog4, hlog2m, hlog_add]
    linarith [hlog_sqrt, hlog_pi]
  have hint_zero : Tendsto (fun k : ℕ =>
      ∫ v in Ioi (0 : ℝ), (binetH v / v) * Real.exp (-(((k + 1 : ℕ) : ℝ) + 1 / 2) * v))
      atTop (nhds 0) := by
    refine squeeze_zero (fun k => ?_) (fun k => ?_) (show Tendsto (fun k : ℕ =>
        1 / (12 * (((k + 1 : ℕ) : ℝ) + 1 / 2))) atTop (nhds 0) by
      have ht : Tendsto (fun k : ℕ => 12 * (((k + 1 : ℕ) : ℝ) + 1 / 2)) atTop atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num)
          ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_add tendsto_const_nhds)
      exact (tendsto_inv_atTop_zero.comp ht).congr fun k => by simp [one_div])
    · exact setIntegral_nonneg measurableSet_Ioi fun v hv =>
        mul_nonneg (div_nonneg (binetH_nonneg hv) (le_of_lt hv)) (Real.exp_pos _).le
    · have hx : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 / 2 := by positivity
      have hle := setIntegral_mono_on (integrableOn_binetH_div_mul_exp hx)
        ((integrableOn_exp_neg_mul_Ioi hx).const_mul (1 / 12 : ℝ))
        measurableSet_Ioi fun v hv => by
          have hv_pos : 0 < v := hv
          have h1 : binetH v / v ≤ 1 / 12 := by rw [div_le_iff₀ hv_pos]; linarith [binetH_le hv_pos]
          nlinarith [Real.exp_pos (-(((k + 1 : ℕ) : ℝ) + 1 / 2) * v)]
      rw [integral_const_mul, integral_exp_neg_mul_Ioi' hx] at hle
      have hcal : (1 / 12 : ℝ) * (1 / (((k + 1 : ℕ) : ℝ) + 1 / 2)) =
          1 / (12 * (((k + 1 : ℕ) : ℝ) + 1 / 2)) := by
        have hne : ((k + 1 : ℕ) : ℝ) + 1 / 2 ≠ 0 := hx.ne'
        field_simp
      linarith
  have hgt : Tendsto g atTop (nhds 0) := by
    have h1 := hstirling_log.comp (tendsto_add_atTop_nat 1)
    have h2 := h1.sub hint_zero
    simpa [g] using h2
  have hg0 : g 0 = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr (fun k => (hg_all k).symm)) hgt
  have h := hg_all (y - 1)
  rw [hg0] at h
  have hy_eq : y - 1 + 1 = y := by omega
  dsimp [g] at h
  rw [hy_eq] at h
  linarith

/-! ### Part 5: Exact Binet integral for `log(w_y q(y) / c₀)` and global `w_y q(y) < c₀` -/

/-- Exact Binet integral representation for `log(w_y q(y) / c₀)` for every integer `y ≥ 1`
    (Lemma 3, eq. (15) ff.):
    `log(w_y q(y) / c₀) = (1/2 - y log(1 + 1/(2y))) - ∫_0^∞ (y + e^{-v/2}/v) h(v) e^{-yv} dv`. -/
theorem log_centralBinomWeight_mul_digammaWeight_div_c₀ {y : ℕ} (hy : 1 ≤ y) :
    Real.log (centralBinomWeight y * digammaWeight y / c₀) =
      (1 / 2 - (y : ℝ) * Real.log (1 + 1 / (2 * (y : ℝ)))) -
        ∫ v in Ioi (0 : ℝ), ((y : ℝ) + Real.exp (-v / 2) / v) * binetH v * Real.exp (-(y : ℝ) * v) := by
  have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcw_pos : 0 < centralBinomWeight y := centralBinomWeight_pos y
  have hq_pos : 0 < digammaWeight y := digammaWeight_pos y
  have hc0_pos : 0 < c₀ := by unfold c₀; positivity
  -- Express `w_y q(y) / c₀ = √(2πe) * exp(y ψ(y) - y) / Γ(y + 1/2)`
  have hq_eq : digammaWeight y =
      Real.exp ((y : ℝ) * realDigamma (y : ℝ) - (y : ℝ)) / (y.factorial : ℝ) := by
    cases y with
    | zero => omega
    | succ m => rfl
  have hprod_eq : centralBinomWeight y * digammaWeight y / c₀ =
      Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp ((y : ℝ) * realDigamma (y : ℝ) - (y : ℝ)) /
        Real.Gamma ((y : ℝ) + 1 / 2) := by
    rw [centralBinomWeight_eq_gamma, hq_eq, c₀, div_inv_eq_mul]
    have hfac : (y.factorial : ℝ) ≠ 0 := by positivity
    have hgp : Real.Gamma ((y : ℝ) + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hsqrt : Real.sqrt Real.pi * Real.sqrt (2 * Real.exp 1) =
        Real.sqrt (2 * Real.exp 1 * Real.pi) := by
      rw [← Real.sqrt_mul Real.pi_pos.le]; congr 1; ring
    field_simp
    rw [← hsqrt]
  rw [hprod_eq, Real.log_div (by positivity) (Real.Gamma_pos_of_pos (by positivity)).ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_exp, Real.log_sqrt (by positivity),
    Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp,
    binet_digamma_nat hy, binet_log_gamma_half_nat hy]
  have hlog_add : Real.log ((y : ℝ) + 1 / 2) = Real.log (y : ℝ) + Real.log (1 + 1 / (2 * (y : ℝ))) := by
    rw [show (y : ℝ) + 1 / 2 = (y : ℝ) * (1 + 1 / (2 * (y : ℝ))) by field_simp,
      Real.log_mul hy_pos.ne' (by positivity)]
  rw [hlog_add]
  -- Combine the two Binet integrals
  have hint1 : IntegrableOn (fun v : ℝ => (y : ℝ) * (binetH v * Real.exp (-(y : ℝ) * v))) (Ioi 0) volume :=
    (integrableOn_binetH_mul_exp hy_pos).const_mul (y : ℝ)
  have hint2 : IntegrableOn (fun v : ℝ => (binetH v / v) * Real.exp (-((y : ℝ) + 1 / 2) * v)) (Ioi 0) volume :=
    integrableOn_binetH_div_mul_exp (by positivity)
  have hcomb_int :
      (y : ℝ) * (∫ v in Ioi (0 : ℝ), binetH v * Real.exp (-(y : ℝ) * v)) +
      (∫ v in Ioi (0 : ℝ), (binetH v / v) * Real.exp (-((y : ℝ) + 1 / 2) * v)) =
      ∫ v in Ioi (0 : ℝ), ((y : ℝ) + Real.exp (-v / 2) / v) * binetH v * Real.exp (-(y : ℝ) * v) := by
    rw [← integral_const_mul, ← integral_add hint1 hint2]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    have hexp : Real.exp (-((y : ℝ) + 1 / 2) * v) = Real.exp (-v / 2) * Real.exp (-(y : ℝ) * v) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  have hy_cancel : (y : ℝ) * (1 / (2 * (y : ℝ))) = 1 / 2 := by field_simp
  linarith [hcomb_int, hy_cancel]

/-- **Lemma 3 (Global Strict Bound `w_y q(y) < c₀`):**
    For every integer `y : ℕ`, `centralBinomWeight y * digammaWeight y < c₀`. -/
theorem centralBinomWeight_mul_digammaWeight_lt_c₀ (y : ℕ) :
    centralBinomWeight y * digammaWeight y < c₀ := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · exact centralBinomWeight_mul_digammaWeight_zero_lt
  have hy1 : 1 ≤ y := hy
  have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr hy
  have hc0_pos : 0 < c₀ := by unfold c₀; positivity
  -- Suffices to show `log(w_y q(y) / c₀) ≤ -1 / (360 y) < 0`
  have hlog_lt : Real.log (centralBinomWeight y * digammaWeight y / c₀) ≤ -1 / (360 * (y : ℝ)) := by
    rw [log_centralBinomWeight_mul_digammaWeight_div_c₀ hy1]
    -- Step 1: `1/2 - y log(1 + 1/(2y)) ≤ 1/(8y)` using `log(1+t) ≥ t - t^2/2`
    have hbrack : 1 / 2 - (y : ℝ) * Real.log (1 + 1 / (2 * (y : ℝ))) ≤ 1 / (8 * (y : ℝ)) := by
      have ht_pos : (0 : ℝ) < 1 / (2 * (y : ℝ)) := by positivity
      have hlo : 1 / (2 * (y : ℝ)) - (1 / (2 * (y : ℝ))) ^ 2 / 2 ≤
          Real.log (1 + 1 / (2 * (y : ℝ))) := by
        have hmono : MonotoneOn (fun s : ℝ => Real.log (1 + s) - s + s ^ 2 / 2) (Ici 0) := by
          apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
          · intro s hs
            have h1 : ContinuousAt (fun t : ℝ => Real.log (1 + t)) s :=
              (Real.continuousAt_log (by linarith [mem_Ici.mp hs])).comp (continuousAt_const.add continuousAt_id)
            have h2 : ContinuousAt (fun t : ℝ => t ^ 2 / 2) s := by fun_prop
            exact ((h1.sub continuousAt_id).add h2).continuousWithinAt
          · intro s hs
            have hs0 : 0 ≤ s := mem_Ici.mp (interior_subset hs)
            have hd : HasDerivAt (fun t : ℝ => Real.log (1 + t) - t + t ^ 2 / 2)
                (s ^ 2 / (1 + s)) s := by
              have h1 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + s)) s := by
                simpa using ((hasDerivAt_id' s).const_add 1).log (by linarith)
              have h2 := (h1.sub (hasDerivAt_id' s)).add ((hasDerivAt_pow 2 s).div_const 2)
              convert h2 using 1; field_simp; ring
            exact hd.differentiableAt.differentiableWithinAt
          · intro s hs
            have hs0 : 0 ≤ s := mem_Ici.mp (interior_subset hs)
            have hd : HasDerivAt (fun t : ℝ => Real.log (1 + t) - t + t ^ 2 / 2)
                (s ^ 2 / (1 + s)) s := by
              have h1 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + s)) s := by
                simpa using ((hasDerivAt_id' s).const_add 1).log (by linarith)
              have h2 := (h1.sub (hasDerivAt_id' s)).add ((hasDerivAt_pow 2 s).div_const 2)
              convert h2 using 1; field_simp; ring
            rw [hd.deriv]; positivity
        have h0 := hmono (Set.mem_Ici.mpr le_rfl) ht_pos.le ht_pos.le
        simp only [add_zero, Real.log_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, zero_div, add_zero] at h0
        linarith
      have h1 : (y : ℝ) * (1 / (2 * (y : ℝ))) = 1 / 2 := by field_simp
      have h2 : (y : ℝ) * ((1 / (2 * (y : ℝ))) ^ 2 / 2) = 1 / (8 * (y : ℝ)) := by field_simp; ring
      nlinarith
    -- Step 2: Lower bound the Binet integral using `binetH_ge`: `h(v) ≥ v/12 - v^3/720`
    have hint_ge :
        1 / (12 * (y : ℝ)) + 1 / (12 * ((y : ℝ) + 1 / 2)) -
          1 / (120 * (y : ℝ) ^ 3) - 1 / (360 * ((y : ℝ) + 1 / 2) ^ 3) ≤
        ∫ v in Ioi (0 : ℝ), ((y : ℝ) + Real.exp (-v / 2) / v) * binetH v * Real.exp (-(y : ℝ) * v) := by
      have hlow_int : IntegrableOn (fun v : ℝ =>
          ((y : ℝ) * (v ^ 1 * Real.exp (-(y : ℝ) * v)) / 12 -
           (y : ℝ) * (v ^ 3 * Real.exp (-(y : ℝ) * v)) / 720) +
          (Real.exp (-((y : ℝ) + 1 / 2) * v) / 12 -
           (v ^ 2 * Real.exp (-((y : ℝ) + 1 / 2) * v)) / 720)) (Ioi 0) volume := by
        refine (((integrableOn_pow_mul_exp_neg_mul_Ioi hy_pos 1).const_mul _).div_const 12 |>.sub
          (((integrableOn_pow_mul_exp_neg_mul_Ioi hy_pos 3).const_mul _).div_const 720)).add ?_
        exact ((integrableOn_exp_neg_mul_Ioi (by positivity)).div_const 12).sub
          ((integrableOn_pow_mul_exp_neg_mul_Ioi (by positivity) 2).div_const 720)
      have hhigh_int : IntegrableOn (fun v : ℝ =>
          ((y : ℝ) + Real.exp (-v / 2) / v) * binetH v * Real.exp (-(y : ℝ) * v)) (Ioi 0) volume := by
        have h1 : IntegrableOn (fun v : ℝ =>
            (y : ℝ) * (binetH v * Real.exp (-(y : ℝ) * v)) +
            (binetH v / v) * Real.exp (-((y : ℝ) + 1 / 2) * v)) (Ioi 0) volume :=
          ((integrableOn_binetH_mul_exp hy_pos).const_mul _).add
            (integrableOn_binetH_div_mul_exp (by positivity))
        refine h1.congr_fun (fun v _ => ?_) measurableSet_Ioi
        dsimp only
        have hexp : Real.exp (-((y : ℝ) + 1 / 2) * v) = Real.exp (-v / 2) * Real.exp (-(y : ℝ) * v) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
      have hmono := setIntegral_mono_on hlow_int hhigh_int measurableSet_Ioi fun v hv => by
        have hv_pos : 0 < v := hv
        have hb := binetH_ge hv_pos
        have hexp : Real.exp (-((y : ℝ) + 1 / 2) * v) = Real.exp (-v / 2) * Real.exp (-(y : ℝ) * v) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]
        have hfac : ((y : ℝ) * (v ^ 1 * Real.exp (-(y : ℝ) * v)) / 12 -
            (y : ℝ) * (v ^ 3 * Real.exp (-(y : ℝ) * v)) / 720) +
            (Real.exp (-v / 2) * Real.exp (-(y : ℝ) * v) / 12 -
            v ^ 2 * (Real.exp (-v / 2) * Real.exp (-(y : ℝ) * v)) / 720) =
            ((y : ℝ) + Real.exp (-v / 2) / v) * (v / 12 - v ^ 3 / 720) * Real.exp (-(y : ℝ) * v) := by
          have hvne : v ≠ 0 := hv_pos.ne'
          field_simp
        rw [hfac]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hb (by positivity)) (Real.exp_pos _).le
      -- Evaluate the lower-bound integral explicitly
      have heval : ∫ v in Ioi (0 : ℝ),
          (((y : ℝ) * (v ^ 1 * Real.exp (-(y : ℝ) * v)) / 12 -
           (y : ℝ) * (v ^ 3 * Real.exp (-(y : ℝ) * v)) / 720) +
          (Real.exp (-((y : ℝ) + 1 / 2) * v) / 12 -
           (v ^ 2 * Real.exp (-((y : ℝ) + 1 / 2) * v)) / 720)) =
          1 / (12 * (y : ℝ)) + 1 / (12 * ((y : ℝ) + 1 / 2)) -
            1 / (120 * (y : ℝ) ^ 3) - 1 / (360 * ((y : ℝ) + 1 / 2) ^ 3) := by
        have hI1 := integrableOn_pow_mul_exp_neg_mul_Ioi hy_pos 1
        have hI3 := integrableOn_pow_mul_exp_neg_mul_Ioi hy_pos 3
        have hJ0 := integrableOn_exp_neg_mul_Ioi (show (0 : ℝ) < (y : ℝ) + 1 / 2 by positivity)
        have hJ2 := integrableOn_pow_mul_exp_neg_mul_Ioi (show (0 : ℝ) < (y : ℝ) + 1 / 2 by positivity) 2
        have hA : ∫ v in Ioi (0 : ℝ),
            (((y : ℝ) * (v ^ 1 * Real.exp (-(y : ℝ) * v)) / 12 -
             (y : ℝ) * (v ^ 3 * Real.exp (-(y : ℝ) * v)) / 720) +
            (Real.exp (-((y : ℝ) + 1 / 2) * v) / 12 -
             (v ^ 2 * Real.exp (-((y : ℝ) + 1 / 2) * v)) / 720)) =
            (∫ v in Ioi (0 : ℝ), ((y : ℝ) * (v ^ 1 * Real.exp (-(y : ℝ) * v)) / 12 -
             (y : ℝ) * (v ^ 3 * Real.exp (-(y : ℝ) * v)) / 720)) +
            (∫ v in Ioi (0 : ℝ), (Real.exp (-((y : ℝ) + 1 / 2) * v) / 12 -
             (v ^ 2 * Real.exp (-((y : ℝ) + 1 / 2) * v)) / 720)) :=
          integral_add (((hI1.const_mul _).div_const 12).sub ((hI3.const_mul _).div_const 720))
            ((hJ0.div_const 12).sub (hJ2.div_const 720))
        have hB : ∫ v in Ioi (0 : ℝ), ((y : ℝ) * (v ^ 1 * Real.exp (-(y : ℝ) * v)) / 12 -
             (y : ℝ) * (v ^ 3 * Real.exp (-(y : ℝ) * v)) / 720) =
            (∫ v in Ioi (0 : ℝ), (y : ℝ) * (v ^ 1 * Real.exp (-(y : ℝ) * v)) / 12) -
            (∫ v in Ioi (0 : ℝ), (y : ℝ) * (v ^ 3 * Real.exp (-(y : ℝ) * v)) / 720) :=
          integral_sub ((hI1.const_mul _).div_const 12) ((hI3.const_mul _).div_const 720)
        have hC : ∫ v in Ioi (0 : ℝ), (Real.exp (-((y : ℝ) + 1 / 2) * v) / 12 -
             (v ^ 2 * Real.exp (-((y : ℝ) + 1 / 2) * v)) / 720) =
            (∫ v in Ioi (0 : ℝ), Real.exp (-((y : ℝ) + 1 / 2) * v) / 12) -
            (∫ v in Ioi (0 : ℝ), v ^ 2 * Real.exp (-((y : ℝ) + 1 / 2) * v) / 720) :=
          integral_sub (hJ0.div_const 12) (hJ2.div_const 720)
        rw [hA, hB, hC, integral_div, integral_div, integral_div, integral_div,
            integral_const_mul, integral_const_mul,
            integral_pow_mul_exp_neg_mul_Ioi hy_pos 1,
            integral_pow_mul_exp_neg_mul_Ioi hy_pos 3,
            integral_exp_neg_mul_Ioi' (show (0 : ℝ) < (y : ℝ) + 1 / 2 by positivity),
            integral_pow_mul_exp_neg_mul_Ioi (show (0 : ℝ) < (y : ℝ) + 1 / 2 by positivity) 2]
        simp only [Nat.factorial]
        push_cast
        have hyne : (y : ℝ) ≠ 0 := hy_pos.ne'
        have hy12 : (y : ℝ) + 1 / 2 ≠ 0 := by positivity
        field_simp
        ring
      linarith
    linarith [lemma3_log_margin_le hy1]
  have hlt0 : Real.log (centralBinomWeight y * digammaWeight y / c₀) < 0 := by
    have : -1 / (360 * (y : ℝ)) < 0 := by
      rw [neg_div, neg_lt_zero]; positivity
    linarith
  have hdiv_lt : centralBinomWeight y * digammaWeight y / c₀ < 1 := by
    rw [← Real.exp_log (div_pos (mul_pos (centralBinomWeight_pos y) (digammaWeight_pos y)) hc0_pos)]
    exact Real.exp_lt_one_iff.mpr hlt0
  rwa [div_lt_one hc0_pos] at hdiv_lt

/-- **Lemma 3 (Asymptotic `w_y q(y) = c₀ (1 + O((y + 1)⁻¹))`):**
    Explicit quantitative bound `|w_y q(y) / c₀ - 1| ≤ 1 / (y + 1)` for all `y : ℕ`. -/
theorem centralBinomWeight_mul_digammaWeight_asymptotic (y : ℕ) :
    |centralBinomWeight y * digammaWeight y / c₀ - 1| ≤ 1 / ((y : ℝ) + 1) := by
  have hc0_pos : 0 < c₀ := by unfold c₀; positivity
  have hlt : centralBinomWeight y * digammaWeight y / c₀ < 1 :=
    (div_lt_one hc0_pos).mpr (centralBinomWeight_mul_digammaWeight_lt_c₀ y)
  have hpos : 0 < centralBinomWeight y * digammaWeight y / c₀ :=
    div_pos (mul_pos (centralBinomWeight_pos y) (digammaWeight_pos y)) hc0_pos
  rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp only [Nat.cast_zero, zero_add, div_one]; linarith
  have hy1 : 1 ≤ y := hy
  have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr hy
  -- Show `log(w_y q(y) / c₀) ≥ -1 / (6 * y) ≥ -1 / (y + 1)` using `binetH_le` (`h(v) ≤ v/12`)
  have hlog_ge : -(1 / ((y : ℝ) + 1)) ≤ Real.log (centralBinomWeight y * digammaWeight y / c₀) := by
    rw [log_centralBinomWeight_mul_digammaWeight_div_c₀ hy1]
    have hbrack : 0 ≤ 1 / 2 - (y : ℝ) * Real.log (1 + 1 / (2 * (y : ℝ))) := by
      have hup : Real.log (1 + 1 / (2 * (y : ℝ))) ≤ 1 / (2 * (y : ℝ)) := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (2 * (y : ℝ)))]
      have h1 : (y : ℝ) * (1 / (2 * (y : ℝ))) = 1 / 2 := by field_simp
      nlinarith
    have hint_le :
        ∫ v in Ioi (0 : ℝ), ((y : ℝ) + Real.exp (-v / 2) / v) * binetH v * Real.exp (-(y : ℝ) * v) ≤
        1 / (12 * (y : ℝ)) + 1 / (12 * ((y : ℝ) + 1 / 2)) := by
      have hhigh_int : IntegrableOn (fun v : ℝ =>
          (y : ℝ) * (v ^ 1 * Real.exp (-(y : ℝ) * v)) / 12 +
          Real.exp (-((y : ℝ) + 1 / 2) * v) / 12) (Ioi 0) volume :=
        (((integrableOn_pow_mul_exp_neg_mul_Ioi hy_pos 1).const_mul _).div_const 12).add
          ((integrableOn_exp_neg_mul_Ioi (by positivity)).div_const 12)
      have hlow_int : IntegrableOn (fun v : ℝ =>
          ((y : ℝ) + Real.exp (-v / 2) / v) * binetH v * Real.exp (-(y : ℝ) * v)) (Ioi 0) volume := by
        have h1 : IntegrableOn (fun v : ℝ =>
            (y : ℝ) * (binetH v * Real.exp (-(y : ℝ) * v)) +
            (binetH v / v) * Real.exp (-((y : ℝ) + 1 / 2) * v)) (Ioi 0) volume :=
          ((integrableOn_binetH_mul_exp hy_pos).const_mul _).add
            (integrableOn_binetH_div_mul_exp (by positivity))
        refine h1.congr_fun (fun v _ => ?_) measurableSet_Ioi
        dsimp only
        have hexp : Real.exp (-((y : ℝ) + 1 / 2) * v) = Real.exp (-v / 2) * Real.exp (-(y : ℝ) * v) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
      have hmono := setIntegral_mono_on hlow_int hhigh_int measurableSet_Ioi fun v hv => by
        have hv_pos : 0 < v := hv
        have hb := binetH_le hv_pos
        have hexp : Real.exp (-((y : ℝ) + 1 / 2) * v) = Real.exp (-v / 2) * Real.exp (-(y : ℝ) * v) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]
        have hfac : (y : ℝ) * (v ^ 1 * Real.exp (-(y : ℝ) * v)) / 12 +
            Real.exp (-v / 2) * Real.exp (-(y : ℝ) * v) / 12 =
            ((y : ℝ) + Real.exp (-v / 2) / v) * (v / 12) * Real.exp (-(y : ℝ) * v) := by
          have hvne : v ≠ 0 := hv_pos.ne'
          field_simp
        rw [hfac]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hb (by positivity)) (Real.exp_pos _).le
      have heval : ∫ v in Ioi (0 : ℝ),
          ((y : ℝ) * (v ^ 1 * Real.exp (-(y : ℝ) * v)) / 12 +
           Real.exp (-((y : ℝ) + 1 / 2) * v) / 12) =
          1 / (12 * (y : ℝ)) + 1 / (12 * ((y : ℝ) + 1 / 2)) := by
        have hI1 := integrableOn_pow_mul_exp_neg_mul_Ioi hy_pos 1
        have hJ0 := integrableOn_exp_neg_mul_Ioi (show (0 : ℝ) < (y : ℝ) + 1 / 2 by positivity)
        rw [integral_add ((hI1.const_mul _).div_const 12) (hJ0.div_const 12),
          integral_div, integral_div, integral_const_mul,
          integral_pow_mul_exp_neg_mul_Ioi hy_pos 1,
          integral_exp_neg_mul_Ioi' (show (0 : ℝ) < (y : ℝ) + 1 / 2 by positivity)]
        simp only [Nat.factorial_one, Nat.cast_one]
        have hyne : (y : ℝ) ≠ 0 := hy_pos.ne'
        have hy12 : (y : ℝ) + 1 / 2 ≠ 0 := by positivity
        field_simp; ring
      linarith
    have hcomp : 1 / (12 * (y : ℝ)) + 1 / (12 * ((y : ℝ) + 1 / 2)) ≤ 1 / ((y : ℝ) + 1) := by
      have h1 : 1 / (12 * ((y : ℝ) + 1 / 2)) ≤ 1 / (12 * (y : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h2 : 1 / (6 * (y : ℝ)) ≤ 1 / ((y : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by
          have : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy1
          linarith)
      have h3 : 1 / (12 * (y : ℝ)) + 1 / (12 * (y : ℝ)) = 1 / (6 * (y : ℝ)) := by field_simp; ring
      linarith
    linarith
  -- From `1 - x ≤ -log x` (since `log x ≤ x - 1`), we get `1 - w_y q(y) / c₀ ≤ -log(w_y q(y) / c₀) ≤ 1/(y+1)`
  have h1 : Real.log (centralBinomWeight y * digammaWeight y / c₀) ≤
      centralBinomWeight y * digammaWeight y / c₀ - 1 :=
    Real.log_le_sub_one_of_pos hpos
  linarith

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
