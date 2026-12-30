/-
Copyright (c) 2026 Information Theory Collaboration. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.BinaryMultiplierTwcConverseSupport.GenieConverse
import InfoTheory.PaperProofs.BinaryMultiplierTwcConverseSupport.CornerInner
import InfoTheory.PaperProofs.BinaryMultiplierTwcConverseSupport.HwClosedFormAndDual

/-!
# Theorem 4: Exact One-Way Corner Asymptotics of Outer Bounds

This file proves **Theorem 4 (`thm:corner_outer`)**:
As `d → 0+`, both the Hekstra–Willems boundary `F_HW(d)` and the input-history genie boundary
`F_genie(d)` satisfy
`F_HW(d) = F_genie(d) = h(d) / 2 + d^(3/2) / ln 2 + o(d^(3/2))`,
and unconditionally `F_op(d) ≤ F_genie(d)` (by Lemma 1), yielding the operational upper bound
`F_op(d) ≤ h(d) / 2 + d^(3/2) / ln 2 + o(d^(3/2))`.
-/

namespace InfoTheory.PaperProofs.BinaryMultiplierTwcConverse

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known
open InfoTheory.Problems.BinaryMultiplierTwoWayChannel

/-! ### Section 1: Legendre Transform `K_d(b)` and Uniform Tangent Bound -/

/-- Legendre transform `K_d(b) = sup_{t ∈ [0, 1]} [b h(t) - λ t]` at `λ = h'(d)/2`. -/
noncomputable def Kd (d b : ℝ) : ℝ :=
  if b = 0 then 0 else b * log2 (1 + (2 : ℝ) ^ (-(binaryEntropyDeriv d / 2) / b))

lemma Kd_nonneg {d b : ℝ} (hb0 : 0 ≤ b) : 0 ≤ Kd d b := by
  unfold Kd; split_ifs with h0
  · exact le_rfl
  · refine mul_nonneg hb0 ?_
    unfold log2
    exact div_nonneg (Real.log_nonneg (by linarith [Real.rpow_pos_of_pos zero_lt_two (-(binaryEntropyDeriv d / 2) / b)]))
      (Real.log_pos one_lt_two).le

/-- Exact value `K_d(1/2) = h(d)/2 - λ d`. -/
lemma Kd_half {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) :
    Kd d (1 / 2) = binaryEntropy d / 2 - (binaryEntropyDeriv d / 2) * d := by
  unfold Kd
  have h12 : (1 / 2 : ℝ) ≠ 0 := by norm_num
  simp only [h12, ↓reduceIte]
  have h1d : 0 < 1 - d := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpow : (2 : ℝ) ^ (-(binaryEntropyDeriv d / 2) / (1 / 2)) = d / (1 - d) := by
    unfold binaryEntropyDeriv log2
    rw [Real.rpow_def_of_pos zero_lt_two]
    have heq : Real.log 2 * (-(Real.log ((1 - d) / d) / Real.log 2 / 2) / (1 / 2)) = Real.log (d / (1 - d)) := by
      rw [Real.log_div h1d.ne' hd0.ne', Real.log_div hd0.ne' h1d.ne']
      field_simp [hl2.ne']; ring
    rw [heq, Real.exp_log (div_pos hd0 h1d)]
  rw [hpow]
  have h1r : 1 + d / (1 - d) = 1 / (1 - d) := by field_simp [h1d.ne']; ring
  rw [h1r]
  unfold binaryEntropy negPLogP binaryEntropyDeriv log2
  simp only [not_le.mpr hd0, not_le.mpr h1d, ↓reduceIte]
  rw [Real.log_div h1d.ne' hd0.ne', Real.log_div one_ne_zero h1d.ne', Real.log_one]
  field_simp [hl2.ne']; ring

/-- `b * h(t) - λ t ≤ K_d(b)` for all `b, t ∈ [0, 1]` and `d ∈ (0, 1/2)`. -/
lemma bh_sub_lam_le_Kd {d b t : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2)
    (hb0 : 0 ≤ b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    b * binaryEntropy t - (binaryEntropyDeriv d / 2) * t ≤ Kd d b := by
  have hlam : 0 < binaryEntropyDeriv d / 2 := by
    unfold binaryEntropyDeriv log2
    have hgt1 : 1 < (1 - d) / d := by rw [one_lt_div hd0]; linarith
    exact div_pos (div_pos (Real.log_pos hgt1) (Real.log_pos one_lt_two)) (by norm_num)
  rcases eq_or_lt_of_le hb0 with rfl | hb_pos
  · simp only [Kd, ↓reduceIte, zero_mul, zero_sub]; nlinarith
  · unfold Kd; simp only [hb_pos.ne', ↓reduceIte]
    exact binaryEntropy_legendre_le hb_pos hlam ht0 ht1

/-- Rewrite `K_d(b)` in natural-exponential form for `b > 0`:
`K_d(b) = (b / ln 2) * log(1 + exp(-ℓ / b))` where `ℓ = (1/2) * log((1 - d)/d)`. -/
lemma Kd_eq_exp_form {d b : ℝ} (hb : 0 < b) :
    let ell := (binaryEntropyDeriv d / 2) * Real.log 2
    Kd d b = b * Real.log (1 + Real.exp (-ell / b)) / Real.log 2 := by
  intro ell
  unfold Kd log2
  simp only [hb.ne', ↓reduceIte]
  have hpow : (2 : ℝ) ^ (-(binaryEntropyDeriv d / 2) / b) = Real.exp (-ell / b) := by
    rw [Real.rpow_def_of_pos zero_lt_two]
    dsimp only [ell]; congr 1; ring
  rw [hpow]; ring

/-- First derivative of `K_d` on `(0, ∞)`: `K_d'(b) = h((1 + exp(ℓ / b))⁻¹)`. -/
lemma hasDerivAt_Kd {d b : ℝ} (hb : 0 < b) :
    let ell := (binaryEntropyDeriv d / 2) * Real.log 2
    HasDerivAt (Kd d) (binaryEntropy ((1 + Real.exp (ell / b))⁻¹)) b := by
  intro ell
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have heq : Kd d =ᶠ[nhds b] fun x => x * Real.log (1 + Real.exp (-ell / x)) / Real.log 2 := by
    filter_upwards [Ioi_mem_nhds hb] with x hx
    exact Kd_eq_exp_form hx
  refine (HasDerivAt.congr_of_eventuallyEq ?_ heq)
  have hexp_pos : 0 < Real.exp (-ell / b) := Real.exp_pos _
  have h1e_pos : 0 < 1 + Real.exp (-ell / b) := by linarith
  have hdiv : HasDerivAt (fun x : ℝ => -ell / x) (ell / b ^ 2) b := by
    have h := (hasDerivAt_inv hb.ne').const_mul (-ell)
    convert h using 1
    · funext x; ring
    · ring
  have hexp : HasDerivAt (fun x : ℝ => 1 + Real.exp (-ell / x)) (Real.exp (-ell / b) * (ell / b ^ 2)) b := by
    have h := ((Real.hasDerivAt_exp (-ell / b)).comp b hdiv).const_add 1
    convert h using 1
    funext x; simp only [Function.comp_apply]
  have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + Real.exp (-ell / x)))
      ((1 + Real.exp (-ell / b))⁻¹ * (Real.exp (-ell / b) * (ell / b ^ 2))) b := by
    have h := (Real.hasDerivAt_log h1e_pos.ne').comp b hexp
    convert h using 1
    funext x; simp only [Function.comp_apply]
  have hmul := ((hasDerivAt_id b).mul hlog).div_const (Real.log 2)
  convert hmul using 1
  · funext x; rfl
  · -- Simplify derivative to `binaryEntropy ((1 + exp (ell / b))⁻¹)`:
    set t : ℝ := (1 + Real.exp (ell / b))⁻¹ with ht_def
    have hpos_e : 0 < Real.exp (ell / b) := Real.exp_pos _
    have ht0 : 0 < t := inv_pos.mpr (by linarith)
    have ht1 : t < 1 := by
      dsimp only [t]; rw [inv_lt_one_iff₀]; right; linarith
    have h1t : 1 - t = Real.exp (ell / b) / (1 + Real.exp (ell / b)) := by
      dsimp only [t]; field_simp [(by linarith : (1 + Real.exp (ell / b)) ≠ 0)]; ring
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
    have hexp_inv : Real.exp (-ell / b) = (Real.exp (ell / b))⁻¹ := by
      rw [← Real.exp_neg, neg_div]
    have ht_eq : Real.exp (-ell / b) / (1 + Real.exp (-ell / b)) = t := by
      rw [hexp_inv]; dsimp only [t]
      field_simp [hpos_e.ne', (by linarith : (1 + Real.exp (ell / b)) ≠ 0)]; ring
    have hlog1e : Real.log (1 + Real.exp (-ell / b)) = -Real.log (1 - t) := by
      rw [h1t, Real.log_div hpos_e.ne' (by linarith)]
      rw [hexp_inv]
      have hsum : 1 + (Real.exp (ell / b))⁻¹ = (1 + Real.exp (ell / b)) / Real.exp (ell / b) := by
        field_simp [hpos_e.ne']; ring
      rw [hsum, Real.log_div (by linarith) hpos_e.ne']; ring
    have hlogt : Real.log t = -Real.log (1 + Real.exp (ell / b)) := by
      dsimp only [t]; rw [Real.log_inv]
    have hlog_ratio : Real.log (1 - t) - Real.log t = ell / b := by
      rw [h1t, Real.log_div hpos_e.ne' (by linarith), hlogt, Real.log_exp]; ring
    have hbe_t : binaryEntropy ((1 + Real.exp (ell / b))⁻¹) =
        -t * (Real.log t / Real.log 2) + -(1 - t) * (Real.log (1 - t) / Real.log 2) := by
      change binaryEntropy t = _
      unfold binaryEntropy negPLogP log2
      simp only [not_le.mpr ht0, not_le.mpr h1t_pos, ↓reduceIte]
    rw [hbe_t]
    have hcomb : -t * (Real.log t / Real.log 2) + -(1 - t) * (Real.log (1 - t) / Real.log 2) =
        (-Real.log (1 - t) + t * (ell / b)) / Real.log 2 := by
      rw [← hlog_ratio]; field_simp [hl2.ne']; ring
    rw [hcomb, ← hlog1e, ← ht_eq]
    dsimp only [id_eq]
    field_simp [hl2.ne', hb.ne', h1e_pos.ne']

/-- Second derivative of `K_d` on `(0, ∞)`. -/
lemma hasDerivAt_Kd_deriv {d b : ℝ} (hb : 0 < b) :
    let ell := (binaryEntropyDeriv d / 2) * Real.log 2
    HasDerivAt (fun x => binaryEntropy ((1 + Real.exp (ell / x))⁻¹))
      (ell ^ 2 * Real.exp (-ell / b) / (Real.log 2 * b ^ 3 * (1 + Real.exp (-ell / b)) ^ 2)) b := by
  intro ell
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpos_e : 0 < Real.exp (ell / b) := Real.exp_pos _
  set t : ℝ := (1 + Real.exp (ell / b))⁻¹
  have ht0 : 0 < t := inv_pos.mpr (by linarith)
  have ht1 : t < 1 := by dsimp only [t]; rw [inv_lt_one_iff₀]; right; linarith
  have hdiv : HasDerivAt (fun x : ℝ => ell / x) (-ell / b ^ 2) b := by
    have h := (hasDerivAt_inv hb.ne').const_mul ell
    convert h using 1
    · funext x; ring
    · ring
  have hexp : HasDerivAt (fun x : ℝ => 1 + Real.exp (ell / x)) (Real.exp (ell / b) * (-ell / b ^ 2)) b := by
    have h := ((Real.hasDerivAt_exp (ell / b)).comp b hdiv).const_add 1
    convert h using 1
    funext x; simp only [Function.comp_apply]
  have hinv : HasDerivAt (fun x : ℝ => (1 + Real.exp (ell / x))⁻¹)
      (-(Real.exp (ell / b) * (-ell / b ^ 2)) / (1 + Real.exp (ell / b)) ^ 2) b :=
    hexp.inv (by linarith)
  have hcomp := (hasDerivAt_binaryEntropy ht0 ht1).comp b hinv
  convert hcomp using 1
  · funext x; simp only [Function.comp_apply]
  · have h1t : 1 - t = Real.exp (ell / b) / (1 + Real.exp (ell / b)) := by
      dsimp only [t]; field_simp [(by linarith : (1 + Real.exp (ell / b)) ≠ 0)]; ring
    have hderiv_val : binaryEntropyDeriv ((1 + Real.exp (ell / b))⁻¹) = ell / (b * Real.log 2) := by
      change binaryEntropyDeriv t = _
      unfold binaryEntropyDeriv log2
      have hratio : (1 - t) / t = Real.exp (ell / b) := by
        rw [h1t]; dsimp only [t]; field_simp [(by linarith : (1 + Real.exp (ell / b)) ≠ 0)]
      rw [hratio, Real.log_exp]; ring
    rw [hderiv_val]
    have hexp_inv : Real.exp (-ell / b) = (Real.exp (ell / b))⁻¹ := by
      rw [← Real.exp_neg, neg_div]
    rw [hexp_inv]
    field_simp [hl2.ne', hb.ne', hpos_e.ne', (by linarith : (1 + Real.exp (ell / b)) ≠ 0),
      (by positivity : (1 + (Real.exp (ell / b))⁻¹) ≠ 0)]
    ring

/-- `K_d` is increasing on `(0, 1]` when `d ∈ (0, 1/2)`. -/
lemma Kd_mono {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) :
    MonotoneOn (Kd d) (Set.Ioc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
  · intro b hb; exact (hasDerivAt_Kd hb.1).continuousAt.continuousWithinAt
  · intro b hb; rw [interior_Ioc] at hb; exact (hasDerivAt_Kd hb.1).differentiableAt.differentiableWithinAt
  · intro b hb; rw [interior_Ioc] at hb
    rw [(hasDerivAt_Kd hb.1).deriv]
    have hpos : 0 < Real.exp ((binaryEntropyDeriv d / 2) * Real.log 2 / b) := Real.exp_pos _
    exact binaryEntropy_nonneg_unit (inv_nonneg.mpr (by linarith)) ((inv_le_one₀ (by linarith)).mpr (by linarith))

/-- Uniform tangent bound (eq:Kd_tangent): for every `ε > 0`, for all sufficiently small `d > 0`
and all `b ∈ [0, 1]`,
`K_d(b) ≤ K_d(1/2) + h(d)(b - 1/2) + (1 / ln 2 + ε) √d (1 - h(b))`. -/
lemma Kd_uniform_tangent {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ d ∈ Set.Ioo (0 : ℝ) δ, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      Kd d b ≤ Kd d (1 / 2) + binaryEntropy d * (b - 1 / 2) +
        (1 / Real.log 2 + ε) * d ^ (1 / 2 : ℝ) * (1 - binaryEntropy b) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- Choose `δ > 0` small enough so that `ℓ = (1/2) log((1-d)/d)` is huge!
  -- Specifically, we need:
  -- (1) `d < 1/4`, `ℓ > 16` (so `η = ℓ^(-1/2) < 1/4`, `1 - η > 3/4`)
  -- (2) `K_d''(b) ≤ (2 / ln 2) * ε * √d` on `(0, 1 - η]`:
  --     note `K_d''(b) ≤ (ell^2 / ln 2) * (1-η)^(-3) * exp(-√ell) * √(d/(1-d))`,
  --     and `exp(-√ell) ≤ 24 / (√ell)^6 = 24 / ell^3` (using `e^u ≥ u^6/720` or `e^u ≥ u^3/6` -> `ell^2 * exp(-√ell) ≤ 720 / ell`),
  -- (3) `(1 / ln 2) * √(1/(1-d)) / (1 - h(η)) ≤ 1 / ln 2 + ε`,
  -- (4) `(binaryEntropyDeriv d / 2) * d ≤ (1 / ln 2) * √d` (for `b = 0`).
  -- Let's use `Tendsto` to pick `δ` cleanly in 15 lines!
  have hell_tendsto : Filter.Tendsto (fun d : ℝ => (binaryEntropyDeriv d / 2) * Real.log 2)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    have h1 : Filter.Tendsto (fun d : ℝ => (1 - d) / d) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
      have hrew : (fun d : ℝ => (1 - d) / d) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun d => d⁻¹ - 1 := by
        filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
        field_simp [hd.ne']
      refine Filter.Tendsto.congr' hrew.symm ?_
      exact Filter.Tendsto.atTop_add tendsto_inv_nhdsGT_zero tendsto_const_nhds
    have h2 : Filter.Tendsto (fun d : ℝ => Real.log ((1 - d) / d) / 2)
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
      (Real.tendsto_log_atTop.comp h1).atTop_div_const (by norm_num)
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with d _
    unfold binaryEntropyDeriv log2; field_simp [hl2.ne']
  -- `η(d) = ℓ(d)^(-1/2) → 0+` as `d → 0+`:
  have heta_tendsto : Filter.Tendsto (fun d : ℝ => ((binaryEntropyDeriv d / 2) * Real.log 2) ^ (-(1 / 2 : ℝ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hell_tendsto
  -- `(1 / ln 2) * (1 - d)^(-1/2) / (1 - h(η(d))) → 1 / ln 2` as `d → 0+`:
  have hratio_tendsto : Filter.Tendsto
      (fun d : ℝ => (1 / Real.log 2) * (1 - d) ^ (-(1 / 2 : ℝ)) /
        (1 - binaryEntropy (((binaryEntropyDeriv d / 2) * Real.log 2) ^ (-(1 / 2 : ℝ)))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / Real.log 2)) := by
    have hnum : Filter.Tendsto (fun d : ℝ => (1 / Real.log 2) * (1 - d) ^ (-(1 / 2 : ℝ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / Real.log 2)) := by
      have h1 : Filter.Tendsto (fun d : ℝ => (1 - d) ^ (-(1 / 2 : ℝ)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 - (0 : ℝ)) ^ (-(1 / 2 : ℝ)))) :=
        ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num : (1 - (0 : ℝ)) ≠ 0))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using tendsto_const_nhds.mul h1
    have hden : Filter.Tendsto
        (fun d : ℝ => 1 - binaryEntropy (((binaryEntropyDeriv d / 2) * Real.log 2) ^ (-(1 / 2 : ℝ))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hbe := (continuous_binaryEntropy.tendsto 0).comp heta_tendsto
      simpa [binaryEntropy_zero] using tendsto_const_nhds.sub hbe
    have hdiv := hnum.div hden one_ne_zero
    rwa [div_one] at hdiv
  -- `(ell^2 / ln 2) * 4 * exp(-√ell) * (1 - d)^(-1/2) → 0` as `d → 0+`:
  have hcurv_tendsto : Filter.Tendsto
      (fun d : ℝ => let ell := (binaryEntropyDeriv d / 2) * Real.log 2
        (ell ^ 2 / Real.log 2) * 4 * Real.exp (-(ell ^ (1 / 2 : ℝ))) * (1 - d) ^ (-(1 / 2 : ℝ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hexp_lim : Filter.Tendsto (fun u : ℝ => u ^ 4 * Real.exp (-u)) Filter.atTop (nhds 0) := by
      have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4
      exact h
    have hsqrt : Filter.Tendsto (fun d : ℝ => ((binaryEntropyDeriv d / 2) * Real.log 2) ^ (1 / 2 : ℝ))
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hell_tendsto
    have hmain : Filter.Tendsto
        (fun d : ℝ => (((binaryEntropyDeriv d / 2) * Real.log 2) ^ (1 / 2 : ℝ)) ^ 4 *
          Real.exp (-(((binaryEntropyDeriv d / 2) * Real.log 2) ^ (1 / 2 : ℝ))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := hexp_lim.comp hsqrt
    have h1d : Filter.Tendsto (fun d : ℝ => (4 / Real.log 2) * (1 - d) ^ (-(1 / 2 : ℝ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 / Real.log 2)) := by
      have h1 : Filter.Tendsto (fun d : ℝ => (1 - d) ^ (-(1 / 2 : ℝ)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have h : Filter.Tendsto (fun d : ℝ => (1 - d) ^ (-(1 / 2 : ℝ)))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 - (0 : ℝ)) ^ (-(1 / 2 : ℝ)))) :=
          ((continuousAt_const.sub continuousAt_id).rpow_const
            (Or.inl (by norm_num : (1 - (0 : ℝ)) ≠ 0))).tendsto.mono_left nhdsWithin_le_nhds
        norm_num at h; exact h
      simpa using tendsto_const_nhds.mul h1
    have hprod := hmain.mul h1d
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hell_tendsto.eventually (Filter.eventually_gt_atTop 0)] with d hd
    have hsq4 : (((binaryEntropyDeriv d / 2) * Real.log 2) ^ (1 / 2 : ℝ)) ^ 4 =
        ((binaryEntropyDeriv d / 2) * Real.log 2) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le]; norm_num
    rw [hsq4]; ring
  -- Combine all eventual conditions into a single `δ > 0`:
  have hev : ∀ᶠ d in nhdsWithin 0 (Set.Ioi 0),
      d < 1 / 4 ∧
      16 < (binaryEntropyDeriv d / 2) * Real.log 2 ∧
      ((binaryEntropyDeriv d / 2) * Real.log 2) ^ (-(1 / 2 : ℝ)) < 1 / 4 ∧
      binaryEntropy (((binaryEntropyDeriv d / 2) * Real.log 2) ^ (-(1 / 2 : ℝ))) < 1 / 2 ∧
      (1 / Real.log 2) * (1 - d) ^ (-(1 / 2 : ℝ)) /
        (1 - binaryEntropy (((binaryEntropyDeriv d / 2) * Real.log 2) ^ (-(1 / 2 : ℝ)))) ≤ 1 / Real.log 2 + ε ∧
      (let ell := (binaryEntropyDeriv d / 2) * Real.log 2
       (ell ^ 2 / Real.log 2) * 4 * Real.exp (-(ell ^ (1 / 2 : ℝ))) * (1 - d) ^ (-(1 / 2 : ℝ)) ≤
        (4 / Real.log 2) * (1 / Real.log 2 + ε)) ∧
      (binaryEntropyDeriv d / 2) * d ≤ (1 / Real.log 2) * d ^ (1 / 2 : ℝ) := by
    have hbd0 : ∀ᶠ d in nhdsWithin 0 (Set.Ioi 0),
        (binaryEntropyDeriv d / 2) * d ≤ (1 / Real.log 2) * d ^ (1 / 2 : ℝ) := by
      -- Since `binaryEntropyDeriv d / 2 ≤ log2 (1/d) / 2 ≤ 4 d^(-1/4)`, `(h'(d)/2) * d ≤ 4 d^(3/4) ≤ d^(1/2) / ln 2`!
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 10000)] with d hd
      have h1 : binaryEntropyDeriv d / 2 ≤ 4 * d ^ (-(1 / 4 : ℝ)) := by
        unfold binaryEntropyDeriv log2
        have h1d : 0 < 1 - d := by linarith [hd.2]
        have hlog1 : Real.log ((1 - d) / d) ≤ Real.log (1 / d) :=
          Real.log_le_log (div_pos h1d hd.1) (div_le_div_of_nonneg_right (by linarith [hd.1]) hd.1.le)
        have hlog2 : Real.log (d ^ (-(1 / 4 : ℝ))) ≤ d ^ (-(1 / 4 : ℝ)) - 1 :=
          Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hd.1 _)
        rw [Real.log_rpow hd.1] at hlog2
        rw [one_div, Real.log_inv] at hlog1
        have hl2_gt : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), div_le_iff₀ hl2]
        nlinarith [Real.rpow_pos_of_pos hd.1 (-(1 / 4 : ℝ))]
      have hd14 : d ^ (1 / 4 : ℝ) ≤ 1 / 10 := by
        have hsq : (d ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = d := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hd.1.le]; norm_num
        exact le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by norm_num)
          (by rw [hsq]; linarith [hd.2, show (1 / 10000 : ℝ) ≤ (1 / 10 : ℝ) ^ (4 : ℕ) by norm_num])
      have hmul : d ^ (-(1 / 4 : ℝ)) * d = d ^ (3 / 4 : ℝ) := by
        conv_lhs => rhs; rw [← Real.rpow_one d]
        rw [← Real.rpow_add hd.1]; norm_num
      have hmul2 : d ^ (3 / 4 : ℝ) = d ^ (1 / 4 : ℝ) * d ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hd.1]; norm_num
      have hl2_lt : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
      have hconst : (4 : ℝ) / 10 ≤ 1 / Real.log 2 := by rw [le_div_iff₀ hl2]; linarith
      calc (binaryEntropyDeriv d / 2) * d
          ≤ (4 * d ^ (-(1 / 4 : ℝ))) * d := mul_le_mul_of_nonneg_right h1 hd.1.le
        _ = 4 * (d ^ (-(1 / 4 : ℝ)) * d) := by ring
        _ = 4 * (d ^ (1 / 4 : ℝ) * d ^ (1 / 2 : ℝ)) := by rw [hmul, hmul2]
        _ ≤ (4 / 10) * d ^ (1 / 2 : ℝ) := by nlinarith [Real.rpow_nonneg hd.1.le (1 / 2 : ℝ)]
        _ ≤ (1 / Real.log 2) * d ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hd.1.le _)
    filter_upwards [
      Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4),
      hell_tendsto.eventually (Filter.eventually_gt_atTop 16),
      heta_tendsto.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      ((continuous_binaryEntropy.tendsto 0).comp heta_tendsto).eventually
        (by rw [binaryEntropy_zero]; exact Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hratio_tendsto.eventually (Iic_mem_nhds (by linarith : 1 / Real.log 2 < 1 / Real.log 2 + ε)),
      hcurv_tendsto.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < (4 / Real.log 2) * (1 / Real.log 2 + ε))),
      hbd0] with d h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1.2, h2, h3, h4, h5, h6, h7⟩
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ, hspec⟩ := hev
  refine ⟨δ, hδ, fun d hd b hb => ?_⟩
  have hmem : d ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi (0 : ℝ) :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hd.1]; exact hd.2, hd.1⟩
  obtain ⟨hd14, hell16, heta14, hbe_eta, hratio, hcurv, hbd0⟩ := hspec hmem
  set ell : ℝ := (binaryEntropyDeriv d / 2) * Real.log 2
  set η : ℝ := ell ^ (-(1 / 2 : ℝ))
  have hell_pos : 0 < ell := by linarith
  have h1d : 0 < 1 - d := by linarith
  have heta_pos : 0 < η := Real.rpow_pos_of_pos hell_pos _
  -- Case 0: `b = 0`.
  by_cases hb0 : b = 0
  · subst hb0
    rw [Kd, if_pos rfl, binaryEntropy_zero, sub_zero, mul_one]
    rw [Kd_half hd.1 (by linarith)]
    have : 0 ≤ ε * d ^ (1 / 2 : ℝ) := mul_nonneg hε.le (Real.rpow_nonneg hd.1.le _)
    linarith
  have hb_pos : 0 < b := lt_of_le_of_ne hb.1 (Ne.symm hb0)
  -- Case 1: `b ≤ 1 - η`.
  by_cases hb_le : b ≤ 1 - η
  · -- Uniform upper bound on `K_d''(x)` for `x ∈ (0, 1 - η]`:
    set M : ℝ := (4 / Real.log 2) * (1 / Real.log 2 + ε) * d ^ (1 / 2 : ℝ)
    have hK2_le : ∀ x ∈ Set.Ioc (0 : ℝ) (1 - η),
        ell ^ 2 * Real.exp (-ell / x) / (Real.log 2 * x ^ 3 * (1 + Real.exp (-ell / x)) ^ 2) ≤ M := by
      intro x hx
      have hx_pos : 0 < x := hx.1
      have h1e_ge1 : 1 ≤ (1 + Real.exp (-ell / x)) ^ 2 := by
        have := Real.exp_pos (-ell / x); nlinarith
      -- `x ↦ x^(-3) * exp(-ell / x)` is increasing on `(0, 1]` since `ell > 3`:
      have hmono_aux : MonotoneOn (fun y : ℝ => Real.exp (-ell / y) / y ^ 3) (Set.Ioc 0 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
        · intro y hy
          exact ((Real.continuous_exp.continuousAt.comp (continuousAt_const.div continuousAt_id hy.1.ne')).div
            (continuousAt_id.pow 3) (pow_ne_zero 3 hy.1.ne')).continuousWithinAt
        · intro y hy
          rw [interior_Ioc] at hy
          have hdiv : HasDerivAt (fun z : ℝ => -ell / z) (ell / y ^ 2) y := by
            have h := (hasDerivAt_inv hy.1.ne').const_mul (-ell)
            convert h using 1
            · funext z; ring
            · ring
          have hexp : HasDerivAt (fun z : ℝ => Real.exp (-ell / z)) (Real.exp (-ell / y) * (ell / y ^ 2)) y := by
            convert (Real.hasDerivAt_exp (-ell / y)).comp y hdiv using 1
            funext z; simp only [Function.comp_apply]
          have hd := hexp.div (hasDerivAt_pow 3 y) (pow_ne_zero 3 hy.1.ne')
          exact hd.differentiableAt.differentiableWithinAt
        · intro y hy
          rw [interior_Ioc] at hy
          have hdiv : HasDerivAt (fun z : ℝ => -ell / z) (ell / y ^ 2) y := by
            have h := (hasDerivAt_inv hy.1.ne').const_mul (-ell)
            convert h using 1
            · funext z; ring
            · ring
          have hexp : HasDerivAt (fun z : ℝ => Real.exp (-ell / z)) (Real.exp (-ell / y) * (ell / y ^ 2)) y := by
            convert (Real.hasDerivAt_exp (-ell / y)).comp y hdiv using 1
            funext z; simp only [Function.comp_apply]
          have hd := hexp.div (hasDerivAt_pow 3 y) (pow_ne_zero 3 hy.1.ne')
          have hderiv : deriv (fun z : ℝ => Real.exp (-ell / z) / z ^ 3) y =
              (Real.exp (-ell / y) * (ell / y ^ 2) * y ^ 3 - Real.exp (-ell / y) * ((3 : ℕ) * y ^ (3 - 1))) /
                (y ^ 3) ^ 2 := hd.deriv
          rw [hderiv]
          have hrew : (Real.exp (-ell / y) * (ell / y ^ 2) * y ^ 3 - Real.exp (-ell / y) * ((3 : ℕ) * y ^ (3 - 1))) /
              (y ^ 3) ^ 2 = Real.exp (-ell / y) * (ell - 3 * y) / y ^ 5 := by
            push_cast; field_simp [hy.1.ne']
          rw [hrew]
          exact div_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith [hy.2])) (pow_nonneg hy.1.le 5)
      have hx_le1 : x ≤ 1 := hx.2.trans (by linarith)
      have h1eta_pos : 0 < 1 - η := by linarith
      have hmono_val := hmono_aux ⟨hx_pos, hx_le1⟩ ⟨h1eta_pos, by linarith⟩ hx.2
      have h1eta_cub : 1 / (1 - η) ^ 3 ≤ 4 := by
        rw [div_le_iff₀ (pow_pos h1eta_pos 3)]
        have : (3 / 4 : ℝ) ≤ 1 - η := by linarith
        nlinarith [sq_nonneg (1 - η)]
      have hexp_split : Real.exp (-ell / (1 - η)) ≤ Real.exp (-(ell ^ (1 / 2 : ℝ))) * Real.exp (-ell) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h1 : -ell / (1 - η) = -ell - ell * η / (1 - η) := by field_simp [h1eta_pos.ne']; ring
        have h2 : ell * η = ell ^ (1 / 2 : ℝ) := by
          dsimp only [η]
          conv_lhs => lhs; rw [← Real.rpow_one ell]
          rw [← Real.rpow_add hell_pos]; norm_num
        have h3 : ell ^ (1 / 2 : ℝ) ≤ ell * η / (1 - η) := by
          rw [h2, le_div_iff₀ h1eta_pos]
          nlinarith [Real.rpow_pos_of_pos hell_pos (1 / 2 : ℝ)]
        linarith
      have hexp_ell : Real.exp (-ell) = d ^ (1 / 2 : ℝ) * (1 - d) ^ (-(1 / 2 : ℝ)) := by
        have h1 : -ell = (1 / 2) * Real.log (d / (1 - d)) := by
          dsimp only [ell]; unfold binaryEntropyDeriv log2
          rw [Real.log_div h1d.ne' hd.1.ne', Real.log_div hd.1.ne' h1d.ne']
          field_simp [hl2.ne']; ring
        rw [h1, mul_comm, ← Real.rpow_def_of_pos (div_pos hd.1 h1d), Real.div_rpow hd.1.le h1d.le,
          div_eq_mul_inv, ← Real.rpow_neg h1d.le]
      calc ell ^ 2 * Real.exp (-ell / x) / (Real.log 2 * x ^ 3 * (1 + Real.exp (-ell / x)) ^ 2)
          ≤ ell ^ 2 * Real.exp (-ell / x) / (Real.log 2 * x ^ 3 * 1) := by
              apply div_le_div_of_nonneg_left (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_left h1e_ge1 (by positivity)
        _ = (ell ^ 2 / Real.log 2) * (Real.exp (-ell / x) / x ^ 3) := by ring
        _ ≤ (ell ^ 2 / Real.log 2) * (Real.exp (-ell / (1 - η)) / (1 - η) ^ 3) :=
              mul_le_mul_of_nonneg_left hmono_val (by positivity)
        _ ≤ (ell ^ 2 / Real.log 2) * (4 * Real.exp (-ell / (1 - η))) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rw [div_eq_mul_inv, mul_comm]
              exact mul_le_mul_of_nonneg_right (by simpa [one_div] using h1eta_cub) (Real.exp_pos _).le
        _ ≤ (ell ^ 2 / Real.log 2) * (4 * (Real.exp (-(ell ^ (1 / 2 : ℝ))) * (d ^ (1 / 2 : ℝ) * (1 - d) ^ (-(1 / 2 : ℝ))))) := by
              rw [← hexp_ell]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_split (by norm_num)) (by positivity)
        _ = ((ell ^ 2 / Real.log 2) * 4 * Real.exp (-(ell ^ (1 / 2 : ℝ))) * (1 - d) ^ (-(1 / 2 : ℝ))) * d ^ (1 / 2 : ℝ) := by ring
        _ ≤ M := mul_le_mul_of_nonneg_right hcurv (Real.rpow_nonneg hd.1.le _)
    -- Integrate `K_d''(x) ≤ M` twice from `1/2` to `b`!
    -- Let `Φ(x) = K_d(1/2) + h(d)(x - 1/2) + (M/2)(x - 1/2)^2 - K_d(x)`.
    let Φ : ℝ → ℝ := fun x => Kd d (1 / 2) + binaryEntropy d * (x - 1 / 2) + (M / 2) * (x - 1 / 2) ^ 2 - Kd d x
    let Φ' : ℝ → ℝ := fun x => binaryEntropy d + M * (x - 1 / 2) - binaryEntropy ((1 + Real.exp (ell / x))⁻¹)
    have hΦ'_mono : MonotoneOn Φ' (Set.Ioc 0 (1 - η)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 (1 - η))
      · intro x hx
        have h1 := hasDerivAt_Kd_deriv (d := d) hx.1
        exact ((continuousAt_const.add (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))).sub
          h1.continuousAt).continuousWithinAt
      · intro x hx; rw [interior_Ioc] at hx
        have hd1' : HasDerivAt Φ' (M - ell ^ 2 * Real.exp (-ell / x) / (Real.log 2 * x ^ 3 * (1 + Real.exp (-ell / x)) ^ 2)) x := by
          have hlin : HasDerivAt (fun y : ℝ => binaryEntropy d + M * (y - 1 / 2)) M x := by
            simpa using (((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).const_mul M).const_add (binaryEntropy d)
          exact hlin.sub (hasDerivAt_Kd_deriv hx.1)
        exact hd1'.differentiableAt.differentiableWithinAt
      · intro x hx; rw [interior_Ioc] at hx
        have hd1' : HasDerivAt Φ' (M - ell ^ 2 * Real.exp (-ell / x) / (Real.log 2 * x ^ 3 * (1 + Real.exp (-ell / x)) ^ 2)) x := by
          have hlin : HasDerivAt (fun y : ℝ => binaryEntropy d + M * (y - 1 / 2)) M x := by
            simpa using (((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).const_mul M).const_add (binaryEntropy d)
          exact hlin.sub (hasDerivAt_Kd_deriv hx.1)
        rw [hd1'.deriv]
        linarith [hK2_le x ⟨hx.1, hx.2.le⟩]
    have hΦ'_half : Φ' (1 / 2) = 0 := by
      dsimp only [Φ']
      have harg : (1 + Real.exp (ell / (1 / 2)))⁻¹ = d := by
        have h2ell : ell / (1 / 2) = Real.log ((1 - d) / d) := by
          dsimp only [ell]; unfold binaryEntropyDeriv log2; field_simp [hl2.ne']
        rw [h2ell, Real.exp_log (div_pos h1d hd.1)]
        field_simp [hd.1.ne']; ring
      rw [harg]; ring
    have hΦ_deriv : ∀ x > 0, HasDerivAt Φ (Φ' x) x := fun x hx => by
      have h1 : HasDerivAt (fun y : ℝ => Kd d (1 / 2) + binaryEntropy d * (y - 1 / 2)) (binaryEntropy d) x := by
        simpa using (((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).const_mul (binaryEntropy d)).const_add (Kd d (1 / 2))
      have h2 : HasDerivAt (fun y : ℝ => (M / 2) * (y - 1 / 2) ^ 2) (M * (x - 1 / 2)) x := by
        have hlin : HasDerivAt (fun y : ℝ => y - 1 / 2) 1 x := (hasDerivAt_id x).sub_const (1 / 2 : ℝ)
        have hsq : HasDerivAt (fun y : ℝ => (y - 1 / 2) ^ 2) (2 * (x - 1 / 2)) x := by
          convert hlin.mul hlin using 1
          · funext y; simp only [Pi.mul_apply]; ring
          · ring
        convert hsq.const_mul (M / 2) using 1; ring
      exact (h1.add h2).sub (hasDerivAt_Kd hx)
    have hΦ_half : Φ (1 / 2) = 0 := by simp [Φ]
    have hΦ_nn : 0 ≤ Φ b := by
      rcases le_total b (1 / 2) with hble | hbge
      · have hanti : AntitoneOn Φ (Set.Ioc 0 (1 / 2)) := by
          apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 (1 / 2))
          · intro x hx; exact (hΦ_deriv x hx.1).continuousAt.continuousWithinAt
          · intro x hx; rw [interior_Ioc] at hx; exact (hΦ_deriv x hx.1).differentiableAt.differentiableWithinAt
          · intro x hx; rw [interior_Ioc] at hx; rw [(hΦ_deriv x hx.1).deriv]
            rw [← hΦ'_half]
            exact hΦ'_mono ⟨hx.1, hx.2.le.trans (by linarith)⟩ ⟨by norm_num, by linarith⟩ hx.2.le
        rw [← hΦ_half]
        exact hanti ⟨hb_pos, hble⟩ ⟨by norm_num, le_rfl⟩ hble
      · have hmono : MonotoneOn Φ (Set.Icc (1 / 2) (1 - η)) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc (1 / 2) (1 - η))
          · intro x hx; exact (hΦ_deriv x (by linarith [hx.1])).continuousAt.continuousWithinAt
          · intro x hx; rw [interior_Icc] at hx; exact (hΦ_deriv x (by linarith [hx.1])).differentiableAt.differentiableWithinAt
          · intro x hx; rw [interior_Icc] at hx; rw [(hΦ_deriv x (by linarith [hx.1])).deriv]
            rw [← hΦ'_half]
            exact hΦ'_mono ⟨by norm_num, by linarith⟩ ⟨by linarith [hx.1], hx.2.le⟩ hx.1.le
        rw [← hΦ_half]
        exact hmono ⟨le_rfl, by linarith⟩ ⟨hbge, hb_le⟩ hbge
    -- Convert `(M / 2) * (b - 1/2)^2` to `(1 / ln 2 + ε) * √d * (1 - h(b))` via `one_sub_binaryEntropy_ge_quad`!
    have hq := one_sub_binaryEntropy_ge_quad hb.1 hb.2
    have hM2 : (M / 2) * (b - 1 / 2) ^ 2 ≤ (1 / Real.log 2 + ε) * d ^ (1 / 2 : ℝ) * (1 - binaryEntropy b) := by
      have heq : (M / 2) * (b - 1 / 2) ^ 2 =
          (1 / Real.log 2 + ε) * d ^ (1 / 2 : ℝ) * ((2 / Real.log 2) * (b - 1 / 2) ^ 2) := by
        dsimp only [M]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hq (mul_nonneg (by positivity) (Real.rpow_nonneg hd.1.le _))
    dsimp only [Φ] at hΦ_nn
    linarith
  · -- Case 2: `1 - η < b ≤ 1`.
    push Not at hb_le
    -- `K_d(b) ≤ K_d(1) ≤ exp(-ell) / ln 2 = (1 / ln 2) * (1 - d)^(-1/2) * √d`:
    have hKd_le : Kd d b ≤ (1 / Real.log 2) * (1 - d) ^ (-(1 / 2 : ℝ)) * d ^ (1 / 2 : ℝ) := by
      have h1 : Kd d b ≤ Kd d 1 := Kd_mono hd.1 (by linarith) ⟨hb_pos, hb.2⟩ ⟨by norm_num, le_rfl⟩ hb.2
      rw [Kd_eq_exp_form zero_lt_one, one_mul, div_one] at h1
      have hlog : Real.log (1 + Real.exp (-ell)) ≤ Real.exp (-ell) := by
        have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.exp (-ell)); linarith
      have hexp_ell : Real.exp (-ell) = d ^ (1 / 2 : ℝ) * (1 - d) ^ (-(1 / 2 : ℝ)) := by
        have h1' : -ell = (1 / 2) * Real.log (d / (1 - d)) := by
          dsimp only [ell]; unfold binaryEntropyDeriv log2
          rw [Real.log_div h1d.ne' hd.1.ne', Real.log_div hd.1.ne' h1d.ne']
          field_simp [hl2.ne']; ring
        rw [h1', mul_comm, ← Real.rpow_def_of_pos (div_pos hd.1 h1d), Real.div_rpow hd.1.le h1d.le,
          div_eq_mul_inv, ← Real.rpow_neg h1d.le]
      calc Kd d b ≤ Real.log (1 + Real.exp (-ell)) / Real.log 2 := h1
        _ ≤ Real.exp (-ell) / Real.log 2 := div_le_div_of_nonneg_right hlog hl2.le
        _ = (1 / Real.log 2) * (1 - d) ^ (-(1 / 2 : ℝ)) * d ^ (1 / 2 : ℝ) := by rw [hexp_ell]; ring
    -- `binaryEntropy` is antitone on `[1/2, 1]`, so `1 - h(b) ≥ 1 - h(1 - η) = 1 - h(η)`:
    have h1hb_ge : 1 - binaryEntropy η ≤ 1 - binaryEntropy b := by
      have hanti : AntitoneOn binaryEntropy (Set.Icc (1 / 2) 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc (1 / 2) 1) continuous_binaryEntropy.continuousOn
        · intro x hx; rw [interior_Icc] at hx
          exact (hasDerivAt_binaryEntropy (by linarith [hx.1]) hx.2).differentiableAt.differentiableWithinAt
        · intro x hx; rw [interior_Icc] at hx
          rw [(hasDerivAt_binaryEntropy (by linarith [hx.1]) hx.2).deriv]
          unfold binaryEntropyDeriv log2
          exact div_nonpos_of_nonpos_of_nonneg
            (Real.log_nonpos (div_nonneg (by linarith [hx.2]) (by linarith [hx.1]))
              ((div_le_one (by linarith [hx.1])).mpr (by linarith [hx.1]))) hl2.le
      have hle := hanti ⟨by linarith, by linarith⟩ ⟨by linarith, hb.2⟩ hb_le.le
      rw [← binaryEntropy_symm η] at hle
      linarith
    have h1eta_pos : 0 < 1 - binaryEntropy η := by linarith
    have hKd_term : Kd d b ≤ (1 / Real.log 2 + ε) * d ^ (1 / 2 : ℝ) * (1 - binaryEntropy b) := by
      have h1 : (1 / Real.log 2) * (1 - d) ^ (-(1 / 2 : ℝ)) ≤
          (1 / Real.log 2 + ε) * (1 - binaryEntropy η) := (div_le_iff₀ h1eta_pos).mp hratio
      calc Kd d b ≤ (1 / Real.log 2) * (1 - d) ^ (-(1 / 2 : ℝ)) * d ^ (1 / 2 : ℝ) := hKd_le
        _ ≤ ((1 / Real.log 2 + ε) * (1 - binaryEntropy η)) * d ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hd.1.le _)
        _ = (1 / Real.log 2 + ε) * d ^ (1 / 2 : ℝ) * (1 - binaryEntropy η) := by ring
        _ ≤ (1 / Real.log 2 + ε) * d ^ (1 / 2 : ℝ) * (1 - binaryEntropy b) :=
              mul_le_mul_of_nonneg_left h1hb_ge (mul_nonneg (by positivity) (Real.rpow_nonneg hd.1.le _))
    have hbase_nn : 0 ≤ Kd d (1 / 2) + binaryEntropy d * (b - 1 / 2) := by
      have h1 : 0 ≤ Kd d (1 / 2) := Kd_nonneg (by norm_num)
      have h2 : 0 ≤ binaryEntropy d := binaryEntropy_nonneg_unit hd.1.le (by linarith)
      have h3 : 0 ≤ b - 1 / 2 := by linarith
      nlinarith
    linarith

/-! ### Section 2: Pointwise and Expected Leakage Remainder for `rho1` -/

/-- Elementary inequality: `-(1 - u) * log(1 - u) ≤ u` for all `u ∈ [0, 1)`. -/
lemma neg_one_sub_mul_log_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    -(1 - u) * Real.log (1 - u) ≤ u := by
  let f : ℝ → ℝ := fun x => x + (1 - x) * Real.log (1 - x)
  suffices h : 0 ≤ f u by dsimp only [f] at h; linarith
  have hmono : MonotoneOn f (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · intro x hx
      have h1x : 0 < 1 - x := sub_pos.mpr hx.2
      exact (continuousAt_id.add ((continuousAt_const.sub continuousAt_id).mul
        ((Real.continuousAt_log h1x.ne').comp (continuousAt_const.sub continuousAt_id)))).continuousWithinAt
    · intro x hx; rw [interior_Ico] at hx
      have h1x : 0 < 1 - x := sub_pos.mpr hx.2
      have hlin : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
      have hd : HasDerivAt f (-Real.log (1 - x)) x := by
        have hlog1 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((1 - x)⁻¹ * (-1)) x := by
          convert (Real.hasDerivAt_log h1x.ne').comp x hlin using 1
          funext y; rfl
        have h := (hasDerivAt_id x).add (hlin.mul hlog1)
        convert h using 1
        · funext y; rfl
        · field_simp [h1x.ne']; ring
      exact hd.differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Ico] at hx
      have h1x : 0 < 1 - x := sub_pos.mpr hx.2
      have hlin : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
      have hd : HasDerivAt f (-Real.log (1 - x)) x := by
        have hlog1 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((1 - x)⁻¹ * (-1)) x := by
          convert (Real.hasDerivAt_log h1x.ne').comp x hlin using 1
          funext y; rfl
        have h := (hasDerivAt_id x).add (hlin.mul hlog1)
        convert h using 1
        · funext y; rfl
        · field_simp [h1x.ne']; ring
      rw [hd.deriv]
      linarith [Real.log_nonpos h1x.le (by linarith [hx.1])]
  have hf0 : f 0 = 0 := by simp [f]
  rw [← hf0]
  exact hmono ⟨le_rfl, zero_lt_one⟩ ⟨hu0, hu1⟩ hu0

/-- `binaryEntropy t ≤ t * log₂(e / t)` for all `t ∈ (0, 1)`. -/
lemma binaryEntropy_le_mul_log2_e_div {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    binaryEntropy t ≤ t * log2 (Real.exp 1 / t) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  unfold binaryEntropy negPLogP log2
  simp only [not_le.mpr ht0, not_le.mpr h1t, ↓reduceIte]
  rw [Real.log_div (Real.exp_pos 1).ne' ht0.ne', Real.log_exp]
  have h := neg_one_sub_mul_log_le ht0.le ht1
  have hdiv : -(1 - t) * (Real.log (1 - t) / Real.log 2) ≤ t / Real.log 2 := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h hl2.le
  linarith [show t * ((1 - Real.log t) / Real.log 2) = -t * (Real.log t / Real.log 2) + t / Real.log 2 by ring]

/-- Pointwise comparison `b * h(t) ≤ rho1 (1 - t) b` for all `t, b ∈ [0, 1]`. -/
lemma bh_le_rho1 {t b : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    b * binaryEntropy t ≤ rho1 (1 - t) b := by
  unfold rho1
  dsimp only
  rw [binaryEntropy_symm t, show 1 - (1 - t) = t by ring]
  set p := hwCrossover (1 - t) b
  have hp0 : 0 ≤ p := by
    dsimp only [p, hwCrossover]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hb1))
      (add_nonneg (mul_nonneg (by linarith) hb0) (mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hb1)))
  have hp1 : p ≤ 1 := by
    dsimp only [p, hwCrossover]
    by_cases hden : (1 - (1 - t)) * b + (1 - t) * (1 - b) = 0
    · rw [hden, div_zero]; exact zero_le_one
    · have hpos : 0 < (1 - (1 - t)) * b + (1 - t) * (1 - b) :=
        lt_of_le_of_ne (add_nonneg (mul_nonneg (by linarith) hb0) (mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hb1)))
          (Ne.symm hden)
      rw [div_le_one hpos]; nlinarith
  have hconc := concaveOn_binaryEntropy.2 ⟨le_rfl, zero_le_one⟩ ⟨sub_nonneg.mpr hp1, by linarith⟩
    (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [smul_eq_mul, binaryEntropy_zero, mul_zero, zero_add] at hconc
  rw [← binaryEntropy_symm p] at hconc
  nlinarith

/-- Pointwise leakage excess bound (eq:hw_diff_bound):
`rho1 (1 - t) b - b * h(t) ≤ (t² / (1 - t)) * log₂(e / t)` for `t ∈ (0, 1)`, `b ∈ [0, 1]`. -/
lemma rho1_sub_bh_le {t b : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    rho1 (1 - t) b - b * binaryEntropy t ≤ (t ^ 2 / (1 - t)) * log2 (Real.exp 1 / t) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold rho1
  dsimp only
  rw [binaryEntropy_symm t, show 1 - (1 - t) = t by ring]
  set p := hwCrossover (1 - t) b
  set γ := 1 - p
  have hden : (1 - (1 - t)) * b + (1 - t) * (1 - b) = t * b + (1 - t) * (1 - b) := by ring
  have hden_pos : 0 < t * b + (1 - t) * (1 - b) := by
    by_cases hb : b = 0
    · subst hb; nlinarith
    · have hb' : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb)
      nlinarith
  have hγ_eq : γ = t * b / (t * b + (1 - t) * (1 - b)) := by
    dsimp only [γ, p, hwCrossover]; rw [hden]; field_simp [hden_pos.ne']; ring
  have hγ0 : 0 ≤ γ := by rw [hγ_eq]; positivity
  have hγ1 : γ ≤ 1 := by rw [hγ_eq, div_le_one hden_pos]; nlinarith
  have hgoal_rew : b * binaryEntropy (1 - t) + (1 - b) * (binaryEntropy (t * γ) - t * binaryEntropy p) - b * binaryEntropy (1 - t) =
      (1 - b) * (binaryEntropy (t * γ) - t * binaryEntropy γ) := by
    have hp_eq : binaryEntropy p = binaryEntropy γ := by dsimp only [γ]; exact binaryEntropy_symm p
    rw [hp_eq]; ring
  change b * binaryEntropy (1 - t) + (1 - b) * (binaryEntropy (t * γ) - t * binaryEntropy p) - b * binaryEntropy (1 - t) ≤ _
  rw [hgoal_rew]
  -- Show `h(t * γ) - t * h(γ) ≤ t * γ * log₂(e / t)`:
  have hcore : binaryEntropy (t * γ) - t * binaryEntropy γ ≤ t * γ * log2 (Real.exp 1 / t) := by
    by_cases hγz : γ = 0
    · rw [hγz]; simp [binaryEntropy_zero]
    have hγ_pos : 0 < γ := lt_of_le_of_ne hγ0 (Ne.symm hγz)
    have htγ_pos : 0 < t * γ := mul_pos ht0 hγ_pos
    have htγ_lt1 : t * γ < 1 := by nlinarith
    have h1tγ : 0 < 1 - t * γ := sub_pos.mpr htγ_lt1
    have hlog_e : log2 (Real.exp 1 / t) = (1 - Real.log t) / Real.log 2 := by
      unfold log2; rw [Real.log_div (Real.exp_pos 1).ne' ht0.ne', Real.log_exp]
    rw [hlog_e]
    unfold binaryEntropy negPLogP log2
    simp only [not_le.mpr htγ_pos, not_le.mpr h1tγ, not_le.mpr hγ_pos, ↓reduceIte]
    rw [Real.log_mul ht0.ne' hγ_pos.ne']
    have hterm2 : -(1 - t * γ) * (Real.log (1 - t * γ) / Real.log 2) ≤ t * γ / Real.log 2 := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (neg_one_sub_mul_log_le htγ_pos.le htγ_lt1) hl2.le
    have hterm3 : 0 ≤ (if 1 - γ ≤ 0 then 0 else -(1 - γ) * (Real.log (1 - γ) / Real.log 2)) := by
      split_ifs with h
      · exact le_rfl
      · push Not at h
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
          (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos h.le (by linarith)) hl2.le)
    nlinarith [show -((t * γ) * ((Real.log t + Real.log γ) / Real.log 2)) + t * γ / Real.log 2 -
      t * (-γ * (Real.log γ / Real.log 2)) = t * γ * ((1 - Real.log t) / Real.log 2) by ring]
  -- Multiply by `1 - b` and use `(1 - b) * γ ≤ t / (1 - t)`:
  have h1bγ : (1 - b) * γ ≤ t / (1 - t) := by
    rw [hγ_eq, le_div_iff₀ (sub_pos.mpr ht1)]
    have h1 : (1 - b) * (t * b / (t * b + (1 - t) * (1 - b))) * (1 - t) =
        t * (b * ((1 - t) * (1 - b)) / (t * b + (1 - t) * (1 - b))) := by ring
    rw [h1]
    have h2 : (1 - t) * (1 - b) ≤ t * b + (1 - t) * (1 - b) := by nlinarith
    have h3 : (1 - t) * (1 - b) / (t * b + (1 - t) * (1 - b)) ≤ 1 := (div_le_one hden_pos).mpr h2
    have h4 : b * ((1 - t) * (1 - b) / (t * b + (1 - t) * (1 - b))) ≤ 1 := by nlinarith
    have h5 : b * ((1 - t) * (1 - b)) / (t * b + (1 - t) * (1 - b)) =
        b * ((1 - t) * (1 - b) / (t * b + (1 - t) * (1 - b))) := by ring
    nlinarith
  have hlog_nn : 0 ≤ log2 (Real.exp 1 / t) := by
    unfold log2
    have hgt1 : 1 ≤ Real.exp 1 / t := (one_le_div ht0).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
    exact div_nonneg (Real.log_nonneg hgt1) hl2.le
  calc (1 - b) * (binaryEntropy (t * γ) - t * binaryEntropy γ)
      ≤ (1 - b) * (t * γ * log2 (Real.exp 1 / t)) := mul_le_mul_of_nonneg_left hcore (sub_nonneg.mpr hb1)
    _ = ((1 - b) * γ) * (t * log2 (Real.exp 1 / t)) := by ring
    _ ≤ (t / (1 - t)) * (t * log2 (Real.exp 1 / t)) :=
          mul_le_mul_of_nonneg_right h1bγ (mul_nonneg ht0.le hlog_nn)
    _ = (t ^ 2 / (1 - t)) * log2 (Real.exp 1 / t) := by ring

/-- `x ↦ x * log₂(e / x)` is monotone on `(0, 1]`. -/
private lemma mul_log2_e_div_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    x * log2 (Real.exp 1 / x) ≤ y * log2 (Real.exp 1 / y) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold log2
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hl2.le
  have hmono : MonotoneOn (fun z : ℝ => z * Real.log (Real.exp 1 / z)) (Set.Ioc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
    · intro z hz
      exact (continuousAt_id.mul ((Real.continuousAt_log (div_pos (Real.exp_pos 1) hz.1).ne').comp
        (continuousAt_const.div continuousAt_id hz.1.ne'))).continuousWithinAt
    · intro z hz; rw [interior_Ioc] at hz
      have hd1 : HasDerivAt (fun w : ℝ => w * Real.log (Real.exp 1 / w)) (-Real.log z) z := by
        have heq : (fun w : ℝ => w * Real.log (Real.exp 1 / w)) =ᶠ[nhds z] fun w => w - w * Real.log w := by
          filter_upwards [Ioi_mem_nhds hz.1] with w hw
          rw [Real.log_div (Real.exp_pos 1).ne' hw.ne', Real.log_exp]; ring
        refine (HasDerivAt.congr_of_eventuallyEq ?_ heq)
        have h := (hasDerivAt_id z).sub ((hasDerivAt_id z).mul (Real.hasDerivAt_log hz.1.ne'))
        convert h using 1
        · funext w; rfl
        · dsimp only [id_eq]; field_simp [hz.1.ne']; ring
      exact hd1.differentiableAt.differentiableWithinAt
    · intro z hz; rw [interior_Ioc] at hz
      have hd1 : HasDerivAt (fun w : ℝ => w * Real.log (Real.exp 1 / w)) (-Real.log z) z := by
        have heq : (fun w : ℝ => w * Real.log (Real.exp 1 / w)) =ᶠ[nhds z] fun w => w - w * Real.log w := by
          filter_upwards [Ioi_mem_nhds hz.1] with w hw
          rw [Real.log_div (Real.exp_pos 1).ne' hw.ne', Real.log_exp]; ring
        refine (HasDerivAt.congr_of_eventuallyEq ?_ heq)
        have h := (hasDerivAt_id z).sub ((hasDerivAt_id z).mul (Real.hasDerivAt_log hz.1.ne'))
        convert h using 1
        · funext w; rfl
        · dsimp only [id_eq]; field_simp [hz.1.ne']; ring
      rw [hd1.deriv]; linarith [Real.log_nonpos hz.1.le hz.2.le]
  exact hmono ⟨hx, hxy.trans hy1⟩ ⟨lt_of_lt_of_le hx hxy, hy1⟩ hxy

set_option maxHeartbeats 600000 in
/-- Leakage remainder in expectation (eq:hw_leak_rem): for every `ε > 0`, for all sufficiently
small `d > 0` and every finite mixture `(w, T, B)` with `E[1 - h(B)] ≤ d`,
`E[rho1(1 - T, B) - λ T] ≤ E[K_d(B)] + ε d^(3/2)`. -/
lemma hw_leakage_expect {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ d ∈ Set.Ioo (0 : ℝ) δ,
      ∀ (k : ℕ) (w T B : Fin k → ℝ),
        (∀ u, 0 ≤ w u) → (∑ u, w u = 1) →
        (∀ u, 0 ≤ T u ∧ T u ≤ 1) → (∀ u, 0 ≤ B u ∧ B u ≤ 1) →
        (∑ u, w u * (1 - binaryEntropy (B u))) ≤ d →
        ∑ u, w u * (rho1 (1 - T u) (B u) - (binaryEntropyDeriv d / 2) * T u) ≤
          ∑ u, w u * Kd d (B u) + ε * d ^ (3 / 2 : ℝ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- Use explicit small-`d` threshold via `Tendsto`!
  -- Key facts as `d → 0+`:
  -- `λ = h'(d)/2 → ∞`, `2^(-λ) = √(d/(1-d)) ≤ 2 √d`, `2^(-8λ/5) = (d/(1-d))^(4/5) ≤ 2 d^(4/5)`.
  -- For `b ≤ 3/5`:
  --   * if `t ≤ e * 2^(-8λ/5)`, excess `≤ 2 t² log₂(e/t) ≤ C₁ d^(8/5) log₂(1/d) ≤ (ε/2) d^(3/2)`
  --   * if `e * 2^(-8λ/5) < t ≤ 1/200`: `rho1(1-t, b) ≤ (3/5 + 6/200) * t log₂(e/t) = (63/100) t log₂(e/t) < (5/8) t log₂(e/t)` (wait: `3/5 + 6/200 = 0.63 > 0.625`! Use `t ≤ 1/300` so `3/5 + 6/300 = 0.62 < 5/8 = 0.625`!), and `log₂(e/t) < 8λ/5`, so `rho1(1-t, b) < λ t`, hence `rho1 - λ t < 0 ≤ Kd d b`!
  --   * if `t > 1/300`: `rho1(1-t, b) ≤ 1 < λ / 300 < λ t` (for `λ > 300`), hence `rho1 - λ t < 0 ≤ Kd d b`!
  -- For `b > 3/5`:
  --   * `1 - h(b) ≥ 1 - h(3/5) ≥ (2 / ln 2) * (1/10)² > 1/50`, so `∑_{B u > 3/5} w u ≤ 50 d`.
  --   * if `t ≤ e * 2^(-λ)`, excess `≤ 2 t² log₂(e/t) ≤ C₂ d log₂(1/d)`, and weighted by `50 d` gives `≤ 50 C₂ d² log₂(1/d) ≤ (ε/2) d^(3/2)`!
  --   * if `t > e * 2^(-λ)`: `rho1(1-t, b) ≤ h(t) ≤ t log₂(e/t) < λ t`, hence `rho1 - λ t < 0 ≤ Kd d b`!
  have hlam_tendsto : Filter.Tendsto (fun d : ℝ => binaryEntropyDeriv d / 2)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    have h1 : Filter.Tendsto (fun d : ℝ => (1 - d) / d) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
      have hrew : (fun d : ℝ => (1 - d) / d) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun d => d⁻¹ - 1 := by
        filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d); field_simp [hd.ne']
      exact (Filter.Tendsto.atTop_add tendsto_inv_nhdsGT_zero tendsto_const_nhds).congr' hrew.symm
    exact ((Real.tendsto_log_atTop.comp h1).atTop_div_const hl2).atTop_div_const (by norm_num)
  -- `d^(1/10) * log₂(1/d) → 0` as `d → 0+`:
  have hd_small_lim : Filter.Tendsto (fun d : ℝ => d ^ (1 / 10 : ℝ) * log2 (1 / d))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h1 : Filter.Tendsto (fun d : ℝ => d ^ (1 / 20 : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 20)).tendsto 0
      rw [Real.zero_rpow (by norm_num)] at h
      exact h.mono_left nhdsWithin_le_nhds
    have h2 : Filter.Tendsto (fun d : ℝ => (40 / Real.log 2) * d ^ (1 / 20 : ℝ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by simpa using tendsto_const_nhds.mul h1
    refine squeeze_zero' ?_ ?_ h2
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with d hd
      unfold log2; exact mul_nonneg (Real.rpow_nonneg hd.1.le _)
        (div_nonneg (Real.log_nonneg ((one_le_div hd.1).mpr hd.2.le)) hl2.le)
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with d hd
      unfold log2
      have hlog : Real.log (d ^ (-(1 / 20 : ℝ))) ≤ d ^ (-(1 / 20 : ℝ)) - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hd.1 _)
      rw [Real.log_rpow hd.1] at hlog
      rw [show Real.log (1 / d) = -Real.log d by rw [one_div, Real.log_inv]]
      have h3 : -Real.log d ≤ 20 * d ^ (-(1 / 20 : ℝ)) := by linarith
      have h4 : d ^ (1 / 10 : ℝ) * (-Real.log d / Real.log 2) ≤
          (20 / Real.log 2) * (d ^ (1 / 10 : ℝ) * d ^ (-(1 / 20 : ℝ))) := by
        have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 hl2.le) (Real.rpow_nonneg hd.1.le (1 / 10 : ℝ))
        linarith [show d ^ (1 / 10 : ℝ) * (20 * d ^ (-(1 / 20 : ℝ)) / Real.log 2) =
          (20 / Real.log 2) * (d ^ (1 / 10 : ℝ) * d ^ (-(1 / 20 : ℝ))) by ring]
      have hadd : d ^ (1 / 10 : ℝ) * d ^ (-(1 / 20 : ℝ)) = d ^ (1 / 20 : ℝ) := by
        rw [← Real.rpow_add hd.1]; norm_num
      rw [hadd] at h4
      exact h4.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hl2.le) (Real.rpow_nonneg hd.1.le _))
  -- Pick `δ > 0` satisfying all smallness inequalities:
  have hev : ∀ᶠ d in nhdsWithin 0 (Set.Ioi 0),
      d < 1 / 4 ∧
      300 < binaryEntropyDeriv d / 2 ∧
      Real.exp 1 * (2 : ℝ) ^ (-(binaryEntropyDeriv d / 2)) ≤ 1 / 2 ∧
      Real.exp 1 * (2 : ℝ) ^ (-(8 / 5 : ℝ) * (binaryEntropyDeriv d / 2)) ≤ 1 / 300 ∧
      300 * d ^ (1 / 10 : ℝ) * log2 (1 / d) ≤ ε / 2 ∧
      20000 * d ^ (1 / 2 : ℝ) * log2 (1 / d) ≤ ε / 2 := by
    have hpow1 : Filter.Tendsto (fun d : ℝ => Real.exp 1 * (2 : ℝ) ^ (-(binaryEntropyDeriv d / 2)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h := ((Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
        (hlam_tendsto.atTop_mul_const hl2)))).const_mul (Real.exp 1)
      rw [mul_zero] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with d _
      show Real.exp 1 * Real.exp (-(binaryEntropyDeriv d / 2 * Real.log 2)) =
        Real.exp 1 * (2 : ℝ) ^ (-(binaryEntropyDeriv d / 2))
      rw [Real.rpow_def_of_pos zero_lt_two]; congr 2; ring
    have hpow2 : Filter.Tendsto (fun d : ℝ => Real.exp 1 * (2 : ℝ) ^ (-(8 / 5 : ℝ) * (binaryEntropyDeriv d / 2)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h := ((Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
        ((hlam_tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 8 / 5)).atTop_mul_const hl2)))).const_mul (Real.exp 1)
      rw [mul_zero] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with d _
      show Real.exp 1 * Real.exp (-(8 / 5 * (binaryEntropyDeriv d / 2) * Real.log 2)) =
        Real.exp 1 * (2 : ℝ) ^ (-(8 / 5 : ℝ) * (binaryEntropyDeriv d / 2))
      rw [Real.rpow_def_of_pos zero_lt_two]; congr 2; ring
    have hd_half_lim : Filter.Tendsto (fun d : ℝ => 20000 * d ^ (1 / 2 : ℝ) * log2 (1 / d))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h1 : Filter.Tendsto (fun d : ℝ => (20000 : ℝ) * d ^ (2 / 5 : ℝ) * (d ^ (1 / 10 : ℝ) * log2 (1 / d)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have ha : Filter.Tendsto (fun d : ℝ => d ^ (2 / 5 : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          have h := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 5)).tendsto 0
          rw [Real.zero_rpow (by norm_num)] at h; exact h.mono_left nhdsWithin_le_nhds
        simpa using (tendsto_const_nhds.mul ha).mul hd_small_lim
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
      have : d ^ (2 / 5 : ℝ) * d ^ (1 / 10 : ℝ) = d ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hd]; norm_num
      calc 20000 * d ^ (2 / 5 : ℝ) * (d ^ (1 / 10 : ℝ) * log2 (1 / d))
          = 20000 * (d ^ (2 / 5 : ℝ) * d ^ (1 / 10 : ℝ)) * log2 (1 / d) := by ring
        _ = 20000 * d ^ (1 / 2 : ℝ) * log2 (1 / d) := by rw [this]
    filter_upwards [
      Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4),
      hlam_tendsto.eventually (Filter.eventually_gt_atTop 300),
      hpow1.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hpow2.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 300)),
      (hd_small_lim.const_mul 300).eventually (by rw [mul_zero]; exact Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 2)),
      hd_half_lim.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 2))] with d h1 h2 h3 h4 h5 h6
    exact ⟨h1.2, h2, h3, h4, by linarith, h6⟩
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ, hspec⟩ := hev
  refine ⟨δ, hδ, fun d hd k w T B hw hw1 hT hB hEB => ?_⟩
  have hmem : d ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi (0 : ℝ) :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hd.1]; exact hd.2, hd.1⟩
  obtain ⟨hd14, hlam300, hpow1_le, hpow2_le, hrem1, hrem2⟩ := hspec hmem
  set lam : ℝ := binaryEntropyDeriv d / 2
  have hlam_pos : 0 < lam := by linarith
  have h1d : 0 < 1 - d := by linarith
  have h2lam : (2 : ℝ) ^ (-lam) = (d / (1 - d)) ^ (1 / 2 : ℝ) := by
    dsimp only [lam]; unfold binaryEntropyDeriv log2
    rw [Real.rpow_def_of_pos zero_lt_two, Real.rpow_def_of_pos (div_pos hd.1 h1d)]
    rw [Real.log_div h1d.ne' hd.1.ne', Real.log_div hd.1.ne' h1d.ne']
    congr 1; field_simp [hl2.ne']; ring
  have h2lam_le : (2 : ℝ) ^ (-lam) ≤ 2 * d ^ (1 / 2 : ℝ) := by
    rw [h2lam]
    have h1 : d / (1 - d) ≤ 2 * d := by rw [div_le_iff₀ h1d]; nlinarith [hd.1, hd14]
    calc (d / (1 - d)) ^ (1 / 2 : ℝ) ≤ (2 * d) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (div_nonneg hd.1.le h1d.le) h1 (by norm_num)
      _ = (2 : ℝ) ^ (1 / 2 : ℝ) * d ^ (1 / 2 : ℝ) := Real.mul_rpow (by norm_num) hd.1.le
      _ ≤ 2 * d ^ (1 / 2 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hd.1.le _)
          calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
            _ = 2 := Real.rpow_one 2
  have h2lam85_le : (2 : ℝ) ^ (-(8 / 5 : ℝ) * lam) ≤ 4 * d ^ (4 / 5 : ℝ) := by
    have h1 : (2 : ℝ) ^ (-(8 / 5 : ℝ) * lam) = ((2 : ℝ) ^ (-lam)) ^ (8 / 5 : ℝ) := by
      rw [← Real.rpow_mul zero_le_two]; congr 1; ring
    rw [h1]
    calc ((2 : ℝ) ^ (-lam)) ^ (8 / 5 : ℝ) ≤ (2 * d ^ (1 / 2 : ℝ)) ^ (8 / 5 : ℝ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg zero_le_two _) h2lam_le (by norm_num)
      _ = (2 : ℝ) ^ (8 / 5 : ℝ) * (d ^ (1 / 2 : ℝ)) ^ (8 / 5 : ℝ) := Real.mul_rpow (by norm_num) (Real.rpow_nonneg hd.1.le _)
      _ = (2 : ℝ) ^ (8 / 5 : ℝ) * d ^ (4 / 5 : ℝ) := by rw [← Real.rpow_mul hd.1.le]; norm_num
      _ ≤ 4 * d ^ (4 / 5 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hd.1.le _)
          calc (2 : ℝ) ^ (8 / 5 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
            _ = 4 := by norm_num
  have hlog_inv_d_ge1 : 1 ≤ log2 (1 / d) := by
    unfold log2; rw [one_le_div hl2]; apply Real.log_le_log zero_lt_two
    rw [le_div_iff₀ hd.1]; linarith
  -- Helper: `t² log₂(e/t)` is increasing on `(0, 1/2]`!
  -- Actually even simpler: for `0 < t ≤ M ≤ 1/2`, `t² log₂(e/t) = t * (t log₂(e/t))`!
  -- And `x ↦ x * log(e/x)` is increasing on `(0, 1]` (derivative `-log x ≥ 0`)!
  have hmul_log_mono : ∀ {x y : ℝ}, 0 < x → x ≤ y → y ≤ 1 →
      x * log2 (Real.exp 1 / x) ≤ y * log2 (Real.exp 1 / y) := fun hx hxy hy1 =>
    mul_log2_e_div_mono hx hxy hy1
  -- Pointwise bound for each `u : Fin k`:
  have hpt : ∀ u : Fin k,
      rho1 (1 - T u) (B u) - lam * T u ≤
        Kd d (B u) +
          (if B u ≤ 3 / 5 then (ε / 2) * d ^ (3 / 2 : ℝ)
           else (400 * d * log2 (1 / d))) := by
    intro u
    set t := T u
    set b := B u
    have ht0 := (hT u).1; have ht1 := (hT u).2
    have hb0 := (hB u).1; have hb1 := (hB u).2
    have hKd_nn : 0 ≤ Kd d b := Kd_nonneg hb0
    have hrem_nn : 0 ≤ (if b ≤ 3 / 5 then (ε / 2) * d ^ (3 / 2 : ℝ) else 400 * d * log2 (1 / d)) := by
      split_ifs
      · exact mul_nonneg (by linarith) (Real.rpow_nonneg hd.1.le _)
      · exact mul_nonneg (mul_nonneg (by norm_num) hd.1.le) (by linarith)
    -- Handle `t = 0` and `t = 1` first:
    by_cases ht_z : t = 0
    · have h0 : rho1 (1 - t) b = 0 := by
        have h1t_eq : 1 - t = 1 := by linarith only [ht_z]
        rw [h1t_eq]
        have h := rho1_bounds zero_le_one le_rfl hb0 hb1
        rw [binaryEntropy_one] at h; linarith only [h.1, h.2]
      change rho1 (1 - t) b - lam * t ≤ Kd d b + (if b ≤ 3 / 5 then (ε / 2) * d ^ (3 / 2 : ℝ) else 400 * d * log2 (1 / d))
      rw [h0, ht_z, mul_zero, sub_zero]; linarith only [hKd_nn, hrem_nn]
    have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_z)
    by_cases hb35 : b ≤ 3 / 5
    · simp only [hb35, ↓reduceIte]
      set M2 : ℝ := Real.exp 1 * (2 : ℝ) ^ (-(8 / 5 : ℝ) * lam)
      by_cases ht_le : t ≤ M2
      · -- Small `t ≤ M2 ≤ 1/300`: use `rho1 - bh ≤ (t² / (1 - t)) log₂(e/t)`!
        have ht_lt1 : t < 1 := by linarith
        have hbh := bh_sub_lam_le_Kd hd.1 (by linarith) hb0 ht0 ht1
        have hex := rho1_sub_bh_le ht_pos ht_lt1 hb0 hb1
        have h1mt : (1 / 2 : ℝ) ≤ 1 - t := by linarith
        have hM2_pos : 0 < M2 := by positivity
        have hM2_le : M2 ≤ 12 * d ^ (4 / 5 : ℝ) := by
          have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          dsimp only [M2]
          calc Real.exp 1 * (2 : ℝ) ^ (-(8 / 5 : ℝ) * lam)
              ≤ 3 * (4 * d ^ (4 / 5 : ℝ)) := mul_le_mul he3.le h2lam85_le (Real.rpow_nonneg zero_le_two _) (by norm_num)
            _ = 12 * d ^ (4 / 5 : ℝ) := by ring
        have hlogM2 : log2 (Real.exp 1 / M2) ≤ log2 (1 / d) := by
          dsimp only [M2]
          rw [div_mul_eq_div_div, div_self (Real.exp_pos 1).ne', one_div, ← Real.rpow_neg zero_le_two,
            show -(-(8 / 5 : ℝ) * lam) = (8 / 5 : ℝ) * lam by ring]
          unfold log2
          rw [Real.log_rpow zero_lt_two, mul_div_cancel_right₀ _ hl2.ne']
          have h1 : lam ≤ Real.log (1 / d) / Real.log 2 / 2 := by
            dsimp only [lam]; unfold binaryEntropyDeriv log2
            exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
              (Real.log_le_log (div_pos h1d hd.1) (div_le_div_of_nonneg_right (by linarith only [hd.1]) hd.1.le)) hl2.le) (by norm_num)
          have hlog_nn' : 0 ≤ Real.log (1 / d) / Real.log 2 :=
            div_nonneg (Real.log_nonneg ((one_le_div hd.1).mpr (by linarith only [hd14]))) hl2.le
          linarith only [h1, hlog_nn']
        have hbound : (t ^ 2 / (1 - t)) * log2 (Real.exp 1 / t) ≤ (ε / 2) * d ^ (3 / 2 : ℝ) := by
          have h1 : t ^ 2 / (1 - t) * log2 (Real.exp 1 / t) ≤ 2 * t * (t * log2 (Real.exp 1 / t)) := by
            have hlog_nn : 0 ≤ log2 (Real.exp 1 / t) := by
              unfold log2; exact div_nonneg (Real.log_nonneg ((one_le_div ht_pos).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)]))) hl2.le
            have hdiv2 : t ^ 2 / (1 - t) ≤ 2 * t ^ 2 := by
              rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg t]
            calc t ^ 2 / (1 - t) * log2 (Real.exp 1 / t)
                ≤ (2 * t ^ 2) * log2 (Real.exp 1 / t) := mul_le_mul_of_nonneg_right hdiv2 hlog_nn
              _ = 2 * t * (t * log2 (Real.exp 1 / t)) := by ring
          have h2 : t * log2 (Real.exp 1 / t) ≤ M2 * log2 (Real.exp 1 / M2) :=
            hmul_log_mono ht_pos ht_le (hpow2_le.trans (by norm_num))
          have h3 : 2 * t * (t * log2 (Real.exp 1 / t)) ≤ 2 * M2 ^ 2 * log2 (1 / d) := by
            have hM2_log_nn : 0 ≤ M2 * log2 (Real.exp 1 / M2) := by
              have h := hmul_log_mono ht_pos ht_le (hpow2_le.trans (by norm_num))
              have hlog_nn : 0 ≤ log2 (Real.exp 1 / t) := by
                unfold log2; exact div_nonneg (Real.log_nonneg ((one_le_div ht_pos).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)]))) hl2.le
              exact (mul_nonneg ht0 hlog_nn).trans h
            calc 2 * t * (t * log2 (Real.exp 1 / t))
                ≤ 2 * M2 * (M2 * log2 (Real.exp 1 / M2)) :=
                    mul_le_mul (by linarith) h2 (by
                      have hlog_nn : 0 ≤ log2 (Real.exp 1 / t) := by
                        unfold log2; exact div_nonneg (Real.log_nonneg ((one_le_div ht_pos).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)]))) hl2.le
                      positivity) (by positivity)
              _ = 2 * M2 ^ 2 * log2 (Real.exp 1 / M2) := by ring
              _ ≤ 2 * M2 ^ 2 * log2 (1 / d) := mul_le_mul_of_nonneg_left hlogM2 (by positivity)
          have h4 : 2 * M2 ^ 2 * log2 (1 / d) ≤ 288 * d ^ (8 / 5 : ℝ) * log2 (1 / d) := by
            have hsq : M2 ^ 2 ≤ 144 * d ^ (8 / 5 : ℝ) := by
              have h := sq_le_sq' (by linarith [Real.rpow_nonneg hd.1.le (4 / 5 : ℝ)]) hM2_le
              have heq : (12 * d ^ (4 / 5 : ℝ)) ^ 2 = 144 * d ^ (8 / 5 : ℝ) := by
                have hd85 : (d ^ (4 / 5 : ℝ)) ^ (2 : ℕ) = d ^ (8 / 5 : ℝ) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hd.1.le]; norm_num
                rw [mul_pow, hd85]; norm_num
              linarith
            nlinarith [hlog_inv_d_ge1]
          have h5 : d ^ (8 / 5 : ℝ) = d ^ (1 / 10 : ℝ) * d ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_add hd.1]; norm_num
          rw [h5] at h4
          have h6 : 288 * (d ^ (1 / 10 : ℝ) * d ^ (3 / 2 : ℝ)) * log2 (1 / d) =
              (288 * d ^ (1 / 10 : ℝ) * log2 (1 / d)) * d ^ (3 / 2 : ℝ) := by ring
          have h7 : 288 * d ^ (1 / 10 : ℝ) * log2 (1 / d) ≤ 300 * d ^ (1 / 10 : ℝ) * log2 (1 / d) := by
            have : 0 ≤ d ^ (1 / 10 : ℝ) * log2 (1 / d) := mul_nonneg (Real.rpow_nonneg hd.1.le _) (by linarith)
            linarith
          have h8 : (288 * d ^ (1 / 10 : ℝ) * log2 (1 / d)) * d ^ (3 / 2 : ℝ) ≤ (ε / 2) * d ^ (3 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right (h7.trans hrem1) (Real.rpow_nonneg hd.1.le _)
          linarith [h1, h3, h4, h6, h8]
        dsimp only [lam] at *
        linarith only [hbh, hex, hbound]
      · -- `t > M2`: show `rho1 (1 - t) b ≤ lam * t`!
        push Not at ht_le
        by_cases ht_300 : t ≤ 1 / 300
        · -- `M2 < t ≤ 1/300`: `rho1 (1 - t) b ≤ (3/5 + 2 t / (1 - t)) * t log₂(e/t) ≤ (5/8) t log₂(e/t) < lam * t`!
          have ht_lt1 : t < 1 := by linarith
          have h1 : rho1 (1 - t) b ≤ b * binaryEntropy t + (t ^ 2 / (1 - t)) * log2 (Real.exp 1 / t) := by
            linarith [rho1_sub_bh_le ht_pos ht_lt1 hb0 hb1]
          have h2 : binaryEntropy t ≤ t * log2 (Real.exp 1 / t) := binaryEntropy_le_mul_log2_e_div ht_pos ht_lt1
          have hlog_nn : 0 ≤ log2 (Real.exp 1 / t) := by
            unfold log2; exact div_nonneg (Real.log_nonneg ((one_le_div ht_pos).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)]))) hl2.le
          have h3 : rho1 (1 - t) b ≤ (b + t / (1 - t)) * (t * log2 (Real.exp 1 / t)) := by
            have := mul_le_mul_of_nonneg_left h2 hb0
            linarith [show (b + t / (1 - t)) * (t * log2 (Real.exp 1 / t)) =
              b * (t * log2 (Real.exp 1 / t)) + (t ^ 2 / (1 - t)) * log2 (Real.exp 1 / t) by ring]
          have hcoeff : b + t / (1 - t) ≤ 5 / 8 := by
            have htdiv : t / (1 - t) ≤ 1 / 200 := by rw [div_le_iff₀ (by linarith)]; linarith
            linarith
          have hlog_lt : log2 (Real.exp 1 / t) < (8 / 5) * lam := by
            unfold log2
            rw [div_lt_iff₀ hl2]
            have h1' : Real.exp 1 / t < (2 : ℝ) ^ ((8 / 5 : ℝ) * lam) := by
              rw [div_lt_iff₀ ht_pos]
              have hmul := mul_lt_mul_of_pos_right ht_le (Real.rpow_pos_of_pos zero_lt_two ((8 / 5 : ℝ) * lam))
              dsimp only [M2] at hmul
              rw [mul_assoc, ← Real.rpow_add zero_lt_two,
                show -(8 / 5 : ℝ) * lam + (8 / 5 : ℝ) * lam = 0 by ring, Real.rpow_zero, mul_one] at hmul
              linarith only [hmul]
            have hlog := Real.log_lt_log (div_pos (Real.exp_pos 1) ht_pos) h1'
            rw [Real.log_rpow zero_lt_two] at hlog; linarith
          have hle_lam : rho1 (1 - t) b ≤ lam * t := by
            calc rho1 (1 - t) b ≤ (5 / 8) * (t * log2 (Real.exp 1 / t)) :=
                  h3.trans (mul_le_mul_of_nonneg_right hcoeff (mul_nonneg ht0 hlog_nn))
              _ ≤ (5 / 8) * (t * ((8 / 5) * lam)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_lt.le ht0) (by norm_num)
              _ = lam * t := by ring
          have hrem_nn' : 0 ≤ (ε / 2) * d ^ (3 / 2 : ℝ) := mul_nonneg (by linarith) (Real.rpow_nonneg hd.1.le _)
          linarith only [hle_lam, hKd_nn, hrem_nn']
        · -- `t > 1 / 300`: `rho1 (1 - t) b ≤ 1 < lam / 300 < lam * t`!
          push Not at ht_300
          have h1 : rho1 (1 - t) b ≤ 1 := by
            have h := (rho1_bounds (sub_nonneg.mpr ht1) (by linarith) hb0 hb1).2
            have h2 := one_sub_binaryEntropy_ge_quad (sub_nonneg.mpr ht1) (by linarith)
            linarith [mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hl2.le) (sq_nonneg (1 - t - 1 / 2))]
          have hrem_nn' : 0 ≤ (ε / 2) * d ^ (3 / 2 : ℝ) := mul_nonneg (by linarith) (Real.rpow_nonneg hd.1.le _)
          have hlam_t : 1 < lam * t := by nlinarith only [hlam300, ht_300]
          linarith only [h1, hlam_t, hKd_nn, hrem_nn']
    · -- `b > 3 / 5`:
      simp only [hb35, ↓reduceIte]
      set M1 : ℝ := Real.exp 1 * (2 : ℝ) ^ (-lam)
      by_cases ht_le : t ≤ M1
      · have ht_lt1 : t < 1 := by linarith
        have hbh := bh_sub_lam_le_Kd hd.1 (by linarith) hb0 ht0 ht1
        have hex := rho1_sub_bh_le ht_pos ht_lt1 hb0 hb1
        have hM1_le : M1 ≤ 6 * d ^ (1 / 2 : ℝ) := by
          have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          dsimp only [M1]
          calc Real.exp 1 * (2 : ℝ) ^ (-lam)
              ≤ 3 * (2 * d ^ (1 / 2 : ℝ)) := mul_le_mul he3.le h2lam_le (Real.rpow_nonneg zero_le_two _) (by norm_num)
            _ = 6 * d ^ (1 / 2 : ℝ) := by ring
        have hlogM1 : log2 (Real.exp 1 / M1) ≤ log2 (1 / d) := by
          dsimp only [M1]
          rw [div_mul_eq_div_div, div_self (Real.exp_pos 1).ne', one_div, ← Real.rpow_neg zero_le_two, neg_neg]
          unfold log2
          rw [Real.log_rpow zero_lt_two, mul_div_cancel_right₀ _ hl2.ne']
          have h1 : lam ≤ Real.log (1 / d) / Real.log 2 / 2 := by
            dsimp only [lam]; unfold binaryEntropyDeriv log2
            exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
              (Real.log_le_log (div_pos h1d hd.1) (div_le_div_of_nonneg_right (by linarith only [hd.1]) hd.1.le)) hl2.le) (by norm_num)
          have hlog_nn' : 0 ≤ Real.log (1 / d) / Real.log 2 :=
            div_nonneg (Real.log_nonneg ((one_le_div hd.1).mpr (by linarith only [hd14]))) hl2.le
          linarith only [h1, hlog_nn']
        have hbound : (t ^ 2 / (1 - t)) * log2 (Real.exp 1 / t) ≤ 400 * d * log2 (1 / d) := by
          have hlog_nn : 0 ≤ log2 (Real.exp 1 / t) := by
            unfold log2; exact div_nonneg (Real.log_nonneg ((one_le_div ht_pos).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)]))) hl2.le
          have hdiv2 : t ^ 2 / (1 - t) ≤ 2 * t ^ 2 := by
            rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg t]
          have h2 : t * log2 (Real.exp 1 / t) ≤ M1 * log2 (Real.exp 1 / M1) :=
            hmul_log_mono ht_pos ht_le (hpow1_le.trans (by norm_num))
          have hsq : M1 ^ 2 ≤ 36 * d := by
            have h := sq_le_sq' (by linarith [Real.rpow_nonneg hd.1.le (1 / 2 : ℝ)]) hM1_le
            have heq : (6 * d ^ (1 / 2 : ℝ)) ^ 2 = 36 * d := by
              have hd2 : (d ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = d := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hd.1.le]; norm_num
              rw [mul_pow, hd2]; norm_num
            linarith
          calc (t ^ 2 / (1 - t)) * log2 (Real.exp 1 / t)
              ≤ (2 * t ^ 2) * log2 (Real.exp 1 / t) := mul_le_mul_of_nonneg_right hdiv2 hlog_nn
            _ = 2 * t * (t * log2 (Real.exp 1 / t)) := by ring
            _ ≤ 2 * M1 * (M1 * log2 (Real.exp 1 / M1)) :=
                  mul_le_mul (by linarith) h2 (mul_nonneg ht0 hlog_nn) (by positivity)
            _ = 2 * M1 ^ 2 * log2 (Real.exp 1 / M1) := by ring
            _ ≤ 2 * M1 ^ 2 * log2 (1 / d) := mul_le_mul_of_nonneg_left hlogM1 (by positivity)
            _ ≤ 400 * d * log2 (1 / d) := by nlinarith [hlog_inv_d_ge1]
        dsimp only [lam] at *
        linarith only [hbh, hex, hbound]
      · -- `t > M1`: `rho1 (1 - t) b ≤ h(t) ≤ t log₂(e/t) < lam * t`!
        push Not at ht_le
        have hle_ht : rho1 (1 - t) b ≤ binaryEntropy t := by
          have h := (rho1_bounds (sub_nonneg.mpr ht1) (by linarith) hb0 hb1).2
          rwa [← binaryEntropy_symm t] at h
        have hle_lam : binaryEntropy t ≤ lam * t := by
          by_cases ht_1 : t = 1
          · rw [ht_1, binaryEntropy_one, mul_one]; linarith
          have ht_lt1 : t < 1 := lt_of_le_of_ne ht1 ht_1
          have h1 := binaryEntropy_le_mul_log2_e_div ht_pos ht_lt1
          have hlog_lt : log2 (Real.exp 1 / t) < lam := by
            unfold log2; rw [div_lt_iff₀ hl2]
            have h1' : Real.exp 1 / t < (2 : ℝ) ^ lam := by
              rw [div_lt_iff₀ ht_pos]
              have hmul := mul_lt_mul_of_pos_right ht_le (Real.rpow_pos_of_pos zero_lt_two lam)
              dsimp only [M1] at hmul
              rw [mul_assoc, ← Real.rpow_add zero_lt_two, show -lam + lam = 0 by ring, Real.rpow_zero, mul_one] at hmul
              linarith only [hmul]
            have hlog := Real.log_lt_log (div_pos (Real.exp_pos 1) ht_pos) h1'
            rw [Real.log_rpow zero_lt_two] at hlog; linarith
          calc binaryEntropy t ≤ t * log2 (Real.exp 1 / t) := h1
            _ ≤ t * lam := mul_le_mul_of_nonneg_left hlog_lt.le ht0
            _ = lam * t := mul_comm _ _
        have hrem_nn' : 0 ≤ 400 * d * log2 (1 / d) :=
          mul_nonneg (mul_nonneg (by norm_num) hd.1.le) (by linarith)
        linarith only [hle_ht, hle_lam, hKd_nn, hrem_nn']
  -- Average `hpt` over `u` and apply Markov's inequality on `{u | B u > 3/5}`!
  have hmarkov : ∑ u : Fin k, (if B u ≤ 3 / 5 then (0 : ℝ) else w u) ≤ 50 * d := by
    have hterm : ∀ u : Fin k, (if B u ≤ 3 / 5 then (0 : ℝ) else w u) ≤ 50 * (w u * (1 - binaryEntropy (B u))) := by
      intro u
      split_ifs with hb35
      · have hbe_le1 : binaryEntropy (B u) ≤ 1 := by
          have h := one_sub_binaryEntropy_ge_quad (hB u).1 (hB u).2
          linarith [mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hl2.le) (sq_nonneg (B u - 1 / 2))]
        exact mul_nonneg (by norm_num) (mul_nonneg (hw u) (sub_nonneg.mpr hbe_le1))
      · push Not at hb35
        have hq := one_sub_binaryEntropy_ge_quad (hB u).1 (hB u).2
        have hl2_lt : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
        have h1 : (1 / 50 : ℝ) ≤ 1 - binaryEntropy (B u) := by
          have hsq : (1 / 100 : ℝ) ≤ (B u - 1 / 2) ^ 2 := by nlinarith
          have h2 : (1 / 50 : ℝ) ≤ (2 / Real.log 2) * (1 / 100) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
          have h3 : (2 / Real.log 2) * (1 / 100) ≤ (2 / Real.log 2) * (B u - 1 / 2) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
          linarith
        nlinarith [hw u]
    calc ∑ u : Fin k, (if B u ≤ 3 / 5 then (0 : ℝ) else w u)
        ≤ ∑ u : Fin k, 50 * (w u * (1 - binaryEntropy (B u))) := Finset.sum_le_sum fun u _ => hterm u
      _ = 50 * ∑ u : Fin k, w u * (1 - binaryEntropy (B u)) := (Finset.mul_sum _ _ _).symm
      _ ≤ 50 * d := mul_le_mul_of_nonneg_left hEB (by norm_num)
  calc ∑ u : Fin k, w u * (rho1 (1 - T u) (B u) - lam * T u)
      ≤ ∑ u : Fin k, w u * (Kd d (B u) + if B u ≤ 3 / 5 then (ε / 2) * d ^ (3 / 2 : ℝ) else 400 * d * log2 (1 / d)) :=
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hpt u) (hw u)
    _ = ∑ u : Fin k, w u * Kd d (B u) +
        ∑ u : Fin k, (if B u ≤ 3 / 5 then w u * ((ε / 2) * d ^ (3 / 2 : ℝ)) else 0) +
        ∑ u : Fin k, (if B u ≤ 3 / 5 then 0 else w u * (400 * d * log2 (1 / d))) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          split_ifs <;> ring
    _ ≤ ∑ u : Fin k, w u * Kd d (B u) + (ε / 2) * d ^ (3 / 2 : ℝ) +
        (50 * d) * (400 * d * log2 (1 / d)) := by
          have h1 : ∑ u : Fin k, (if B u ≤ 3 / 5 then w u * ((ε / 2) * d ^ (3 / 2 : ℝ)) else 0) ≤
              (ε / 2) * d ^ (3 / 2 : ℝ) := by
            calc ∑ u : Fin k, (if B u ≤ 3 / 5 then w u * ((ε / 2) * d ^ (3 / 2 : ℝ)) else 0)
                ≤ ∑ u : Fin k, w u * ((ε / 2) * d ^ (3 / 2 : ℝ)) :=
                    Finset.sum_le_sum fun u _ => by split_ifs; exact le_rfl; exact mul_nonneg (hw u) (mul_nonneg (by linarith) (Real.rpow_nonneg hd.1.le _))
              _ = (∑ u : Fin k, w u) * ((ε / 2) * d ^ (3 / 2 : ℝ)) := (Finset.sum_mul _ _ _).symm
              _ = (ε / 2) * d ^ (3 / 2 : ℝ) := by rw [hw1, one_mul]
          have h2 : ∑ u : Fin k, (if B u ≤ 3 / 5 then 0 else w u * (400 * d * log2 (1 / d))) =
              (∑ u : Fin k, if B u ≤ 3 / 5 then (0 : ℝ) else w u) * (400 * d * log2 (1 / d)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
          rw [h2]
          have h3 := mul_le_mul_of_nonneg_right hmarkov
            (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 400) hd.1.le) (by linarith only [hlog_inv_d_ge1]))
          linarith only [h1, h3]
    _ ≤ ∑ u : Fin k, w u * Kd d (B u) + ε * d ^ (3 / 2 : ℝ) := by
          have hpow : d * d = d ^ (1 / 2 : ℝ) * d ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_add hd.1]; norm_num; ring
          have heq : 50 * d * (400 * d * log2 (1 / d)) =
              (20000 * d ^ (1 / 2 : ℝ) * log2 (1 / d)) * d ^ (3 / 2 : ℝ) := by
            calc 50 * d * (400 * d * log2 (1 / d)) = 20000 * (d * d) * log2 (1 / d) := by ring
              _ = 20000 * (d ^ (1 / 2 : ℝ) * d ^ (3 / 2 : ℝ)) * log2 (1 / d) := by rw [hpow]
              _ = (20000 * d ^ (1 / 2 : ℝ) * log2 (1 / d)) * d ^ (3 / 2 : ℝ) := by ring
          rw [heq]
          have := mul_le_mul_of_nonneg_right hrem2 (Real.rpow_nonneg hd.1.le (3 / 2 : ℝ))
          linarith

/-! ### Section 3: Upper Bound, Two-Component Sharpness Witness, and Theorem 4 -/

/-- Unified upper bound for any finite mixture `(w, T, B)` satisfying the `R_HW`/`R_genie`
reverse-rate constraints at `1 - d` and `R₁ ≤ E[rho1 (1 - T) B]`. -/
lemma outer_mixture_upper_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ d ∈ Set.Ioo (0 : ℝ) δ,
      ∀ (k : ℕ) (w T B : Fin k → ℝ) (R₁ : ℝ),
        (∀ u, 0 ≤ w u) → (∑ u, w u = 1) →
        (∀ u, 0 ≤ T u ∧ T u ≤ 1) → (∀ u, 0 ≤ B u ∧ B u ≤ 1) →
        let ET := ∑ u, w u * T u
        let E1TB := ∑ u, w u * ((1 - T u) * B u)
        1 - d ≤ ∑ u, w u * binaryEntropy (B u) →
        1 - d ≤ (1 - ET) * binaryEntropy (E1TB / (1 - ET)) →
        R₁ ≤ ∑ u, w u * rho1 (1 - T u) (B u) →
        R₁ ≤ binaryEntropy d / 2 + (1 / Real.log 2 + ε) * d ^ (3 / 2 : ℝ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨δ₁, hδ₁, htan⟩ := Kd_uniform_tangent (ε := ε / 3) (by positivity)
  obtain ⟨δ₂, hδ₂, hleak⟩ := hw_leakage_expect (ε := ε / 3) (by positivity)
  -- Also need `(ln 2) h(d)² / (4 λ) + (1/2) d h(d) ≤ (ε / 3) d^(3/2)` for small `d`:
  have hrem_ev : ∀ᶠ d in nhdsWithin 0 (Set.Ioi 0),
      d < 1 / 4 ∧
      (Real.log 2 * (binaryEntropy d) ^ 2) / (4 * (binaryEntropyDeriv d / 2)) +
        (1 / 2) * d * binaryEntropy d ≤ (ε / 3) * d ^ (3 / 2 : ℝ) := by
    -- Since `h(d) ≤ d log₂(e/d)` and `λ ≥ (1/4) log₂(1/d)`, `h(d)² / λ ≤ C d² log₂(1/d) = o(d^(3/2))`!
    -- Even simpler: `d^(1/4) * log₂(1/d) → 0` and `h(d) ≤ 2 d log₂(1/d)`, `λ ≥ 1`, so
    -- `(ln 2 * h(d)² / 4 + d h(d) / 2) ≤ 2 d² (log₂(1/d))² ≤ (ε/3) d^(3/2)`!
    have hd14_log : Filter.Tendsto (fun d : ℝ => d ^ (1 / 4 : ℝ) * log2 (1 / d))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h1 : Filter.Tendsto (fun d : ℝ => (16 / Real.log 2) * d ^ (1 / 8 : ℝ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have h := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 8)).tendsto 0
        rw [Real.zero_rpow (by norm_num)] at h
        simpa using tendsto_const_nhds.mul (h.mono_left nhdsWithin_le_nhds)
      refine squeeze_zero' ?_ ?_ h1
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with d hd
        unfold log2; exact mul_nonneg (Real.rpow_nonneg hd.1.le _)
          (div_nonneg (Real.log_nonneg ((one_le_div hd.1).mpr hd.2.le)) hl2.le)
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with d hd
        unfold log2
        have hlog : Real.log (d ^ (-(1 / 8 : ℝ))) ≤ d ^ (-(1 / 8 : ℝ)) - 1 :=
          Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hd.1 _)
        rw [Real.log_rpow hd.1] at hlog
        rw [show Real.log (1 / d) = -Real.log d by rw [one_div, Real.log_inv]]
        have h3 : -Real.log d ≤ 8 * d ^ (-(1 / 8 : ℝ)) := by linarith
        have hadd : d ^ (1 / 4 : ℝ) * d ^ (-(1 / 8 : ℝ)) = d ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_add hd.1]; norm_num
        have h4 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 hl2.le) (Real.rpow_nonneg hd.1.le (1 / 4 : ℝ))
        have h5 : d ^ (1 / 4 : ℝ) * (8 * d ^ (-(1 / 8 : ℝ)) / Real.log 2) = (8 / Real.log 2) * d ^ (1 / 8 : ℝ) := by
          rw [← hadd]; ring
        rw [h5] at h4
        exact h4.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hl2.le) (Real.rpow_nonneg hd.1.le _))
    have hsq_lim : Filter.Tendsto (fun d : ℝ => 4 * (d ^ (1 / 4 : ℝ) * log2 (1 / d)) ^ 2 +
        2 * d ^ (1 / 4 : ℝ) * (d ^ (1 / 4 : ℝ) * log2 (1 / d))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have ha : Filter.Tendsto (fun d : ℝ => d ^ (1 / 4 : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have h := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).tendsto 0
        rw [Real.zero_rpow (by norm_num)] at h; exact h.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds.mul (hd14_log.pow 2)).add ((tendsto_const_nhds.mul ha).mul hd14_log)
    filter_upwards [
      Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 16),
      hsq_lim.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 3))] with d hd hlim
    refine ⟨by linarith [hd.2], ?_⟩
    have h1d : 0 < 1 - d := by linarith [hd.2]
    have hlam_ge1 : 1 ≤ binaryEntropyDeriv d / 2 := by
      unfold binaryEntropyDeriv log2
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), le_div_iff₀ hl2]
      have hpow : (2 : ℝ) ^ (2 : ℕ) ≤ (1 - d) / d := by rw [le_div_iff₀ hd.1]; linarith [hd.2]
      have hlog := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hlog; push_cast at hlog; linarith
    have hlog_ge2 : 2 ≤ log2 (1 / d) := by
      unfold log2; rw [le_div_iff₀ hl2]
      have hpow : (2 : ℝ) ^ (2 : ℕ) ≤ 1 / d := by rw [le_div_iff₀ hd.1]; linarith [hd.2]
      have hlog := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hlog; push_cast at hlog; linarith
    have hhd_le : binaryEntropy d ≤ 2 * d * log2 (1 / d) := by
      have h1 := binaryEntropy_le_mul_log2_e_div hd.1 (by linarith [hd.2])
      have h2 : log2 (Real.exp 1 / d) ≤ 2 * log2 (1 / d) := by
        unfold log2
        rw [Real.log_div (Real.exp_pos 1).ne' hd.1.ne', Real.log_exp, one_div, Real.log_inv]
        have hl2_gt : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
        have h1l2 : 1 / Real.log 2 ≤ 2 := by rw [div_le_iff₀ hl2]; linarith
        unfold log2 at hlog_ge2; rw [one_div, Real.log_inv] at hlog_ge2
        linarith [show (1 - Real.log d) / Real.log 2 = 1 / Real.log 2 + (-Real.log d / Real.log 2) by ring]
      nlinarith [hd.1]
    have hhd_nn : 0 ≤ binaryEntropy d := binaryEntropy_nonneg_unit hd.1.le (by linarith [hd.2])
    have hl2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hterm1 : Real.log 2 * (binaryEntropy d) ^ 2 / (4 * (binaryEntropyDeriv d / 2)) ≤
        (binaryEntropy d) ^ 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg (binaryEntropy d)]
    have hhd2_le : (binaryEntropy d) ^ 2 ≤ 4 * d ^ 2 * (log2 (1 / d)) ^ 2 := by
      have h := sq_le_sq' (by linarith [mul_nonneg (by linarith [hd.1] : (0 : ℝ) ≤ 2 * d) (by linarith : 0 ≤ log2 (1 / d))]) hhd_le
      linarith [show (2 * d * log2 (1 / d)) ^ 2 = 4 * d ^ 2 * (log2 (1 / d)) ^ 2 by ring]
    have hd_pow1 : d ^ 2 = d ^ (1 / 2 : ℝ) * d ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_add hd.1]; norm_num
    have hd_pow2 : d ^ (1 / 2 : ℝ) = (d ^ (1 / 4 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd.1.le]; norm_num
    have hrew1 : 4 * d ^ 2 * (log2 (1 / d)) ^ 2 =
        (4 * (d ^ (1 / 4 : ℝ) * log2 (1 / d)) ^ 2) * d ^ (3 / 2 : ℝ) := by
      rw [hd_pow1, hd_pow2]; ring
    have hrew2 : (1 / 2) * d * (2 * d * log2 (1 / d)) =
        (d ^ (1 / 4 : ℝ) * (d ^ (1 / 4 : ℝ) * log2 (1 / d))) * d ^ (3 / 2 : ℝ) := by
      calc (1 / 2) * d * (2 * d * log2 (1 / d)) = d ^ 2 * log2 (1 / d) := by ring
        _ = (d ^ (1 / 4 : ℝ)) ^ 2 * d ^ (3 / 2 : ℝ) * log2 (1 / d) := by rw [hd_pow1, hd_pow2]
        _ = (d ^ (1 / 4 : ℝ) * (d ^ (1 / 4 : ℝ) * log2 (1 / d))) * d ^ (3 / 2 : ℝ) := by ring
    have hterm2 : (1 / 2) * d * binaryEntropy d ≤ (1 / 2) * d * (2 * d * log2 (1 / d)) := by
      nlinarith [hd.1]
    have hpos_d14 : 0 ≤ d ^ (1 / 4 : ℝ) * (d ^ (1 / 4 : ℝ) * log2 (1 / d)) :=
      mul_nonneg (Real.rpow_nonneg hd.1.le _) (mul_nonneg (Real.rpow_nonneg hd.1.le _) (by linarith))
    calc Real.log 2 * (binaryEntropy d) ^ 2 / (4 * (binaryEntropyDeriv d / 2)) + (1 / 2) * d * binaryEntropy d
        ≤ 4 * d ^ 2 * (log2 (1 / d)) ^ 2 + (1 / 2) * d * (2 * d * log2 (1 / d)) := by linarith
      _ ≤ (4 * (d ^ (1 / 4 : ℝ) * log2 (1 / d)) ^ 2 +
            2 * d ^ (1 / 4 : ℝ) * (d ^ (1 / 4 : ℝ) * log2 (1 / d))) * d ^ (3 / 2 : ℝ) := by
            rw [hrew1, hrew2]; nlinarith [Real.rpow_nonneg hd.1.le (3 / 2 : ℝ)]
      _ ≤ (ε / 3) * d ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_right hlim (Real.rpow_nonneg hd.1.le _)
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hrem_ev
  obtain ⟨δ₃, hδ₃, hrem_spec⟩ := hrem_ev
  refine ⟨min (min δ₁ δ₂) δ₃, lt_min (lt_min hδ₁ hδ₂) hδ₃, fun d hd k w T B R₁ hw hw1 hT hB hR2_h hR2_u hR1 => ?_⟩
  let ET : ℝ := ∑ u, w u * T u
  let E1TB : ℝ := ∑ u, w u * ((1 - T u) * B u)
  have hd₁ : d ∈ Set.Ioo 0 δ₁ := ⟨hd.1, lt_of_lt_of_le hd.2 (le_trans (min_le_left _ _) (min_le_left _ _))⟩
  have hd₂ : d ∈ Set.Ioo 0 δ₂ := ⟨hd.1, lt_of_lt_of_le hd.2 (le_trans (min_le_left _ _) (min_le_right _ _))⟩
  have hd₃ : d ∈ Metric.ball (0 : ℝ) δ₃ ∩ Set.Ioi (0 : ℝ) :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hd.1]; exact lt_of_lt_of_le hd.2 (min_le_right _ _), hd.1⟩
  obtain ⟨hd14, hrem_bd⟩ := hrem_spec hd₃
  set lam : ℝ := binaryEntropyDeriv d / 2
  have hlam_pos : 0 < lam := by
    dsimp only [lam]; unfold binaryEntropyDeriv log2
    exact div_pos (div_pos (Real.log_pos ((one_lt_div hd.1).mpr (by linarith))) hl2) (by norm_num)
  -- `E[1 - h(B)] ≤ d`:
  have hE1hB : ∑ u : Fin k, w u * (1 - binaryEntropy (B u)) ≤ d := by
    have heq : ∑ u : Fin k, w u * (1 - binaryEntropy (B u)) = 1 - ∑ u : Fin k, w u * binaryEntropy (B u) := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hw1]
    linarith
  -- `ET ≤ d` and `eps := d - ET ≥ 0`:
  have hET_nn : 0 ≤ ET := Finset.sum_nonneg fun u _ => mul_nonneg (hw u) (hT u).1
  have hET_le1 : ET ≤ 1 := by
    calc ET = ∑ u, w u * T u := rfl
      _ ≤ ∑ u, w u * 1 := Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hT u).2 (hw u)
      _ = 1 := by simp [hw1]
  have h1ET_pos : 0 < 1 - ET := by
    by_contra hle; push Not at hle
    have h0 : 1 - ET = 0 := by linarith
    rw [h0, zero_mul] at hR2_u; linarith
  have hE1TB_nn : 0 ≤ E1TB := Finset.sum_nonneg fun u _ =>
    mul_nonneg (hw u) (mul_nonneg (sub_nonneg.mpr (hT u).2) (hB u).1)
  have hE1TB_le : E1TB ≤ 1 - ET := by
    calc E1TB ≤ ∑ u, w u * ((1 - T u) * 1) := Finset.sum_le_sum fun u _ =>
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB u).2 (sub_nonneg.mpr (hT u).2)) (hw u)
      _ = 1 - ET := by simp_rw [mul_one, mul_sub, mul_one, Finset.sum_sub_distrib, hw1]; rfl
  have hbe_u_le1 : binaryEntropy (E1TB / (1 - ET)) ≤ 1 := by
    have h := one_sub_binaryEntropy_ge_quad (div_nonneg hE1TB_nn h1ET_pos.le) ((div_le_one h1ET_pos).mpr hE1TB_le)
    linarith [mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hl2.le) (sq_nonneg (E1TB / (1 - ET) - 1 / 2))]
  have hET_le_d : ET ≤ d := by nlinarith
  set eps : ℝ := d - ET
  have heps_nn : 0 ≤ eps := sub_nonneg.mpr hET_le_d
  -- Bound `|E[B] - 1/2| ≤ √(eps * ln 2) + d / 2`:
  have h1h_u : 1 - binaryEntropy (E1TB / (1 - ET)) ≤ 2 * eps := by
    have h1 : (1 - d) / (1 - ET) ≤ binaryEntropy (E1TB / (1 - ET)) := (div_le_iff₀' h1ET_pos).mpr hR2_u
    have h2 : 1 - (1 - d) / (1 - ET) = eps / (1 - ET) := by
      dsimp only [eps]; field_simp [h1ET_pos.ne']; ring
    have h3 : eps / (1 - ET) ≤ 2 * eps := by
      rw [div_le_iff₀ h1ET_pos]; nlinarith
    linarith
  have hquad_u := one_sub_binaryEntropy_ge_quad (div_nonneg hE1TB_nn h1ET_pos.le) ((div_le_one h1ET_pos).mpr hE1TB_le)
  have hdiff_u : |E1TB / (1 - ET) - 1 / 2| ≤ Real.sqrt (eps * Real.log 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    have h1 : (2 / Real.log 2) * (E1TB / (1 - ET) - 1 / 2) ^ 2 ≤ 2 * eps := hquad_u.trans h1h_u
    have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg hl2.le (by norm_num : (0 : ℝ) ≤ 2))
    have h3 : (Real.log 2 / 2) * ((2 / Real.log 2) * (E1TB / (1 - ET) - 1 / 2) ^ 2) =
        (E1TB / (1 - ET) - 1 / 2) ^ 2 := by field_simp [hl2.ne']
    linarith
  have hEB_diff : (∑ u, w u * B u) - 1 / 2 ≤ Real.sqrt (eps * Real.log 2) + (1 / 2) * d := by
    have hid : (∑ u, w u * B u) - 1 / 2 =
        (1 - ET) * (E1TB / (1 - ET) - 1 / 2) + ∑ u, w u * (T u * (B u - 1 / 2)) := by
      have h1 : (1 - ET) * (E1TB / (1 - ET) - 1 / 2) = E1TB - (1 - ET) / 2 := by
        field_simp [h1ET_pos.ne']
      rw [h1]
      have h2 : E1TB + ∑ u, w u * (T u * (B u - 1 / 2)) = (∑ u, w u * B u) - ET / 2 := by
        dsimp only [E1TB, ET]
        rw [← Finset.sum_add_distrib]
        have h3 : ∑ u, (w u * ((1 - T u) * B u) + w u * (T u * (B u - 1 / 2))) =
            ∑ u, (w u * B u - (w u * T u) / 2) :=
          Finset.sum_congr rfl fun u _ => by ring
        rw [h3, Finset.sum_sub_distrib, ← Finset.sum_div]
      linarith
    rw [hid]
    have h1 : (1 - ET) * (E1TB / (1 - ET) - 1 / 2) ≤ Real.sqrt (eps * Real.log 2) := by
      calc (1 - ET) * (E1TB / (1 - ET) - 1 / 2)
          ≤ (1 - ET) * |E1TB / (1 - ET) - 1 / 2| := mul_le_mul_of_nonneg_left (le_abs_self _) h1ET_pos.le
        _ ≤ 1 * Real.sqrt (eps * Real.log 2) := mul_le_mul (by linarith) hdiff_u (abs_nonneg _) zero_le_one
        _ = Real.sqrt (eps * Real.log 2) := one_mul _
    have h2 : ∑ u, w u * (T u * (B u - 1 / 2)) ≤ (1 / 2) * d := by
      calc ∑ u, w u * (T u * (B u - 1 / 2))
          ≤ ∑ u, w u * (T u * (1 / 2)) := Finset.sum_le_sum fun u _ =>
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith [(hB u).2]) (hT u).1) (hw u)
        _ = (1 / 2) * ET := by dsimp only [ET]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
        _ ≤ (1 / 2) * d := by linarith
    linarith
  -- Combine `hleak` and `htan`:
  have h1 := hleak d hd₂ k w T B hw hw1 hT hB hE1hB
  have h2 : ∑ u, w u * Kd d (B u) ≤
      Kd d (1 / 2) + binaryEntropy d * ((∑ u, w u * B u) - 1 / 2) +
        (1 / Real.log 2 + ε / 3) * d ^ (1 / 2 : ℝ) * (∑ u, w u * (1 - binaryEntropy (B u))) := by
    calc ∑ u, w u * Kd d (B u)
        ≤ ∑ u, w u * (Kd d (1 / 2) + binaryEntropy d * (B u - 1 / 2) +
            (1 / Real.log 2 + ε / 3) * d ^ (1 / 2 : ℝ) * (1 - binaryEntropy (B u))) :=
            Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (htan d hd₁ (B u) (hB u)) (hw u)
      _ = Kd d (1 / 2) + binaryEntropy d * ((∑ u, w u * B u) - 1 / 2) +
            (1 / Real.log 2 + ε / 3) * d ^ (1 / 2 : ℝ) * (∑ u, w u * (1 - binaryEntropy (B u))) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            have ha : ∑ u, w u * Kd d (1 / 2) = Kd d (1 / 2) := by rw [← Finset.sum_mul, hw1, one_mul]
            have hb : ∑ u, w u * (binaryEntropy d * (B u - 1 / 2)) =
                binaryEntropy d * ((∑ u, w u * B u) - 1 / 2) := by
              have hsub : ∑ u, w u * (binaryEntropy d * (B u - 1 / 2)) =
                  ∑ u, (binaryEntropy d * (w u * B u) - w u * (binaryEntropy d * (1 / 2))) :=
                Finset.sum_congr rfl fun u _ => by ring
              rw [hsub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hw1, one_mul]; ring
            have hc : ∑ u, w u * ((1 / Real.log 2 + ε / 3) * d ^ (1 / 2 : ℝ) * (1 - binaryEntropy (B u))) =
                (1 / Real.log 2 + ε / 3) * d ^ (1 / 2 : ℝ) * (∑ u, w u * (1 - binaryEntropy (B u))) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
            rw [ha, hb, hc]
  -- Complete the square on `h(d) * √(eps * ln 2) - lam * eps ≤ (ln 2 * h(d)²) / (4 lam)`:
  have hsq_opt : binaryEntropy d * Real.sqrt (eps * Real.log 2) - lam * eps ≤
      Real.log 2 * (binaryEntropy d) ^ 2 / (4 * lam) := by
    rw [le_div_iff₀ (by positivity)]
    have hsq : (Real.sqrt (eps * Real.log 2)) ^ 2 = eps * Real.log 2 :=
      Real.sq_sqrt (mul_nonneg heps_nn hl2.le)
    have hmul_l2 : (binaryEntropy d * Real.sqrt (eps * Real.log 2) - lam * eps) * (4 * lam) * Real.log 2 ≤
        Real.log 2 * (binaryEntropy d) ^ 2 * Real.log 2 := by
      have hnn := sq_nonneg (2 * lam * Real.sqrt (eps * Real.log 2) - binaryEntropy d * Real.log 2)
      have hexp : (2 * lam * Real.sqrt (eps * Real.log 2) - binaryEntropy d * Real.log 2) ^ 2 =
          4 * lam ^ 2 * (eps * Real.log 2) - 4 * lam * binaryEntropy d * Real.log 2 * Real.sqrt (eps * Real.log 2) +
            (binaryEntropy d) ^ 2 * (Real.log 2) ^ 2 := by
        rw [sub_sq, mul_pow, mul_pow, hsq]; ring
      linarith only [hnn, hexp]
    exact le_of_mul_le_mul_right hmul_l2 hl2
  have h3 : (1 / Real.log 2 + ε / 3) * d ^ (1 / 2 : ℝ) * (∑ u, w u * (1 - binaryEntropy (B u))) ≤
      (1 / Real.log 2 + ε / 3) * d ^ (3 / 2 : ℝ) := by
    have hpow : d ^ (1 / 2 : ℝ) * d = d ^ (3 / 2 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one d]
      rw [← Real.rpow_add hd.1]; norm_num
    calc (1 / Real.log 2 + ε / 3) * d ^ (1 / 2 : ℝ) * (∑ u, w u * (1 - binaryEntropy (B u)))
        ≤ (1 / Real.log 2 + ε / 3) * d ^ (1 / 2 : ℝ) * d :=
            mul_le_mul_of_nonneg_left hE1hB (mul_nonneg (by positivity) (Real.rpow_nonneg hd.1.le _))
      _ = (1 / Real.log 2 + ε / 3) * d ^ (3 / 2 : ℝ) := by rw [mul_assoc, hpow]
  have hsum_split : ∑ u, w u * rho1 (1 - T u) (B u) =
      (∑ u, w u * (rho1 (1 - T u) (B u) - lam * T u)) + lam * ET := by
    dsimp only [ET]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => by ring
  have hhd_nn : 0 ≤ binaryEntropy d := binaryEntropy_nonneg_unit hd.1.le (by linarith)
  have hEB_mul : binaryEntropy d * ((∑ u, w u * B u) - 1 / 2) ≤
      binaryEntropy d * Real.sqrt (eps * Real.log 2) + (1 / 2) * d * binaryEntropy d := by
    have := mul_le_mul_of_nonneg_left hEB_diff hhd_nn
    linarith [show binaryEntropy d * (Real.sqrt (eps * Real.log 2) + 1 / 2 * d) =
      binaryEntropy d * Real.sqrt (eps * Real.log 2) + 1 / 2 * d * binaryEntropy d by ring]
  have hKd_half := Kd_half hd.1 (by linarith)
  have hET_eq : lam * ET = lam * d - lam * eps := by dsimp only [eps]; ring
  have hfinal_d : (1 / Real.log 2 + ε / 3) * d ^ (3 / 2 : ℝ) + (ε / 3) * d ^ (3 / 2 : ℝ) + (ε / 3) * d ^ (3 / 2 : ℝ) =
      (1 / Real.log 2 + ε) * d ^ (3 / 2 : ℝ) := by ring
  dsimp only [lam] at h1 h2 h3 hEB_mul hsq_opt hKd_half hET_eq hrem_bd hsum_split
  linarith only [hR1, hsum_split, h1, h2, h3, hEB_mul, hsq_opt, hKd_half, hET_eq, hrem_bd, hfinal_d]

/-- Both `F_HW(d)` and `F_genie(d)` satisfy the upper bound `h(d)/2 + (1/ln 2 + ε) d^(3/2)`
for all sufficiently small `d > 0`. -/
lemma F_HW_and_genie_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ d ∈ Set.Ioo (0 : ℝ) δ,
      F_HW d ≤ binaryEntropy d / 2 + (1 / Real.log 2 + ε) * d ^ (3 / 2 : ℝ) ∧
      F_genie d ≤ binaryEntropy d / 2 + (1 / Real.log 2 + ε) * d ^ (3 / 2 : ℝ) := by
  obtain ⟨δ₀, hδ₀, hmix⟩ := outer_mixture_upper_bound (ε := ε / 2) (by positivity)
  refine ⟨min δ₀ (1 / 4), lt_min hδ₀ (by norm_num), fun d hd => ?_⟩
  have hd_lt : d < δ₀ := lt_of_lt_of_le hd.2 (min_le_left _ _)
  -- Helper: pass from unclosed `S` to `closure S` by taking `d' = d + η → d+`!
  have hpass : ∀ (S : Set (ℝ × ℝ)),
      (∀ d' ∈ Set.Ioo (0 : ℝ) δ₀, ∀ p ∈ S, 1 - d' ≤ p.2 →
        p.1 ≤ binaryEntropy d' / 2 + (1 / Real.log 2 + ε / 2) * d' ^ (3 / 2 : ℝ)) →
      (∃ R₂, (0, R₂) ∈ closure S ∧ 1 - d ≤ R₂) →
      sSup { R₁ : ℝ | ∃ R₂ : ℝ, (R₁, R₂) ∈ closure S ∧ 1 - d ≤ R₂ } ≤
        binaryEntropy d / 2 + (1 / Real.log 2 + ε) * d ^ (3 / 2 : ℝ) := by
    intro S hS hne
    refine csSup_le ⟨0, hne⟩ ?_
    rintro R₁ ⟨R₂, hcl, hR2⟩
    -- Show `R₁ ≤ h(d)/2 + (1/ln 2 + ε/2) d^(3/2)` (hence `≤ ... + ε`) by letting `η → 0+`!
    set f : ℝ → ℝ := fun x => binaryEntropy x / 2 + (1 / Real.log 2 + ε / 2) * x ^ (3 / 2 : ℝ)
    have hf_cont : ContinuousAt f d := by
      exact (continuous_binaryEntropy.continuousAt.div_const 2).add
        (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hd.1.ne')))
    suffices hle : R₁ ≤ f d by
      dsimp only [f] at hle
      have : 0 ≤ (ε / 2) * d ^ (3 / 2 : ℝ) := mul_nonneg (by positivity) (Real.rpow_nonneg hd.1.le _)
      linarith
    -- For every `η > 0`, pick `p ∈ S` with `dist p (R₁, R₂) < min η (δ₀ - d)`:
    by_contra hgt; push Not at hgt
    set gap : ℝ := R₁ - f d
    have hgap : 0 < gap := sub_pos.mpr hgt
    have hf_ev : ∀ᶠ x in nhds d, f x < f d + gap / 2 :=
      hf_cont.eventually (Iio_mem_nhds (by linarith))
    rw [Metric.eventually_nhds_iff] at hf_ev
    obtain ⟨r₁, hr₁, hr₁_spec⟩ := hf_ev
    let η : ℝ := min (min (r₁ / 2) (gap / 2)) ((δ₀ - d) / 2)
    have hη : 0 < η := lt_min (lt_min (by positivity) (by positivity)) (by linarith)
    rw [Metric.mem_closure_iff] at hcl
    obtain ⟨p, hpS, hpdist⟩ := hcl η hη
    rw [Prod.dist_eq, max_lt_iff] at hpdist
    have hp1 : R₁ - η < p.1 := by
      have := (abs_lt.mp (Real.dist_eq (R₁, R₂).1 p.1 ▸ hpdist.1)).2; linarith
    have hp2 : 1 - (d + η) ≤ p.2 := by
      have := (abs_lt.mp (Real.dist_eq (R₁, R₂).2 p.2 ▸ hpdist.2)).2; linarith
    have hd'_mem : d + η ∈ Set.Ioo (0 : ℝ) δ₀ := ⟨by linarith [hd.1], by
      have : η ≤ (δ₀ - d) / 2 := min_le_right _ _
      linarith⟩
    have hbound := hS (d + η) hd'_mem p hpS hp2
    have hfd' : f (d + η) < f d + gap / 2 := hr₁_spec (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη]
      exact lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith))
    have hη_gap : η ≤ gap / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    dsimp only [f, gap] at hfd' hbound hη_gap
    linarith
  constructor
  · apply hpass R_HW
    · intro d' hd' ⟨R₁, R₂⟩ hHW hR2
      rw [hw_region_closed_form] at hHW
      rcases hHW with ⟨_, _, k, w, α, β, hw, hw1, hα, hβ, h1, h2⟩
      let T : Fin k → ℝ := fun u => 1 - α u
      have hT : ∀ u, 0 ≤ T u ∧ T u ≤ 1 := fun u => ⟨sub_nonneg.mpr (hα u).2, by linarith [(hα u).1]⟩
      have h1T : ∀ u, 1 - T u = α u := fun u => by dsimp only [T]; ring
      have hR2_h : 1 - d' ≤ ∑ u, w u * binaryEntropy (β u) := by
        calc 1 - d' ≤ R₂ := hR2
          _ ≤ ∑ u, w u * rho2 (α u) (β u) := h2.trans (min_le_left _ _)
          _ ≤ ∑ u, w u * binaryEntropy (β u) := Finset.sum_le_sum fun u _ =>
                mul_le_mul_of_nonneg_left (rho2_bounds (hα u).1 (hα u).2 (hβ u).1 (hβ u).2).2 (hw u)
      have hR2_u : 1 - d' ≤ (1 - ∑ u, w u * T u) *
          binaryEntropy ((∑ u, w u * ((1 - T u) * β u)) / (1 - ∑ u, w u * T u)) := by
        have hET_eq : 1 - ∑ u, w u * T u = ∑ u, w u * α u := by
          dsimp only [T]; simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hw1]; ring
        have hE1TB_eq : ∑ u, w u * ((1 - T u) * β u) = ∑ u, w u * (α u * β u) :=
          Finset.sum_congr rfl fun u _ => by rw [h1T]
        rw [hET_eq, hE1TB_eq]
        exact hR2.trans (h2.trans (min_le_right _ _))
      have hR1' : R₁ ≤ ∑ u, w u * rho1 (1 - T u) (β u) := by
        have heq : ∑ u, w u * rho1 (1 - T u) (β u) = ∑ u, w u * rho1 (α u) (β u) :=
          Finset.sum_congr rfl fun u _ => by rw [h1T]
        rw [heq]; exact h1.trans (min_le_left _ _)
      exact hmix d' hd' k w T β R₁ hw hw1 hT hβ hR2_h hR2_u hR1'
    · refine ⟨1, subset_closure ?_, by linarith [hd.1]⟩
      rw [hw_region_closed_form]
      refine ⟨le_rfl, zero_le_one, 1, fun _ => 1, fun _ => 1, fun _ => 1 / 2,
        fun _ => zero_le_one, by simp, fun _ => ⟨zero_le_one, le_rfl⟩, fun _ => ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
      · simp [rho1, hwCrossover, binaryEntropy_one, binaryEntropy_zero]
      · have hhalf : binaryEntropy (2⁻¹ : ℝ) = 1 := by rw [← one_div]; exact binaryEntropy_half
        simp [rho2, hwCrossover, hhalf]
  · apply hpass R_genie
    · intro d' hd' ⟨R₁, R₂⟩ hG hR2
      rcases hG with ⟨_, _, k, w, T, B, hw, hw1, hT, hB, h1, h2⟩
      have hR1' : R₁ ≤ ∑ u, w u * rho1 (1 - T u) (B u) := by
        calc R₁ ≤ ∑ u, w u * (B u * binaryEntropy (T u)) := h1.trans (min_le_left _ _)
          _ ≤ ∑ u, w u * rho1 (1 - T u) (B u) := Finset.sum_le_sum fun u _ =>
                mul_le_mul_of_nonneg_left (bh_le_rho1 (hT u).1 (hT u).2 (hB u).1 (hB u).2) (hw u)
      exact hmix d' hd' k w T B R₁ hw hw1 hT hB (hR2.trans (h2.trans (min_le_left _ _)))
        (hR2.trans (h2.trans (min_le_right _ _))) hR1'
    · refine ⟨1, subset_closure ?_, by linarith [hd.1]⟩
      refine ⟨le_rfl, zero_le_one, 1, fun _ => 1, fun _ => 0, fun _ => 1 / 2,
        fun _ => zero_le_one, by simp, fun _ => ⟨le_rfl, zero_le_one⟩, fun _ => ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
      · simp [binaryEntropy_zero]
      · have hhalf : binaryEntropy (2⁻¹ : ℝ) = 1 := by rw [← one_div]; exact binaryEntropy_half
        simp [hhalf]

set_option maxHeartbeats 2400000 in
/-- Two-component sharpness witness: for every `ε > 0`, for all sufficiently small `d > 0`,
both `F_HW(d)` and `F_genie(d)` are at least `h(d)/2 + (1/ln 2 - ε) d^(3/2)`. -/
lemma F_HW_and_genie_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ d ∈ Set.Ioo (0 : ℝ) δ,
      binaryEntropy d / 2 + (1 / Real.log 2 - ε) * d ^ (3 / 2 : ℝ) ≤ F_HW d ∧
      binaryEntropy d / 2 + (1 / Real.log 2 - ε) * d ^ (3 / 2 : ℝ) ≤ F_genie d := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl2_lt : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hl2_gt : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  -- Eventual small-`d` conditions via `d^(1/2) * log₂(1/d) → 0`:
  have hd_half_log : Filter.Tendsto (fun d : ℝ => d ^ (1 / 2 : ℝ) * log2 (1 / d))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h1 : Filter.Tendsto (fun d : ℝ => (8 / Real.log 2) * d ^ (1 / 4 : ℝ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).tendsto 0
      rw [Real.zero_rpow (by norm_num)] at h
      simpa using tendsto_const_nhds.mul (h.mono_left nhdsWithin_le_nhds)
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with d hd
      unfold log2; exact mul_nonneg (Real.rpow_nonneg hd.1.le _)
        (div_nonneg (Real.log_nonneg ((one_le_div hd.1).mpr hd.2.le)) hl2.le)
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with d hd
      unfold log2
      have hlog : Real.log (d ^ (-(1 / 4 : ℝ))) ≤ d ^ (-(1 / 4 : ℝ)) - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hd.1 _)
      rw [Real.log_rpow hd.1] at hlog
      rw [show Real.log (1 / d) = -Real.log d by rw [one_div, Real.log_inv]]
      have h3 : -Real.log d ≤ 4 * d ^ (-(1 / 4 : ℝ)) := by linarith
      have hadd : d ^ (1 / 2 : ℝ) * d ^ (-(1 / 4 : ℝ)) = d ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hd.1]; norm_num
      have h4 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 hl2.le) (Real.rpow_nonneg hd.1.le (1 / 2 : ℝ))
      have h5 : d ^ (1 / 2 : ℝ) * (4 * d ^ (-(1 / 4 : ℝ)) / Real.log 2) = (4 / Real.log 2) * d ^ (1 / 4 : ℝ) := by
        rw [← hadd]; ring
      rw [h5] at h4
      exact h4.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hl2.le) (Real.rpow_nonneg hd.1.le _))
  have hev : ∀ᶠ d in nhdsWithin 0 (Set.Ioi 0),
      d < 1 / 1000000 ∧
      50 ≤ log2 (1 / d) ∧
      20 * d ^ (1 / 2 : ℝ) * log2 (1 / d) ≤ ε ∧
      20 * d ^ (1 / 2 : ℝ) ≤ ε := by
    have hlog_atTop : Filter.Tendsto (fun d : ℝ => log2 (1 / d)) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
      have h1 : Filter.Tendsto (fun d : ℝ => Real.log (1 / d)) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
        have heq : (fun d : ℝ => Real.log (1 / d)) = (fun d : ℝ => Real.log d⁻¹) := funext fun d => by rw [one_div]
        rw [heq]; exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
      exact h1.atTop_div_const hl2
    have hsqrt : Filter.Tendsto (fun d : ℝ => 20 * d ^ (1 / 2 : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0
      rw [Real.zero_rpow (by norm_num)] at h
      simpa using tendsto_const_nhds.mul (h.mono_left nhdsWithin_le_nhds)
    filter_upwards [
      Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 1000000),
      hlog_atTop.eventually (Filter.eventually_ge_atTop 50),
      (hd_half_log.const_mul 20).eventually (by rw [mul_zero]; exact Iic_mem_nhds hε),
      hsqrt.eventually (Iic_mem_nhds hε)] with d h1 h2 h3 h4
    exact ⟨h1.2, h2, by linarith, h4⟩
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ, hspec⟩ := hev
  refine ⟨δ, hδ, fun d hd => ?_⟩
  have hmem : d ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi (0 : ℝ) :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hd.1]; exact hd.2, hd.1⟩
  obtain ⟨hd_mil, hlog50, hrem_log, hrem_sqrt⟩ := hspec hmem
  have h1d : 0 < 1 - d := by linarith
  have hd_sqrt : d ^ (1 / 2 : ℝ) ≤ 1 / 1000 := by
    have hsq : (d ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = d := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd.1.le]; norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by norm_num)
      (by rw [hsq]; linarith [hd_mil, show (1 / 1000000 : ℝ) ≤ (1 / 1000 : ℝ) ^ (2 : ℕ) by norm_num])
  have hd_log_le : d * log2 (1 / d) ≤ 1 / 100 := by
    -- `d * log2 (1/d) = d^(1/2) * (d^(1/2) * log2(1/d))` and `log2(1/d) ≤ 8 d^(-1/4)` so `d * log2(1/d) ≤ 8 d^(3/4) ≤ 8/1000`!
    have h1 : log2 (1 / d) ≤ 8 * d ^ (-(1 / 4 : ℝ)) := by
      unfold log2
      have hlog : Real.log (d ^ (-(1 / 4 : ℝ))) ≤ d ^ (-(1 / 4 : ℝ)) - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hd.1 _)
      rw [Real.log_rpow hd.1] at hlog; rw [show Real.log (1 / d) = -Real.log d by rw [one_div, Real.log_inv], div_le_iff₀ hl2]
      nlinarith [Real.rpow_pos_of_pos hd.1 (-(1 / 4 : ℝ))]
    have hmul : d * d ^ (-(1 / 4 : ℝ)) = d ^ (3 / 4 : ℝ) := by
      calc d * d ^ (-(1 / 4 : ℝ)) = d ^ (1 : ℝ) * d ^ (-(1 / 4 : ℝ)) := by rw [Real.rpow_one]
        _ = d ^ ((1 : ℝ) + -(1 / 4 : ℝ)) := (Real.rpow_add hd.1 _ _).symm
        _ = d ^ (3 / 4 : ℝ) := by norm_num
    have hd14 : d ^ (1 / 4 : ℝ) ≤ 1 / 10 := by
      have hsq : (d ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = d := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd.1.le]; norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by norm_num)
        (by rw [hsq]; linarith [hd_mil, show (1 / 1000000 : ℝ) ≤ (1 / 10 : ℝ) ^ (4 : ℕ) by norm_num])
    have hmul2 : d ^ (3 / 4 : ℝ) = d ^ (1 / 4 : ℝ) * d ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hd.1]; norm_num
    calc d * log2 (1 / d) ≤ d * (8 * d ^ (-(1 / 4 : ℝ))) := mul_le_mul_of_nonneg_left h1 hd.1.le
      _ = 8 * (d * d ^ (-(1 / 4 : ℝ))) := by ring
      _ = 8 * (d ^ (1 / 4 : ℝ) * d ^ (1 / 2 : ℝ)) := by rw [hmul, hmul2]
      _ ≤ 8 * ((1 / 10) * (1 / 1000)) := by
            exact mul_le_mul_of_nonneg_left (mul_le_mul hd14 hd_sqrt (Real.rpow_nonneg hd.1.le _) (by norm_num)) (by norm_num)
      _ ≤ 1 / 100 := by norm_num
  -- Define the 2-component witness parameters:
  set lam : ℝ := binaryEntropyDeriv d / 2
  set q : ℝ := d - d ^ 2 * log2 (1 / d)
  set r_half : ℝ := (2 : ℝ) ^ (-lam)
  set t_star : ℝ := r_half / (1 + r_half)
  set t0 : ℝ := (d - q * t_star) / (1 - q)
  set b0 : ℝ := 1 / 2 - q * (1 - t_star) / (2 * (1 - q) * (1 - t0))
  have hr_half_eq : r_half = (d / (1 - d)) ^ (1 / 2 : ℝ) := by
    dsimp only [r_half, lam]; unfold binaryEntropyDeriv log2
    rw [Real.rpow_def_of_pos zero_lt_two, Real.rpow_def_of_pos (div_pos hd.1 h1d)]
    rw [Real.log_div h1d.ne' hd.1.ne', Real.log_div hd.1.ne' h1d.ne']
    congr 1; field_simp [hl2.ne']; ring
  have hr_half_ge : d ^ (1 / 2 : ℝ) ≤ r_half := by
    rw [hr_half_eq]; exact Real.rpow_le_rpow hd.1.le ((le_div_iff₀ h1d).mpr (by nlinarith [hd.1, hd_mil])) (by norm_num)
  have hr_half_le : r_half ≤ 2 * d ^ (1 / 2 : ℝ) := by
    rw [hr_half_eq]
    have h1 : d / (1 - d) ≤ 2 * d := by rw [div_le_iff₀ h1d]; nlinarith [hd.1, hd_mil]
    calc (d / (1 - d)) ^ (1 / 2 : ℝ) ≤ (2 * d) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (div_nonneg hd.1.le h1d.le) h1 (by norm_num)
      _ = (2 : ℝ) ^ (1 / 2 : ℝ) * d ^ (1 / 2 : ℝ) := Real.mul_rpow (by norm_num) hd.1.le
      _ ≤ 2 * d ^ (1 / 2 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hd.1.le _)
          calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
            _ = 2 := Real.rpow_one 2
  have hr_half_pos : 0 < r_half := Real.rpow_pos_of_pos zero_lt_two _
  have hq_pos : 0 < q := by dsimp only [q]; nlinarith [hd.1, hd_log_le]
  have hq_lt_d : q < d := by dsimp only [q]; nlinarith [hd.1, hlog50]
  have h1q_pos : 0 < 1 - q := by linarith
  have ht_star_pos : 0 < t_star := div_pos hr_half_pos (by linarith)
  have ht_star_le : t_star ≤ 2 * d ^ (1 / 2 : ℝ) := by
    dsimp only [t_star]; rw [div_le_iff₀ (by linarith)]; nlinarith
  have ht_star_ge : (1 / 2) * d ^ (1 / 2 : ℝ) ≤ t_star := by
    dsimp only [t_star]; rw [le_div_iff₀ (by linarith)]; nlinarith [hd_sqrt]
  have ht_star_gt_d : d < t_star := by
    have hd_lt_half : d < (1 / 2) * d ^ (1 / 2 : ℝ) := by
      have hsq : d = d ^ (1 / 2 : ℝ) * d ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hd.1]; norm_num
      nlinarith [Real.rpow_pos_of_pos hd.1 (1 / 2 : ℝ)]
    linarith
  have ht_star_lt1 : t_star < 1 := by linarith
  -- Bounds on `t0` and `b0`:
  have ht0_lt_d : t0 < d := by
    dsimp only [t0]; rw [div_lt_iff₀ h1q_pos]; nlinarith [hq_pos, ht_star_gt_d]
  have ht0_ge_half_d : d / 2 ≤ t0 := by
    dsimp only [t0]; rw [le_div_iff₀ h1q_pos]
    have hqt : q * t_star ≤ (2 / 1000) * d := by nlinarith [hq_lt_d, ht_star_le, hd_sqrt]
    nlinarith
  have ht0_pos : 0 < t0 := by linarith
  have h1t0_pos : 0 < 1 - t0 := by linarith
  have hb0_lt_half : b0 < 1 / 2 := by
    dsimp only [b0]; have : 0 < q * (1 - t_star) / (2 * (1 - q) * (1 - t0)) := by positivity
    linarith
  have hhalf_sub_b0 : 1 / 2 - b0 ≤ d := by
    dsimp only [b0]
    have h1 : 1 / 2 - (1 / 2 - q * (1 - t_star) / (2 * (1 - q) * (1 - t0))) =
        q * (1 - t_star) / (2 * (1 - q) * (1 - t0)) := by ring
    rw [h1, div_le_iff₀ (by positivity)]
    have h2 : (1 : ℝ) ≤ 2 * (1 - q) * (1 - t0) := by nlinarith only [hq_lt_d, ht0_lt_d, hd_mil, hd.1]
    have h3 : q * (1 - t_star) ≤ d := by nlinarith only [hq_lt_d, ht_star_pos, hq_pos]
    nlinarith only [h2, h3, hd.1]
  have hb0_pos : 0 < b0 := by linarith
  -- Define the 2-component mixture `(w, T, B)` on `Fin 2`:
  let w : Fin 2 → ℝ := ![1 - q, q]
  let T : Fin 2 → ℝ := ![t0, t_star]
  let B : Fin 2 → ℝ := ![b0, 1]
  have hw_nn : ∀ u, 0 ≤ w u := fun u => by fin_cases u <;> simp [w] <;> linarith
  have hw_sum : ∑ u : Fin 2, w u = 1 := by simp [Fin.sum_univ_two, w]
  have hT_bd : ∀ u, 0 ≤ T u ∧ T u ≤ 1 := fun u => by fin_cases u <;> simp [T] <;> constructor <;> linarith
  have hB_bd : ∀ u, 0 ≤ B u ∧ B u ≤ 1 := fun u => by fin_cases u <;> simp [B] <;> constructor <;> linarith
  -- Exact expectations: `E[T] = d` and `E[(1-T)B] = (1-d)/2`!
  have hET : ∑ u : Fin 2, w u * T u = d := by
    simp only [Fin.sum_univ_two, w, T, Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp only [t0]; field_simp [h1q_pos.ne']; ring
  have hE1TB : ∑ u : Fin 2, w u * ((1 - T u) * B u) = (1 - d) / 2 := by
    simp only [Fin.sum_univ_two, w, T, B, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    have hsum1 : (1 - q) * (1 - t0) + q * (1 - t_star) = 1 - d := by
      have : (1 - q) * t0 + q * t_star = d := by dsimp only [t0]; field_simp [h1q_pos.ne']; ring
      linarith
    have h1 : (1 - q) * (1 - t0) * b0 = (1 - q) * (1 - t0) / 2 - q * (1 - t_star) / 2 := by
      dsimp only [b0]; field_simp [h1q_pos.ne', h1t0_pos.ne']
    linarith
  have hR2_ungenied : (1 - ∑ u, w u * T u) *
      binaryEntropy ((∑ u, w u * ((1 - T u) * B u)) / (1 - ∑ u, w u * T u)) = 1 - d := by
    rw [hET, hE1TB]
    have hdiv : (1 - d) / 2 / (1 - d) = 1 / 2 := by field_simp [h1d.ne']
    rw [hdiv, binaryEntropy_half, mul_one]
  -- Genied direction-2 bound for `R_genie` (`E[h(B)] ≥ 1 - d`) AND `R_HW` (`E[rho2(1-T, B)] ≥ 1 - d`):
  have hhb0_ge : 1 - 4 * d ^ 2 ≤ binaryEntropy b0 := by
    have h := binaryEntropy_half_add_ge_four_sq (show 0 ≤ 1 / 2 - b0 by linarith) (by linarith)
    rw [show 1 / 2 + (1 / 2 - b0) = 1 - b0 by ring, ← binaryEntropy_symm b0] at h
    have hsq : (1 / 2 - b0) ^ 2 ≤ d ^ 2 := by nlinarith only [hhalf_sub_b0, hb0_lt_half]
    linarith only [h, hsq]
  have hR2_genie : 1 - d ≤ ∑ u : Fin 2, w u * binaryEntropy (B u) := by
    simp only [Fin.sum_univ_two, w, B, Matrix.cons_val_zero, Matrix.cons_val_one, binaryEntropy_one, mul_zero, add_zero]
    have h1 : (1 - q) * (1 - 4 * d ^ 2) ≤ (1 - q) * binaryEntropy b0 :=
      mul_le_mul_of_nonneg_left hhb0_ge h1q_pos.le
    dsimp only [q] at h1 ⊢
    have h4 : 1 - d ≤ (1 - (d - d ^ 2 * log2 (1 / d))) * (1 - 4 * d ^ 2) := by
      have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
      have h1' : 4 * d ^ 2 ≤ (1 - 4 * d ^ 2) * (d ^ 2 * log2 (1 / d)) := by
        have h1d2 : (1 / 2 : ℝ) ≤ 1 - 4 * d ^ 2 := by nlinarith only [hd.1, hd_mil]
        have hdl : 8 * d ^ 2 ≤ d ^ 2 * log2 (1 / d) := by nlinarith only [hd2, hlog50]
        nlinarith only [h1d2, hdl, hd2]
      have hid : (1 - (d - d ^ 2 * log2 (1 / d))) * (1 - 4 * d ^ 2) - (1 - d) =
          (1 - 4 * d ^ 2) * (d ^ 2 * log2 (1 / d)) - 4 * d ^ 2 + 4 * d ^ 3 := by ring
      nlinarith only [h1', hid, pow_nonneg hd.1.le 3]
    exact h4.trans h1
  have hR2_HW : 1 - d ≤ ∑ u : Fin 2, w u * rho2 (1 - T u) (B u) := by
    simp only [Fin.sum_univ_two, w, T, B, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hrho2_1 : 0 ≤ rho2 (1 - t_star) 1 := (rho2_bounds (by linarith) (by linarith) zero_le_one le_rfl).1
    -- Lower bound `rho2 (1 - t0) b0 = h(b0) - t0 * (h(b0) - h((1-b0)p0) + (1-b0)h(p0))`!
    have hrho2_0 : 1 - (7 / 10) * d ^ 2 * log2 (1 / d) - 10 * d ^ 2 ≤ rho2 (1 - t0) b0 := by
      unfold rho2; dsimp only
      set p0 := hwCrossover (1 - t0) b0
      set γ0 := 1 - p0
      have hden_pos : 0 < t0 * b0 + (1 - t0) * (1 - b0) :=
        add_pos (mul_pos ht0_pos hb0_pos) (mul_pos h1t0_pos (by linarith only [hb0_lt_half]))
      have hγ0_eq : γ0 = t0 * b0 / (t0 * b0 + (1 - t0) * (1 - b0)) := by
        dsimp only [γ0, p0, hwCrossover]
        have heq : (1 - (1 - t0)) * b0 + (1 - t0) * (1 - b0) = t0 * b0 + (1 - t0) * (1 - b0) := by ring
        rw [heq]; field_simp [hden_pos.ne']; ring
      have hγ0_pos : 0 < γ0 := by rw [hγ0_eq]; exact div_pos (mul_pos ht0_pos hb0_pos) hden_pos
      have hγ0_le : γ0 ≤ (11 / 10) * d := by
        rw [hγ0_eq, div_le_iff₀ hden_pos]
        have h1 : t0 * b0 ≤ d * (1 / 2) := by nlinarith only [ht0_lt_d, hb0_lt_half, ht0_pos, hb0_pos]
        have h2 : (1 - d) * (1 / 2) ≤ (1 - t0) * (1 - b0) := by nlinarith only [ht0_lt_d, hb0_lt_half, h1t0_pos]
        nlinarith only [h1, h2, hd_mil, hd.1, mul_pos ht0_pos hb0_pos]
      have hγ0_lt1 : γ0 < 1 := by linarith
      have hp0_ge : 1 - (11 / 10) * d ≤ p0 := by dsimp only [γ0] at hγ0_le; linarith
      have hp0_le1 : p0 ≤ 1 := by dsimp only [γ0] at hγ0_pos; linarith
      -- `(1 - b0) * p0` is within `2 d` of `1/2`, so `h((1-b0)p0) ≥ 1 - 16 d²`:
      have harg_bd : |(1 - b0) * p0 - 1 / 2| ≤ 2 * d := by
        rw [abs_le]; constructor <;> nlinarith [hhalf_sub_b0, hb0_lt_half, hp0_ge, hp0_le1]
      have hharg_ge : 1 - 16 * d ^ 2 ≤ binaryEntropy ((1 - b0) * p0) := by
        set u := |(1 - b0) * p0 - 1 / 2|
        have hu_le : u ≤ 2 * d := harg_bd
        have h := binaryEntropy_half_add_ge_four_sq (abs_nonneg ((1 - b0) * p0 - 1 / 2)) (by linarith only [hu_le, hd_mil])
        have hsymm : binaryEntropy (1 / 2 + u) = binaryEntropy ((1 - b0) * p0) := by
          dsimp only [u]
          rcases le_total ((1 - b0) * p0) (1 / 2) with hle | hge
          · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
            have : 1 / 2 + -((1 - b0) * p0 - 1 / 2) = 1 - (1 - b0) * p0 := by ring
            rw [this, ← binaryEntropy_symm ((1 - b0) * p0)]
          · rw [abs_of_nonneg (sub_nonneg.mpr hge)]
            congr 1; ring
        rw [hsymm] at h
        have hsq : u ^ 2 ≤ 4 * d ^ 2 := by nlinarith only [hu_le, abs_nonneg ((1 - b0) * p0 - 1 / 2)]
        linarith only [h, hsq]
      have hhp0_le : binaryEntropy p0 ≤ (11 / 10) * d * (log2 (1 / d) + 2) := by
        rw [show p0 = 1 - γ0 by dsimp only [γ0]; ring, ← binaryEntropy_symm γ0]
        have h1 := binaryEntropy_le_mul_log2_e_div hγ0_pos hγ0_lt1
        have h2 : γ0 * log2 (Real.exp 1 / γ0) ≤ (11 / 10) * d * log2 (Real.exp 1 / ((11 / 10) * d)) :=
          mul_log2_e_div_mono hγ0_pos hγ0_le (by linarith only [hd_mil])
        have h3 : log2 (Real.exp 1 / ((11 / 10) * d)) ≤ log2 (1 / d) + 2 := by
          unfold log2
          have hdiv : Real.exp 1 / ((11 / 10) * d) ≤ Real.exp 1 / d :=
            div_le_div_of_nonneg_left (Real.exp_pos 1).le hd.1 (by linarith only [hd.1])
          have hlog := Real.log_le_log (div_pos (Real.exp_pos 1) (mul_pos (by norm_num) hd.1)) hdiv
          rw [Real.log_div (Real.exp_pos 1).ne' hd.1.ne', Real.log_exp] at hlog
          rw [show Real.log (1 / d) = -Real.log d by rw [one_div, Real.log_inv], div_le_iff₀ hl2]
          have h1l2 : 1 ≤ 2 * Real.log 2 := by linarith only [hl2_gt]
          have hmul : (-Real.log d / Real.log 2 + 2) * Real.log 2 = -Real.log d + 2 * Real.log 2 := by
            field_simp [hl2.ne']
          linarith only [hlog, h1l2, hmul]
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num) hd.1.le)))
      have hhb0_le1 : binaryEntropy b0 ≤ 1 := by
        have h := one_sub_binaryEntropy_ge_quad hb0_pos.le (by linarith only [hb0_lt_half])
        linarith only [h, mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hl2.le) (sq_nonneg (b0 - 1 / 2))]
      -- Combine: `(1 - t0) h(b0) + t0 (h((1-b0)p0) - (1-b0)h(p0))`!
      have hterm1 : t0 * (1 - b0) * binaryEntropy p0 ≤ (7 / 10) * d ^ 2 * log2 (1 / d) + 2 * d ^ 2 := by
        have h1b0 : 1 - b0 ≤ 51 / 100 := by linarith only [hhalf_sub_b0, hd_mil]
        have hprod1 : t0 * (1 - b0) ≤ (51 / 100) * d := by nlinarith only [ht0_lt_d, ht0_pos, h1b0, hb0_lt_half]
        have hprod2 : t0 * (1 - b0) * binaryEntropy p0 ≤ ((51 / 100) * d) * ((11 / 10) * d * (log2 (1 / d) + 2)) :=
          mul_le_mul hprod1 hhp0_le (binaryEntropy_nonneg_unit (by linarith only [hp0_ge, hd_mil]) hp0_le1) (mul_nonneg (by norm_num) hd.1.le)
        nlinarith only [hprod2, pow_nonneg hd.1.le 2, hlog50]
      have hterm2 : t0 * (binaryEntropy b0 - binaryEntropy ((1 - b0) * p0)) ≤ 2 * d ^ 2 := by
        have hsub : binaryEntropy b0 - binaryEntropy ((1 - b0) * p0) ≤ 16 * d ^ 2 := by linarith only [hhb0_le1, hharg_ge]
        nlinarith only [hsub, ht0_lt_d, ht0_pos, hd_mil, pow_nonneg hd.1.le 2]
      have heq : (1 - t0) * binaryEntropy b0 + (1 - (1 - t0)) * (binaryEntropy ((1 - b0) * p0) - (1 - b0) * binaryEntropy p0) =
          binaryEntropy b0 - t0 * (binaryEntropy b0 - binaryEntropy ((1 - b0) * p0)) - t0 * (1 - b0) * binaryEntropy p0 := by
        ring
      rw [heq]; linarith only [hhb0_ge, hterm1, hterm2, sq_nonneg d]
    have h1 : (1 - q) * (1 - (7 / 10) * d ^ 2 * log2 (1 / d) - 10 * d ^ 2) ≤ (1 - q) * rho2 (1 - t0) b0 :=
      mul_le_mul_of_nonneg_left hrho2_0 h1q_pos.le
    have h2 : 1 - d ≤ (1 - q) * (1 - (7 / 10) * d ^ 2 * log2 (1 / d) - 10 * d ^ 2) := by
      dsimp only [q]
      have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
      have hrem_small : (d - d ^ 2 * log2 (1 / d)) * ((7 / 10) * d ^ 2 * log2 (1 / d) + 10 * d ^ 2) ≤
          (1 / 100) * (d ^ 2 * log2 (1 / d)) := by
        have h1' : (7 / 10) * d ^ 2 * log2 (1 / d) + 10 * d ^ 2 ≤ d ^ 2 * log2 (1 / d) := by
          nlinarith only [hd2, hlog50]
        have h2' : 0 ≤ d - d ^ 2 * log2 (1 / d) := hq_pos.le
        have h3' : d - d ^ 2 * log2 (1 / d) ≤ 1 / 100 := by linarith only [hq_lt_d, hd_mil]
        have h4' : 0 ≤ (7 / 10) * d ^ 2 * log2 (1 / d) + 10 * d ^ 2 := by nlinarith only [hd2, hlog50]
        nlinarith only [h1', h2', h3', h4']
      have hid : (1 - (d - d ^ 2 * log2 (1 / d))) * (1 - (7 / 10) * d ^ 2 * log2 (1 / d) - 10 * d ^ 2) - (1 - d) =
          (3 / 10) * (d ^ 2 * log2 (1 / d)) - 10 * d ^ 2 +
            (d - d ^ 2 * log2 (1 / d)) * ((7 / 10) * d ^ 2 * log2 (1 / d) + 10 * d ^ 2) := by ring
      have hpos_rem : 0 ≤ (d - d ^ 2 * log2 (1 / d)) * ((7 / 10) * d ^ 2 * log2 (1 / d) + 10 * d ^ 2) :=
        mul_nonneg hq_pos.le (by nlinarith only [hd2, hlog50])
      nlinarith only [hid, hpos_rem, hd2, hlog50]
    nlinarith only [h1, h2, hq_pos, hrho2_1]
  -- Forward-rate lower bound: `E[B h(T)] ≥ h(d)/2 + (1/ln 2 - ε) d^(3/2)`!
  have hR1_genie : binaryEntropy d / 2 + (1 / Real.log 2 - ε) * d ^ (3 / 2 : ℝ) ≤
      ∑ u : Fin 2, w u * (B u * binaryEntropy (T u)) := by
    simp only [Fin.sum_univ_two, w, T, B, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    -- `h(t0) ≥ h(d) - h'(t0) * (d - t0)` by concavity of `h` at `t0`:
    have hht0_ge : binaryEntropy d - binaryEntropyDeriv t0 * (d - t0) ≤ binaryEntropy t0 := by
      have h := binaryEntropy_le_tangent ht0_pos (by linarith only [ht0_lt_d, hd_mil]) hd.1.le (by linarith only [hd_mil])
      linarith only [h]
    -- `h'(t0) - h'(d) = log₂(d / t0) + log₂((1 - t0)/(1 - d)) ≤ 4 (d - t0) / d`:
    have hh'diff : binaryEntropyDeriv t0 - binaryEntropyDeriv d ≤ 4 * (d - t0) / d := by
      unfold binaryEntropyDeriv log2
      rw [← sub_div, ← Real.log_div (div_pos h1t0_pos ht0_pos).ne' (div_pos h1d hd.1).ne']
      have hratio : ((1 - t0) / t0) / ((1 - d) / d) = 1 + (d - t0) / (t0 * (1 - d)) := by
        field_simp [ht0_pos.ne', h1d.ne']; ring
      rw [hratio]
      have hlog : Real.log (1 + (d - t0) / (t0 * (1 - d))) ≤ (d - t0) / (t0 * (1 - d)) := by
        have hpos : 0 < 1 + (d - t0) / (t0 * (1 - d)) :=
          add_pos one_pos (div_pos (sub_pos.mpr ht0_lt_d) (mul_pos ht0_pos h1d))
        linarith only [Real.log_le_sub_one_of_pos hpos]
      have hdiv_le : (d - t0) / (t0 * (1 - d)) / Real.log 2 ≤ 4 * (d - t0) / d := by
        rw [div_div, div_le_div_iff₀ (mul_pos (mul_pos ht0_pos h1d) hl2) hd.1]
        have h1 : d / 2 * (1 - d) * Real.log 2 ≤ t0 * (1 - d) * Real.log 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht0_ge_half_d h1d.le) hl2.le
        have h2 : (1 / 4 : ℝ) * d ≤ d / 2 * (1 - d) * Real.log 2 := by
          have h12 : (1 / 2 : ℝ) ≤ (1 - d) * Real.log 2 := by nlinarith only [hl2_gt, hd_mil]
          nlinarith only [h12, hd.1]
        have h3 : d ≤ 4 * (t0 * (1 - d) * Real.log 2) := by linarith only [h1, h2]
        have h4 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr ht0_lt_d.le)
        linarith only [h4, show 4 * (d - t0) * (t0 * (1 - d) * Real.log 2) = (d - t0) * (4 * (t0 * (1 - d) * Real.log 2)) by ring]
      exact (div_le_div_of_nonneg_right hlog hl2.le).trans hdiv_le
    -- `d - t0 = q * (t_star - d) / (1 - q) ≤ 3 d^(3/2)`:
    have hdt0_eq : (1 - q) * (d - t0) = q * (t_star - d) := by
      dsimp only [t0]; field_simp [h1q_pos.ne']; ring
    have hdt0_le : d - t0 ≤ 3 * d ^ (3 / 2 : ℝ) := by
      have hpow : d * d ^ (1 / 2 : ℝ) = d ^ (3 / 2 : ℝ) := by
        calc d * d ^ (1 / 2 : ℝ) = d ^ (1 : ℝ) * d ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
          _ = d ^ ((1 : ℝ) + (1 / 2 : ℝ)) := (Real.rpow_add hd.1 _ _).symm
          _ = d ^ (3 / 2 : ℝ) := by norm_num
      have h1 : q * (t_star - d) ≤ 2 * d ^ (3 / 2 : ℝ) := by
        calc q * (t_star - d) ≤ d * (2 * d ^ (1 / 2 : ℝ)) :=
              mul_le_mul hq_lt_d.le (by linarith only [ht_star_le, hd.1]) (sub_nonneg.mpr ht_star_gt_d.le) hd.1.le
          _ = 2 * d ^ (3 / 2 : ℝ) := by rw [← hpow]; ring
      have h2 : (2 / 3 : ℝ) ≤ 1 - q := by linarith only [hq_lt_d, hd_mil]
      have h3 : (2 / 3 : ℝ) * (d - t0) ≤ (1 - q) * (d - t0) :=
        mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr ht0_lt_d.le)
      linarith only [hdt0_eq, h1, h3]
    have hh'diff_mul : (binaryEntropyDeriv t0 - binaryEntropyDeriv d) * (d - t0) ≤ 36 * d ^ 2 := by
      have hsq : (d ^ (3 / 2 : ℝ)) ^ 2 = d ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd.1.le]; norm_num
      have h1 : (4 * (d - t0) / d) * (d - t0) = 4 * (d - t0) ^ 2 / d := by ring
      have h2 : (d - t0) ^ 2 ≤ 9 * d ^ 3 := by
        have := sq_le_sq' (by linarith [Real.rpow_nonneg hd.1.le (3 / 2 : ℝ)]) hdt0_le
        linarith [show (3 * d ^ (3 / 2 : ℝ)) ^ 2 = 9 * (d ^ (3 / 2 : ℝ)) ^ 2 by ring]
      have h3 : 4 * (d - t0) ^ 2 / d ≤ 36 * d ^ 2 := by
        rw [div_le_iff₀ hd.1]; linarith [show 36 * d ^ 2 * d = 36 * d ^ 3 by ring]
      calc (binaryEntropyDeriv t0 - binaryEntropyDeriv d) * (d - t0)
          ≤ (4 * (d - t0) / d) * (d - t0) := mul_le_mul_of_nonneg_right hh'diff (by linarith)
        _ = 4 * (d - t0) ^ 2 / d := h1
        _ ≤ 36 * d ^ 2 := h3
    have hht0_ge2 : binaryEntropy d - 2 * lam * (d - t0) - 36 * d ^ 2 ≤ binaryEntropy t0 := by
      have hlam2 : binaryEntropyDeriv d = 2 * lam := by dsimp only [lam]; ring
      have hexp : (binaryEntropyDeriv t0 - 2 * lam) * (d - t0) =
          binaryEntropyDeriv t0 * (d - t0) - 2 * lam * (d - t0) := by ring
      rw [hlam2] at hh'diff_mul
      linarith only [hht0_ge, hh'diff_mul, hexp]
    -- Also `h(t_star) - lam * t_star = Kd d 1 = log₂(1 + r_half)`!
    have hht_star_eq : binaryEntropy t_star - lam * t_star = log2 (1 + r_half) := by
      have h1t : 1 - t_star = 1 / (1 + r_half) := by dsimp only [t_star]; field_simp [(by linarith : (1 + r_half) ≠ 0)]; ring
      have hlam_eq : lam = log2 (1 / r_half) := by
        dsimp only [r_half]; unfold log2
        rw [one_div, ← Real.rpow_neg zero_le_two, neg_neg, Real.log_rpow zero_lt_two, mul_div_cancel_right₀ _ hl2.ne']
      unfold binaryEntropy negPLogP log2
      simp only [not_le.mpr ht_star_pos, not_le.mpr (sub_pos.mpr ht_star_lt1), ↓reduceIte]
      rw [h1t, hlam_eq]; unfold log2
      have hlogt : Real.log t_star = Real.log r_half - Real.log (1 + r_half) := by
        dsimp only [t_star]; exact Real.log_div hr_half_pos.ne' (by linarith)
      have hlog1t : Real.log (1 / (1 + r_half)) = -Real.log (1 + r_half) := by rw [one_div, Real.log_inv]
      have hlog1r : Real.log (1 / r_half) = -Real.log r_half := by rw [one_div, Real.log_inv]
      rw [hlogt, hlog1t, hlog1r]
      dsimp only [t_star]
      field_simp [hl2.ne', (by linarith : (1 + r_half) ≠ 0)]; ring
    -- Lower bound `log₂(1 + r_half) ≥ (1 / ln 2) d^(1/2) - 2 d`:
    have hlog_r_ge : (1 / Real.log 2) * d ^ (1 / 2 : ℝ) - 3 * d ≤ log2 (1 + r_half) := by
      have h1 := log_one_add_ge_sub_sq hr_half_pos.le
      unfold log2
      have h2 : (r_half - r_half ^ 2 / 2) / Real.log 2 ≤ Real.log (1 + r_half) / Real.log 2 :=
        div_le_div_of_nonneg_right h1 hl2.le
      have hr2 : r_half ^ 2 ≤ 4 * d := by
        have hsq : (d ^ (1 / 2 : ℝ)) ^ 2 = d := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hd.1.le]; norm_num
        have := sq_le_sq' (by linarith [Real.rpow_nonneg hd.1.le (1 / 2 : ℝ)]) hr_half_le
        linarith [show (2 * d ^ (1 / 2 : ℝ)) ^ 2 = 4 * (d ^ (1 / 2 : ℝ)) ^ 2 by ring]
      have h3 : r_half ^ 2 / 2 / Real.log 2 ≤ 3 * d := by
        rw [div_div, div_le_iff₀ (by positivity)]; nlinarith [hl2_gt]
      have h4 : (1 / Real.log 2) * d ^ (1 / 2 : ℝ) ≤ r_half / Real.log 2 := by
        rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hr_half_ge hl2.le
      linarith [show (r_half - r_half ^ 2 / 2) / Real.log 2 = r_half / Real.log 2 - r_half ^ 2 / 2 / Real.log 2 by ring]
    -- Also `Kd d (1/2) = h(d)/2 - lam * d ≤ 2 d`:
    have hKd_half_le : binaryEntropy d / 2 - lam * d ≤ 2 * d := by
      rw [← Kd_half hd.1 (by linarith)]
      unfold Kd; simp only [show (1 / 2 : ℝ) ≠ 0 by norm_num, ↓reduceIte]
      have hpow : (2 : ℝ) ^ (-lam / (1 / 2)) = d / (1 - d) := by
        have h1 : -lam / (1 / 2) = (-lam) * 2 := by ring
        rw [h1, Real.rpow_mul zero_le_two, show (2 : ℝ) ^ (-lam) = r_half from rfl, hr_half_eq]
        rw [← Real.rpow_mul (div_pos hd.1 h1d).le]; norm_num
      rw [hpow]; unfold log2
      have hlog : Real.log (1 + d / (1 - d)) ≤ d / (1 - d) := by
        have hpos : 0 < 1 + d / (1 - d) := add_pos one_pos (div_pos hd.1 h1d)
        linarith only [Real.log_le_sub_one_of_pos hpos]
      have hd1d : d / (1 - d) ≤ 2 * d := by rw [div_le_iff₀ h1d]; nlinarith only [hd.1, hd_mil]
      have hdiv : (1 / 2) * (Real.log (1 + d / (1 - d)) / Real.log 2) ≤ (1 / 2) * ((2 * d) / Real.log 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hlog.trans hd1d) hl2.le) (by norm_num)
      have hconst : (1 / 2) * ((2 * d) / Real.log 2) ≤ 2 * d := by
        rw [show (1 / 2) * ((2 * d) / Real.log 2) = d / Real.log 2 by ring, div_le_iff₀ hl2]
        nlinarith only [hl2_gt, hd.1]
      linarith only [hdiv, hconst]
    -- Now combine `(1 - q) * b0 * h(t0) + q * h(t_star)`!
    have h1qb0 : (1 - q) * b0 ≥ (1 - q) / 2 - d := by
      have hid : (1 - q) * b0 = (1 - q) / 2 - (1 - q) * (1 / 2 - b0) := by ring
      nlinarith only [hid, hhalf_sub_b0, h1q_pos, hq_pos, hb0_lt_half]
    have hhd_le : binaryEntropy d ≤ 2 * d * log2 (1 / d) := by
      have h1 := binaryEntropy_le_mul_log2_e_div hd.1 (by linarith only [hd_mil])
      have h2 : log2 (Real.exp 1 / d) ≤ 2 * log2 (1 / d) := by
        unfold log2
        rw [Real.log_div (Real.exp_pos 1).ne' hd.1.ne', Real.log_exp,
          show Real.log (1 / d) = -Real.log d by rw [one_div, Real.log_inv]]
        have h1l2 : 1 / Real.log 2 ≤ 2 := by rw [div_le_iff₀ hl2]; linarith only [hl2_gt]
        have hlog50' : 50 ≤ -Real.log d / Real.log 2 := by
          unfold log2 at hlog50; rwa [one_div, Real.log_inv] at hlog50
        linarith only [h1l2, hlog50', show (1 - Real.log d) / Real.log 2 = 1 / Real.log 2 + (-Real.log d / Real.log 2) by ring]
      nlinarith only [h1, h2, hd.1]
    have hmain_ge : (1 - q) * b0 * binaryEntropy t0 + q * binaryEntropy t_star ≥
        binaryEntropy d / 2 + q * ((1 / Real.log 2) * d ^ (1 / 2 : ℝ) - 5 * d) - 3 * d ^ 2 * log2 (1 / d) - 36 * d ^ 2 := by
      have h1 : (1 - q) * b0 * binaryEntropy t0 ≥
          ((1 - q) / 2 - d) * binaryEntropy d - (1 - q) * lam * (d - t0) - 36 * d ^ 2 := by
        have hpos_coef : 0 ≤ (1 - q) * b0 := mul_nonneg h1q_pos.le hb0_pos.le
        have ha := mul_le_mul_of_nonneg_left hht0_ge2 hpos_coef
        have hb : (1 - q) * b0 * (2 * lam * (d - t0)) ≤ (1 - q) * lam * (d - t0) := by
          have hlam_nn : 0 ≤ lam := by
            dsimp only [lam]; unfold binaryEntropyDeriv log2
            exact div_nonneg (div_nonneg (Real.log_nonneg ((one_le_div hd.1).mpr (by linarith only [hd_mil]))) hl2.le) (by norm_num)
          have hnn : 0 ≤ lam * (d - t0) := mul_nonneg hlam_nn (sub_nonneg.mpr ht0_lt_d.le)
          calc (1 - q) * b0 * (2 * lam * (d - t0))
              = (2 * b0) * ((1 - q) * (lam * (d - t0))) := by ring
            _ ≤ 1 * ((1 - q) * (lam * (d - t0))) :=
                  mul_le_mul_of_nonneg_right (by linarith only [hb0_lt_half]) (mul_nonneg h1q_pos.le hnn)
            _ = (1 - q) * lam * (d - t0) := by ring
        have hc : (1 - q) * b0 * (36 * d ^ 2) ≤ 36 * d ^ 2 := by
          have hle1 : (1 - q) * b0 ≤ 1 := by nlinarith only [hq_pos, hb0_lt_half, h1q_pos, hb0_pos]
          nlinarith only [hle1, sq_nonneg d]
        have hd' : ((1 - q) / 2 - d) * binaryEntropy d ≤ (1 - q) * b0 * binaryEntropy d :=
          mul_le_mul_of_nonneg_right h1qb0 (binaryEntropy_nonneg_unit hd.1.le (by linarith only [hd_mil]))
        linarith only [ha, hb, hc, hd',
          show (1 - q) * b0 * (binaryEntropy d - 2 * lam * (d - t0) - 36 * d ^ 2) =
            (1 - q) * b0 * binaryEntropy d - (1 - q) * b0 * (2 * lam * (d - t0)) - (1 - q) * b0 * (36 * d ^ 2) by ring]
      have h2 : (1 - q) * lam * (d - t0) = q * lam * (t_star - d) := by
        have h := congrArg (lam * ·) hdt0_eq
        linarith only [h, show lam * ((1 - q) * (d - t0)) = (1 - q) * lam * (d - t0) by ring,
          show lam * (q * (t_star - d)) = q * lam * (t_star - d) by ring]
      have h3 : ((1 - q) / 2 - d) * binaryEntropy d - q * lam * (t_star - d) + q * binaryEntropy t_star =
          binaryEntropy d / 2 - d * binaryEntropy d + q * (binaryEntropy t_star - lam * t_star - (binaryEntropy d / 2 - lam * d)) := by
        ring
      have h4 : d * binaryEntropy d ≤ 2 * d ^ 2 * log2 (1 / d) := by nlinarith only [hd.1, hhd_le]
      have h5 : (1 / Real.log 2) * d ^ (1 / 2 : ℝ) - 5 * d ≤
          binaryEntropy t_star - lam * t_star - (binaryEntropy d / 2 - lam * d) := by
        linarith only [hht_star_eq, hlog_r_ge, hKd_half_le]
      have h6 := mul_le_mul_of_nonneg_left h5 hq_pos.le
      have hdl_nn : 0 ≤ d ^ 2 * log2 (1 / d) := mul_nonneg (sq_nonneg d) (by linarith only [hlog50])
      linarith only [h1, h2, h3, h4, h6, hdl_nn]
    -- Finally expand `q * ((1 / ln 2) d^(1/2) - 5 d) = (1 / ln 2) d^(3/2) - O(d² log₂(1/d))`:
    have hpow32 : d * d ^ (1 / 2 : ℝ) = d ^ (3 / 2 : ℝ) := by
      calc d * d ^ (1 / 2 : ℝ) = d ^ (1 : ℝ) * d ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
        _ = d ^ ((1 : ℝ) + (1 / 2 : ℝ)) := (Real.rpow_add hd.1 _ _).symm
        _ = d ^ (3 / 2 : ℝ) := by norm_num
    have hpow2 : d ^ 2 = d ^ (1 / 2 : ℝ) * d ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_add hd.1]; norm_num
    have hq_exp : q * ((1 / Real.log 2) * d ^ (1 / 2 : ℝ) - 5 * d) ≥
        (1 / Real.log 2) * d ^ (3 / 2 : ℝ) - 2 * d ^ 2 * log2 (1 / d) - 5 * d ^ 2 := by
      dsimp only [q]
      have h1 : (d ^ 2 * log2 (1 / d)) * ((1 / Real.log 2) * d ^ (1 / 2 : ℝ)) ≤ 2 * d ^ 2 * log2 (1 / d) := by
        have hconst : (1 / Real.log 2) * d ^ (1 / 2 : ℝ) ≤ 2 := by
          have h1' : 1 / Real.log 2 ≤ 2 := by rw [div_le_iff₀ hl2]; linarith only [hl2_gt]
          nlinarith only [h1', hd_sqrt, Real.rpow_nonneg hd.1.le (1 / 2 : ℝ)]
        have hdl_nn : 0 ≤ d ^ 2 * log2 (1 / d) := mul_nonneg (sq_nonneg d) (by linarith only [hlog50])
        nlinarith only [hconst, hdl_nn]
      have h2 : 0 ≤ (d ^ 2 * log2 (1 / d)) * (5 * d) :=
        mul_nonneg (mul_nonneg (sq_nonneg d) (by linarith only [hlog50])) (by linarith only [hd.1])
      have hexp : (d - d ^ 2 * log2 (1 / d)) * ((1 / Real.log 2) * d ^ (1 / 2 : ℝ) - 5 * d) =
          (1 / Real.log 2) * (d * d ^ (1 / 2 : ℝ)) - 5 * d ^ 2 -
            (d ^ 2 * log2 (1 / d)) * ((1 / Real.log 2) * d ^ (1 / 2 : ℝ)) +
            (d ^ 2 * log2 (1 / d)) * (5 * d) := by ring
      rw [hpow32] at hexp
      linarith only [hexp, h1, h2]
    have herr_le : 5 * d ^ 2 * log2 (1 / d) + 41 * d ^ 2 ≤ ε * d ^ (3 / 2 : ℝ) := by
      have h1 : 5 * d ^ 2 * log2 (1 / d) + 41 * d ^ 2 ≤ 6 * d ^ 2 * log2 (1 / d) := by
        nlinarith only [sq_nonneg d, hlog50]
      have h2 : 6 * d ^ 2 * log2 (1 / d) = (6 * d ^ (1 / 2 : ℝ) * log2 (1 / d)) * d ^ (3 / 2 : ℝ) := by
        rw [hpow2]; ring
      rw [h2] at h1
      have h3 : 6 * d ^ (1 / 2 : ℝ) * log2 (1 / d) ≤ ε := by
        have hnn : 0 ≤ d ^ (1 / 2 : ℝ) * log2 (1 / d) :=
          mul_nonneg (Real.rpow_nonneg hd.1.le _) (by linarith only [hlog50])
        linarith only [hrem_log, hnn]
      exact h1.trans (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hd.1.le _))
    linarith only [hmain_ge, hq_exp, herr_le,
      show (1 / Real.log 2 - ε) * d ^ (3 / 2 : ℝ) = (1 / Real.log 2) * d ^ (3 / 2 : ℝ) - ε * d ^ (3 / 2 : ℝ) by ring]
  -- Ungenied direction-1 bound: `EB * h(EBT / EB) ≥ h(d)/2 + (1/ln 2) d^(3/2)`!
  have hR1_ungenied : binaryEntropy d / 2 + (1 / Real.log 2 - ε) * d ^ (3 / 2 : ℝ) ≤
      (∑ u : Fin 2, w u * B u) *
        binaryEntropy ((∑ u : Fin 2, w u * (B u * T u)) / (∑ u : Fin 2, w u * B u)) := by
    set EB := ∑ u : Fin 2, w u * B u
    set EBT := ∑ u : Fin 2, w u * (B u * T u)
    have hEB_ge : 1 / 2 ≤ EB := by
      dsimp only [EB]; simp only [Fin.sum_univ_two, w, B, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
      have h1 : (1 - q) * b0 + q = 1 / 2 + q * (t_star - t0) / (2 * (1 - t0)) := by
        dsimp only [b0]; field_simp [h1q_pos.ne', h1t0_pos.ne']; ring
      rw [h1]
      have hnn : 0 ≤ q * (t_star - t0) / (2 * (1 - t0)) :=
        div_nonneg (mul_nonneg hq_pos.le (by linarith only [ht_star_gt_d, ht0_lt_d])) (by linarith only [h1t0_pos])
      linarith only [hnn]
    have hEB_le1 : EB ≤ 1 := by
      calc EB ≤ ∑ u : Fin 2, w u * 1 := Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hB_bd u).2 (hw_nn u)
        _ = 1 := by simp [hw_sum]
    have hEB_pos : 0 < EB := by linarith only [hEB_ge]
    have hEBT_diff : EBT - d * EB ≥ (1 / 5) * d ^ (3 / 2 : ℝ) := by
      have hid : EBT - d * EB = q * (t_star - d) * (1 - b0) := by
        dsimp only [EBT, EB]
        simp only [Fin.sum_univ_two, w, T, B, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_one]
        have hdt : (1 - q) * (t0 - d) = -q * (t_star - d) := by
          dsimp only [t0]; field_simp [h1q_pos.ne']; ring
        rw [show (1 - q) * (b0 * t0) + q * t_star - d * ((1 - q) * b0 + q) =
          b0 * ((1 - q) * (t0 - d)) + q * (t_star - d) by ring, hdt]; ring
      rw [hid]
      have hpow : d * d ^ (1 / 2 : ℝ) = d ^ (3 / 2 : ℝ) := by
        calc d * d ^ (1 / 2 : ℝ) = d ^ (1 : ℝ) * d ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
          _ = d ^ ((1 : ℝ) + (1 / 2 : ℝ)) := (Real.rpow_add hd.1 _ _).symm
          _ = d ^ (3 / 2 : ℝ) := by norm_num
      have hq_ge : (9 / 10) * d ≤ q := by dsimp only [q]; nlinarith only [hd_log_le, hd.1]
      have hts_ge : (9 / 20) * d ^ (1 / 2 : ℝ) ≤ t_star - d := by
        have hd_le : d ≤ (1 / 20) * d ^ (1 / 2 : ℝ) := by
          have hsq : d = d ^ (1 / 2 : ℝ) * d ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hd.1]; norm_num
          nlinarith only [hsq, hd_sqrt, Real.rpow_pos_of_pos hd.1 (1 / 2 : ℝ)]
        linarith only [ht_star_ge, hd_le]
      have h1b0 : 1 / 2 ≤ 1 - b0 := by linarith only [hb0_lt_half]
      calc q * (t_star - d) * (1 - b0)
          ≥ ((9 / 10) * d) * ((9 / 20) * d ^ (1 / 2 : ℝ)) * (1 / 2) := by
            refine mul_le_mul (mul_le_mul hq_ge hts_ge (mul_nonneg (by norm_num) (Real.rpow_nonneg hd.1.le _)) hq_pos.le)
              h1b0 (by norm_num) (mul_nonneg hq_pos.le (sub_nonneg.mpr ht_star_gt_d.le))
        _ = (81 / 400) * (d * d ^ (1 / 2 : ℝ)) := by ring
        _ ≥ (1 / 5) * d ^ (3 / 2 : ℝ) := by rw [hpow]; nlinarith only [Real.rpow_nonneg hd.1.le (3 / 2 : ℝ)]
    set u := EBT / EB
    have hu_ge : d + (1 / 5) * d ^ (3 / 2 : ℝ) ≤ u := by
      dsimp only [u]; rw [le_div_iff₀ hEB_pos]
      have h1 : (1 / 5) * d ^ (3 / 2 : ℝ) * EB ≤ (1 / 5) * d ^ (3 / 2 : ℝ) :=
        mul_le_of_le_one_right (mul_nonneg (by norm_num) (Real.rpow_nonneg hd.1.le _)) hEB_le1
      linarith only [hEBT_diff, h1, show (d + (1 / 5) * d ^ (3 / 2 : ℝ)) * EB = d * EB + (1 / 5) * d ^ (3 / 2 : ℝ) * EB by ring]
    have hu_le : u ≤ 1 / 4 := by
      dsimp only [u]; rw [div_le_iff₀ hEB_pos]
      have hEBT_le : EBT ≤ d + t_star := by
        dsimp only [EBT]
        simp only [Fin.sum_univ_two, w, T, B, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
        have h1 : (1 - q) * (b0 * t0) ≤ d := by
          have hb0t0 : b0 * t0 ≤ d := by nlinarith only [hb0_lt_half, hb0_pos, ht0_lt_d, ht0_pos]
          nlinarith only [hb0t0, h1q_pos, hq_pos, hd.1]
        have h2 : q * t_star ≤ t_star := by nlinarith only [hq_lt_d, hd_mil, ht_star_pos]
        linarith only [h1, h2]
      linarith only [hEBT_le, hEB_ge, hd_mil, ht_star_le, hd_sqrt]
    set v : ℝ := d + (1 / 5) * d ^ (3 / 2 : ℝ)
    have hv_pos : 0 < v := add_pos hd.1 (mul_pos (by norm_num) (Real.rpow_pos_of_pos hd.1 _))
    have hv_le_u : v ≤ u := hu_ge
    have hv_le14 : v ≤ 1 / 4 := hv_le_u.trans hu_le
    have hhu_ge_hv : binaryEntropy v ≤ binaryEntropy u := by
      have hmono : MonotoneOn binaryEntropy (Set.Icc 0 (1 / 2)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) continuous_binaryEntropy.continuousOn
        · intro x hx; rw [interior_Icc] at hx
          exact (hasDerivAt_binaryEntropy hx.1 (by linarith [hx.2])).differentiableAt.differentiableWithinAt
        · intro x hx; rw [interior_Icc] at hx
          rw [(hasDerivAt_binaryEntropy hx.1 (by linarith [hx.2])).deriv]
          unfold binaryEntropyDeriv log2
          exact div_nonneg (Real.log_nonneg ((one_le_div hx.1).mpr (by linarith [hx.2]))) hl2.le
      exact hmono ⟨hv_pos.le, by linarith⟩ ⟨by linarith, by linarith⟩ hv_le_u
    have hhv_ge : binaryEntropy d + (1 / 5) * d ^ (3 / 2 : ℝ) * binaryEntropyDeriv v ≤ binaryEntropy v := by
      have h := binaryEntropy_le_tangent hv_pos (by linarith only [hv_le14]) hd.1.le (by linarith only [hd_mil])
      rw [show d - v = -((1 / 5) * d ^ (3 / 2 : ℝ)) by dsimp only [v]; ring] at h
      linarith only [h]
    have hh'v_ge : 16 ≤ binaryEntropyDeriv v := by
      unfold binaryEntropyDeriv log2
      rw [le_div_iff₀ hl2]
      have hv_le2d : v ≤ 2 * d := by
        dsimp only [v]
        have hpow : d ^ (3 / 2 : ℝ) = d * d ^ (1 / 2 : ℝ) := by
          calc d ^ (3 / 2 : ℝ) = d ^ ((1 : ℝ) + (1 / 2 : ℝ)) := by norm_num
            _ = d ^ (1 : ℝ) * d ^ (1 / 2 : ℝ) := Real.rpow_add hd.1 _ _
            _ = d * d ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
        rw [hpow]; nlinarith only [hd_sqrt, hd.1]
      have hpow : (2 : ℝ) ^ (16 : ℕ) ≤ (1 - v) / v := by
        rw [le_div_iff₀ hv_pos]; norm_num; linarith only [hv_le2d, hd_mil]
      have hlog := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hlog; push_cast at hlog; linarith only [hlog]
    have hhu_ge2 : binaryEntropy d + (16 / 5) * d ^ (3 / 2 : ℝ) ≤ binaryEntropy u := by
      have h1 : (1 / 5) * d ^ (3 / 2 : ℝ) * 16 ≤ (1 / 5) * d ^ (3 / 2 : ℝ) * binaryEntropyDeriv v :=
        mul_le_mul_of_nonneg_left hh'v_ge (mul_nonneg (by norm_num) (Real.rpow_nonneg hd.1.le _))
      linarith only [hhu_ge_hv, hhv_ge, h1]
    have hEB_hu : (1 / 2) * binaryEntropy u ≤ EB * binaryEntropy u :=
      mul_le_mul_of_nonneg_right hEB_ge (binaryEntropy_nonneg_unit (by linarith only [hv_pos, hv_le_u]) (by linarith only [hu_le]))
    have hconst : 1 / Real.log 2 ≤ 8 / 5 := by rw [div_le_iff₀ hl2]; linarith only [hl2_gt]
    have h1 : (1 / Real.log 2 - ε) * d ^ (3 / 2 : ℝ) ≤ (8 / 5) * d ^ (3 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hconst, hε]) (Real.rpow_nonneg hd.1.le _)
    linarith only [hhu_ge2, hEB_hu, h1]
  -- Package into `F_HW d` and `F_genie d`!
  set R₁_w : ℝ := binaryEntropy d / 2 + (1 / Real.log 2 - ε) * d ^ (3 / 2 : ℝ)
  have hR₁_w_nn : 0 ≤ max 0 R₁_w := le_max_left _ _
  -- Check `BddAbove` for `F_HW` and `F_genie` (from `F_HW_and_genie_upper`? Even simpler: every `p ∈ closure R_HW` / `closure R_genie` has `p.1 ≤ 1`!):
  have hR_genie_le1 : ∀ p ∈ closure R_genie, p.1 ≤ 1 := by
    have hsub : R_genie ⊆ { q : ℝ × ℝ | q.1 ≤ 1 } := by
      rintro ⟨r1, r2⟩ ⟨_, _, k, w', T', B', hw', hw1', hT', hB', h1', _⟩
      have hle : ∑ u, w' u * (B' u * binaryEntropy (T' u)) ≤ 1 := by
        calc ∑ u, w' u * (B' u * binaryEntropy (T' u))
            ≤ ∑ u, w' u * 1 := Finset.sum_le_sum fun u _ => by
                apply mul_le_mul_of_nonneg_left _ (hw' u)
                have hbe : binaryEntropy (T' u) ≤ 1 := by
                  have h := one_sub_binaryEntropy_ge_quad (hT' u).1 (hT' u).2
                  linarith [mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hl2.le) (sq_nonneg (T' u - 1 / 2))]
                nlinarith [(hB' u).1, (hB' u).2, binaryEntropy_nonneg_unit (hT' u).1 (hT' u).2]
          _ = 1 := by simp [hw1']
      exact (h1'.trans (min_le_left _ _)).trans hle
    exact closure_minimal hsub (isClosed_le continuous_fst continuous_const)
  have hR_HW_le1 : ∀ p ∈ closure R_HW, p.1 ≤ 1 := by
    have hsub : R_HW ⊆ { q : ℝ × ℝ | q.1 ≤ 1 } := by
      rintro ⟨r1, r2⟩ hHW
      rw [hw_region_closed_form] at hHW
      rcases hHW with ⟨_, _, k, w', α', β', hw', hw1', hα', hβ', h1', _⟩
      have hle : ∑ u, w' u * rho1 (α' u) (β' u) ≤ 1 := by
        calc ∑ u, w' u * rho1 (α' u) (β' u)
            ≤ ∑ u, w' u * 1 := Finset.sum_le_sum fun u _ => by
                apply mul_le_mul_of_nonneg_left _ (hw' u)
                have h1 := (rho1_bounds (hα' u).1 (hα' u).2 (hβ' u).1 (hβ' u).2).2
                have h2 := one_sub_binaryEntropy_ge_quad (hα' u).1 (hα' u).2
                linarith [mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hl2.le) (sq_nonneg (α' u - 1 / 2))]
          _ = 1 := by simp [hw1']
      exact (h1'.trans (min_le_left _ _)).trans hle
    exact closure_minimal hsub (isClosed_le continuous_fst continuous_const)
  have hR1_HW_ge : R₁_w ≤ ∑ u : Fin 2, w u * rho1 (1 - T u) (B u) := by
    refine hR1_genie.trans (Finset.sum_le_sum fun u _ => ?_)
    exact mul_le_mul_of_nonneg_left (bh_le_rho1 (hT_bd u).1 (hT_bd u).2 (hB_bd u).1 (hB_bd u).2) (hw_nn u)
  -- Check that `E[B * (1 - T)] / EB` has the same binary entropy as `E[B * T] / EB`!
  have hE1TB_symm : (∑ u : Fin 2, w u * B u) *
      binaryEntropy ((∑ u : Fin 2, w u * ((1 - T u) * B u)) / (∑ u : Fin 2, w u * B u)) =
      (∑ u : Fin 2, w u * B u) *
      binaryEntropy ((∑ u : Fin 2, w u * (B u * T u)) / (∑ u : Fin 2, w u * B u)) := by
    have hEB_pos : 0 < ∑ u : Fin 2, w u * B u := by
      simp only [Fin.sum_univ_two, w, B, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
      exact add_pos (mul_pos h1q_pos hb0_pos) hq_pos
    have hcomp : (∑ u : Fin 2, w u * ((1 - T u) * B u)) / (∑ u : Fin 2, w u * B u) =
        1 - (∑ u : Fin 2, w u * (B u * T u)) / (∑ u : Fin 2, w u * B u) := by
      have hsum : (∑ u : Fin 2, w u * ((1 - T u) * B u)) + (∑ u : Fin 2, w u * (B u * T u)) =
          ∑ u : Fin 2, w u * B u := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u _ => by ring
      rw [eq_sub_iff_add_eq, ← add_div, hsum, div_self hEB_pos.ne']
    rw [hcomp, ← binaryEntropy_symm]
  constructor
  · -- `F_HW d ≥ R₁_w`:
    refine (le_max_right 0 R₁_w).trans (le_csSup ⟨1, fun r ⟨r2, hr, _⟩ => hR_HW_le1 (r, r2) hr⟩ ?_)
    refine ⟨1 - d, subset_closure ?_, le_rfl⟩
    rw [hw_region_closed_form]
    refine ⟨hR₁_w_nn, h1d.le, 2, w, fun u => 1 - T u, B, hw_nn, hw_sum,
      fun u => ⟨sub_nonneg.mpr (hT_bd u).2, by linarith [(hT_bd u).1]⟩, hB_bd, ?_, ?_⟩
    · refine max_le ?_ (le_min hR1_HW_ge ?_)
      · refine le_min
          (Finset.sum_nonneg fun u _ => mul_nonneg (hw_nn u) (rho1_bounds (sub_nonneg.mpr (hT_bd u).2) (by linarith [(hT_bd u).1]) (hB_bd u).1 (hB_bd u).2).1)
          ?_
        rw [hE1TB_symm]
        refine mul_nonneg (Finset.sum_nonneg fun u _ => mul_nonneg (hw_nn u) (hB_bd u).1)
          (binaryEntropy_nonneg_unit
            (div_nonneg (Finset.sum_nonneg fun u _ => mul_nonneg (hw_nn u) (mul_nonneg (hB_bd u).1 (hT_bd u).1))
              (Finset.sum_nonneg fun u _ => mul_nonneg (hw_nn u) (hB_bd u).1))
            (by
              have hEB_pos : 0 < ∑ u : Fin 2, w u * B u := by
                simp only [Fin.sum_univ_two, w, B, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
                exact add_pos (mul_pos h1q_pos hb0_pos) hq_pos
              rw [div_le_one hEB_pos]
              exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
                (mul_le_of_le_one_right (hB_bd u).1 (hT_bd u).2) (hw_nn u)))
      · rw [hE1TB_symm]; exact hR1_ungenied
    · refine le_min hR2_HW ?_
      have hsum1 : ∑ u : Fin 2, w u * (1 - T u) = 1 - ∑ u : Fin 2, w u * T u := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hw_sum]
      rw [hsum1, hR2_ungenied]
  · -- `F_genie d ≥ R₁_w`:
    refine (le_max_right 0 R₁_w).trans (le_csSup ⟨1, fun r ⟨r2, hr, _⟩ => hR_genie_le1 (r, r2) hr⟩ ?_)
    refine ⟨1 - d, subset_closure ?_, le_rfl⟩
    refine ⟨hR₁_w_nn, h1d.le, 2, w, T, B, hw_nn, hw_sum, hT_bd, hB_bd, ?_, ?_⟩
    · refine max_le ?_ (le_min hR1_genie hR1_ungenied)
      exact le_min
        (Finset.sum_nonneg fun u _ => mul_nonneg (hw_nn u) (mul_nonneg (hB_bd u).1 (binaryEntropy_nonneg_unit (hT_bd u).1 (hT_bd u).2)))
        (mul_nonneg (Finset.sum_nonneg fun u _ => mul_nonneg (hw_nn u) (hB_bd u).1)
          (binaryEntropy_nonneg_unit
            (div_nonneg (Finset.sum_nonneg fun u _ => mul_nonneg (hw_nn u) (mul_nonneg (hB_bd u).1 (hT_bd u).1))
              (Finset.sum_nonneg fun u _ => mul_nonneg (hw_nn u) (hB_bd u).1))
            (by
              have hEB_pos : 0 < ∑ u : Fin 2, w u * B u := by
                simp only [Fin.sum_univ_two, w, B, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
                exact add_pos (mul_pos h1q_pos hb0_pos) hq_pos
              rw [div_le_one hEB_pos]
              exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
                (mul_le_of_le_one_right (hB_bd u).1 (hT_bd u).2) (hw_nn u))))
    · exact le_min hR2_genie hR2_ungenied.ge

/-- **Theorem 4 (`thm:corner_outer`)**: Exact one-way corner asymptotics of `F_HW(d)` and
`F_genie(d)`, together with the unconditional operational upper bound `F_op(d) ≤ F_genie(d)`
from Lemma 1. -/
theorem corner_outer_asymptotics :
    Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0))
      (fun d => F_HW d - (binaryEntropy d / 2 + d ^ (3 / 2 : ℝ) / Real.log 2))
      (fun d => d ^ (3 / 2 : ℝ)) ∧
    Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0))
      (fun d => F_genie d - (binaryEntropy d / 2 + d ^ (3 / 2 : ℝ) / Real.log 2))
      (fun d => d ^ (3 / 2 : ℝ)) ∧
    (∀ d : ℝ, 0 < d → F_op d ≤ F_genie d) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ₁, hδ₁, hup⟩ := F_HW_and_genie_upper hc
    obtain ⟨δ₂, hδ₂, hlo⟩ := F_HW_and_genie_lower hc
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₁ hδ₂)] with d hd
    have hd1 : d ∈ Set.Ioo (0 : ℝ) δ₁ := ⟨hd.1, lt_of_lt_of_le hd.2 (min_le_left _ _)⟩
    have hd2 : d ∈ Set.Ioo (0 : ℝ) δ₂ := ⟨hd.1, lt_of_lt_of_le hd.2 (min_le_right _ _)⟩
    have h1 := (hup d hd1).1
    have h2 := (hlo d hd2).1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hd.1.le _), abs_le]
    constructor <;> linarith [show (1 / Real.log 2 + c) * d ^ (3 / 2 : ℝ) = d ^ (3 / 2 : ℝ) / Real.log 2 + c * d ^ (3 / 2 : ℝ) by ring,
      show (1 / Real.log 2 - c) * d ^ (3 / 2 : ℝ) = d ^ (3 / 2 : ℝ) / Real.log 2 - c * d ^ (3 / 2 : ℝ) by ring]
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ₁, hδ₁, hup⟩ := F_HW_and_genie_upper hc
    obtain ⟨δ₂, hδ₂, hlo⟩ := F_HW_and_genie_lower hc
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₁ hδ₂)] with d hd
    have hd1 : d ∈ Set.Ioo (0 : ℝ) δ₁ := ⟨hd.1, lt_of_lt_of_le hd.2 (min_le_left _ _)⟩
    have hd2 : d ∈ Set.Ioo (0 : ℝ) δ₂ := ⟨hd.1, lt_of_lt_of_le hd.2 (min_le_right _ _)⟩
    have h1 := (hup d hd1).2
    have h2 := (hlo d hd2).2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hd.1.le _), abs_le]
    constructor <;> linarith [show (1 / Real.log 2 + c) * d ^ (3 / 2 : ℝ) = d ^ (3 / 2 : ℝ) / Real.log 2 + c * d ^ (3 / 2 : ℝ) by ring,
      show (1 / Real.log 2 - c) * d ^ (3 / 2 : ℝ) = d ^ (3 / 2 : ℝ) / Real.log 2 - c * d ^ (3 / 2 : ℝ) by ring]
  · intro d hd
    unfold F_op F_genie
    by_cases hne : ({ R₁ : ℝ | ∃ R₂ : ℝ, (R₁, R₂) ∈ twcCapacityRegion binaryMultiplyingChannel ∧ 1 - d ≤ R₂ }).Nonempty
    · refine csSup_le_csSup ?_ hne ?_
      · -- `BddAbove` for `F_genie`:
        refine ⟨1, fun r ⟨r2, hr, _⟩ => ?_⟩
        have hsub : R_genie ⊆ { q : ℝ × ℝ | q.1 ≤ 1 } := by
          rintro ⟨r1, r2'⟩ ⟨_, _, k, w', T', B', hw', hw1', hT', hB', h1', _⟩
          have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
          have hle : ∑ u, w' u * (B' u * binaryEntropy (T' u)) ≤ 1 := by
            calc ∑ u, w' u * (B' u * binaryEntropy (T' u))
                ≤ ∑ u, w' u * 1 := Finset.sum_le_sum fun u _ => by
                    apply mul_le_mul_of_nonneg_left _ (hw' u)
                    have hbe : binaryEntropy (T' u) ≤ 1 := by
                      have h := one_sub_binaryEntropy_ge_quad (hT' u).1 (hT' u).2
                      linarith [mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hl2.le) (sq_nonneg (T' u - 1 / 2))]
                    nlinarith [(hB' u).1, (hB' u).2, binaryEntropy_nonneg_unit (hT' u).1 (hT' u).2]
              _ = 1 := by simp [hw1']
          exact (h1'.trans (min_le_left _ _)).trans hle
        exact closure_minimal hsub (isClosed_le continuous_fst continuous_const) hr
      · rintro R₁ ⟨R₂, hcap, hR2⟩
        exact ⟨R₂, input_history_genie_converse hcap, hR2⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      -- `0 ≤ F_genie d` since `(0, 1) ∈ closure R_genie` and `1 - d ≤ 1`:
      refine le_csSup ?_ ⟨1, subset_closure ?_, by linarith⟩
      · refine ⟨1, fun r ⟨r2, hr, _⟩ => ?_⟩
        have hsub : R_genie ⊆ { q : ℝ × ℝ | q.1 ≤ 1 } := by
          rintro ⟨r1, r2'⟩ ⟨_, _, k, w', T', B', hw', hw1', hT', hB', h1', _⟩
          have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
          have hle : ∑ u, w' u * (B' u * binaryEntropy (T' u)) ≤ 1 := by
            calc ∑ u, w' u * (B' u * binaryEntropy (T' u))
                ≤ ∑ u, w' u * 1 := Finset.sum_le_sum fun u _ => by
                    apply mul_le_mul_of_nonneg_left _ (hw' u)
                    have hbe : binaryEntropy (T' u) ≤ 1 := by
                      have h := one_sub_binaryEntropy_ge_quad (hT' u).1 (hT' u).2
                      linarith [mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hl2.le) (sq_nonneg (T' u - 1 / 2))]
                    nlinarith [(hB' u).1, (hB' u).2, binaryEntropy_nonneg_unit (hT' u).1 (hT' u).2]
              _ = 1 := by simp [hw1']
          exact (h1'.trans (min_le_left _ _)).trans hle
        exact closure_minimal hsub (isClosed_le continuous_fst continuous_const) hr
      · refine ⟨le_rfl, zero_le_one, 1, fun _ => 1, fun _ => 0, fun _ => 1 / 2,
          fun _ => zero_le_one, by simp, fun _ => ⟨le_rfl, zero_le_one⟩, fun _ => ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
        · simp [binaryEntropy_zero]
        · have hhalf : binaryEntropy (2⁻¹ : ℝ) = 1 := by rw [← one_div]; exact binaryEntropy_half
          simp [hhalf]

end InfoTheory.PaperProofs.BinaryMultiplierTwcConverse
