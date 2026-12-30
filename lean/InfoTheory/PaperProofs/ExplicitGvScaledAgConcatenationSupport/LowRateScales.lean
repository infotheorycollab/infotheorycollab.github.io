import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateRounding
import Lean.Util.CollectAxioms

/-! Asymptotic scales of the rounded dimension, inner length, and tower genus. -/

open Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

private theorem eventually_lowRate_unit_interval : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ x < 1 := by
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with x hx hx'
  exact ⟨hx, hx'⟩

/-- The rounded binary dimension diverges as the rate parameter tends to zero. -/
theorem lowRateDimension_tendsto_atTop {p : ℝ} (hp : 0 < p) :
    Tendsto (lowRateDimension p) (𝓝[>] (0 : ℝ)) atTop := by
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Tendsto (fun x : ℝ => p * log2 (1 / x)) (𝓝[>] (0 : ℝ)) atTop := by
    have h := (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).const_mul_atTop
      (div_pos hp hln)
    convert h using 1
    funext x
    simp only [Function.comp_apply, log2, one_div]
    ring
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  refine tendsto_atTop_mono' _ ?_ hlog
  filter_upwards [eventually_lowRate_unit_interval] with x hx
  exact (lowRateDimension_bounds hp hx.1 hx.2).1

/-- The logarithmic dimension grows sublinearly in the inverse rate parameter. -/
theorem lowRateDimension_mul_tendsto_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ => (lowRateDimension p x : ℝ) * x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ => Real.log (1 / x) * x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_inv_nhdsGT_zero
    simpa only [Function.comp_def, id_eq, one_div, div_eq_mul_inv, inv_inv, one_mul] using h
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hupper : Tendsto (fun x : ℝ => (p * log2 (1 / x) + 2) * x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (hlog.const_mul (p / Real.log 2)).add (hx.const_mul 2)
    simp only [mul_zero, add_zero] at h
    refine h.congr fun x => ?_
    unfold log2
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_lowRate_unit_interval] with x hx
    exact mul_nonneg (Nat.cast_nonneg _) hx.1.le
  · filter_upwards [eventually_lowRate_unit_interval] with x hx
    exact mul_le_mul_of_nonneg_right (lowRateDimension_bounds hp hx.1 hx.2).2.le hx.1.le

/-- The inner block length times the squared rate parameter tends to zero. -/
theorem lowRateLength_mul_sq_tendsto_zero {p c : ℝ} (hp : 0 < p) (hc : 0 < c) :
    Tendsto (fun x : ℝ => (lowRateLength c x (lowRateDimension p x) : ℝ) * x ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hupper : Tendsto (fun x : ℝ => ((lowRateDimension p x : ℝ) * x) / c + x ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_div, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero] using
      ((lowRateDimension_mul_tendsto_zero hp).div_const c).add (hx.pow 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards with x
    positivity
  · filter_upwards [eventually_lowRate_unit_interval] with x hx
    let k := lowRateDimension p x
    have hm : (lowRateLength c x k : ℝ) < (k : ℝ) / (c * x) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg _) (mul_pos hc hx.1).le)
    have h := mul_le_mul_of_nonneg_right hm.le (sq_nonneg x)
    have heq : ((k : ℝ) / (c * x) + 1) * x ^ 2 = ((k : ℝ) * x) / c + x ^ 2 := by
      field_simp [hc.ne', hx.1.ne']
    exact h.trans_eq heq

/-- With polynomial alphabet exponent above two, the tower genus ratio is
of strictly smaller order than the rate parameter. -/
theorem lowRate_genusRatio_div_tendsto_zero {p : ℝ} (hp : 2 < p) :
    Tendsto (fun x : ℝ => (Real.sqrt ((2 : ℝ) ^ lowRateDimension p x) - 1)⁻¹ / x)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_two.trans hp
  have hexp : 0 < p / 2 - 1 := by linarith only [hp]
  have hrpow :
      Tendsto (fun x : ℝ => x ^ (p / 2 - 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := ((Real.continuous_rpow_const hexp.le).continuousAt :
      ContinuousAt (fun x : ℝ => x ^ (p / 2 - 1)) 0).tendsto
    simpa only [Real.zero_rpow hexp.ne'] using h.mono_left nhdsWithin_le_nhds
  have hupper := hrpow.const_mul (2 : ℝ)
  rw [mul_zero] at hupper
  have hk2 := (lowRateDimension_tendsto_atTop hp0).eventually_ge_atTop 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_lowRate_unit_interval, hk2] with x hx hk
    have hQ4 : (4 : ℝ) ≤ (2 : ℝ) ^ lowRateDimension p x := by
      simpa only [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] using
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk)
    have hΓ : 0 ≤ (Real.sqrt ((2 : ℝ) ^ lowRateDimension p x) - 1)⁻¹ :=
      inv_nonneg.mpr (sub_nonneg.mpr (Real.one_le_sqrt.mpr (by linarith only [hQ4])))
    exact div_nonneg hΓ hx.1.le
  · filter_upwards [eventually_lowRate_unit_interval, hk2] with x hx hk
    have hQ4 : (4 : ℝ) ≤ (2 : ℝ) ^ lowRateDimension p x := by
      simpa only [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] using
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk)
    have hΓ := lowRate_genusRatio_le hQ4 hx.1 (lowRateAlphabet_bounds hp0 hx.1 hx.2).1
    refine (div_le_div_of_nonneg_right hΓ hx.1.le).trans_eq ?_
    rw [mul_div_assoc, Real.rpow_sub hx.1, Real.rpow_one]

/-- The rounded outer rate divided by the rate parameter tends to `1/c`. -/
theorem lowRateOuterRate_div_tendsto {p c : ℝ} (hp : 0 < p) (hc : 0 < c) :
    Tendsto (fun x : ℝ =>
      let k := lowRateDimension p x
      let m := lowRateLength c x k
      (x ^ 2 / ((k : ℝ) / (m : ℝ))) / x)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / c)) := by
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hupper : Tendsto (fun x : ℝ => 1 / c + x) (𝓝[>] (0 : ℝ)) (𝓝 (1 / c)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hx
  have hk0 := (lowRateDimension_tendsto_atTop hp).eventually_gt_atTop 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_lowRate_unit_interval, hk0] with x hx hk
    exact (lowRateOuterRate_relative_bounds hc hx.1 hk).1
  · filter_upwards [eventually_lowRate_unit_interval, hk0] with x hx hk
    exact (lowRateOuterRate_relative_bounds hc hx.1 hk).2.le

/-- All four scale margins can be imposed on one positive rate interval. -/
theorem lowRate_exists_scale_cutoff {p c ε : ℝ} (hp : 2 < p) (hc : 0 < c) (hε : 0 < ε)
    (K : ℕ) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ {x : ℝ}, 0 < x → x ≤ x₀ →
      let k := lowRateDimension p x
      let m := lowRateLength c x k
      let u := x ^ 2 / ((k : ℝ) / (m : ℝ))
      let γ := (Real.sqrt ((2 : ℝ) ^ k) - 1)⁻¹
      K ≤ k ∧ (m : ℝ) * x ^ 2 < ε ∧ γ < ε * x ∧ u < (1 / c + ε) * x := by
  have hp0 : 0 < p := zero_lt_two.trans hp
  have hk := (lowRateDimension_tendsto_atTop hp0).eventually_ge_atTop K
  have hm := (tendsto_order.1 (lowRateLength_mul_sq_tendsto_zero hp0 hc)).2 ε hε
  have hγ := (tendsto_order.1 (lowRate_genusRatio_div_tendsto_zero hp)).2 ε hε
  have hu := (tendsto_order.1 (lowRateOuterRate_div_tendsto hp0 hc)).2 (1 / c + ε)
    (lt_add_of_pos_right _ hε)
  have hevent : ∀ᶠ x : ℝ in 𝓝[>] 0,
     let k := lowRateDimension p x
     let m := lowRateLength c x k
     let u := x ^ 2 / ((k : ℝ) / (m : ℝ))
     let γ := (Real.sqrt ((2 : ℝ) ^ k) - 1)⁻¹
     K ≤ k ∧ (m : ℝ) * x ^ 2 < ε ∧ γ < ε * x ∧ u < (1 / c + ε) * x := by
    filter_upwards [eventually_lowRate_unit_interval, hk, hm, hγ, hu] with x hx hki hmi hγi hui
    exact ⟨hki, hmi, (div_lt_iff₀ hx.1).mp hγi, (div_lt_iff₀ hx.1).mp hui⟩
  obtain ⟨x₀, hx₀, hcutoff⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).eventually_iff.mp hevent
  refine ⟨x₀, hx₀, ?_⟩
  intro x hx hx'
  exact hcutoff ⟨hx, hx'⟩

/-- The independent multiplier seed rate is the rounded inner rate. Dividing
that rate by the low-rate parameter gives the coefficient `c` in the limit. -/
theorem lowRateInnerRate_div_tendsto {p c : ℝ} (hp : 0 < p) (hc : 0 < c) :
    Tendsto (fun x : ℝ =>
      let k := lowRateDimension p x
      let m := lowRateLength c x k
      ((k : ℝ) / (m : ℝ)) / x)
      (𝓝[>] (0 : ℝ)) (𝓝 c) := by
  have hne : 1 / c ≠ 0 := (one_div_pos.mpr hc).ne'
  have hinv := (lowRateOuterRate_div_tendsto hp hc).inv₀ hne
  simp only [one_div, inv_inv] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_lowRate_unit_interval] with x hx
  let r := (lowRateDimension p x : ℝ) / (lowRateLength c x (lowRateDimension p x) : ℝ)
  change (x ^ 2 / r / x)⁻¹ = r / x
  rw [div_div, inv_div, pow_two]
  field_simp [hx.1.ne']

/-- Rounding the binary inner dimension leaves the leading logarithmic
coefficient equal to the specified polynomial alphabet exponent. -/
theorem lowRateDimension_div_log_tendsto {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ => (lowRateDimension p x : ℝ) / log2 (1 / x))
      (𝓝[>] (0 : ℝ)) (𝓝 p) := by
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Tendsto (fun x : ℝ => log2 (1 / x)) (𝓝[>] (0 : ℝ)) atTop := by
    have h := (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).atTop_div_const hln
    simpa only [Function.comp_def, log2, one_div] using h
  have hrecip : Tendsto (fun x : ℝ => 2 / log2 (1 / x)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [div_eq_mul_inv, Function.comp_def, mul_zero] using
      (tendsto_inv_atTop_zero.comp hlog).const_mul (2 : ℝ)
  have hConst : Tendsto (fun _ : ℝ => p) (𝓝[>] (0 : ℝ)) (𝓝 p) := tendsto_const_nhds
  have hupper : Tendsto (fun x : ℝ => p + 2 / log2 (1 / x)) (𝓝[>] (0 : ℝ)) (𝓝 p) := by
    simpa only [add_zero] using hConst.add hrecip
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hConst hupper ?_ ?_
  · filter_upwards [hlog.eventually_gt_atTop 0, eventually_lowRate_unit_interval] with x hL hx
    exact (le_div_iff₀ hL).mpr (lowRateDimension_bounds hp hx.1 hx.2).1
  · filter_upwards [hlog.eventually_gt_atTop 0, eventually_lowRate_unit_interval] with x hL hx
    have h := div_le_div_of_nonneg_right (lowRateDimension_bounds hp hx.1 hx.2).2.le hL.le
    rwa [add_div, mul_div_cancel_right₀ _ hL.ne'] at h

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [
      ``lowRateDimension_tendsto_atTop, ``lowRateDimension_mul_tendsto_zero,
      ``lowRateLength_mul_sq_tendsto_zero, ``lowRate_genusRatio_div_tendsto_zero,
      ``lowRateOuterRate_div_tendsto, ``lowRate_exists_scale_cutoff,
      ``lowRateInnerRate_div_tendsto, ``lowRateDimension_div_log_tendsto] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
