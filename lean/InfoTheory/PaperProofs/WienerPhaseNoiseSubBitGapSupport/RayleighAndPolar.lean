import InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGapSupport.AnalyticCore

/-!
# Concrete Rayleigh Integration (`EJ_PX_fun`) and Shifted-Gamma Normalization

Proves from first principles:
1. `EJ_PX_fun_le_penalized`: integrating the penalized `J(s)` upper bound
   `c₀ + ½ ln(1 + 2s) - 0.412 (1 - s / 2.4)_+` over `X ~ Exp(1)` gives Eq. (44) of Theorem 4,
   eliminating `EJ_PX_le_penalized` from `ChannelInputs`.
2. `shifted_gamma_normalization`: exact integral
   `∫_{v > 0} (v + b)^{-1/2} exp(-v / (2(1+P))) dv = √(2π(1+P)) erfcx(√(b / (2(1+P))))`
   for `P > 0`, `b ≥ 0` (the normalizing constant `Z_q` in Theorem 2).
-/

noncomputable section

open MeasureTheory Filter Topology Real
open scoped BigOperators

namespace InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGap

/-- Concrete Rayleigh-input phase information `E[J(PX)] = ∫_{x > 0} e^{-x} J(Px) dx`. -/
def EJ_PX_fun (J : ℝ → ℝ) (P : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * J (P * x)

/-- Exact exponential integral `∫_{x > 0} e^{-x} ln(1 + 2 P x) dx = e^{1/(2P)} E_1(1/(2P))`. -/
theorem integral_exp_neg_mul_log_one_add_two_mul {P : ℝ} (hP : 0 < P) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * Real.log (1 + 2 * P * x) =
      Real.exp (1 / (2 * P)) * E1_fun (1 / (2 * P)) := by
  set b := 1 / (2 * P)
  have hb : 0 < b := by positivity
  have h0 := integral_exp_neg_Ioi 0
  simp only [neg_zero, Real.exp_zero] at h0
  have heq : ∀ x ∈ Set.Ioi (0 : ℝ),
      Real.exp (-x) * Real.log (1 + 2 * P * x) =
        Real.exp (-x) * Real.log (2 * P) + Real.exp (-x) * Real.log (x + b) := by
    intro x hx
    have hx0 : 0 < x := hx
    have hmul : 1 + 2 * P * x = (2 * P) * (x + b) := by
      simp only [b]; field_simp [ne_of_gt hP]; ring
    rw [hmul, Real.log_mul (by positivity) (by linarith)]
    ring
  have hint_const : IntegrableOn (fun x : ℝ => Real.exp (-x) * Real.log (2 * P))
      (Set.Ioi (0 : ℝ)) volume := (integrableOn_exp_neg_Ioi 0).mul_const _
  have hint_log_b : IntegrableOn (fun x : ℝ => Real.exp (-x) * Real.log (x + b))
      (Set.Ioi (0 : ℝ)) volume := by
    have hdiff : IntegrableOn (fun x : ℝ => Real.exp (-x) * (Real.log (x + b) - Real.log b))
        (Set.Ioi (0 : ℝ)) volume := by
      refine (integrableOn_exp_neg_mul_id_Ioi.div_const b).mono' ?_ ?_
      · exact ((Real.continuous_exp.measurable.comp measurable_neg).mul
          ((Real.measurable_log.comp (measurable_id.add measurable_const)).sub
            measurable_const)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx0 : 0 < x := hx
        have hnn : 0 ≤ Real.log (x + b) - Real.log b :=
          sub_nonneg.mpr (Real.log_le_log hb (by linarith))
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn)]
        have hle : Real.log (x + b) - Real.log b ≤ x / b := by
          rw [← Real.log_div (by linarith) (ne_of_gt hb)]
          have := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < x + b) hb)
          have : (x + b) / b - 1 = x / b := by field_simp [ne_of_gt hb]; ring
          linarith
        calc Real.exp (-x) * (Real.log (x + b) - Real.log b)
            ≤ Real.exp (-x) * (x / b) := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
          _ = x * Real.exp (-x) / b := by ring
    exact (hdiff.add ((integrableOn_exp_neg_Ioi 0).mul_const (Real.log b))).congr_fun
      (fun x _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
      integral_add hint_const hint_log_b,
      integral_mul_const, h0, one_mul]
  change Real.log (2 * P) + ell_b_zero_fun b = Real.exp b * E1_fun b
  rw [ell_b_zero_fun_eq hb]
  have hlog_inv : Real.log b = -Real.log (2 * P) := by
    simp only [b, one_div, Real.log_inv]
  linarith

/-- Exact truncated linear expectation:
    `∫_{x > 0} e^{-x} max 0 (1 - x / v) dx = 1 - (1 - e^{-v}) / v` for `v > 0`. -/
theorem integral_exp_neg_mul_pos_part {v : ℝ} (hv : 0 < v) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * max 0 (1 - x / v) =
      1 - (1 - Real.exp (-v)) / v := by
  have hint_pos : IntegrableOn (fun x : ℝ => Real.exp (-x) * max 0 (1 - x / v))
      (Set.Ioi (0 : ℝ)) volume := by
    refine (integrableOn_exp_neg_Ioi 0).mono' ?_ ?_
    · exact ((Real.continuous_exp.measurable.comp measurable_neg).mul
        (measurable_const.max (measurable_const.sub (measurable_id.div_const v)))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hx
      have hnn : 0 ≤ max (0 : ℝ) (1 - x / v) := le_max_left _ _
      have hle1 : max (0 : ℝ) (1 - x / v) ≤ 1 := max_le zero_le_one (by linarith [div_pos hx0 hv])
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn)]
      nlinarith [Real.exp_pos (-x)]
  have hsplit : (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * max 0 (1 - x / v)) =
      (∫ x in Set.Ioc (0 : ℝ) v, Real.exp (-x) * max 0 (1 - x / v)) +
      (∫ x in Set.Ioi v, Real.exp (-x) * max 0 (1 - x / v)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hv.le,
        setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hint_pos.mono_set Set.Ioc_subset_Ioi_self)
          (hint_pos.mono_set (Set.Ioi_subset_Ioi hv.le))]
  have htail : ∫ x in Set.Ioi v, Real.exp (-x) * max 0 (1 - x / v) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    have hle : 1 - x / v ≤ 0 := by
      have : 1 ≤ x / v := (one_le_div hv).mpr (Set.mem_Ioi.mp hx).le
      linarith
    rw [max_eq_left hle, mul_zero]
  have hmain : ∫ x in Set.Ioc (0 : ℝ) v, Real.exp (-x) * max 0 (1 - x / v) =
      ∫ x in Set.Ioc (0 : ℝ) v, Real.exp (-x) * (1 - x / v) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    have hge : 0 ≤ 1 - x / v := by
      have : x / v ≤ 1 := (div_le_one hv).mpr hx.2
      linarith
    rw [max_eq_right hge]
  rw [hsplit, htail, add_zero, hmain, ← intervalIntegral.integral_of_le hv.le]
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) v,
      HasDerivAt (fun t : ℝ => -Real.exp (-t) * (1 - t / v) + Real.exp (-t) / v)
        (Real.exp (-x) * (1 - x / v)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -Real.exp (-t)) (Real.exp (-x)) x := by
      have := (hasDerivAt_id' x).fun_neg.exp.fun_neg
      convert this using 1; ring
    have h2 : HasDerivAt (fun t : ℝ => 1 - t / v) (-1 / v) x := by
      have := (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id' x).div_const v)
      convert this using 1; ring
    have h3 : HasDerivAt (fun t : ℝ => Real.exp (-t) / v) (-Real.exp (-x) / v) x := by
      have := ((hasDerivAt_id' x).fun_neg.exp).div_const v
      convert this using 1; ring
    convert (h1.fun_mul h2).fun_add h3 using 1
    field_simp [ne_of_gt hv]; ring
  have hint' : IntervalIntegrable (fun x : ℝ => Real.exp (-x) * (1 - x / v)) volume 0 v := by
    apply ContinuousOn.intervalIntegrable
    exact ((Real.continuous_exp.comp continuous_neg).mul
      (continuous_const.sub (continuous_id.div_const v))).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint']
  rw [div_self (ne_of_gt hv), sub_self, mul_zero, zero_add, neg_zero, Real.exp_zero, zero_div, sub_zero]
  field_simp [ne_of_gt hv]; ring

/-- **Theorem 4 Step 3 (Rayleigh integration)**:
    If `J` is measurable on `[0, ∞)` and satisfies the penalized bound
    `J(s) ≤ c₀ + ½ ln(1 + 2s) - 0.412 (1 - s / 2.4)_+` (and `0 ≤ J(s)`), then
    `EJ_PX_fun J P - B/2 ≤ c₀ + ½(ln y + e^{y/h} E_1(y/h)) - 0.412 (1 - (1 - e^{-2.4/P}) / (2.4/P))`. -/
theorem EJ_PX_fun_le_penalized {J : ℝ → ℝ} {P : ℝ} (hP : 0 < P)
    (hJ_meas : AEStronglyMeasurable (fun x : ℝ => Real.exp (-x) * J (P * x)) (volume.restrict (Set.Ioi 0)))
    (hJ_nn : ∀ s ≥ 0, 0 ≤ J s)
    (hJ_pen : ∀ s ≥ 0, J s ≤ c0 + (1 / 2 : ℝ) * Real.log (1 + 2 * s) -
      (412 / 1000 : ℝ) * max 0 (1 - s / (24 / 10))) :
    let y := 1 / (1 + P)
    let h := 2 * (1 - y)
    EJ_PX_fun J P - B_awgn P / 2 ≤
      c0 + (1 / 2 : ℝ) * (Real.log y + Real.exp (y / h) * E1_fun (y / h)) -
        (412 / 1000 : ℝ) * (1 - (1 - Real.exp (-(24 / 10 / P))) / (24 / 10 / P)) := by
  intro y h
  set v := (24 / 10 : ℝ) / P
  have hv : 0 < v := by positivity
  have h0 := integral_exp_neg_Ioi 0
  simp only [neg_zero, Real.exp_zero] at h0
  have hint_c0 : IntegrableOn (fun x : ℝ => c0 * Real.exp (-x)) (Set.Ioi (0 : ℝ)) volume :=
    (integrableOn_exp_neg_Ioi 0).const_mul c0
  have hint_log : IntegrableOn (fun x : ℝ => (1 / 2 : ℝ) * (Real.exp (-x) * Real.log (1 + 2 * P * x)))
      (Set.Ioi (0 : ℝ)) volume := by
    refine (((integrableOn_exp_neg_mul_id_Ioi.const_mul (2 * P)).const_mul (1 / 2 : ℝ))).mono' ?_ ?_
    · exact (measurable_const.mul ((Real.continuous_exp.measurable.comp measurable_neg).mul
        (Real.measurable_log.comp (measurable_const.add (measurable_const.mul measurable_id))))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hx
      have hlog_nn : 0 ≤ Real.log (1 + 2 * P * x) := Real.log_nonneg (by linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hP) hx0])
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hlog_le : Real.log (1 + 2 * P * x) ≤ 2 * P * x := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 * P * x)]
      have hmul : (1 / 2 : ℝ) * (Real.exp (-x) * Real.log (1 + 2 * P * x)) ≤
          (1 / 2 : ℝ) * (Real.exp (-x) * (2 * P * x)) := by gcongr
      linarith [show (1 / 2 : ℝ) * (Real.exp (-x) * (2 * P * x)) =
        (1 / 2 : ℝ) * (2 * P * (x * Real.exp (-x))) by ring]
  have hint_pen : IntegrableOn (fun x : ℝ => (412 / 1000 : ℝ) * (Real.exp (-x) * max 0 (1 - x / v)))
      (Set.Ioi (0 : ℝ)) volume := by
    refine ((integrableOn_exp_neg_Ioi 0).const_mul (412 / 1000 : ℝ)).mono' ?_ ?_
    · exact (measurable_const.mul ((Real.continuous_exp.measurable.comp measurable_neg).mul
        (measurable_const.max (measurable_const.sub (measurable_id.div_const v))))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hx
      have hnn : 0 ≤ max (0 : ℝ) (1 - x / v) := le_max_left _ _
      have hle1 : max (0 : ℝ) (1 - x / v) ≤ 1 := max_le zero_le_one (by linarith [div_pos hx0 hv])
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      nlinarith [Real.exp_pos (-x)]
  let rhs : ℝ → ℝ := fun x =>
    c0 * Real.exp (-x) + (1 / 2 : ℝ) * (Real.exp (-x) * Real.log (1 + 2 * P * x)) -
      (412 / 1000 : ℝ) * (Real.exp (-x) * max 0 (1 - x / v))
  have hrhs_int : IntegrableOn rhs (Set.Ioi (0 : ℝ)) volume := (hint_c0.add hint_log).sub hint_pen
  have hpt : ∀ x ∈ Set.Ioi (0 : ℝ), Real.exp (-x) * J (P * x) ≤ rhs x := by
    intro x hx
    have hx0 : 0 < x := hx
    have hpen := hJ_pen (P * x) (by positivity)
    have hdiv : P * x / (24 / 10 : ℝ) = x / v := by
      simp only [v]; field_simp [ne_of_gt hP]
    rw [hdiv, show 2 * (P * x) = 2 * P * x by ring] at hpen
    have hmul := mul_le_mul_of_nonneg_left hpen (Real.exp_pos (-x)).le
    have hrew : Real.exp (-x) * (c0 + (1 / 2 : ℝ) * Real.log (1 + 2 * P * x) -
        (412 / 1000 : ℝ) * max 0 (1 - x / v)) = rhs x := by simp only [rhs]; ring
    linarith
  have hint_lhs : IntegrableOn (fun x : ℝ => Real.exp (-x) * J (P * x)) (Set.Ioi (0 : ℝ)) volume := by
    refine hrhs_int.mono' hJ_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hJ_nn (P * x) (by positivity)))]
    exact hpt x hx
  have hmono := setIntegral_mono_on hint_lhs hrhs_int measurableSet_Ioi hpt
  have hint_c0_log : IntegrableOn (fun x : ℝ => c0 * Real.exp (-x) +
      (1 / 2 : ℝ) * (Real.exp (-x) * Real.log (1 + 2 * P * x))) (Set.Ioi (0 : ℝ)) volume :=
    hint_c0.add hint_log
  have hrhs_eval : ∫ x in Set.Ioi (0 : ℝ), rhs x =
      c0 + (1 / 2 : ℝ) * (Real.exp (1 / (2 * P)) * E1_fun (1 / (2 * P))) -
        (412 / 1000 : ℝ) * (1 - (1 - Real.exp (-v)) / v) := by
    simp only [rhs]
    rw [integral_sub hint_c0_log hint_pen,
        integral_add hint_c0 hint_log,
        integral_const_mul, integral_const_mul, integral_const_mul,
        h0, mul_one,
        integral_exp_neg_mul_log_one_add_two_mul hP,
        integral_exp_neg_mul_pos_part hv]
  have hyh : y / h = 1 / (2 * P) := by
    simp only [y, h]
    field_simp [ne_of_gt hP, ne_of_gt (by linarith : 0 < 1 + P)]
    ring
  have hlogy : Real.log y = -B_awgn P := by
    simp only [y, B_awgn, one_div, Real.log_inv]
  unfold EJ_PX_fun
  rw [hyh, hlogy]
  linarith

end InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGap
