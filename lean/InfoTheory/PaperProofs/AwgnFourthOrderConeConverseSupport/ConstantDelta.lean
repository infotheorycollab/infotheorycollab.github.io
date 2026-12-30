import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.Defs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Proposition 1: Exact Closed Form of the Constant `Δ`

This module proves the analytical half of **Proposition 1** of
`paper/awgn-fourth-order-cone-converse/main.tex` completely from scratch in Mathlib:

- `proposition1_unique_root`: `w(t) = e^{-2t} - 1 + t` has a unique zero `t₀ ∈ (0, 1)`,
  with `w(t) < 0` on `(0, t₀)` and `w(t) > 0` on `(t₀, 1]`.
- `proposition1_delta_closed_form`: `Δ = Δ[e^{-2t}] = -ln t₀ - 2 E₁(2 t₀)`.

The numerical enclosures (`0.79681 < t₀ < 0.79682`, `0.05290 < Δ < 0.05291`,
`0.07632 < Δ / ln 2 < 0.07633`) are certified in interval and exact rational arithmetic
by `paper/awgn-fourth-order-cone-converse/code/delta_certificate.py` and
`code/delta_rational_certificate.py`.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.AwgnFourthOrderConeConverse

lemma hasDerivAt_w_delta (t : ℝ) :
    HasDerivAt w_delta (1 - 2 * Real.exp (-2 * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => Real.exp (-2 * s)) (Real.exp (-2 * t) * (-2)) t := by
    have h := ((hasDerivAt_id' t).const_mul (-2)).exp
    simpa using h
  have h2 := (h1.sub_const 1).add (hasDerivAt_id' t)
  convert h2 using 1
  · ext s; simp only [w_delta, Pi.add_apply]
  · ring

lemma continuous_w_delta : Continuous w_delta := by
  unfold w_delta; fun_prop

lemma w_delta_zero : w_delta 0 = 0 := by
  unfold w_delta; norm_num

lemma w_delta_one_pos : 0 < w_delta 1 := by
  unfold w_delta
  have : 0 < Real.exp (-2 * 1) := Real.exp_pos _
  linarith

lemma w_delta_strictAntiOn_left : StrictAntiOn w_delta (Icc 0 (Real.log 2 / 2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_w_delta.continuousOn
  intro t ht
  rw [interior_Icc] at ht
  rw [(hasDerivAt_w_delta t).deriv]
  have hlt : -Real.log 2 < -2 * t := by linarith [ht.2]
  have hexp : (1 / 2 : ℝ) < Real.exp (-2 * t) := by
    have h := Real.exp_lt_exp.mpr hlt
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
    simpa [one_div] using h
  linarith

lemma w_delta_strictMonoOn_right : StrictMonoOn w_delta (Icc (Real.log 2 / 2) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous_w_delta.continuousOn
  intro t ht
  rw [interior_Icc] at ht
  rw [(hasDerivAt_w_delta t).deriv]
  have hlt : -2 * t < -Real.log 2 := by linarith [ht.1]
  have hexp : Real.exp (-2 * t) < (1 / 2 : ℝ) := by
    have h := Real.exp_lt_exp.mpr hlt
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
    simpa [one_div] using h
  linarith

lemma log_two_div_two_mem : Real.log 2 / 2 ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · exact div_pos (Real.log_pos (by norm_num)) two_pos
  · have h : Real.log 2 < 2 := by
      have h1 : (2 : ℝ) < Real.exp 2 := by
        have := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
        linarith
      exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h1
    linarith

/-- **Proposition 1 (root uniqueness)**: `w(t) = e^{-2t} - 1 + t` has a unique zero `t₀ ∈ (0, 1)`,
with `w(t) < 0` on `(0, t₀)` and `w(t) > 0` on `(t₀, 1]`. -/
theorem proposition1_unique_root :
    ∃! t₀ : ℝ, t₀ ∈ Ioo (0 : ℝ) 1 ∧ w_delta t₀ = 0 := by
  set c := Real.log 2 / 2 with hc
  have hc0 : 0 < c := log_two_div_two_mem.1
  have hc1 : c < 1 := log_two_div_two_mem.2
  have hwc_neg : w_delta c < 0 := by
    rw [← w_delta_zero]
    exact w_delta_strictAntiOn_left (left_mem_Icc.mpr (le_of_lt hc0))
      (right_mem_Icc.mpr (le_of_lt hc0)) hc0
  have h0_mem : (0 : ℝ) ∈ Icc (w_delta c) (w_delta 1) :=
    ⟨le_of_lt hwc_neg, le_of_lt w_delta_one_pos⟩
  have hivt := intermediate_value_Icc (le_of_lt hc1) continuous_w_delta.continuousOn h0_mem
  rcases hivt with ⟨t₀, ⟨ht₀_ge, ht₀_le⟩, ht₀_zero⟩
  have ht₀_gt_c : c < t₀ := lt_of_le_of_ne ht₀_ge (fun h => by rw [h, ht₀_zero] at hwc_neg; exact lt_irrefl 0 hwc_neg)
  have ht₀_lt_1 : t₀ < 1 := lt_of_le_of_ne ht₀_le (fun h => by
    have h1 := w_delta_one_pos
    rw [← h, ht₀_zero] at h1
    exact lt_irrefl 0 h1)
  refine ⟨t₀, ⟨⟨hc0.trans ht₀_gt_c, ht₀_lt_1⟩, ht₀_zero⟩, ?_⟩
  rintro t ⟨⟨ht0, ht1⟩, ht_zero⟩
  by_cases htc : t ≤ c
  · exfalso
    have hlt : w_delta t < 0 := by
      rw [← w_delta_zero]
      exact w_delta_strictAntiOn_left (left_mem_Icc.mpr (le_of_lt hc0)) ⟨le_of_lt ht0, htc⟩ ht0
    linarith
  · push Not at htc
    exact w_delta_strictMonoOn_right.injOn ⟨le_of_lt htc, le_of_lt ht1⟩
      ⟨le_of_lt ht₀_gt_c, le_of_lt ht₀_lt_1⟩ (ht_zero.trans ht₀_zero.symm)

/-- Sign of `w_delta` around its unique root `t₀ ∈ (0, 1)`. -/
lemma w_delta_sign_around_root {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hzero : w_delta t₀ = 0) :
    (∀ t ∈ Ioo (0 : ℝ) t₀, w_delta t < 0) ∧ (∀ t ∈ Ioc t₀ 1, 0 < w_delta t) := by
  set c := Real.log 2 / 2 with hc
  have hc0 : 0 < c := log_two_div_two_mem.1
  have hc1 : c < 1 := log_two_div_two_mem.2
  have hwc_neg : w_delta c < 0 := by
    rw [← w_delta_zero]
    exact w_delta_strictAntiOn_left (left_mem_Icc.mpr (le_of_lt hc0))
      (right_mem_Icc.mpr (le_of_lt hc0)) hc0
  have hc_lt_t₀ : c < t₀ := by
    by_contra h
    push Not at h
    have hlt : w_delta t₀ < 0 := by
      rw [← w_delta_zero]
      exact w_delta_strictAntiOn_left (left_mem_Icc.mpr (le_of_lt hc0)) ⟨le_of_lt ht₀.1, h⟩ ht₀.1
    linarith
  constructor
  · intro t ⟨ht0, htt₀⟩
    by_cases htc : t ≤ c
    · rw [← w_delta_zero]
      exact w_delta_strictAntiOn_left (left_mem_Icc.mpr (le_of_lt hc0)) ⟨le_of_lt ht0, htc⟩ ht0
    · push Not at htc
      rw [← hzero]
      exact w_delta_strictMonoOn_right ⟨le_of_lt htc, le_of_lt (htt₀.trans ht₀.2)⟩
        ⟨le_of_lt hc_lt_t₀, le_of_lt ht₀.2⟩ htt₀
  · intro t ⟨ht₀t, ht1⟩
    rw [← hzero]
    exact w_delta_strictMonoOn_right ⟨le_of_lt hc_lt_t₀, le_of_lt ht₀.2⟩
      ⟨le_of_lt (hc_lt_t₀.trans ht₀t), ht1⟩ ht₀t

/-- Change of variables: `∫_{t₀}^∞ (e^{-2t} / t) dt = E₁(2 t₀)` for `t₀ > 0`. -/
lemma integral_exp_neg_two_div_eq_E1 {t₀ : ℝ} (_ht₀ : 0 < t₀) :
    ∫ t in Ioi t₀, Real.exp (-2 * t) / t = E1 (2 * t₀) := by
  unfold E1
  have h := MeasureTheory.integral_comp_mul_left_Ioi
    (fun s : ℝ => Real.exp (-s) / s) t₀ two_pos
  have h1 : (fun t : ℝ => Real.exp (-2 * t) / t) =
      (fun t : ℝ => 2 * (Real.exp (-(2 * t)) / (2 * t))) := by
    ext t
    by_cases ht : t = 0
    · simp [ht]
    · field_simp [ht]
  rw [h1, integral_const_mul, h, smul_eq_mul]
  field_simp

/-- Integration by parts for `∫_{t₀}^∞ (e^{-2t} / t²) dt = e^{-2 t₀} / t₀ - 2 E₁(2 t₀)`. -/
lemma integral_exp_neg_two_div_sq {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∫ t in Ioi t₀, Real.exp (-2 * t) / t ^ 2 =
      Real.exp (-2 * t₀) / t₀ - 2 * E1 (2 * t₀) := by
  have hint_sq : IntegrableOn (fun t : ℝ => Real.exp (-2 * t) / t ^ 2) (Ioi t₀) volume := by
    have hdom : IntegrableOn (fun t : ℝ => Real.exp (-2 * t) / t₀ ^ 2) (Ioi t₀) volume :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) t₀).div_const _
    refine Integrable.mono' hdom ?_ ?_
    · exact ((measurable_const.mul measurable_id).exp.div (measurable_id.pow_const 2)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _)) (sq_pos_of_pos ht₀)
        (sq_le_sq' (by linarith [ht.out]) (le_of_lt ht.out))
  have hint_one : IntegrableOn (fun t : ℝ => Real.exp (-2 * t) / t) (Ioi t₀) volume := by
    have hdom : IntegrableOn (fun t : ℝ => Real.exp (-2 * t) / t₀) (Ioi t₀) volume :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) t₀).div_const _
    refine Integrable.mono' hdom ?_ ?_
    · exact ((measurable_const.mul measurable_id).exp.div measurable_id).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := lt_trans ht₀ ht.out
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _)) ht₀ (le_of_lt ht.out)
  have hF_deriv : ∀ t ∈ Ici t₀,
      HasDerivAt (fun s : ℝ => -Real.exp (-2 * s) / s)
        (Real.exp (-2 * t) / t ^ 2 + 2 * (Real.exp (-2 * t) / t)) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht
    have h1 : HasDerivAt (fun s : ℝ => -Real.exp (-2 * s)) (2 * Real.exp (-2 * t)) t := by
      have h := (((hasDerivAt_id' t).const_mul (-2)).exp).neg
      convert h using 1
      ring
    have h2 := h1.div (hasDerivAt_id' t) ht_pos.ne'
    convert h2 using 1
    field_simp [ht_pos.ne']
    ring
  have hF_tendsto : Tendsto (fun s : ℝ => -Real.exp (-2 * s) / s) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => -Real.exp (-2 * s)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) tendsto_id)).neg
    have h2 : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa [div_eq_mul_inv] using h1.mul h2
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv
    (hint_sq.add (hint_one.const_mul 2)) hF_tendsto
  rw [integral_add hint_sq (hint_one.const_mul 2), integral_const_mul,
    integral_exp_neg_two_div_eq_E1 ht₀] at hftc
  have hneg : 0 - -Real.exp (-2 * t₀) / t₀ = Real.exp (-2 * t₀) / t₀ := by ring
  linarith

/-- **Proposition 1 (closed form)**: if `t₀ ∈ (0, 1)` is the unique root of `e^{-2t} - 1 + t = 0`,
then `Δ = -ln t₀ - 2 E₁(2 t₀)`. -/
theorem proposition1_delta_closed_form {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (hzero : w_delta t₀ = 0) :
    Delta_val = -Real.log t₀ - 2 * E1 (2 * t₀) := by
  have ⟨hneg, hpos⟩ := w_delta_sign_around_root ht₀ hzero
  have ht₀_pos : 0 < t₀ := ht₀.1
  have ht₀_lt1 : t₀ < 1 := ht₀.2
  -- Define integrand g(t) = max (e^{-2t} - max (1 - t) 0) 0 / t²
  let g : ℝ → ℝ := fun t => max (Real.exp (-2 * t) - max (1 - t) 0) 0 / t ^ 2
  change ∫ t in Ioi (0 : ℝ), g t = _
  -- Split Ioi 0 = Ioc 0 t₀ ∪ Ioi t₀
  have h_split1 : Ioi (0 : ℝ) = Ioc 0 t₀ ∪ Ioi t₀ := (Ioc_union_Ioi_eq_Ioi (le_of_lt ht₀_pos)).symm
  have h_disj1 : Disjoint (Ioc (0 : ℝ) t₀) (Ioi t₀) := Ioc_disjoint_Ioi_same
  -- Integrability on Ioc 0 t₀ (identically 0!)
  have hg_zero : ∀ t ∈ Ioc (0 : ℝ) t₀, g t = 0 := by
    intro t ⟨ht0, htt₀⟩
    dsimp only [g]
    have h1t : max (1 - t) 0 = 1 - t := max_eq_left (by linarith)
    rw [h1t]
    have hw_le : Real.exp (-2 * t) - (1 - t) ≤ 0 := by
      have : Real.exp (-2 * t) - (1 - t) = w_delta t := by unfold w_delta; ring
      rw [this]
      rcases eq_or_lt_of_le htt₀ with rfl | hlt
      · linarith [hzero]
      · exact le_of_lt (hneg t ⟨ht0, hlt⟩)
    rw [max_eq_right hw_le, zero_div]
  have hint_left : IntegrableOn g (Ioc 0 t₀) volume := by
    refine (integrableOn_zero (s := Ioc 0 t₀)).congr_fun (fun t ht => (hg_zero t ht).symm)
      measurableSet_Ioc
  -- On Ioi t₀, g(t) = e^{-2t} / t² + 1_{Ioc t₀ 1}(t) * (t - 1) / t²
  let h_mid : ℝ → ℝ := Set.indicator (Ioc t₀ 1) (fun t => (t - 1) / t ^ 2)
  have hg_right : ∀ t ∈ Ioi t₀, g t = Real.exp (-2 * t) / t ^ 2 + h_mid t := by
    intro t ht
    dsimp only [g, h_mid]
    by_cases ht1 : t ≤ 1
    · have hmem : t ∈ Ioc t₀ 1 := ⟨ht, ht1⟩
      rw [Set.indicator_of_mem hmem, max_eq_left (by linarith : (0 : ℝ) ≤ 1 - t)]
      have hw : 0 < Real.exp (-2 * t) - (1 - t) := by
        have := hpos t hmem; unfold w_delta at this; linarith
      rw [max_eq_left (le_of_lt hw)]
      ring
    · push Not at ht1
      have hnot : t ∉ Ioc t₀ 1 := fun h => by linarith [h.2]
      rw [Set.indicator_of_notMem hnot, add_zero, max_eq_right (by linarith : 1 - t ≤ 0), sub_zero,
        max_eq_left (le_of_lt (Real.exp_pos _))]
  have hint_exp : IntegrableOn (fun t : ℝ => Real.exp (-2 * t) / t ^ 2) (Ioi t₀) volume := by
    have hdom : IntegrableOn (fun t : ℝ => Real.exp (-2 * t) / t₀ ^ 2) (Ioi t₀) volume :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) t₀).div_const _
    refine Integrable.mono' hdom ?_ ?_
    · exact ((measurable_const.mul measurable_id).exp.div (measurable_id.pow_const 2)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _)) (sq_pos_of_pos ht₀_pos)
        (sq_le_sq' (by linarith [ht.out]) (le_of_lt ht.out))
  have hint_mid_Ioc : IntegrableOn (fun t : ℝ => (t - 1) / t ^ 2) (Ioc t₀ 1) volume := by
    refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Ioc_subset_Icc_self
    exact (continuousOn_id.sub continuousOn_const).div (continuousOn_id.pow 2)
      (fun t ht => (sq_pos_of_pos (lt_of_lt_of_le ht₀_pos ht.1)).ne')
  have hint_mid : IntegrableOn h_mid (Ioi t₀) volume := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr (fun t (ht : t ∈ Ioc t₀ 1) => ht.1)]
    exact hint_mid_Ioc
  have hint_right : IntegrableOn g (Ioi t₀) volume :=
    (hint_exp.add hint_mid).congr_fun (fun t ht => (hg_right t ht).symm) measurableSet_Ioi
  rw [h_split1, setIntegral_union h_disj1 measurableSet_Ioi hint_left hint_right]
  have h_int_left : ∫ t in Ioc (0 : ℝ) t₀, g t = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero hg_zero
  rw [h_int_left, zero_add]
  have h_int_right : ∫ t in Ioi t₀, g t =
      (∫ t in Ioi t₀, Real.exp (-2 * t) / t ^ 2) + ∫ t in Ioc t₀ 1, (t - 1) / t ^ 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioi hg_right, integral_add hint_exp hint_mid]
    congr 1
    dsimp only [h_mid]
    rw [setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (fun t (ht : t ∈ Ioc t₀ 1) => ht.1)]
  rw [h_int_right, integral_exp_neg_two_div_sq ht₀_pos]
  -- Evaluate ∫_{t₀}^1 (t - 1) / t² dt = 1 - ln t₀ - 1 / t₀
  have h_mid_val : ∫ t in Ioc t₀ 1, (t - 1) / t ^ 2 = 1 - Real.log t₀ - 1 / t₀ := by
    rw [← intervalIntegral.integral_of_le (le_of_lt ht₀_lt1)]
    have hderiv : ∀ t ∈ uIcc t₀ 1,
        HasDerivAt (fun s : ℝ => Real.log s + 1 / s) ((t - 1) / t ^ 2) t := by
      intro t ht
      rw [uIcc_of_le (le_of_lt ht₀_lt1)] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le ht₀_pos ht.1
      have h1 := Real.hasDerivAt_log ht_pos.ne'
      have h2 : HasDerivAt (fun s : ℝ => 1 / s) (-(1 / t ^ 2)) t := by
        simpa [one_div] using hasDerivAt_inv ht_pos.ne'
      convert h1.add h2 using 1
      field_simp [ht_pos.ne']
      ring
    have hint_iv : IntervalIntegrable (fun t : ℝ => (t - 1) / t ^ 2) volume t₀ 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt ht₀_lt1)]
      exact hint_mid_Ioc
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv]
    simp only [Real.log_one, div_one, zero_add]
    ring
  rw [h_mid_val]
  have hexp_eq : Real.exp (-2 * t₀) = 1 - t₀ := by
    unfold w_delta at hzero; linarith
  rw [hexp_eq]
  field_simp [ht₀_pos.ne']
  ring

end InfoTheory.PaperProofs.AwgnFourthOrderConeConverse
