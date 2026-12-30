import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.Defs
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.CitedInputs
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.CapAsymptotics
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.RandomCovering
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# Proposition 2: Calibration by Random Coverings (Section VI)

This module proves **Proposition 2** of `paper/awgn-fourth-order-cone-converse/main.tex`:

- `proposition2_part_a`: `Δ[e^{-t}] = γ` (`Real.eulerMascheroniConstant`), proved
  completely from scratch in Mathlib via `Real.eulerMascheroniConstant_eq_neg_integral_log`.
- `proposition2_part_b`: Every uncovered-fraction profile `η` at any angle `c ∈ (0, 1)`
  satisfies `η(t) ≤ e^{-t}` for all `t > 0`, and hence `Δ[η] ≤ γ`.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.AwgnFourthOrderConeConverse

/-! ### Helper: FTC on `(0, 1]` via `ε → 0⁺` -/

lemma integral_Ioc_zero_one_of_hasDerivAt {F f : ℝ → ℝ} {L : ℝ}
    (hderiv : ∀ t ∈ Ioc (0 : ℝ) 1, HasDerivAt F (f t) t)
    (hint : IntegrableOn f (Ioc 0 1) volume)
    (hlim : Tendsto F (𝓝[>] 0) (𝓝 L)) :
    ∫ t in Ioc (0 : ℝ) 1, f t = F 1 - L := by
  have h_iv : ∀ ε ∈ Ioo (0 : ℝ) 1, ∫ t in Ioc ε 1, f t = F 1 - F ε := by
    intro ε hε
    rw [← intervalIntegral.integral_of_le (le_of_lt hε.2)]
    have hderiv' : ∀ t ∈ uIcc ε 1, HasDerivAt F (f t) t := by
      intro t ht
      rw [uIcc_of_le (le_of_lt hε.2)] at ht
      exact hderiv t ⟨lt_of_lt_of_le hε.1 ht.1, ht.2⟩
    have hint' : IntervalIntegrable f volume ε 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hε.2)]
      exact hint.mono_set (Ioc_subset_Ioc_left (le_of_lt hε.1))
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv' hint'
  have h_tendsto_rhs : Tendsto (fun ε : ℝ => F 1 - F ε) (𝓝[>] 0) (𝓝 (F 1 - L)) :=
    tendsto_const_nhds.sub hlim
  have h_tendsto_lhs : Tendsto (fun ε : ℝ => ∫ t in Ioc ε 1, f t) (𝓝[>] 0)
      (𝓝 (∫ t in Ioc (0 : ℝ) 1, f t)) := by
    have h_ind : Tendsto (fun ε : ℝ => ∫ t in Ioc (0 : ℝ) 1, (Ioc ε 1).indicator f t)
        (𝓝[>] 0) (𝓝 (∫ t in Ioc (0 : ℝ) 1, f t)) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun t => ‖f t‖) ?_ ?_ hint.norm ?_
      · filter_upwards with ε
        exact hint.aestronglyMeasurable.indicator measurableSet_Ioc
      · filter_upwards with ε
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
        exact norm_indicator_le_norm_self f t
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT ht.1] with ε hε
        rw [Set.indicator_of_mem (⟨hε.2, ht.2⟩ : t ∈ Ioc ε 1)]
    refine h_ind.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
    rw [setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Ioc_subset_Ioc_left (le_of_lt hε.1))]
  have h_eq : (fun ε : ℝ => ∫ t in Ioc ε 1, f t) =ᶠ[𝓝[>] 0] (fun ε : ℝ => F 1 - F ε) := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
    exact h_iv ε hε
  exact tendsto_nhds_unique (h_tendsto_lhs.congr' h_eq) h_tendsto_rhs

/-! ### Part (a): `Δ[e^{-t}] = γ` -/

lemma integrableOn_exp_neg_div_Ioi_one :
    IntegrableOn (fun t : ℝ => Real.exp (-t) / t) (Ioi 1) volume := by
  have hdom : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi 1) volume := by
    simpa using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1
  refine Integrable.mono' hdom ?_ ?_
  · exact ((measurable_id.neg.exp).div measurable_id).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := lt_trans one_pos ht.out
    rw [Real.norm_of_nonneg (div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt ht_pos))]
    exact div_le_self (le_of_lt (Real.exp_pos _)) (le_of_lt ht.out)

lemma integrableOn_exp_neg_div_sq_Ioi_one :
    IntegrableOn (fun t : ℝ => Real.exp (-t) / t ^ 2) (Ioi 1) volume := by
  have hdom : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi 1) volume := by
    simpa using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1
  refine Integrable.mono' hdom ?_ ?_
  · exact ((measurable_id.neg.exp).div (measurable_id.pow_const 2)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (div_nonneg (le_of_lt (Real.exp_pos _)) (sq_nonneg t))]
    have h1 : (1 : ℝ) ≤ t ^ 2 := by nlinarith [ht.out]
    exact div_le_self (le_of_lt (Real.exp_pos _)) h1

lemma integral_exp_neg_div_sq_Ioi_one :
    ∫ t in Ioi (1 : ℝ), Real.exp (-t) / t ^ 2 = Real.exp (-1) - E1 1 := by
  have hderiv : ∀ t ∈ Ici (1 : ℝ),
      HasDerivAt (fun s : ℝ => -Real.exp (-s) / s)
        (Real.exp (-t) / t ^ 2 + Real.exp (-t) / t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le one_pos ht
    have h1 : HasDerivAt (fun s : ℝ => -Real.exp (-s)) (Real.exp (-t)) t := by
      have h := (((hasDerivAt_id' t).neg).exp).neg
      convert h using 1
      simp
    have h2 := h1.div (hasDerivAt_id' t) ht_pos.ne'
    convert h2 using 1
    field_simp [ht_pos.ne']
    ring
  have hlim : Tendsto (fun s : ℝ => -Real.exp (-s) / s) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => -Real.exp (-s)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
    simpa [div_eq_mul_inv] using h1.mul tendsto_inv_atTop_zero
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_exp_neg_div_sq_Ioi_one.add integrableOn_exp_neg_div_Ioi_one) hlim
  rw [integral_add integrableOn_exp_neg_div_sq_Ioi_one integrableOn_exp_neg_div_Ioi_one] at hftc
  unfold E1
  have hneg : 0 - -Real.exp (-1) / 1 = Real.exp (-1) := by ring
  linarith

lemma integrableOn_ein_integrand :
    IntegrableOn (fun t : ℝ => (1 - Real.exp (-t)) / t) (Ioc 0 1) volume := by
  refine Integrable.mono' (integrableOn_const (by simp) :
      IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 1) volume) ?_ ?_
  · exact ((measurable_const.sub measurable_id.neg.exp).div measurable_id).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h1 : 0 ≤ 1 - Real.exp (-t) := by
      have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
      linarith
    have h2 : 1 - Real.exp (-t) ≤ t := by
      have := Real.add_one_le_exp (-t); linarith
    rw [Real.norm_of_nonneg (div_nonneg h1 (le_of_lt ht.1))]
    exact (div_le_one ht.1).mpr h2

lemma integrableOn_delta_exp_Ioc :
    IntegrableOn (fun t : ℝ => (Real.exp (-t) - 1 + t) / t ^ 2) (Ioc 0 1) volume := by
  refine Integrable.mono' (integrableOn_const (by simp) :
      IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 1) volume) ?_ ?_
  · exact (((measurable_id.neg.exp.sub measurable_const).add measurable_id).div
      (measurable_id.pow_const 2)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h1 : 0 ≤ Real.exp (-t) - 1 + t := by
      have := Real.add_one_le_exp (-t); linarith
    have h2 : Real.exp (-t) - 1 + t ≤ t ^ 2 := by
      have ht_pos : 0 < t := ht.1
      have h_exp : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      have h_inv : Real.exp (-t) ≤ (1 + t)⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ (by linarith) h_exp
      have h_alg : (1 + t)⁻¹ - 1 + t = t ^ 2 / (1 + t) := by
        field_simp [(by linarith : 1 + t ≠ 0)]
        ring
      have h_div : t ^ 2 / (1 + t) ≤ t ^ 2 := div_le_self (sq_nonneg t) (by linarith)
      linarith
    rw [Real.norm_of_nonneg (div_nonneg h1 (sq_nonneg t))]
    exact (div_le_one (sq_pos_of_pos ht.1)).mpr h2

lemma integral_delta_exp_Ioc :
    ∫ t in Ioc (0 : ℝ) 1, (Real.exp (-t) - 1 + t) / t ^ 2 = -Real.exp (-1) + Ein 1 := by
  let F : ℝ → ℝ := fun t => (1 - Real.exp (-t)) / t
  have hderiv : ∀ t ∈ Ioc (0 : ℝ) 1,
      HasDerivAt F ((Real.exp (-t) - 1 + t) / t ^ 2 - (1 - Real.exp (-t)) / t) t := by
    intro t ht
    have ht_pos : 0 < t := ht.1
    have h1 : HasDerivAt (fun s : ℝ => 1 - Real.exp (-s)) (Real.exp (-t)) t := by
      have h := (((hasDerivAt_id' t).neg).exp).const_sub 1
      simpa using h
    have h2 := h1.div (hasDerivAt_id' t) ht_pos.ne'
    convert h2 using 1
    field_simp [ht_pos.ne']
    ring
  have hF_lim : Tendsto F (𝓝[>] 0) (𝓝 1) := by
    have hd : HasDerivAt (fun s : ℝ => 1 - Real.exp (-s)) 1 0 := by
      have h := (((hasDerivAt_id' (0 : ℝ)).neg).exp).const_sub 1
      simpa using h
    have hslope := hd.tendsto_slope_zero
    have h1 : Tendsto F (𝓝[≠] 0) (𝓝 1) := by
      refine hslope.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      dsimp only [F]
      simp [smul_eq_mul, div_eq_inv_mul]
    exact h1.mono_left (nhdsWithin_mono 0 (fun x hx => ne_of_gt hx))
  have hint_diff : IntegrableOn
      (fun t : ℝ => (Real.exp (-t) - 1 + t) / t ^ 2 - (1 - Real.exp (-t)) / t) (Ioc 0 1) volume :=
    integrableOn_delta_exp_Ioc.sub integrableOn_ein_integrand
  have hftc := integral_Ioc_zero_one_of_hasDerivAt hderiv hint_diff hF_lim
  rw [integral_sub integrableOn_delta_exp_Ioc integrableOn_ein_integrand] at hftc
  have hEin : Ein 1 = ∫ t in Ioc (0 : ℝ) 1, (1 - Real.exp (-t)) / t := by
    unfold Ein
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  dsimp only [F] at hftc
  rw [← hEin] at hftc
  norm_num at hftc
  linarith

lemma integrableOn_log_mul_exp_Ioi_zero :
    IntegrableOn (fun t : ℝ => Real.log t * Real.exp (-t)) (Ioi 0) volume := by
  have h1 : IntegrableOn (fun t : ℝ => Real.log t * Real.exp (-t)) (Ioc 0 1) volume := by
    have hdom : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Ioc 0 1) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))
    refine Integrable.mono' (hdom.const_mul 2) ?_ ?_
    · exact ((Real.measurable_log).mul measurable_id.neg.exp).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht_pos : 0 < t := ht.1
      have hlog_neg : Real.log t ≤ 0 := Real.log_nonpos (le_of_lt ht_pos) ht.2
      have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos hlog_neg, abs_of_pos (Real.exp_pos _)]
      have hlog_bd : -Real.log t ≤ 2 * t ^ (-(1 / 2 : ℝ)) := by
        have hpos : 0 < t ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos ht_pos _
        have h1' : Real.log (t ^ (-(1 / 2 : ℝ))) = -(1 / 2 : ℝ) * Real.log t := by
          rw [Real.log_rpow ht_pos]
        have h2' := Real.log_le_sub_one_of_pos hpos
        linarith
      calc
        (-Real.log t) * Real.exp (-t) ≤ (-Real.log t) * 1 :=
            mul_le_mul_of_nonneg_left hexp_le (by linarith)
        _ = -Real.log t := mul_one _
        _ ≤ 2 * t ^ (-(1 / 2 : ℝ)) := hlog_bd
  have h2 : IntegrableOn (fun t : ℝ => Real.log t * Real.exp (-t)) (Ioi 1) volume := by
    have hdom : IntegrableOn (fun t : ℝ => t * Real.exp (-t)) (Ioi 1) volume := by
      have h_half : IntegrableOn (fun t : ℝ => 2 * Real.exp (-(1 / 2 : ℝ) * t)) (Ioi 1) volume :=
        (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 1).const_mul 2
      refine Integrable.mono' h_half ?_ ?_
      · exact (measurable_id.mul measurable_id.neg.exp).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_pos : 0 < t := lt_trans one_pos ht.out
        rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt ht_pos) (le_of_lt (Real.exp_pos _)))]
        have h_et : t / 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
        have h_eq : Real.exp (-t) = Real.exp (-(1 / 2 : ℝ) * t) * Real.exp (-(t / 2)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [h_eq, Real.exp_neg]
        calc
          t * (Real.exp (-(1 / 2 : ℝ) * t) * (Real.exp (t / 2))⁻¹)
            = 2 * Real.exp (-(1 / 2 : ℝ) * t) * ((t / 2) / Real.exp (t / 2)) := by
                rw [div_eq_mul_inv]; ring
          _ ≤ 2 * Real.exp (-(1 / 2 : ℝ) * t) * 1 := by
                gcongr
                exact (div_le_one (Real.exp_pos _)).mpr h_et
          _ = 2 * Real.exp (-(1 / 2 : ℝ) * t) := mul_one _
    refine Integrable.mono' hdom ?_ ?_
    · exact ((Real.measurable_log).mul measurable_id.neg.exp).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg (le_of_lt ht.out)
      rw [Real.norm_of_nonneg (mul_nonneg hlog_nn (le_of_lt (Real.exp_pos _)))]
      have hle : Real.log t ≤ t := by linarith [Real.log_le_sub_one_of_pos (lt_trans one_pos ht.out)]
      exact mul_le_mul_of_nonneg_right hle (le_of_lt (Real.exp_pos _))
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)]
  exact h1.union h2

lemma ein_sub_E1_eq_eulerMascheroni :
    Ein 1 - E1 1 = Real.eulerMascheroniConstant := by
  rw [Real.eulerMascheroniConstant_eq_neg_integral_log]
  have h_split : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
  have h1_int : IntegrableOn (fun t : ℝ => Real.log t * Real.exp (-t)) (Ioc 0 1) volume :=
    integrableOn_log_mul_exp_Ioi_zero.mono_set (fun t ht => ht.1)
  have h2_int : IntegrableOn (fun t : ℝ => Real.log t * Real.exp (-t)) (Ioi 1) volume :=
    integrableOn_log_mul_exp_Ioi_zero.mono_set (fun t (ht : t ∈ Ioi (1 : ℝ)) => lt_trans one_pos ht.out)
  rw [h_split, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h1_int h2_int]
  -- Part 1: ∫_{0}^1 log t * e^{-t} dt = -Ein 1
  have h_left : ∫ t in Ioc (0 : ℝ) 1, Real.log t * Real.exp (-t) = -Ein 1 := by
    let G : ℝ → ℝ := fun t => (1 - Real.exp (-t)) * Real.log t
    have hderiv : ∀ t ∈ Ioc (0 : ℝ) 1,
        HasDerivAt G (Real.log t * Real.exp (-t) + (1 - Real.exp (-t)) / t) t := by
      intro t ht
      have ht_pos : 0 < t := ht.1
      have h1 : HasDerivAt (fun s : ℝ => 1 - Real.exp (-s)) (Real.exp (-t)) t := by
        have h := (((hasDerivAt_id' t).neg).exp).const_sub 1
        simpa using h
      have h2 := h1.mul (Real.hasDerivAt_log ht_pos.ne')
      convert h2 using 1
      ring
    have hG_lim : Tendsto G (𝓝[>] 0) (𝓝 0) := by
      -- On (0, 1), |G(t)| = (1 - e^{-t}) (-log t) ≤ t * (4 t^{-1/4}) = 4 t^{3/4} → 0
      have h_pow : Tendsto (fun t : ℝ => 4 * t ^ (3 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
        have h1 : ContinuousAt (fun t : ℝ => 4 * t ^ (3 / 4 : ℝ)) 0 :=
          continuousAt_const.mul (Real.continuousAt_rpow_const 0 (3 / 4 : ℝ) (Or.inr (by norm_num)))
        simpa [Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0)] using
          h1.tendsto.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ h_pow
      filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      dsimp only [G]
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : 0 ≤ 1 - Real.exp (-t) := by
        have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
        linarith
      have h2 : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
      have hlog_neg : Real.log t ≤ 0 := Real.log_nonpos (le_of_lt ht.1) (le_of_lt ht.2)
      have hlog_bd : -Real.log t ≤ 4 * t ^ (-(1 / 4 : ℝ)) := by
        have hpos : 0 < t ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos ht.1 _
        have h1' : Real.log (t ^ (-(1 / 4 : ℝ))) = -(1 / 4 : ℝ) * Real.log t :=
          Real.log_rpow ht.1 _
        have h2' := Real.log_le_sub_one_of_pos hpos
        linarith
      rw [abs_of_nonneg h1, abs_of_nonpos hlog_neg]
      calc
        (1 - Real.exp (-t)) * (-Real.log t) ≤ t * (4 * t ^ (-(1 / 4 : ℝ))) :=
            mul_le_mul h2 hlog_bd (by linarith) (le_of_lt ht.1)
        _ = 4 * (t ^ (1 : ℝ) * t ^ (-(1 / 4 : ℝ))) := by rw [Real.rpow_one]; ring
        _ = 4 * t ^ (3 / 4 : ℝ) := by
            rw [← Real.rpow_add ht.1]; norm_num
    have hftc := integral_Ioc_zero_one_of_hasDerivAt hderiv
      (h1_int.add integrableOn_ein_integrand) hG_lim
    rw [integral_add h1_int integrableOn_ein_integrand] at hftc
    have hEin : Ein 1 = ∫ t in Ioc (0 : ℝ) 1, (1 - Real.exp (-t)) / t := by
      unfold Ein
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    dsimp only [G] at hftc
    rw [Real.log_one, mul_zero, sub_zero, ← hEin] at hftc
    linarith
  -- Part 2: ∫_1^∞ log t * e^{-t} dt = E1 1
  have h_right : ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-t) = E1 1 := by
    let H : ℝ → ℝ := fun t => -Real.exp (-t) * Real.log t
    have hderiv : ∀ t ∈ Ici (1 : ℝ),
        HasDerivAt H (Real.log t * Real.exp (-t) - Real.exp (-t) / t) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le one_pos ht
      have h1 : HasDerivAt (fun s : ℝ => -Real.exp (-s)) (Real.exp (-t)) t := by
        have h := (((hasDerivAt_id' t).neg).exp).neg
        convert h using 1
        simp
      have h2 := h1.mul (Real.hasDerivAt_log ht_pos.ne')
      convert h2 using 1
      ring
    have hH_lim : Tendsto H atTop (𝓝 0) := by
      have h_te : Tendsto (fun t : ℝ => t * Real.exp (-t)) atTop (𝓝 0) := by
        have := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        simpa using this
      refine squeeze_zero_norm' ?_ h_te
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      dsimp only [H]
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (Real.log_nonneg ht)]
      have hle : Real.log t ≤ t := by linarith [Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos ht)]
      linarith [mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos (-t)))]
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      (h2_int.sub integrableOn_exp_neg_div_Ioi_one) hH_lim
    rw [integral_sub h2_int integrableOn_exp_neg_div_Ioi_one] at hftc
    dsimp only [H] at hftc
    rw [Real.log_one, mul_zero, sub_zero] at hftc
    unfold E1
    linarith
  rw [h_left, h_right]
  ring

/-- **Proposition 2(a)**: `Δ[e^{-t}] = γ` (Euler's constant). -/
theorem proposition2_part_a :
    Delta_func (fun t => Real.exp (-t)) = Real.eulerMascheroniConstant := by
  unfold Delta_func
  have h_split : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
  have h_left_eq : ∀ t ∈ Ioc (0 : ℝ) 1,
      max (Real.exp (-t) - max (1 - t) 0) 0 / t ^ 2 = (Real.exp (-t) - 1 + t) / t ^ 2 := by
    intro t ht
    rw [max_eq_left (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t)]
    have hge : 0 ≤ Real.exp (-t) - (1 - t) := by linarith [Real.add_one_le_exp (-t)]
    rw [max_eq_left hge]
    ring
  have h_right_eq : ∀ t ∈ Ioi (1 : ℝ),
      max (Real.exp (-t) - max (1 - t) 0) 0 / t ^ 2 = Real.exp (-t) / t ^ 2 := by
    intro t ht
    rw [max_eq_right (by linarith [ht.out] : 1 - t ≤ 0), sub_zero,
      max_eq_left (le_of_lt (Real.exp_pos _))]
  have h1_int : IntegrableOn (fun t : ℝ => max (Real.exp (-t) - max (1 - t) 0) 0 / t ^ 2)
      (Ioc 0 1) volume :=
    integrableOn_delta_exp_Ioc.congr_fun (fun t ht => (h_left_eq t ht).symm) measurableSet_Ioc
  have h2_int : IntegrableOn (fun t : ℝ => max (Real.exp (-t) - max (1 - t) 0) 0 / t ^ 2)
      (Ioi 1) volume :=
    integrableOn_exp_neg_div_sq_Ioi_one.congr_fun
      (fun t ht => (h_right_eq t ht).symm) measurableSet_Ioi
  rw [h_split, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h1_int h2_int,
    setIntegral_congr_fun measurableSet_Ioc h_left_eq,
    setIntegral_congr_fun measurableSet_Ioi h_right_eq,
    integral_delta_exp_Ioc, integral_exp_neg_div_sq_Ioi_one, ← ein_sub_E1_eq_eulerMascheroni]
  ring

/-! ### Part (b): Every uncovered-fraction profile satisfies `η(t) ≤ e^{-t}` and `Δ[η] ≤ γ` -/

/-- For `v_n → 0`, `v_n > 0`, and `m_n = ⌈t / v_n⌉`, `(1 - v_n)^{m_n} → exp(-t)`. -/
lemma tendsto_one_sub_pow_ceil {t : ℝ} (ht : 0 < t) {v : ℕ → ℝ}
    (hv_pos : ∀ᶠ n in atTop, 0 < v n) (hv_zero : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (1 - v n) ^ (Nat.ceil (t / v n))) atTop (𝓝 (Real.exp (-t))) := by
  have hm_v : Tendsto (fun n : ℕ => (Nat.ceil (t / v n) : ℝ) * v n) atTop (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hv_zero) ?_ ?_
    · filter_upwards [hv_pos] with n hn
      have hceil : t / v n ≤ (Nat.ceil (t / v n) : ℝ) := Nat.le_ceil _
      have := mul_le_mul_of_nonneg_right hceil (le_of_lt hn)
      rwa [div_mul_cancel₀ _ hn.ne'] at this
    · filter_upwards [hv_pos] with n hn
      have hceil : (Nat.ceil (t / v n) : ℝ) < t / v n + 1 :=
        Nat.ceil_lt_add_one (le_of_lt (div_pos ht hn))
      have := mul_le_mul_of_nonneg_right (le_of_lt hceil) (le_of_lt hn)
      rwa [add_mul, one_mul, div_mul_cancel₀ _ hn.ne'] at this
  -- log(1 - x) / x → -1 as x → 0
  have hlog_lim : Tendsto (fun n : ℕ => (Nat.ceil (t / v n) : ℝ) * Real.log (1 - v n))
      atTop (𝓝 (-t)) := by
    have hslope1 : Tendsto (fun y : ℝ => Real.log (1 + y) / y) (𝓝[≠] 0) (𝓝 1) := by
      have hd := (Real.hasDerivAt_log (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto_slope_zero
      simpa [smul_eq_mul, div_eq_inv_mul, Real.log_one] using hd
    have hneg_map : Tendsto (fun x : ℝ => -x) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with x hx; exact neg_ne_zero.mpr hx)
    have hslope : Tendsto (fun x : ℝ => Real.log (1 - x) / x) (𝓝[≠] 0) (𝓝 (-1)) := by
      have hcomp := (hslope1.comp hneg_map).neg
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x _
      simp only [Function.comp_apply, sub_eq_add_neg, div_neg, neg_neg]
    have hv_ne : ∀ᶠ n in atTop, v n ≠ 0 := hv_pos.mono fun n hn => hn.ne'
    have hcomp : Tendsto (fun n : ℕ => Real.log (1 - v n) / v n) atTop (𝓝 (-1)) :=
      hslope.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv_zero hv_ne)
    have hprod := hm_v.mul hcomp
    rw [mul_neg_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [hv_pos] with n hn
    field_simp [hn.ne']
  have hexp := (Real.continuous_exp.tendsto _).comp hlog_lim
  refine hexp.congr' ?_
  have hv_lt1 : ∀ᶠ n in atTop, v n < 1 := hv_zero.eventually (Iio_mem_nhds one_pos)
  filter_upwards [hv_pos, hv_lt1] with n _ h1
  simp only [Function.comp_apply]
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith : 0 < 1 - v n), mul_comm]

/-- **Proposition 2(b)**: every uncovered-fraction profile `η` at any angle `c ∈ (0, 1)`
satisfies `η(t) ≤ e^{-t}` for all `t > 0`, and hence `Δ[η] ≤ γ`. -/
theorem proposition2_part_b (sph : SphericalDisintegrationInput)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {η : ℝ → ℝ} (hη : IsUncoveredProfile c η) :
    (∀ t > 0, η t ≤ Real.exp (-t)) ∧ Delta_func η ≤ Real.eulerMascheroniConstant := by
  have hle : ∀ t > 0, η t ≤ Real.exp (-t) := by
    intro t ht
    have hv_pos : ∀ n ≥ 4, 0 < v_n n c := by
      intro n hn
      unfold v_n
      have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h_sub : Ioo c 1 ⊆ Ioi c := fun s hs => hs.1
      have hcont : ContinuousOn (f_n n) (Icc c 1) := by
        have h1 : EqOn (f_n n) (fun s => k_n n * (1 - s ^ 2) ^ (((n : ℝ) - 3) / 2)) (Icc c 1) := by
          intro s hs
          by_cases hs1 : s < 1
          · have h_abs : |s| < 1 := abs_lt.mpr ⟨by linarith [hs.1], hs1⟩
            simp [f_n, h_abs]
          · have hs_eq : s = 1 := le_antisymm hs.2 (not_lt.mp hs1)
            subst hs_eq
            have hne : ((n : ℝ) - 3) / 2 ≠ 0 := by linarith
            simp [f_n, Real.zero_rpow hne]
        refine ContinuousOn.congr ?_ h1
        exact continuousOn_const.mul ((continuousOn_const.sub (continuousOn_id.pow 2)).rpow_const
          (fun _ _ => Or.inr (by linarith)))
      have h_int_pos : 0 < ∫ s in Ioo c 1, f_n n s := by
        exact MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
          (Filter.Eventually.of_forall fun s => f_n_nonneg (by omega) s)
          (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self) |>.mpr (by
            have hsub_supp : Ioo c 1 ⊆ Function.support (f_n n) ∩ Ioo c 1 := by
              intro s hs
              exact ⟨(f_n_pos (by omega) (abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩)).ne', hs⟩
            exact lt_of_lt_of_le (by simp [hc1]) (measure_mono hsub_supp))
      have hint_Ioi : IntegrableOn (f_n n) (Ioi c) volume := by
        have h_eq : EqOn (f_n n) (Set.indicator (Ioo c 1) (f_n n)) (Ioi c) := by
          intro s hs
          by_cases hs1 : s < 1
          · rw [Set.indicator_of_mem (⟨hs.out, hs1⟩ : s ∈ Ioo c 1)]
          · rw [Set.indicator_of_notMem (fun (h : s ∈ Ioo c 1) => hs1 h.2)]
            have : ¬ |s| < 1 := fun habs => hs1 (abs_lt.mp habs).2
            simp [f_n, this]
        refine IntegrableOn.congr_fun ?_ (fun s hs => (h_eq hs).symm) measurableSet_Ioi
        rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
          Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr h_sub]
        exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      exact lt_of_lt_of_le h_int_pos (MeasureTheory.setIntegral_mono_set hint_Ioi
        (Filter.Eventually.of_forall fun s => f_n_nonneg (by omega) s)
        (Filter.Eventually.of_forall h_sub))
    let m : ℕ → ℕ := fun n => max 1 (Nat.ceil (t / v_n n c))
    have hm_ge1 : ∀ n ≥ 4, 1 ≤ m n := fun n _ => le_max_left 1 _
    have hm_eq_ceil : ∀ᶠ n in atTop, m n = Nat.ceil (t / v_n n c) := by
      filter_upwards [eventually_ge_atTop 4] with n hn
      have hpos : 0 < t / v_n n c := div_pos ht (hv_pos n hn)
      have h1 : 1 ≤ Nat.ceil (t / v_n n c) := Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        have := Nat.le_ceil (t / v_n n c)
        rw [h0] at this; norm_num at this; linarith)
      exact max_eq_right h1
    have hex : ∀ n, ∃ x : Fin (m n) → Fin n → ℝ,
        (4 ≤ n → (∀ i, OnUnitSphere (x i)) ∧ uncoveredFrac x c ≤ (1 - v_n n c) ^ (m n)) := by
      intro n
      by_cases hn : 4 ≤ n
      · rcases exists_random_covering_proved sph (m := m n) hn c with ⟨x, hunit, hle⟩
        exact ⟨x, fun _ => ⟨hunit, hle⟩⟩
      · exact ⟨fun _ _ => 0, fun h => absurd h hn⟩
    choose x hx using hex
    have hmv : Tendsto (fun n : ℕ => (m n : ℝ) * v_n n c) atTop (𝓝 t) := by
      have hv_zero := tendsto_v_n_zero hc0 hc1
      have h1 : Tendsto (fun n : ℕ => (Nat.ceil (t / v_n n c) : ℝ) * v_n n c) atTop (𝓝 t) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (by simpa using tendsto_const_nhds.add hv_zero) ?_ ?_
        · filter_upwards [eventually_ge_atTop 4] with n hn
          have hpos := hv_pos n hn
          have := mul_le_mul_of_nonneg_right (Nat.le_ceil (t / v_n n c)) (le_of_lt hpos)
          rwa [div_mul_cancel₀ _ hpos.ne'] at this
        · filter_upwards [eventually_ge_atTop 4] with n hn
          have hpos := hv_pos n hn
          have hlt := Nat.ceil_lt_add_one (le_of_lt (div_pos ht hpos))
          have := mul_le_mul_of_nonneg_right (le_of_lt hlt) (le_of_lt hpos)
          rwa [add_mul, one_mul, div_mul_cancel₀ _ hpos.ne'] at this
      refine h1.congr' ?_
      filter_upwards [hm_eq_ceil] with n hn
      rw [hn]
    have hliminf := hη.2.2 t ht m x (fun _ => c) hm_ge1
      (fun n hn => (hx n hn).1) (fun _ _ => ⟨hc0, hc1⟩) tendsto_const_nhds hmv
    have h_upper : Tendsto (fun n : ℕ => (1 - v_n n c) ^ (m n)) atTop (𝓝 (Real.exp (-t))) := by
      have h1 := tendsto_one_sub_pow_ceil ht
        (Filter.eventually_atTop.mpr ⟨4, fun n hn => hv_pos n hn⟩)
        (tendsto_v_n_zero hc0 hc1)
      refine h1.congr' ?_
      filter_upwards [hm_eq_ceil] with n hn
      rw [hn]
    have h_liminf_le : liminf (fun n => uncoveredFrac (x n) c) atTop ≤ Real.exp (-t) := by
      rw [← h_upper.liminf_eq]
      apply liminf_le_liminf
      · filter_upwards [eventually_ge_atTop 4] with n hn
        exact (hx n hn).2
      · exact ⟨0, eventually_map.mpr (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)⟩
      · exact h_upper.isCoboundedUnder_ge
    exact hliminf.trans h_liminf_le
  refine ⟨hle, ?_⟩
  rw [← proposition2_part_a]
  unfold Delta_func
  have hint_exp : IntegrableOn (fun t : ℝ => max (Real.exp (-t) - max (1 - t) 0) 0 / t ^ 2)
      (Ioi 0) volume := by
    have h_split : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
    rw [h_split]
    refine IntegrableOn.union ?_ ?_
    · refine integrableOn_delta_exp_Ioc.congr_fun (fun t ht => ?_) measurableSet_Ioc
      rw [max_eq_left (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t),
        max_eq_left (by linarith [Real.add_one_le_exp (-t)] : 0 ≤ Real.exp (-t) - (1 - t))]
      ring
    · refine integrableOn_exp_neg_div_sq_Ioi_one.congr_fun (fun t ht => ?_) measurableSet_Ioi
      rw [max_eq_right (by linarith [ht.out] : 1 - t ≤ 0), sub_zero,
        max_eq_left (le_of_lt (Real.exp_pos _))]
  have hmeas_eta : AEStronglyMeasurable
      (fun t : ℝ => max (η t - max (1 - t) 0) 0 / t ^ 2) (volume.restrict (Ioi 0)) := by
    have hcont : ContinuousOn (fun t : ℝ => max (η t - max (1 - t) 0) 0 / t ^ 2) (Ioi 0) := by
      refine ContinuousOn.div ?_ (continuousOn_id.pow 2) (fun t ht => (sq_pos_of_pos ht).ne')
      exact (hη.1.sub ((continuousOn_const.sub continuousOn_id).sup continuousOn_const)).sup
        continuousOn_const
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hint_eta : IntegrableOn (fun t : ℝ => max (η t - max (1 - t) 0) 0 / t ^ 2)
      (Ioi 0) volume := by
    refine Integrable.mono' hint_exp hmeas_eta ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (div_nonneg (le_max_right _ _) (sq_nonneg t))]
    apply div_le_div_of_nonneg_right _ (sq_nonneg t)
    exact max_le_max_right 0 (sub_le_sub_right (hle t ht) _)
  refine setIntegral_mono_on hint_eta hint_exp measurableSet_Ioi (fun t ht => ?_)
  apply div_le_div_of_nonneg_right _ (sq_nonneg t)
  exact max_le_max_right 0 (sub_le_sub_right (hle t ht) _)

end InfoTheory.PaperProofs.AwgnFourthOrderConeConverse
