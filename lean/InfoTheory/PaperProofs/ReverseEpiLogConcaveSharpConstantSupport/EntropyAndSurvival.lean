import InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstantSupport.Rearrangement

/-!
# Entropy Bounds, Symmetrized Survival Identities, Single Crossing, and Hazard Bounds

Formalizes Lemmas 6–9 of `reverse-epi-log-concave-sharp-constant`:
- **Lemma 6 (`lem:entropy-bounds`):**
  (a) Jensen's bound `h(Z) ≤ 2 + log (G_Z / 2)`;
  (b) Laplace-tangent bound `h(Z) ≤ log (2L) + 1/2 + (G_Z - L² T_Z) / (2L)` for `L > 0, L M_Z ≤ 1/2`,
      with equality iff `∀ u ∈ (0, 1), L * p(u) = min u (1 - u)`.
- **Symmetrized difference density** `diffDensity f` (density of `X - X'`), its evenness,
  continuity, log-concavity, and survival function `symSurv f t = 2 * tailFunc (diffDensity f) t`.
- **Lemma 7 (`lem:sum-identities`):** `G_{X+Y} = G_X + G_Y - H` and `T_{X+Y} = ∫_0^∞ U' V'`.
- **Lemma 8 (`lem:crossing`):** Single-crossing inequality for log-concave survival functions
  and `H ≥ G_X G_Y / (G_X + G_Y)`.
- **Lemma 9 (`lem:hazard`):** Hazard-rate monotonicity and bounds
  `a₁ + a₂ = 1 / H`, `T_X ≤ a₁ ≤ 1 / G_X`, `T_Y ≤ a₂ ≤ 1 / G_Y`, `T_{X+Y} ≥ H a₁ a₂`.
-/

open scoped BigOperators NNReal ENNReal Real Topology
open InfoTheory MeasureTheory Set Real Filter

namespace InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstant

/-! ### Lemma 6 (`lem:entropy-bounds`): Jensen and Laplace-Tangent Entropy Bounds -/

/-- `∫ u in Ioo 0 1, Real.log (u * (1 - u)) = -2`. -/
private lemma integral_log_mul_one_sub :
    IntegrableOn (fun u : ℝ => Real.log (u * (1 - u))) (Ioo (0 : ℝ) 1) volume ∧
    ∫ u in Ioo (0 : ℝ) 1, Real.log (u * (1 - u)) = -2 := by
  obtain ⟨hlog_int, hlog_val⟩ := integrableOn_log_Ioo
  have h1m_int : IntegrableOn (fun u : ℝ => Real.log (1 - u)) (Ioo (0 : ℝ) 1) volume := by
    have hcomp := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).comp_sub_left (1 : ℝ)
    simpa only [sub_zero, sub_self] using hcomp.2.mono_set Ioo_subset_Ioc_self
  have h1m_val : ∫ u in Ioo (0 : ℝ) 1, Real.log (1 - u) = -1 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hsub := intervalIntegral.integral_comp_sub_left (f := Real.log) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    simp only [sub_zero, sub_self] at hsub
    rw [hsub, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo, hlog_val]
  have heq : EqOn (fun u : ℝ => Real.log (u * (1 - u))) (fun u => Real.log u + Real.log (1 - u)) (Ioo (0 : ℝ) 1) :=
    fun u hu => Real.log_mul hu.1.ne' (by linarith [hu.2])
  refine ⟨(hlog_int.add h1m_int).congr_fun (fun u hu => (heq hu).symm) measurableSet_Ioo, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo heq, integral_add hlog_int h1m_int, hlog_val, h1m_val]
  norm_num

/-- **Lemma 6(a):** Jensen's bound `h(Z) ≤ 2 + log (G_Z / 2)` for any 1D log-concave density. -/
theorem entropy_le_two_add_log_gini {f : Density 1} (hf : LogConcaveLineDensity f) :
    diffEntropy f ≤ 2 + Real.log (giniMean f / 2) := by
  obtain ⟨hlog_int, hh_q⟩ := diffEntropy_eq_quantile hf
  obtain ⟨hG_int, hG_q⟩ := giniMean_eq_quantile hf
  obtain ⟨hlog_u_int, hlog_u_val⟩ := integral_log_mul_one_sub
  have hG_pos : 0 < giniMean f := by
    rw [hG_q]
    have hpos : 0 < ∫ u in Ioo (0 : ℝ) 1, u * (1 - u) / densityQuantile f u := by
      -- Lower bound by `(1/4) * (1/4) / M` on `(1/4, 3/4)`:
      have hM := supPdf_pos hf
      have hlb : ∀ u ∈ Ioo (1 / 4 : ℝ) (3 / 4), (3 / 16 : ℝ) / supPdf f ≤ u * (1 - u) / densityQuantile f u :=
        fun u hu => by
          have hu1 : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
          have hp_pos := densityQuantile_pos hf hu1
          have hp_le : densityQuantile f u ≤ supPdf f := densityQuantile_le_supPdf hf hu1
          have hnum : (3 / 16 : ℝ) ≤ u * (1 - u) := by nlinarith [hu.1, hu.2]
          exact div_le_div₀ (by positivity) hnum hp_pos hp_le
      have hsub : Ioo (1 / 4 : ℝ) (3 / 4) ⊆ Ioo (0 : ℝ) 1 := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
      calc (0 : ℝ) < (1 / 2 : ℝ) * ((3 / 16 : ℝ) / supPdf f) := by positivity
        _ = ∫ _u in Ioo (1 / 4 : ℝ) (3 / 4), (3 / 16 : ℝ) / supPdf f := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
              ENNReal.toReal_ofReal (by norm_num)]; norm_num
        _ ≤ ∫ u in Ioo (1 / 4 : ℝ) (3 / 4), u * (1 - u) / densityQuantile f u :=
            setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
              (hG_int.mono_set hsub) measurableSet_Ioo hlb
        _ ≤ ∫ u in Ioo (0 : ℝ) 1, u * (1 - u) / densityQuantile f u :=
            setIntegral_mono_set hG_int
              (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
                  exact div_nonneg (mul_nonneg hu.1.le (by linarith [hu.2])) (densityQuantile_pos hf hu).le)
              (Eventually.of_forall hsub)
    linarith
  -- Apply `log t ≤ t - 1` to `t = (u * (1 - u) / p u) / (G / 2)`:
  set c := giniMean f / 2
  have hc : 0 < c := by positivity
  have hpt : ∀ u ∈ Ioo (0 : ℝ) 1,
      Real.log (u * (1 - u)) - Real.log (densityQuantile f u) - Real.log c ≤
        (u * (1 - u) / densityQuantile f u) / c - 1 := fun u hu => by
    have hpos_num : 0 < u * (1 - u) := mul_pos hu.1 (by linarith [hu.2])
    have hp_pos := densityQuantile_pos hf hu
    have h1 := Real.log_le_sub_one_of_pos (div_pos (div_pos hpos_num hp_pos) hc)
    rw [Real.log_div (div_pos hpos_num hp_pos).ne' hc.ne', Real.log_div hpos_num.ne' hp_pos.ne'] at h1
    exact h1
  have hint_L : IntegrableOn (fun u => Real.log (u * (1 - u)) - Real.log (densityQuantile f u) - Real.log c)
      (Ioo (0 : ℝ) 1) volume :=
    (hlog_u_int.sub hlog_int).sub (integrableOn_const (hs := measure_Ioo_lt_top.ne))
  have hint_R : IntegrableOn (fun u => (u * (1 - u) / densityQuantile f u) / c - 1) (Ioo (0 : ℝ) 1) volume :=
    (hG_int.div_const c).sub (integrableOn_const (hs := measure_Ioo_lt_top.ne))
  have hle := setIntegral_mono_on hint_L hint_R measurableSet_Ioo hpt
  have hint_L_eval : ∫ u in Ioo (0 : ℝ) 1, (Real.log (u * (1 - u)) - Real.log (densityQuantile f u) - Real.log c) =
      -2 - (-diffEntropy f) - Real.log c := by
    have h12 : IntegrableOn (fun u => Real.log (u * (1 - u)) - Real.log (densityQuantile f u)) (Ioo (0 : ℝ) 1) volume :=
      hlog_u_int.sub hlog_int
    rw [integral_sub h12 (integrableOn_const (hs := measure_Ioo_lt_top.ne)),
      integral_sub hlog_u_int hlog_int, hlog_u_val,
      setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal zero_le_one, one_mul]
    linarith
  have hint_R_eval : ∫ u in Ioo (0 : ℝ) 1, ((u * (1 - u) / densityQuantile f u) / c - 1) = 0 := by
    rw [integral_sub (hG_int.div_const c) (integrableOn_const (hs := measure_Ioo_lt_top.ne)),
      integral_div, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal zero_le_one, one_mul]
    dsimp only [c]; rw [hG_q]
    have hI_pos : 0 < ∫ u in Ioo (0 : ℝ) 1, u * (1 - u) / densityQuantile f u := by linarith
    field_simp [hI_pos.ne']; ring
  rw [hint_L_eval, hint_R_eval] at hle
  linarith

/-- Pointwise inequality for the Laplace-tangent bound: for `u ∈ (0, 1)`, `m = min u (1 - u)`,
and `0 < v ≤ 1 / 2`, `-log v - u(1-u)/v + v ≤ -log m - 1 + 2*m`, with equality iff `v = m`. -/
private lemma laplace_tangent_pointwise {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hv0 : 0 < v) (hv1 : v ≤ 1 / 2) :
    let m := min u (1 - u);
    -Real.log v - u * (1 - u) / v + v ≤ -Real.log m - 1 + 2 * m ∧
    (-Real.log v - u * (1 - u) / v + v = -Real.log m - 1 + 2 * m ↔ v = m) := by
  intro m
  have hm_pos : 0 < m := lt_min hu.1 (by linarith [hu.2])
  have hm_le : m ≤ 1 / 2 := by
    dsimp only [m]; rcases le_total u (1 - u) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hprod : u * (1 - u) = m * (1 - m) := by
    dsimp only [m]; rcases le_total u (1 - u) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]; ring
  set φ : ℝ → ℝ := fun t => -Real.log t - m * (1 - m) / t + t
  have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt φ ((t - m) * (t - (1 - m)) / t ^ 2) t := fun t ht => by
    have h1 : HasDerivAt (fun t : ℝ => -Real.log t) (-t⁻¹) t := (Real.hasDerivAt_log ht.ne').neg
    have h2 : HasDerivAt (fun t : ℝ => m * (1 - m) / t) (-(m * (1 - m)) / t ^ 2) t := by
      have hinv := hasDerivAt_inv ht.ne'
      have := hinv.const_mul (m * (1 - m))
      simpa [div_eq_mul_inv, mul_neg] using this
    have h3 : HasDerivAt (fun t : ℝ => t) 1 t := hasDerivAt_id t
    exact ((h1.sub h2).add h3).congr_deriv (by field_simp [ht.ne']; ring)
  have hφ_m : φ m = -Real.log m - 1 + 2 * m := by
    dsimp only [φ]; field_simp [hm_pos.ne']; ring
  -- Strict monotonicity on `(0, m]` and strict antitonicity on `[m, 1/2]`:
  have hsmono : StrictMonoOn φ (Ioc 0 m) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 m)
      (fun t ht => (hderiv t ht.1).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Ioc] at ht
    rw [(hderiv t ht.1).deriv]
    have h1 : t - m < 0 := by linarith [ht.2]
    have h2 : t - (1 - m) < 0 := by linarith [ht.2, hm_le]
    exact div_pos (mul_pos_of_neg_of_neg h1 h2) (sq_pos_of_pos ht.1)
  have hsanti : StrictAntiOn φ (Icc m (1 / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc m (1 / 2))
      (fun t ht => (hderiv t (lt_of_lt_of_le hm_pos ht.1)).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hderiv t (lt_trans hm_pos ht.1)).deriv]
    have h1 : 0 < t - m := by linarith [ht.1]
    have h2 : t - (1 - m) < 0 := by linarith [ht.2, hm_le]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 h2) (sq_pos_of_pos (lt_trans hm_pos ht.1))
  have hφ_v : -Real.log v - u * (1 - u) / v + v = φ v := by dsimp only [φ]; rw [hprod]
  rw [hφ_v, ← hφ_m]
  rcases lt_trichotomy v m with hlt | rfl | hgt
  · have hlt' := hsmono ⟨hv0, hlt.le⟩ ⟨hm_pos, le_rfl⟩ hlt
    exact ⟨hlt'.le, ⟨fun h => False.elim (hlt'.ne h), fun h => False.elim (hlt.ne h)⟩⟩
  · exact ⟨le_rfl, ⟨fun _ => rfl, fun _ => rfl⟩⟩
  · have hlt' := hsanti ⟨le_rfl, hm_le⟩ ⟨hgt.le, hv1⟩ hgt
    exact ⟨hlt'.le, ⟨fun h => False.elim (hlt'.ne h), fun h => False.elim (hgt.ne' h)⟩⟩

/-- **Lemma 6(b) (Laplace-tangent bound):** If `0 < L` and `L * supPdf f ≤ 1 / 2`, then
`h(Z) ≤ log (2L) + 1/2 + (G_Z - L² T_Z) / (2L)`, with equality iff
`∀ u ∈ (0, 1), L * densityQuantile f u = min u (1 - u)`. -/
theorem entropy_le_laplace_tangent {f : Density 1} (hf : LogConcaveLineDensity f)
    {L : ℝ} (hL : 0 < L) (hLM : L * supPdf f ≤ 1 / 2) :
    diffEntropy f ≤ Real.log (2 * L) + 1 / 2 + (giniMean f - L ^ 2 * collisionFunc f) / (2 * L) ∧
    (diffEntropy f = Real.log (2 * L) + 1 / 2 + (giniMean f - L ^ 2 * collisionFunc f) / (2 * L) ↔
      ∀ u ∈ Ioo (0 : ℝ) 1, L * densityQuantile f u = min u (1 - u)) := by
  obtain ⟨hlog_int, hh_q⟩ := diffEntropy_eq_quantile hf
  obtain ⟨hp_int, hT_q⟩ := collisionFunc_eq_quantile hf
  obtain ⟨hG_int, hG_q⟩ := giniMean_eq_quantile hf
  -- Define `lhs(u) = -log (L * p u) - u(1-u)/(L * p u) + L * p u` and `rhs(u) = -log m(u) - 1 + 2 * m(u)`:
  set lhs : ℝ → ℝ := fun u =>
    -Real.log (L * densityQuantile f u) - u * (1 - u) / (L * densityQuantile f u) + L * densityQuantile f u
  set rhs : ℝ → ℝ := fun u => -Real.log (min u (1 - u)) - 1 + 2 * min u (1 - u)
  -- Integrability and value of `lhs`:
  have hlhs_eq : EqOn lhs (fun u => (-Real.log L - Real.log (densityQuantile f u)) -
      (u * (1 - u) / densityQuantile f u) / L + L * densityQuantile f u) (Ioo (0 : ℝ) 1) := fun u hu => by
    dsimp only [lhs]
    rw [Real.log_mul hL.ne' (densityQuantile_pos hf hu).ne', div_mul_eq_div_div_swap]; ring
  have hlhs_int : IntegrableOn lhs (Ioo (0 : ℝ) 1) volume := by
    have h1 : IntegrableOn (fun u => (-Real.log L - Real.log (densityQuantile f u)) -
        (u * (1 - u) / densityQuantile f u) / L + L * densityQuantile f u) (Ioo (0 : ℝ) 1) volume :=
      (((integrableOn_const (hs := measure_Ioo_lt_top.ne)).sub hlog_int).sub (hG_int.div_const L)).add
        (hp_int.const_mul L)
    exact h1.congr_fun (fun u hu => (hlhs_eq hu).symm) measurableSet_Ioo
  have hlhs_val : ∫ u in Ioo (0 : ℝ) 1, lhs u =
      diffEntropy f - Real.log L - giniMean f / (2 * L) + L * collisionFunc f / 2 := by
    have h1 : IntegrableOn (fun u => -Real.log L - Real.log (densityQuantile f u)) (Ioo (0 : ℝ) 1) volume :=
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)).sub hlog_int
    have h2 : IntegrableOn (fun u => (-Real.log L - Real.log (densityQuantile f u)) -
        (u * (1 - u) / densityQuantile f u) / L) (Ioo (0 : ℝ) 1) volume :=
      h1.sub (hG_int.div_const L)
    rw [setIntegral_congr_fun measurableSet_Ioo hlhs_eq,
      integral_add h2 (hp_int.const_mul L),
      integral_sub h1 (hG_int.div_const L),
      integral_sub (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hlog_int,
      integral_div, integral_const_mul,
      setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal zero_le_one, one_mul, hG_q, hT_q, hh_q]
    field_simp [hL.ne']; ring
  -- Integrability and value of `rhs`: `∫_0^1 rhs u = Real.log 2 + 1 / 2`!
  have hrhs_int_val : IntegrableOn rhs (Ioo (0 : ℝ) 1) volume ∧
      ∫ u in Ioo (0 : ℝ) 1, rhs u = Real.log 2 + 1 / 2 := by
    have hsplit : Ioo (0 : ℝ) 1 =ᵐ[volume] Ioo (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2) 1 := by
      have hdiff : (Ioo (0 : ℝ) 1 \ (Ioo (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2) 1)) ⊆ {1 / 2} := fun u hu => by
        rcases lt_trichotomy u (1 / 2) with h | rfl | h
        · exact False.elim (hu.2 (Or.inl ⟨hu.1.1, h⟩))
        · rfl
        · exact False.elim (hu.2 (Or.inr ⟨h, hu.1.2⟩))
      have hsub : Ioo (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2) 1 ⊆ Ioo (0 : ℝ) 1 :=
        union_subset (Ioo_subset_Ioo_right (by norm_num)) (Ioo_subset_Ioo_left (by norm_num))
      exact ae_eq_set.mpr ⟨measure_mono_null hdiff Real.volume_singleton,
        measure_mono_null (sdiff_eq_empty.mpr hsub).subset measure_empty⟩
    have hL_eq : EqOn rhs (fun u => -Real.log u - 1 + 2 * u) (Ioo (0 : ℝ) (1 / 2)) := fun u hu => by
      dsimp only [rhs]; rw [min_eq_left (by linarith [hu.2])]
    have hR_eq : EqOn rhs (fun u => -Real.log (1 - u) - 1 + 2 * (1 - u)) (Ioo (1 / 2 : ℝ) 1) := fun u hu => by
      dsimp only [rhs]; rw [min_eq_right (by linarith [hu.1])]
    have hlog_half : IntegrableOn Real.log (Ioo (0 : ℝ) (1 / 2)) volume :=
      (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1 / 2)).1.mono_set Ioo_subset_Ioc_self
    have hL_int : IntegrableOn rhs (Ioo (0 : ℝ) (1 / 2)) volume :=
      (((hlog_half.neg).sub (integrableOn_const (hs := measure_Ioo_lt_top.ne))).add
        ((continuous_const.mul continuous_id).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).congr_fun
        (fun u hu => (hL_eq hu).symm) measurableSet_Ioo
    have hR_int : IntegrableOn rhs (Ioo (1 / 2 : ℝ) 1) volume := by
      have hlog_R : IntegrableOn (fun u => Real.log (1 - u)) (Ioo (1 / 2 : ℝ) 1) volume := by
        have hcomp := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1 / 2)).comp_sub_left (1 : ℝ)
        have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
        have h2 : (1 : ℝ) - 0 = 1 := by norm_num
        rw [h1, h2] at hcomp
        exact hcomp.2.mono_set Ioo_subset_Ioc_self
      exact (((hlog_R.neg).sub (integrableOn_const (hs := measure_Ioo_lt_top.ne))).add
        ((continuous_const.mul (continuous_const.sub continuous_id)).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).congr_fun
        (fun u hu => (hR_eq hu).symm) measurableSet_Ioo
    have hL_val : ∫ u in Ioo (0 : ℝ) (1 / 2), rhs u = (Real.log 2 + 1 / 2) / 2 := by
      rw [setIntegral_congr_fun measurableSet_Ioo hL_eq,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have h0 : IntervalIntegrable (fun u : ℝ => -Real.log u) volume 0 (1 / 2) :=
        intervalIntegral.intervalIntegrable_log'.neg
      have h1 : IntervalIntegrable (fun u : ℝ => -Real.log u - 1) volume 0 (1 / 2) :=
        h0.sub intervalIntegrable_const
      have h2 : IntervalIntegrable (fun u : ℝ => 2 * u) volume 0 (1 / 2) :=
        (continuous_const.mul continuous_id).intervalIntegrable _ _
      rw [intervalIntegral.integral_add h1 h2,
        intervalIntegral.integral_sub h0 intervalIntegrable_const,
        intervalIntegral.integral_neg, integral_log, intervalIntegral.integral_const]
      have h2u : ∫ u in (0 : ℝ)..(1 / 2), (2 * u : ℝ) = 1 / 4 := by
        have hd : ∀ u ∈ Set.uIcc (0 : ℝ) (1 / 2), HasDerivAt (fun u => u ^ 2) (2 * u) u := fun u _ =>
          (hasDerivAt_pow 2 u).congr_deriv (by norm_num)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd h2]; norm_num
      rw [h2u, Real.log_div one_ne_zero (by norm_num), Real.log_one]
      simp only [zero_mul, sub_zero, smul_eq_mul, mul_one]; ring
    have hR_val : ∫ u in Ioo (1 / 2 : ℝ) 1, rhs u = (Real.log 2 + 1 / 2) / 2 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
      have hsym : ∫ u in (1 / 2 : ℝ)..1, rhs u = ∫ u in (1 / 2 : ℝ)..1, rhs (1 - u) :=
        intervalIntegral.integral_congr fun u _ => by dsimp only [rhs]; rw [show 1 - (1 - u) = u by ring, min_comm]
      rw [hsym, intervalIntegral.integral_comp_sub_left (f := rhs) (1 : ℝ)]
      norm_num
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), integral_Ioc_eq_integral_Ioo, hL_val]
    have hdisj : Disjoint (Ioo (0 : ℝ) (1 / 2)) (Ioo (1 / 2) 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 => by linarith [h1.2, h2.1]
    refine ⟨(hL_int.union hR_int).congr_set_ae hsplit, ?_⟩
    rw [setIntegral_congr_set hsplit,
      setIntegral_union hdisj measurableSet_Ioo hL_int hR_int, hL_val, hR_val]
    ring
  -- Pointwise inequality `lhs u ≤ rhs u` on `(0, 1)`:
  have hpt : ∀ u ∈ Ioo (0 : ℝ) 1, lhs u ≤ rhs u := fun u hu => by
    have hv0 : 0 < L * densityQuantile f u := mul_pos hL (densityQuantile_pos hf hu)
    have hv1 : L * densityQuantile f u ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (densityQuantile_le_supPdf hf hu) hL.le).trans hLM
    exact (laplace_tangent_pointwise hu hv0 hv1).1
  have hint_le : ∫ u in Ioo (0 : ℝ) 1, lhs u ≤ ∫ u in Ioo (0 : ℝ) 1, rhs u :=
    setIntegral_mono_on hlhs_int hrhs_int_val.1 measurableSet_Ioo hpt
  rw [hlhs_val, hrhs_int_val.2] at hint_le
  have hbound : diffEntropy f ≤ Real.log (2 * L) + 1 / 2 + (giniMean f - L ^ 2 * collisionFunc f) / (2 * L) := by
    rw [Real.log_mul (by norm_num) hL.ne']
    have hdiv : (giniMean f - L ^ 2 * collisionFunc f) / (2 * L) =
        giniMean f / (2 * L) - L * collisionFunc f / 2 := by field_simp [hL.ne']
    linarith
  refine ⟨hbound, ⟨fun heq => ?_, fun hall => ?_⟩⟩
  · -- Equality forces `∫ (rhs - lhs) = 0`, hence `lhs = rhs` everywhere on `(0, 1)` by continuity!
    have hzero_int : ∫ u in Ioo (0 : ℝ) 1, (rhs u - lhs u) = 0 := by
      rw [integral_sub hrhs_int_val.1 hlhs_int, hrhs_int_val.2, hlhs_val, heq,
        Real.log_mul (by norm_num) hL.ne']
      field_simp [hL.ne']; ring
    have hae_eq : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), rhs u - lhs u = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu; exact sub_nonneg.mpr (hpt u hu))
        (hrhs_int_val.1.sub hlhs_int)).mp hzero_int
    -- Since `rhs - lhs` is continuous on `(0, 1)`, `rhs u - lhs u = 0` for EVERY `u ∈ (0, 1)`!
    have hcont_diff : ContinuousOn (fun u => rhs u - lhs u) (Ioo (0 : ℝ) 1) := by
      have hp_cont := densityQuantile_continuousOn hf
      have hrhs_cont : ContinuousOn rhs (Ioo (0 : ℝ) 1) := by
        have hmin_cont : ContinuousOn (fun u : ℝ => min u (1 - u)) (Ioo (0 : ℝ) 1) :=
          continuousOn_id.inf (continuousOn_const.sub continuousOn_id)
        exact (((hmin_cont.log fun u hu => (lt_min hu.1 (by linarith [hu.2])).ne').neg).sub continuousOn_const).add
          (continuousOn_const.mul hmin_cont)
      have hlhs_cont : ContinuousOn lhs (Ioo (0 : ℝ) 1) := by
        have hLp : ContinuousOn (fun u => L * densityQuantile f u) (Ioo (0 : ℝ) 1) :=
          continuousOn_const.mul hp_cont
        exact (((hLp.log fun u hu => (mul_pos hL (densityQuantile_pos hf hu)).ne').neg).sub
          ((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).div hLp
            fun u hu => (mul_pos hL (densityQuantile_pos hf hu)).ne')).add hLp
      exact hrhs_cont.sub hlhs_cont
    intro u hu
    have h0 : rhs u - lhs u = 0 := by
      by_contra hne
      have hpos : 0 < rhs u - lhs u := lt_of_le_of_ne (sub_nonneg.mpr (hpt u hu)) (Ne.symm hne)
      have hopen : IsOpen (Ioo (0 : ℝ) 1 ∩ (fun t => rhs t - lhs t) ⁻¹' Ioi 0) :=
        hcont_diff.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi
      have hmem : u ∈ Ioo (0 : ℝ) 1 ∩ (fun t => rhs t - lhs t) ⁻¹' Ioi 0 := ⟨hu, hpos⟩
      have hvol_pos : 0 < volume (Ioo (0 : ℝ) 1 ∩ (fun t => rhs t - lhs t) ⁻¹' Ioi 0) :=
        hopen.measure_pos volume ⟨u, hmem⟩
      have hvol_zero : volume (Ioo (0 : ℝ) 1 ∩ (fun t => rhs t - lhs t) ⁻¹' Ioi 0) = 0 := by
        have hsub : Ioo (0 : ℝ) 1 ∩ (fun t => rhs t - lhs t) ⁻¹' Ioi 0 ⊆
            {t : ℝ | rhs t - lhs t ≠ 0} ∩ Ioo (0 : ℝ) 1 := fun t ht => ⟨ht.2.ne', ht.1⟩
        have hnull : (volume.restrict (Ioo (0 : ℝ) 1)) (Ioo (0 : ℝ) 1 ∩ (fun t => rhs t - lhs t) ⁻¹' Ioi 0) = 0 := by
          refine measure_mono_null (fun t ht => ht.2.ne') hae_eq
        rw [Measure.restrict_apply hopen.measurableSet, inter_assoc, inter_comm ((fun t => rhs t - lhs t) ⁻¹' Ioi 0),
          ← inter_assoc, inter_self] at hnull
        exact hnull
      exact hvol_pos.ne' hvol_zero
    have hv0 : 0 < L * densityQuantile f u := mul_pos hL (densityQuantile_pos hf hu)
    have hv1 : L * densityQuantile f u ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (densityQuantile_le_supPdf hf hu) hL.le).trans hLM
    exact (laplace_tangent_pointwise hu hv0 hv1).2.mp (by linarith)
  · -- Converse: `∀ u ∈ (0, 1), L * p u = min u (1 - u)` ⇒ `lhs = rhs` on `(0, 1)` ⇒ equality!
    have heq_int : ∫ u in Ioo (0 : ℝ) 1, lhs u = ∫ u in Ioo (0 : ℝ) 1, rhs u :=
      setIntegral_congr_fun measurableSet_Ioo fun u hu => by
        have hv0 : 0 < L * densityQuantile f u := mul_pos hL (densityQuantile_pos hf hu)
        have hv1 : L * densityQuantile f u ≤ 1 / 2 :=
          (mul_le_mul_of_nonneg_left (densityQuantile_le_supPdf hf hu) hL.le).trans hLM
        exact (laplace_tangent_pointwise hu hv0 hv1).2.mpr (hall u hu)
    rw [hlhs_val, hrhs_int_val.2] at heq_int
    rw [Real.log_mul (by norm_num) hL.ne']
    have hdiv : (giniMean f - L ^ 2 * collisionFunc f) / (2 * L) =
        giniMean f / (2 * L) - L * collisionFunc f / 2 := by field_simp [hL.ne']
    linarith

/-! ### Symmetrized Difference Density and Survival Functions -/

/-- Reflected density `x ↦ f(-x)`. -/
noncomputable def reflectDensity (f : Density 1) : Density 1 where
  pdf x := f.pdf (-x)
  nonneg x := f.nonneg (-x)
  integrable := by
    have h1 : Integrable (fun t : ℝ => pdf1 f (-t)) volume := (pdf1_integrable f).comp_neg
    refine ((Bridge.integrable_fin1_iff _).mpr h1).congr (Eventually.of_forall fun x => ?_)
    dsimp only [pdf1]; congr 1; funext i; rw [Fin.eq_zero i]; rfl
  integral_one := by
    have heq : (fun x : Fin 1 → ℝ => f.pdf (-x)) = fun x : Fin 1 → ℝ => pdf1 f (-(x 0)) := by
      funext x; dsimp only [pdf1]; congr 1; funext i; rw [Fin.eq_zero i]; rfl
    rw [heq, Bridge.integral_fin1_eq (fun t => pdf1 f (-t)), integral_neg_eq_self (pdf1 f) volume, pdf1_integral_one]

lemma pdf1_reflectDensity (f : Density 1) (x : ℝ) : pdf1 (reflectDensity f) x = pdf1 f (-x) := rfl

lemma logConcave_reflectDensity {f : Density 1} (hf : LogConcaveLineDensity f) :
    LogConcaveLineDensity (reflectDensity f) := by
  refine logConcave_of_rpow fun x y t hx hy ht0 ht1 => ?_
  simp only [pdf1_reflectDensity] at hx hy ⊢
  rw [show -((1 - t) * x + t * y) = (1 - t) * (-x) + t * (-y) by ring]
  exact logConcave_rpow_ge hf hx hy ht0 ht1

/-- Symmetrized difference density `f_Δ = f * f(-·)`, the density of `X - X'`. -/
noncomputable def diffDensity (f : Density 1) : Density 1 :=
  Bridge.convDensity f (reflectDensity f)

lemma pdf1_convDensity (f g : Density 1) (z : ℝ) :
    pdf1 (Bridge.convDensity f g) z = ∫ y : ℝ, pdf1 f y * pdf1 g (z - y) := by
  change ∫ y : Fin 1 → ℝ, f.pdf y * g.pdf ((fun _ => z) - y) = _
  rw [← Bridge.integral_fin1_eq (fun y => pdf1 f y * pdf1 g (z - y))]
  congr 1; funext y; dsimp only [pdf1]
  have hy : (fun _ : Fin 1 => y 0) = y := funext fun i => congrArg y (Fin.eq_zero i).symm
  have hsub : (fun _ : Fin 1 => z - y 0) = (fun _ : Fin 1 => z) - y := funext fun i => by
    simp [Pi.sub_apply, Fin.eq_zero i]
  rw [hy, hsub]

lemma pdf1_diffDensity (f : Density 1) (z : ℝ) :
    pdf1 (diffDensity f) z = ∫ y : ℝ, pdf1 f y * pdf1 f (y - z) := by
  unfold diffDensity; rw [pdf1_convDensity]
  congr 1; funext y; simp [pdf1_reflectDensity, neg_sub]

lemma pdf1_diffDensity_even (f : Density 1) (z : ℝ) :
    pdf1 (diffDensity f) (-z) = pdf1 (diffDensity f) z := by
  rw [pdf1_diffDensity, pdf1_diffDensity]
  have h1 := integral_add_right_eq_self (μ := volume) (fun y : ℝ => pdf1 f y * pdf1 f (y - (-z))) (-z)
  rw [← h1]; congr 1; funext y; simp [sub_neg_eq_add, add_neg_cancel_right, mul_comm, sub_eq_add_neg]

lemma logConcave_diffDensity {f : Density 1} (hf : LogConcaveLineDensity f) :
    LogConcaveLineDensity (diffDensity f) :=
  logConcave_conv hf (logConcave_reflectDensity hf)

lemma two_mul_pdf1_diffDensity_zero (f : Density 1) :
    2 * pdf1 (diffDensity f) 0 = collisionFunc f := by
  rw [pdf1_diffDensity]; unfold collisionFunc
  congr 1; congr 1; funext y; rw [sub_zero, sq]

/-- `pdf1 (diffDensity f)` is continuous everywhere on `ℝ` (dominated convergence using
boundedness `f ≤ M` and continuity of `f` on its open support). -/
lemma continuous_pdf1_diffDensity {f : Density 1} (hf : LogConcaveLineDensity f) :
    Continuous (pdf1 (diffDensity f)) := by
  rw [continuous_iff_seqContinuous]
  intro u z huz
  simp_rw [pdf1_diffDensity]
  have hM := supPdf_pos hf
  have hbound : ∀ n : ℕ, ∀ᵐ y : ℝ, ‖pdf1 f y * pdf1 f (y - u n)‖ ≤ supPdf f * pdf1 f y := fun n =>
    Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (mul_nonneg (pdf1_nonneg f _) (pdf1_nonneg f _))]
      nlinarith [pdf1_le_supPdf hf (y - u n), pdf1_nonneg f y]
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun y : ℝ => pdf1 f y * pdf1 f (y - u n)) volume := fun n =>
    (logConcave_measurable hf).aestronglyMeasurable.mul
      ((logConcave_measurable hf).comp (measurable_id.sub measurable_const)).aestronglyMeasurable
  -- Pointwise convergence for a.e. `y`: every `y` such that `y - z ∉ frontier {0 < pdf1 f}`!
  have hfront_null : volume (frontier {x : ℝ | 0 < pdf1 f x}) = 0 := by
    -- `frontier S = closure S \ interior S`, and for a convex set in `ℝ` this has at most 2 points!
    have hsub : frontier {x : ℝ | 0 < pdf1 f x} ⊆
        (closure {x : ℝ | 0 < pdf1 f x} \ {x : ℝ | 0 < pdf1 f x}) ∪
        ({x : ℝ | 0 < pdf1 f x} \ interior {x : ℝ | 0 < pdf1 f x}) := fun x hx => by
      by_cases h : x ∈ {x : ℝ | 0 < pdf1 f x}
      · exact Or.inr ⟨h, hx.2⟩
      · exact Or.inl ⟨hx.1, h⟩
    have hdiff_zero : ∀ S : Set ℝ, Convex ℝ S → volume (S \ interior S) = 0 := fun S hS => by
      have h := ae_iff.mp (convex_diff_interior_measure_zero hS)
      convert h using 2; ext t; simp [and_comm]
    have h1 : volume (closure {x : ℝ | 0 < pdf1 f x} \ {x : ℝ | 0 < pdf1 f x}) = 0 := by
      have hconv : Convex ℝ {x : ℝ | 0 < pdf1 f x} := hf.1
      have h2 := hdiff_zero _ hconv.closure
      refine measure_mono_null (fun x (hx : x ∈ closure {x : ℝ | 0 < pdf1 f x} \ {x : ℝ | 0 < pdf1 f x}) =>
        show x ∈ closure {x : ℝ | 0 < pdf1 f x} \ interior (closure {x : ℝ | 0 < pdf1 f x}) from ⟨hx.1, ?_⟩) h2
      intro hx_int
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx_int)
      have hneL : (Ioo (x - ε) x ∩ {t : ℝ | 0 < pdf1 f t}).Nonempty := by
        have hmid : x - ε / 2 ∈ closure {t : ℝ | 0 < pdf1 f t} :=
          interior_subset (hball (by rw [Metric.mem_ball, Real.dist_eq, show x - ε / 2 - x = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith))
        obtain ⟨z, hzS, hzd⟩ := Metric.mem_closure_iff.mp hmid (ε / 2) (by linarith)
        rw [Real.dist_eq, abs_lt] at hzd
        exact ⟨z, ⟨by linarith, by linarith⟩, hzS⟩
      have hneR : (Ioo x (x + ε) ∩ {t : ℝ | 0 < pdf1 f t}).Nonempty := by
        have hmid : x + ε / 2 ∈ closure {t : ℝ | 0 < pdf1 f t} :=
          interior_subset (hball (by rw [Metric.mem_ball, Real.dist_eq, show x + ε / 2 - x = ε / 2 by ring, abs_of_pos (by linarith)]; linarith))
        obtain ⟨z, hzS, hzd⟩ := Metric.mem_closure_iff.mp hmid (ε / 2) (by linarith)
        rw [Real.dist_eq, abs_lt] at hzd
        exact ⟨z, ⟨by linarith, by linarith⟩, hzS⟩
      obtain ⟨z₁, hz₁_ioo, hz₁S⟩ := hneL
      obtain ⟨z₂, hz₂_ioo, hz₂S⟩ := hneR
      exact hx.2 (hconv.ordConnected.out hz₁S hz₂S ⟨hz₁_ioo.2.le, hz₂_ioo.1.le⟩)
    exact measure_mono_null hsub (measure_union_null h1 (hdiff_zero _ hf.1))
  have hae_lim : ∀ᵐ y : ℝ, Tendsto (fun n : ℕ => pdf1 f y * pdf1 f (y - u n)) atTop (𝓝 (pdf1 f y * pdf1 f (y - z))) := by
    have hpre_null : volume ((fun y : ℝ => y - z) ⁻¹' frontier {x : ℝ | 0 < pdf1 f x}) = 0 := by
      have : (fun y : ℝ => y - z) = fun y => y + (-z) := by funext y; ring
      rw [this, (measurePreserving_add_right volume (-z)).measure_preimage
        (isClosed_frontier.measurableSet.nullMeasurableSet), hfront_null]
    filter_upwards [compl_mem_ae_iff.mpr hpre_null] with y hy
    have hnot_front : y - z ∉ frontier {x : ℝ | 0 < pdf1 f x} := hy
    have hsub_lim : Tendsto (fun n : ℕ => y - u n) atTop (𝓝 (y - z)) :=
      tendsto_const_nhds.sub huz
    refine tendsto_const_nhds.mul ?_
    by_cases hmem : y - z ∈ interior {x : ℝ | 0 < pdf1 f x}
    · exact ((logConcave_continuousOn_interior hf).continuousAt (isOpen_interior.mem_nhds hmem)).tendsto.comp hsub_lim
    · have hnot_cl : y - z ∉ closure {x : ℝ | 0 < pdf1 f x} := fun hcl => hnot_front ⟨hcl, hmem⟩
      have hev : ∀ᶠ t in 𝓝 (y - z), pdf1 f t = 0 := by
        filter_upwards [isOpen_compl_iff.mpr isClosed_closure |>.mem_nhds hnot_cl] with t ht
        have hnotS : t ∉ {x : ℝ | 0 < pdf1 f x} := fun h => ht (subset_closure h)
        exact le_antisymm (not_lt.mp hnotS) (pdf1_nonneg f t)
      have h0 : pdf1 f (y - z) = 0 := by
        have hnotS : y - z ∉ {x : ℝ | 0 < pdf1 f x} := fun h => hnot_cl (subset_closure h)
        exact le_antisymm (not_lt.mp hnotS) (pdf1_nonneg f _)
      rw [h0]
      exact tendsto_const_nhds.congr' (by filter_upwards [hsub_lim.eventually hev] with n hn; exact hn.symm)
  simpa only [Function.comp_def, pdf1_diffDensity] using
    tendsto_integral_of_dominated_convergence (fun y => supPdf f * pdf1 f y)
      hmeas ((pdf1_integrable f).const_mul (supPdf f)) hbound hae_lim

private lemma integral_comp_neg_Ioi_eq (g : ℝ → ℝ) (c : ℝ) :
    ∫ x in Iio (-c), g x = ∫ x in Ioi c, g (-x) := by
  rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
    ← integral_neg_eq_self ((Iio (-c)).indicator g) volume]
  congr 1; funext x; by_cases hx : c < x
  · have h1 : -x ∈ Iio (-c) := by change -x < -c; linarith
    simp [Set.indicator_of_mem h1, Set.indicator_of_mem (show x ∈ Ioi c from hx)]
  · have h1 : -x ∉ Iio (-c) := by change ¬(-x < -c); linarith
    simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem (show x ∉ Ioi c from hx)]

/-- Symmetrized survival function `U(t) = P(|X - X'| > t) = 2 * ∫_t^∞ f_Δ(z) dz` for `t ≥ 0`. -/
noncomputable def symSurv (f : Density 1) (t : ℝ) : ℝ :=
  2 * tailFunc (diffDensity f) t

lemma symSurv_zero (f : Density 1) : symSurv f 0 = 1 := by
  unfold symSurv tailFunc
  have h1 : ∫ x in Ioi (0 : ℝ), pdf1 (diffDensity f) x = ∫ x in Iio (0 : ℝ), pdf1 (diffDensity f) x := by
    have hcomp := integral_comp_neg_Ioi_eq (pdf1 (diffDensity f)) 0
    simp only [neg_zero] at hcomp; rw [hcomp]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ => (pdf1_diffDensity_even f x).symm
  have hunion : Iio (0 : ℝ) ∪ Ioi (0 : ℝ) =ᵐ[volume] univ := by
    have hdiff : (univ \ (Iio (0 : ℝ) ∪ Ioi (0 : ℝ))) ⊆ {0} := fun x hx => by
      rcases lt_trichotomy x 0 with h | rfl | h
      · exact False.elim (hx.2 (Or.inl h))
      · rfl
      · exact False.elim (hx.2 (Or.inr h))
    exact ae_eq_set.mpr ⟨by simp, measure_mono_null hdiff Real.volume_singleton⟩
  have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi (0 : ℝ)) :=
    Set.disjoint_left.mpr fun x h1 h2 => by linarith [show x < 0 from h1, show 0 < x from h2]
  have htot : (∫ x in Iio (0 : ℝ), pdf1 (diffDensity f) x) +
      (∫ x in Ioi (0 : ℝ), pdf1 (diffDensity f) x) = 1 := by
    rw [← setIntegral_union hdisj measurableSet_Ioi
      (pdf1_integrable _).integrableOn (pdf1_integrable _).integrableOn,
      setIntegral_congr_set hunion, setIntegral_univ, pdf1_integral_one]
  linarith

lemma symSurv_hasDerivAt {f : Density 1} (hf : LogConcaveLineDensity f) (t : ℝ) :
    HasDerivAt (symSurv f) (-(2 * pdf1 (diffDensity f) t)) t := by
  have hcont := continuous_pdf1_diffDensity hf
  have htail : HasDerivAt (tailFunc (diffDensity f)) (-pdf1 (diffDensity f) t) t := by
    have hftc := intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable t _) (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt
    have hIoc_sub : ∀ a b : ℝ, a ≤ b →
        ∫ y in Ioc a b, pdf1 (diffDensity f) y = tailFunc (diffDensity f) a - tailFunc (diffDensity f) b := by
      intro a b hab
      unfold tailFunc
      have hu := setIntegral_union (s := Ioc a b) (t := Ioi b) (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        ((pdf1_integrable (diffDensity f)).integrableOn) ((pdf1_integrable (diffDensity f)).integrableOn)
      rw [Ioc_union_Ioi_eq_Ioi hab] at hu; linarith
    have heq : tailFunc (diffDensity f) = fun x => tailFunc (diffDensity f) t - ∫ y in t..x, pdf1 (diffDensity f) y := by
      funext x
      rcases le_total t x with htx | hxt
      · rw [intervalIntegral.integral_of_le htx, hIoc_sub t x htx]; ring
      · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hxt, hIoc_sub x t hxt]; ring
    rw [heq]
    exact ((hasDerivAt_const t (tailFunc (diffDensity f) t)).sub hftc).congr_deriv (by ring)
  exact (htail.const_mul 2).congr_deriv (by ring)

lemma symSurv_nonneg (f : Density 1) (t : ℝ) : 0 ≤ symSurv f t :=
  mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioi fun _ _ => pdf1_nonneg _ _)

lemma symSurv_le_one (f : Density 1) {t : ℝ} (ht : 0 ≤ t) : symSurv f t ≤ 1 := by
  rw [← symSurv_zero f]; unfold symSurv tailFunc
  have hle : ∫ x in Ioi t, pdf1 (diffDensity f) x ≤ ∫ x in Ioi (0 : ℝ), pdf1 (diffDensity f) x :=
    setIntegral_mono_set (pdf1_integrable _).integrableOn
      (Eventually.of_forall (pdf1_nonneg _)) (Eventually.of_forall (Ioi_subset_Ioi ht))
  linarith

lemma symSurv_antitone (f : Density 1) : Antitone (symSurv f) := fun s t hst => by
  unfold symSurv tailFunc
  have hle : ∫ x in Ioi t, pdf1 (diffDensity f) x ≤ ∫ x in Ioi s, pdf1 (diffDensity f) x :=
    setIntegral_mono_set (pdf1_integrable _).integrableOn
      (Eventually.of_forall (pdf1_nonneg _)) (Eventually.of_forall (Ioi_subset_Ioi hst))
  linarith

lemma symSurv_tendsto_zero (f : Density 1) : Tendsto (symSurv f) atTop (𝓝 0) := by
  have hnat : Tendsto (fun n : ℕ => ∫ x in Ioi (n : ℝ), pdf1 (diffDensity f) x) atTop (𝓝 0) := by
    have h := tendsto_setIntegral_of_antitone (μ := volume) (f := pdf1 (diffDensity f))
      (s := fun n : ℕ => Ioi (n : ℝ)) (fun _ => measurableSet_Ioi)
      (fun _ _ h => Ioi_subset_Ioi (Nat.cast_le.mpr h)) ⟨0, (pdf1_integrable _).integrableOn⟩
    have hempty : (⋂ n : ℕ, Ioi (n : ℝ)) = ∅ := by
      ext x; simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false, not_forall, not_lt]
      exact ⟨⌈max x 0⌉₊, le_trans (le_max_left x 0) (Nat.le_ceil _)⟩
    rw [hempty, setIntegral_empty] at h; exact h
  have h1 : Tendsto (fun t : ℝ => ∫ x in Ioi t, pdf1 (diffDensity f) x) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hnat ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hnat ε hε
    refine ⟨(N : ℝ), fun t ht => ?_⟩
    have hnn : 0 ≤ ∫ x in Ioi t, pdf1 (diffDensity f) x :=
      setIntegral_nonneg measurableSet_Ioi fun _ _ => pdf1_nonneg _ _
    have hle : ∫ x in Ioi t, pdf1 (diffDensity f) x ≤ ∫ x in Ioi (N : ℝ), pdf1 (diffDensity f) x :=
      setIntegral_mono_set (pdf1_integrable _).integrableOn
        (Eventually.of_forall (pdf1_nonneg _)) (Eventually.of_forall (Ioi_subset_Ioi ht))
    have hN' := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ => pdf1_nonneg _ _)] at hN'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith
  change Tendsto (fun t : ℝ => 2 * ∫ x in Ioi t, pdf1 (diffDensity f) x) atTop (𝓝 0)
  simpa using h1.const_mul 2

lemma symSurv_logConcave {f : Density 1} (hf : LogConcaveLineDensity f) :
    ConcaveOn ℝ {t : ℝ | 0 < symSurv f t} (fun t => Real.log (symSurv f t)) := by
  have htail := logConcave_tailFunc (logConcave_diffDensity hf)
  have hset : {t : ℝ | 0 < symSurv f t} = {t : ℝ | 0 < tailFunc (diffDensity f) t} := by
    ext t; simp only [mem_setOf_eq, symSurv]; constructor <;> intro h <;> linarith
  rw [hset]
  refine ⟨htail.1, fun x hx y hy a b ha hb hab => ?_⟩
  have h := htail.2 hx hy ha hb hab
  simp only [smul_eq_mul, symSurv] at h ⊢
  rw [Real.log_mul (by norm_num) (show 0 < tailFunc (diffDensity f) x from hx).ne',
    Real.log_mul (by norm_num) (show 0 < tailFunc (diffDensity f) y from hy).ne',
    Real.log_mul (by norm_num) (show 0 < tailFunc (diffDensity f) (a * x + b * y) from htail.1 hx hy ha hb hab).ne']
  have h2 : a * Real.log 2 + b * Real.log 2 = Real.log 2 := by rw [← add_mul, hab, one_mul]
  linarith

/-- `giniMean f = ∫ z, |z| * pdf1 (diffDensity f) z`. -/
lemma giniMean_eq_integral_abs_diffDensity {f : Density 1} (hf : LogConcaveLineDensity f) :
    giniMean f = ∫ z : ℝ, |z| * pdf1 (diffDensity f) z := by
  have hΔ := logConcave_diffDensity hf
  obtain ⟨_, _, _, h1_Δ, _⟩ := logConcave_basic_integrability hΔ
  unfold giniMean
  have hinner : ∀ x : ℝ, (∫ y : ℝ, |x - y| * pdf1 f x * pdf1 f y) =
      ∫ z : ℝ, |z| * (pdf1 f x * pdf1 f (x - z)) := fun x => by
    have hsub := integral_sub_left_eq_self (fun y : ℝ => |x - y| * pdf1 f x * pdf1 f y) volume x
    rw [← hsub]; congr 1; funext z; simp [sub_sub_cancel]; ring
  simp_rw [hinner]
  have hprod2 : Integrable (fun p : ℝ × ℝ => |p.2| * (pdf1 f p.1 * pdf1 f (p.1 - p.2))) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => |p.2| * (pdf1 f p.1 * pdf1 f (p.1 - p.2))) (volume.prod volume) :=
      (continuous_abs.comp continuous_snd).aestronglyMeasurable.mul
        (((logConcave_measurable hf).comp measurable_fst).aestronglyMeasurable.mul
          ((logConcave_measurable hf).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable)
    refine ⟨hmeas, ?_⟩
    rw [HasFiniteIntegral]
    have hton : ∫⁻ p : ℝ × ℝ, ‖|p.2| * (pdf1 f p.1 * pdf1 f (p.1 - p.2))‖ₑ ∂(volume.prod volume) =
        ∫⁻ z : ℝ, ENNReal.ofReal (|z| * pdf1 (diffDensity f) z) := by
      have h1' : (fun p : ℝ × ℝ => ‖|p.2| * (pdf1 f p.1 * pdf1 f (p.1 - p.2))‖ₑ) =
          fun p => ENNReal.ofReal (|p.2| * (pdf1 f p.1 * pdf1 f (p.1 - p.2))) := by
        funext p; rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg (pdf1_nonneg f _) (pdf1_nonneg f _)))]
      rw [h1', lintegral_prod_symm (fun p : ℝ × ℝ => ENNReal.ofReal (|p.2| * (pdf1 f p.1 * pdf1 f (p.1 - p.2))))
        (ENNReal.measurable_ofReal.comp
        ((continuous_abs.measurable.comp measurable_snd).mul
          (((logConcave_measurable hf).comp measurable_fst).mul
            ((logConcave_measurable hf).comp (measurable_fst.sub measurable_snd))))).aemeasurable]
      congr 1; funext z
      have hslice_int : Integrable (fun x : ℝ => pdf1 f x * pdf1 f (x - z)) volume :=
        ((pdf1_integrable f).const_mul (supPdf f)).mono'
          (((logConcave_measurable hf).mul ((logConcave_measurable hf).comp (measurable_id.sub measurable_const))).aestronglyMeasurable)
          (Eventually.of_forall fun x => by
            rw [Real.norm_of_nonneg (mul_nonneg (pdf1_nonneg f _) (pdf1_nonneg f _))]
            nlinarith [pdf1_le_supPdf hf (x - z), pdf1_nonneg f x])
      rw [pdf1_diffDensity, ← integral_const_mul,
        ofReal_integral_eq_lintegral_ofReal (hslice_int.const_mul |z|)
          (Eventually.of_forall fun x => mul_nonneg (abs_nonneg _) (mul_nonneg (pdf1_nonneg f _) (pdf1_nonneg f _)))]
    rw [hton, ← ofReal_integral_eq_lintegral_ofReal h1_Δ (Eventually.of_forall fun z => mul_nonneg (abs_nonneg _) (pdf1_nonneg _ _))]
    exact ENNReal.ofReal_lt_top
  rw [← MeasureTheory.integral_prod _ hprod2, MeasureTheory.integral_prod_symm _ hprod2]
  congr 1; funext z; dsimp only; rw [integral_const_mul, pdf1_diffDensity]

/-- `∫ t in Ioi 0, symSurv f t = giniMean f`. -/
lemma integral_symSurv_eq_giniMean {f : Density 1} (hf : LogConcaveLineDensity f) :
    IntegrableOn (symSurv f) (Ioi (0 : ℝ)) volume ∧
    ∫ t in Ioi (0 : ℝ), symSurv f t = giniMean f := by
  have hΔ := logConcave_diffDensity hf
  obtain ⟨_, _, _, h1_Δ, _⟩ := logConcave_basic_integrability hΔ
  have hgini_Δ : giniMean f = ∫ z : ℝ, |z| * pdf1 (diffDensity f) z :=
    giniMean_eq_integral_abs_diffDensity hf
  -- Now Tonelli on `{(t, z) | 0 < t ∧ t < z}` gives `∫ t in Ioi 0, symSurv f t = 2 * ∫ z in Ioi 0, z * f_Δ(z) = ∫ |z| * f_Δ(z)`:
  have heven_z : ∫ z : ℝ, |z| * pdf1 (diffDensity f) z = 2 * ∫ z in Ioi (0 : ℝ), z * pdf1 (diffDensity f) z := by
    have hL : ∫ z in Iio (0 : ℝ), |z| * pdf1 (diffDensity f) z = ∫ z in Ioi (0 : ℝ), z * pdf1 (diffDensity f) z := by
      have hcomp := integral_comp_neg_Ioi_eq (fun z => |z| * pdf1 (diffDensity f) z) 0
      simp only [neg_zero] at hcomp; rw [hcomp]
      refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
      rw [abs_neg, abs_of_pos (show 0 < z from hz), pdf1_diffDensity_even]
    have hR : ∫ z in Ioi (0 : ℝ), |z| * pdf1 (diffDensity f) z = ∫ z in Ioi (0 : ℝ), z * pdf1 (diffDensity f) z :=
      setIntegral_congr_fun measurableSet_Ioi fun z hz => by rw [abs_of_pos (show 0 < z from hz)]
    have hunion : Iio (0 : ℝ) ∪ Ioi (0 : ℝ) =ᵐ[volume] univ := by
      have hdiff : (univ \ (Iio (0 : ℝ) ∪ Ioi (0 : ℝ))) ⊆ {0} := fun x hx => by
        rcases lt_trichotomy x 0 with h | rfl | h
        · exact False.elim (hx.2 (Or.inl h))
        · rfl
        · exact False.elim (hx.2 (Or.inr h))
      exact ae_eq_set.mpr ⟨by simp, measure_mono_null hdiff Real.volume_singleton⟩
    have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi (0 : ℝ)) :=
      Set.disjoint_left.mpr fun x h1 h2 => by linarith [show x < 0 from h1, show 0 < x from h2]
    rw [← setIntegral_univ, ← setIntegral_congr_set hunion,
      setIntegral_union hdisj measurableSet_Ioi h1_Δ.integrableOn h1_Δ.integrableOn, hL, hR]
    ring
  set μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hprod_ton : ∫⁻ t : ℝ, ENNReal.ofReal (symSurv f t) ∂μ =
      ENNReal.ofReal (2 * ∫ z in Ioi (0 : ℝ), z * pdf1 (diffDensity f) z) := by
    have h1 : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (symSurv f t) =
        ∫⁻ z : ℝ, (if t < z then ENNReal.ofReal (2 * pdf1 (diffDensity f) z) else 0) ∂μ := fun t ht => by
      unfold symSurv tailFunc
      rw [← integral_const_mul,
        ofReal_integral_eq_lintegral_ofReal ((pdf1_integrable _).integrableOn.const_mul 2)
          (Eventually.of_forall fun z => mul_nonneg (by norm_num) (pdf1_nonneg _ _))]
      have hset : (fun z => (Ioi (0 : ℝ)).indicator (fun z => if t < z then ENNReal.ofReal (2 * pdf1 (diffDensity f) z) else 0) z) =
          (Ioi t).indicator (fun z => ENNReal.ofReal (2 * pdf1 (diffDensity f) z)) := by
        funext z; by_cases hz : t < z
        · simp [Set.indicator_of_mem (show z ∈ Ioi (0 : ℝ) from lt_trans (show 0 < t from ht) hz), hz]
        · by_cases hz0 : 0 < z
          · simp [Set.indicator_of_mem (show z ∈ Ioi (0 : ℝ) from hz0), hz]
          · simp [Set.indicator_of_notMem (show z ∉ Ioi (0 : ℝ) from hz0),
              Set.indicator_of_notMem (show z ∉ Ioi t from hz)]
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi, hset]
    rw [setLIntegral_congr_fun measurableSet_Ioi h1]
    have hmeas : Measurable (fun p : ℝ × ℝ => if p.1 < p.2 then ENNReal.ofReal (2 * pdf1 (diffDensity f) p.2) else 0) := by
      have heq : (fun p : ℝ × ℝ => if p.1 < p.2 then ENNReal.ofReal (2 * pdf1 (diffDensity f) p.2) else 0) =
          {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p => ENNReal.ofReal (2 * pdf1 (diffDensity f) p.2)) := by
        funext p; by_cases h : p.1 < p.2 <;> simp [h]
      rw [heq]
      exact (ENNReal.measurable_ofReal.comp (measurable_const.mul ((logConcave_measurable hΔ).comp measurable_snd))).indicator
        (measurableSet_lt measurable_fst measurable_snd)
    rw [← lintegral_prod _ hmeas.aemeasurable, lintegral_prod_symm _ hmeas.aemeasurable]
    have h2 : ∀ z ∈ Ioi (0 : ℝ), (∫⁻ t : ℝ, (if t < z then ENNReal.ofReal (2 * pdf1 (diffDensity f) z) else 0) ∂μ) =
        ENNReal.ofReal (2 * (z * pdf1 (diffDensity f) z)) := fun z hz => by
      have hset : (fun t => (Ioi (0 : ℝ)).indicator (fun t => if t < z then ENNReal.ofReal (2 * pdf1 (diffDensity f) z) else 0) t) =
          (Ioo 0 z).indicator (fun _ => ENNReal.ofReal (2 * pdf1 (diffDensity f) z)) := by
        funext t; by_cases ht0 : 0 < t
        · by_cases htz : t < z
          · simp [Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht0),
              Set.indicator_of_mem (show t ∈ Ioo 0 z from ⟨ht0, htz⟩), htz]
          · simp [Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht0), htz]
        · simp [Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht0),
            Set.indicator_of_notMem (show t ∉ Ioo 0 z from fun h => ht0 h.1)]
      rw [← lintegral_indicator measurableSet_Ioi, hset, lintegral_indicator measurableSet_Ioo,
        lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
        ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (pdf1_nonneg _ _))]
      congr 1; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi h2]
    have hz_int : IntegrableOn (fun z => 2 * (z * pdf1 (diffDensity f) z)) (Ioi (0 : ℝ)) volume :=
      (h1_Δ.integrableOn.congr_fun (fun z hz => by rw [abs_of_pos (show 0 < z from hz)]) measurableSet_Ioi).const_mul 2
    rw [← ofReal_integral_eq_lintegral_ofReal hz_int (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      exact mul_nonneg (by norm_num) (mul_nonneg (show 0 < z from hz).le (pdf1_nonneg _ _))),
      integral_const_mul]
  have hint_U : IntegrableOn (symSurv f) (Ioi (0 : ℝ)) volume := by
    refine ⟨(symSurv_antitone f).measurable.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun t => ‖symSurv f t‖ₑ) = fun t => ENNReal.ofReal (symSurv f t) := by
      funext t; rw [← ofReal_norm, Real.norm_of_nonneg (symSurv_nonneg f t)]
    rw [heq, hprod_ton]; exact ENNReal.ofReal_lt_top
  refine ⟨hint_U, ?_⟩
  have hreal := ofReal_integral_eq_lintegral_ofReal hint_U (Eventually.of_forall (symSurv_nonneg f))
  rw [hprod_ton] at hreal
  have hnn : 0 ≤ 2 * ∫ z in Ioi (0 : ℝ), z * pdf1 (diffDensity f) z := by
    rw [← heven_z]; exact integral_nonneg fun z => mul_nonneg (abs_nonneg _) (pdf1_nonneg _ _)
  rw [hgini_Δ, heven_z]
  exact (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg measurableSet_Ioi fun t _ => symSurv_nonneg f t) hnn).mp hreal

/-! ### Lemma 7 (`lem:sum-identities`): Identities for `G_{X+Y}` and `T_{X+Y}` -/

/-- The overlap integral `H = ∫_0^∞ U(t) V(t) dt`. -/
noncomputable def survivalOverlap (f g : Density 1) : ℝ :=
  ∫ t in Ioi (0 : ℝ), symSurv f t * symSurv g t

lemma survivalOverlap_integrable {f g : Density 1} (hf : LogConcaveLineDensity f) :
    IntegrableOn (fun t => symSurv f t * symSurv g t) (Ioi (0 : ℝ)) volume := by
  refine (integral_symSurv_eq_giniMean hf).1.mono'
    (((symSurv_antitone f).measurable.mul (symSurv_antitone g).measurable).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (mul_nonneg (symSurv_nonneg f t) (symSurv_nonneg g t))]
  nlinarith [symSurv_nonneg f t, symSurv_le_one g (show 0 < t from ht).le]

lemma survivalOverlap_pos {f g : Density 1}
    (hf : LogConcaveLineDensity f) (hg : LogConcaveLineDensity g) :
    0 < survivalOverlap f g := by
  have hcont : Continuous (fun t => symSurv f t * symSurv g t) :=
    (continuous_iff_continuousAt.mpr fun t => (symSurv_hasDerivAt hf t).continuousAt).mul
      (continuous_iff_continuousAt.mpr fun t => (symSurv_hasDerivAt hg t).continuousAt)
  have h0 : symSurv f 0 * symSurv g 0 = 1 := by rw [symSurv_zero, symSurv_zero, mul_one]
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) (1 / 2) (by norm_num)
  have hlb : ∀ t ∈ Ioo (0 : ℝ) δ, (1 / 2 : ℝ) ≤ symSurv f t * symSurv g t := fun t ht => by
    have hd := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2)
    rw [Real.dist_eq, h0, abs_lt] at hd; linarith
  calc (0 : ℝ) < (1 / 2 : ℝ) * δ := by positivity
    _ = ∫ _t in Ioo (0 : ℝ) δ, (1 / 2 : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal hδ.le, mul_comm]
    _ ≤ ∫ t in Ioo (0 : ℝ) δ, symSurv f t * symSurv g t :=
        setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
          ((survivalOverlap_integrable hf).mono_set (fun _ h => h.1)) measurableSet_Ioo hlb
    _ ≤ survivalOverlap f g :=
        setIntegral_mono_set (survivalOverlap_integrable hf)
          (Eventually.of_forall fun t => mul_nonneg (symSurv_nonneg f t) (symSurv_nonneg g t))
          (Eventually.of_forall fun _ h => h.1)

/-- Convolution identity for difference densities: `pdf1 (diffDensity (f * g)) = pdf1 (diffDensity f * diffDensity g)`. -/
private lemma pdf1_diffDensity_conv {f g : Density 1}
    (hf : LogConcaveLineDensity f) (hg : LogConcaveLineDensity g) (z : ℝ) :
    pdf1 (diffDensity (Bridge.convDensity f g)) z =
      pdf1 (Bridge.convDensity (diffDensity f) (diffDensity g)) z := by
  -- Both equal `∫∫∫ f(x) g(y) f(x') g(x + y - x' - z) dx dy dx'` via Fubini / Tonelli!
  have hconv_nn : ∀ (a b : Density 1) (t : ℝ), 0 ≤ pdf1 (Bridge.convDensity a b) t := fun a b t =>
    pdf1_nonneg _ t
  -- Compare via `ENNReal.ofReal` + Tonelli so no 3D Bochner integrability boilerplate is needed:
  suffices h : ENNReal.ofReal (pdf1 (diffDensity (Bridge.convDensity f g)) z) =
      ENNReal.ofReal (pdf1 (Bridge.convDensity (diffDensity f) (diffDensity g)) z) by
    exact (ENNReal.ofReal_eq_ofReal_iff (pdf1_nonneg _ _) (pdf1_nonneg _ _)).mp h
  have hS := logConcave_conv hf hg
  have hΔf := logConcave_diffDensity hf
  have hΔg := logConcave_diffDensity hg
  -- LHS: `ofReal (∫ u, (∫ x, f x * g (u - x)) * (∫ x', f x' * g (u - z - x')))`
  -- RHS: `ofReal (∫ a, (∫ x, f x * f (x - a)) * (∫ y, g y * g (y - (z - a))))`
  have h_slice_int : ∀ (p q : Density 1) (hp : LogConcaveLineDensity p) (hq : LogConcaveLineDensity q) (t : ℝ),
      Integrable (fun y => pdf1 p y * pdf1 q (t - y)) volume := fun p q hp hq t =>
    ((pdf1_integrable p).const_mul (supPdf q)).mono'
      (((logConcave_measurable hp).mul ((logConcave_measurable hq).comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (mul_nonneg (pdf1_nonneg p _) (pdf1_nonneg q _))]
        nlinarith [pdf1_le_supPdf hq (t - y), pdf1_nonneg p y])
  have h_slice_int' : ∀ (p : Density 1) (hp : LogConcaveLineDensity p) (t : ℝ),
      Integrable (fun y => pdf1 p y * pdf1 p (y - t)) volume := fun p hp t =>
    ((pdf1_integrable p).const_mul (supPdf p)).mono'
      (((logConcave_measurable hp).mul ((logConcave_measurable hp).comp (measurable_id.sub measurable_const))).aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (mul_nonneg (pdf1_nonneg p _) (pdf1_nonneg p _))]
        nlinarith [pdf1_le_supPdf hp (y - t), pdf1_nonneg p y])
  -- Helper: `ofReal (pdf1 (convDensity p q) t) = ∫⁻ y, ofReal (p y) * ofReal (q (t - y))`
  have hof_conv : ∀ (p q : Density 1) (hp : LogConcaveLineDensity p) (hq : LogConcaveLineDensity q) (t : ℝ),
      ENNReal.ofReal (pdf1 (Bridge.convDensity p q) t) =
        ∫⁻ y : ℝ, ENNReal.ofReal (pdf1 p y) * ENNReal.ofReal (pdf1 q (t - y)) := fun p q hp hq t => by
    rw [pdf1_convDensity, ofReal_integral_eq_lintegral_ofReal (h_slice_int p q hp hq t)
      (Eventually.of_forall fun y => mul_nonneg (pdf1_nonneg p _) (pdf1_nonneg q _))]
    congr 1; funext y; exact ENNReal.ofReal_mul (pdf1_nonneg p _)
  have hof_diff : ∀ (p : Density 1) (hp : LogConcaveLineDensity p) (t : ℝ),
      ENNReal.ofReal (pdf1 (diffDensity p) t) =
        ∫⁻ y : ℝ, ENNReal.ofReal (pdf1 p y) * ENNReal.ofReal (pdf1 p (y - t)) := fun p hp t => by
    rw [pdf1_diffDensity, ofReal_integral_eq_lintegral_ofReal (h_slice_int' p hp t)
      (Eventually.of_forall fun y => mul_nonneg (pdf1_nonneg p _) (pdf1_nonneg p _))]
    congr 1; funext y; exact ENNReal.ofReal_mul (pdf1_nonneg p _)
  -- Rewrite LHS as 3-fold lintegral over `(x, y, x')` by substituting `u = x + y`:
  have hlhs : ENNReal.ofReal (pdf1 (diffDensity (Bridge.convDensity f g)) z) =
      ∫⁻ x : ℝ, ∫⁻ y : ℝ, ∫⁻ x' : ℝ,
        ENNReal.ofReal (pdf1 f x) * ENNReal.ofReal (pdf1 g y) *
          ENNReal.ofReal (pdf1 f x') * ENNReal.ofReal (pdf1 g (x + y - z - x')) := by
    rw [hof_diff _ hS z]
    have hstep1 : ∀ u : ℝ, ENNReal.ofReal (pdf1 (Bridge.convDensity f g) u) *
        ENNReal.ofReal (pdf1 (Bridge.convDensity f g) (u - z)) =
        ∫⁻ x : ℝ, ∫⁻ x' : ℝ, ENNReal.ofReal (pdf1 f x) * ENNReal.ofReal (pdf1 g (u - x)) *
          (ENNReal.ofReal (pdf1 f x') * ENNReal.ofReal (pdf1 g (u - z - x'))) := fun u => by
      rw [hof_conv f g hf hg u, hof_conv f g hf hg (u - z),
        ← lintegral_mul_const (f := fun y => ENNReal.ofReal (pdf1 f y) * ENNReal.ofReal (pdf1 g (u - y))) _
          ((ENNReal.measurable_ofReal.comp (logConcave_measurable hf)).mul
            (ENNReal.measurable_ofReal.comp ((logConcave_measurable hg).comp (measurable_const.sub measurable_id))))]
      congr 1; funext x
      rw [← lintegral_const_mul (f := fun y => ENNReal.ofReal (pdf1 f y) * ENNReal.ofReal (pdf1 g (u - z - y))) _
        ((ENNReal.measurable_ofReal.comp (logConcave_measurable hf)).mul
          (ENNReal.measurable_ofReal.comp ((logConcave_measurable hg).comp (measurable_const.sub measurable_id))))]
    simp_rw [hstep1]
    -- Swap `u` and `x`, then shift `u = x + y`!
    have hm1 : Measurable (fun p : ℝ × ℝ => ∫⁻ x' : ℝ,
        ENNReal.ofReal (pdf1 f p.2) * ENNReal.ofReal (pdf1 g (p.1 - p.2)) *
          (ENNReal.ofReal (pdf1 f x') * ENNReal.ofReal (pdf1 g (p.1 - z - x')))) := by
      have hm3 : Measurable (fun q : (ℝ × ℝ) × ℝ =>
          ENNReal.ofReal (pdf1 f q.1.2) * ENNReal.ofReal (pdf1 g (q.1.1 - q.1.2)) *
            (ENNReal.ofReal (pdf1 f q.2) * ENNReal.ofReal (pdf1 g (q.1.1 - z - q.2)))) :=
        ((ENNReal.measurable_ofReal.comp ((logConcave_measurable hf).comp (measurable_snd.comp measurable_fst))).mul
          (ENNReal.measurable_ofReal.comp ((logConcave_measurable hg).comp
            ((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst))))).mul
        ((ENNReal.measurable_ofReal.comp ((logConcave_measurable hf).comp measurable_snd)).mul
          (ENNReal.measurable_ofReal.comp ((logConcave_measurable hg).comp
            (((measurable_fst.comp measurable_fst).sub measurable_const).sub measurable_snd))))
      exact hm3.lintegral_prod_right'
    rw [← lintegral_prod _ hm1.aemeasurable, lintegral_prod_symm _ hm1.aemeasurable]
    congr 1; funext x
    -- Shift `u ↦ x + y`:
    have hshift := lintegral_add_left_eq_self (μ := volume)
      (fun u : ℝ => ∫⁻ x' : ℝ, ENNReal.ofReal (pdf1 f x) * ENNReal.ofReal (pdf1 g (u - x)) *
        (ENNReal.ofReal (pdf1 f x') * ENNReal.ofReal (pdf1 g (u - z - x')))) x
    rw [← hshift]
    congr 1; funext y; congr 1; funext x'
    rw [show x + y - x = y by ring]; ac_rfl
  -- Rewrite RHS as the EXACT same 3-fold lintegral over `(x, y, x')` by substituting `a = x - x'`:
  have hrhs : ENNReal.ofReal (pdf1 (Bridge.convDensity (diffDensity f) (diffDensity g)) z) =
      ∫⁻ x : ℝ, ∫⁻ y : ℝ, ∫⁻ x' : ℝ,
        ENNReal.ofReal (pdf1 f x) * ENNReal.ofReal (pdf1 g y) *
          ENNReal.ofReal (pdf1 f x') * ENNReal.ofReal (pdf1 g (x + y - z - x')) := by
    rw [hof_conv _ _ hΔf hΔg z]
    have hstep1 : ∀ a : ℝ, ENNReal.ofReal (pdf1 (diffDensity f) a) *
        ENNReal.ofReal (pdf1 (diffDensity g) (z - a)) =
        ∫⁻ x : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal (pdf1 f x) * ENNReal.ofReal (pdf1 f (x - a)) *
          (ENNReal.ofReal (pdf1 g y) * ENNReal.ofReal (pdf1 g (y - (z - a)))) := fun a => by
      rw [hof_diff f hf a, hof_diff g hg (z - a),
        ← lintegral_mul_const (f := fun y => ENNReal.ofReal (pdf1 f y) * ENNReal.ofReal (pdf1 f (y - a))) _
          ((ENNReal.measurable_ofReal.comp (logConcave_measurable hf)).mul
            (ENNReal.measurable_ofReal.comp ((logConcave_measurable hf).comp (measurable_id.sub measurable_const))))]
      congr 1; funext x
      rw [← lintegral_const_mul (f := fun y => ENNReal.ofReal (pdf1 g y) * ENNReal.ofReal (pdf1 g (y - (z - a)))) _
        ((ENNReal.measurable_ofReal.comp (logConcave_measurable hg)).mul
          (ENNReal.measurable_ofReal.comp ((logConcave_measurable hg).comp (measurable_id.sub measurable_const))))]
    simp_rw [hstep1]
    have hm1 : Measurable (fun p : ℝ × ℝ => ∫⁻ y : ℝ,
        ENNReal.ofReal (pdf1 f p.2) * ENNReal.ofReal (pdf1 f (p.2 - p.1)) *
          (ENNReal.ofReal (pdf1 g y) * ENNReal.ofReal (pdf1 g (y - (z - p.1))))) := by
      have hm3 : Measurable (fun q : (ℝ × ℝ) × ℝ =>
          ENNReal.ofReal (pdf1 f q.1.2) * ENNReal.ofReal (pdf1 f (q.1.2 - q.1.1)) *
            (ENNReal.ofReal (pdf1 g q.2) * ENNReal.ofReal (pdf1 g (q.2 - (z - q.1.1))))) :=
        ((ENNReal.measurable_ofReal.comp ((logConcave_measurable hf).comp (measurable_snd.comp measurable_fst))).mul
          (ENNReal.measurable_ofReal.comp ((logConcave_measurable hf).comp
            ((measurable_snd.comp measurable_fst).sub (measurable_fst.comp measurable_fst))))).mul
        ((ENNReal.measurable_ofReal.comp ((logConcave_measurable hg).comp measurable_snd)).mul
          (ENNReal.measurable_ofReal.comp ((logConcave_measurable hg).comp
            (measurable_snd.sub (measurable_const.sub (measurable_fst.comp measurable_fst))))))
      exact hm3.lintegral_prod_right'
    rw [← lintegral_prod _ hm1.aemeasurable, lintegral_prod_symm _ hm1.aemeasurable]
    congr 1; funext x
    -- Swap `a` and `y`, then substitute `a = x - x'`!
    have hm2 : Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal (pdf1 f x) * ENNReal.ofReal (pdf1 f (x - p.1)) *
          (ENNReal.ofReal (pdf1 g p.2) * ENNReal.ofReal (pdf1 g (p.2 - (z - p.1))))) :=
      ((measurable_const.mul
        (ENNReal.measurable_ofReal.comp ((logConcave_measurable hf).comp (measurable_const.sub measurable_fst)))).mul
        ((ENNReal.measurable_ofReal.comp ((logConcave_measurable hg).comp measurable_snd)).mul
          (ENNReal.measurable_ofReal.comp ((logConcave_measurable hg).comp
            (measurable_snd.sub (measurable_const.sub measurable_fst))))))
    rw [← lintegral_prod _ hm2.aemeasurable, lintegral_prod_symm _ hm2.aemeasurable]
    congr 1; funext y
    have hsub := lintegral_sub_left_eq_self (μ := volume)
      (fun a : ℝ => ENNReal.ofReal (pdf1 f x) * ENNReal.ofReal (pdf1 f (x - a)) *
        (ENNReal.ofReal (pdf1 g y) * ENNReal.ofReal (pdf1 g (y - (z - a))))) x
    rw [← hsub]; congr 1; funext x'
    rw [show x - (x - x') = x' by ring, show y - (z - (x - x')) = x + y - z - x' by ring]
    ac_rfl
  rw [hlhs, hrhs]

set_option maxHeartbeats 800000 in
/-- **Lemma 7 (`lem:sum-identities`):**
`G_{X+Y} = G_X + G_Y - H` and `T_{X+Y} = ∫_0^∞ (2 f_{ΔX}(t)) (2 f_{ΔY}(t)) dt`. -/
theorem sum_survival_identities {f g : Density 1}
    (hf : LogConcaveLineDensity f) (hg : LogConcaveLineDensity g) :
    giniMean (Bridge.convDensity f g) = giniMean f + giniMean g - survivalOverlap f g ∧
    collisionFunc (Bridge.convDensity f g) =
      ∫ t in Ioi (0 : ℝ), (2 * pdf1 (diffDensity f) t) * (2 * pdf1 (diffDensity g) t) := by
  have hS := logConcave_conv hf hg
  have hΔf := logConcave_diffDensity hf
  have hΔg := logConcave_diffDensity hg
  -- Part 2 (collision functional): `T_S = 2 f_{ΔS}(0) = 2 ∫ f_{ΔX}(z) f_{ΔY}(-z) dz = 4 ∫_0^∞ f_{ΔX} f_{ΔY}`!
  have hT_eq : collisionFunc (Bridge.convDensity f g) =
      ∫ t in Ioi (0 : ℝ), (2 * pdf1 (diffDensity f) t) * (2 * pdf1 (diffDensity g) t) := by
    rw [← two_mul_pdf1_diffDensity_zero, pdf1_diffDensity_conv hf hg 0, pdf1_convDensity]
    have heven : ∀ z : ℝ, pdf1 (diffDensity f) z * pdf1 (diffDensity g) (0 - z) =
        pdf1 (diffDensity f) z * pdf1 (diffDensity g) z := fun z => by
      rw [zero_sub, pdf1_diffDensity_even]
    simp_rw [heven]
    have hint_fg : Integrable (fun z : ℝ => pdf1 (diffDensity f) z * pdf1 (diffDensity g) z) volume :=
      ((pdf1_integrable (diffDensity f)).const_mul (supPdf (diffDensity g))).mono'
        (((logConcave_measurable hΔf).mul (logConcave_measurable hΔg)).aestronglyMeasurable)
        (Eventually.of_forall fun z => by
          rw [Real.norm_of_nonneg (mul_nonneg (pdf1_nonneg _ _) (pdf1_nonneg _ _))]
          nlinarith [pdf1_le_supPdf hΔg z, pdf1_nonneg (diffDensity f) z])
    have hunion : Iio (0 : ℝ) ∪ Ioi (0 : ℝ) =ᵐ[volume] univ := by
      have hdiff : (univ \ (Iio (0 : ℝ) ∪ Ioi (0 : ℝ))) ⊆ {0} := fun x hx => by
        rcases lt_trichotomy x 0 with h | rfl | h
        · exact False.elim (hx.2 (Or.inl h))
        · rfl
        · exact False.elim (hx.2 (Or.inr h))
      exact ae_eq_set.mpr ⟨by simp, measure_mono_null hdiff Real.volume_singleton⟩
    have hL : ∫ z in Iio (0 : ℝ), pdf1 (diffDensity f) z * pdf1 (diffDensity g) z =
        ∫ z in Ioi (0 : ℝ), pdf1 (diffDensity f) z * pdf1 (diffDensity g) z := by
      have hcomp := integral_comp_neg_Ioi_eq
        (fun z => pdf1 (diffDensity f) z * pdf1 (diffDensity g) z) 0
      simp only [neg_zero] at hcomp; rw [hcomp]
      exact setIntegral_congr_fun measurableSet_Ioi fun z _ => by
        rw [pdf1_diffDensity_even, pdf1_diffDensity_even]
    have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi (0 : ℝ)) :=
      Set.disjoint_left.mpr fun x h1 h2 => by linarith [show x < 0 from h1, show 0 < x from h2]
    rw [← setIntegral_univ, ← setIntegral_congr_set hunion,
      setIntegral_union hdisj measurableSet_Ioi hint_fg.integrableOn hint_fg.integrableOn, hL]
    have h4 : 2 * ((∫ z in Ioi (0 : ℝ), pdf1 (diffDensity f) z * pdf1 (diffDensity g) z) +
        ∫ z in Ioi (0 : ℝ), pdf1 (diffDensity f) z * pdf1 (diffDensity g) z) =
        4 * ∫ z in Ioi (0 : ℝ), pdf1 (diffDensity f) z * pdf1 (diffDensity g) z := by ring
    rw [h4, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
  -- Part 1 (Gini mean difference): `G_S + H = G_X + G_Y`!
  -- Since `|a + b| + |a - b| = 2 * max |a| |b| = 2 * (|a| + |b| - min |a| |b|)`:
  have hG_eq : giniMean (Bridge.convDensity f g) = giniMean f + giniMean g - survivalOverlap f g := by
    obtain ⟨_, _, _, h1_Δf, _⟩ := logConcave_basic_integrability hΔf
    obtain ⟨_, _, _, h1_Δg, _⟩ := logConcave_basic_integrability hΔg
    have hprod_ab_int : Integrable (fun p : ℝ × ℝ => |p.1 + p.2| * pdf1 (diffDensity f) p.1 * pdf1 (diffDensity g) p.2)
        (volume.prod volume) := by
      have hdom : Integrable (fun p : ℝ × ℝ => (|p.1| * pdf1 (diffDensity f) p.1) * pdf1 (diffDensity g) p.2 +
          pdf1 (diffDensity f) p.1 * (|p.2| * pdf1 (diffDensity g) p.2)) (volume.prod volume) :=
        (h1_Δf.mul_prod (pdf1_integrable _)).add ((pdf1_integrable _).mul_prod h1_Δg)
      refine hdom.mono' (((continuous_abs.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable.mul
        ((logConcave_measurable hΔf).comp measurable_fst).aestronglyMeasurable).mul
        ((logConcave_measurable hΔg).comp measurable_snd).aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (pdf1_nonneg _ _)) (pdf1_nonneg _ _))]
      nlinarith [abs_add_le p.1 p.2, mul_nonneg (pdf1_nonneg (diffDensity f) p.1) (pdf1_nonneg (diffDensity g) p.2)]
    -- Show `giniMean S = ∫∫ |a + b| f_{ΔX}(a) f_{ΔY}(b)`:
    have hGS_ab : giniMean (Bridge.convDensity f g) =
        ∫ p : ℝ × ℝ, |p.1 + p.2| * pdf1 (diffDensity f) p.1 * pdf1 (diffDensity g) p.2 ∂(volume.prod volume) := by
      rw [giniMean_eq_integral_abs_diffDensity hS]
      have hconv_eq : (fun z : ℝ => |z| * pdf1 (diffDensity (Bridge.convDensity f g)) z) =
          fun z => |z| * ∫ a : ℝ, pdf1 (diffDensity f) a * pdf1 (diffDensity g) (z - a) := by
        funext z; rw [pdf1_diffDensity_conv hf hg z, pdf1_convDensity]
      rw [hconv_eq]
      have hprod_za : Integrable (fun p : ℝ × ℝ => |p.1| * (pdf1 (diffDensity f) p.2 * pdf1 (diffDensity g) (p.1 - p.2)))
          (volume.prod volume) := by
        -- Compare via `ofReal` Tonelli against `hprod_ab_int`:
        have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ =>
            |p.1| * (pdf1 (diffDensity f) p.2 * pdf1 (diffDensity g) (p.1 - p.2))) (volume.prod volume) :=
          (continuous_abs.comp continuous_fst).aestronglyMeasurable.mul
            (((logConcave_measurable hΔf).comp measurable_snd).aestronglyMeasurable.mul
              ((logConcave_measurable hΔg).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable)
        refine ⟨hmeas, ?_⟩
        rw [HasFiniteIntegral]
        have h1 : (fun p : ℝ × ℝ => ‖|p.1| * (pdf1 (diffDensity f) p.2 * pdf1 (diffDensity g) (p.1 - p.2))‖ₑ) =
            fun p => ENNReal.ofReal (|p.1| * (pdf1 (diffDensity f) p.2 * pdf1 (diffDensity g) (p.1 - p.2))) := by
          funext p; rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg (pdf1_nonneg _ _) (pdf1_nonneg _ _)))]
        rw [h1, lintegral_prod_symm (fun p : ℝ × ℝ => ENNReal.ofReal (|p.1| * (pdf1 (diffDensity f) p.2 * pdf1 (diffDensity g) (p.1 - p.2))))
          (ENNReal.measurable_ofReal.comp
          ((continuous_abs.measurable.comp measurable_fst).mul
            (((logConcave_measurable hΔf).comp measurable_snd).mul
              ((logConcave_measurable hΔg).comp (measurable_fst.sub measurable_snd))))).aemeasurable]
        have hshift : ∀ a : ℝ, (∫⁻ z : ℝ, ENNReal.ofReal (|z| * (pdf1 (diffDensity f) a * pdf1 (diffDensity g) (z - a)))) =
            ∫⁻ b : ℝ, ENNReal.ofReal (|a + b| * pdf1 (diffDensity f) a * pdf1 (diffDensity g) b) := fun a => by
          have hs := lintegral_add_left_eq_self (μ := volume)
            (fun z : ℝ => ENNReal.ofReal (|z| * (pdf1 (diffDensity f) a * pdf1 (diffDensity g) (z - a)))) a
          rw [← hs]; congr 1; funext b; congr 1; rw [add_sub_cancel_left]; ring
        simp_rw [hshift]
        rw [← lintegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal (|p.1 + p.2| * pdf1 (diffDensity f) p.1 * pdf1 (diffDensity g) p.2))
          (ENNReal.measurable_ofReal.comp
          (((continuous_abs.measurable.comp (measurable_fst.add measurable_snd)).mul
            ((logConcave_measurable hΔf).comp measurable_fst)).mul
            ((logConcave_measurable hΔg).comp measurable_snd))).aemeasurable,
          ← ofReal_integral_eq_lintegral_ofReal hprod_ab_int (Eventually.of_forall fun p =>
            mul_nonneg (mul_nonneg (abs_nonneg _) (pdf1_nonneg _ _)) (pdf1_nonneg _ _))]
        exact ENNReal.ofReal_lt_top
      have hinner_z : ∀ z : ℝ, |z| * (∫ a : ℝ, pdf1 (diffDensity f) a * pdf1 (diffDensity g) (z - a)) =
          ∫ a : ℝ, |z| * (pdf1 (diffDensity f) a * pdf1 (diffDensity g) (z - a)) := fun z =>
        (integral_const_mul |z| _).symm
      simp_rw [hinner_z]
      rw [← MeasureTheory.integral_prod _ hprod_za, MeasureTheory.integral_prod_symm _ hprod_za,
        MeasureTheory.integral_prod _ hprod_ab_int]
      congr 1; funext a
      have hs := integral_add_left_eq_self (μ := volume)
        (fun z : ℝ => |z| * (pdf1 (diffDensity f) a * pdf1 (diffDensity g) (z - a))) a
      rw [← hs]; congr 1; funext b; rw [add_sub_cancel_left]; ring
    -- By evenness of `diffDensity g`, `∫∫ |a + b| = ∫∫ |a - b|`:
    have hprod_sub_int : Integrable (fun p : ℝ × ℝ => |p.1 - p.2| * pdf1 (diffDensity f) p.1 * pdf1 (diffDensity g) p.2)
        (volume.prod volume) := by
      have hdom : Integrable (fun p : ℝ × ℝ => (|p.1| * pdf1 (diffDensity f) p.1) * pdf1 (diffDensity g) p.2 +
          pdf1 (diffDensity f) p.1 * (|p.2| * pdf1 (diffDensity g) p.2)) (volume.prod volume) :=
        (h1_Δf.mul_prod (pdf1_integrable _)).add ((pdf1_integrable _).mul_prod h1_Δg)
      refine hdom.mono' (((continuous_abs.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
        ((logConcave_measurable hΔf).comp measurable_fst).aestronglyMeasurable).mul
        ((logConcave_measurable hΔg).comp measurable_snd).aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (pdf1_nonneg _ _)) (pdf1_nonneg _ _))]
      nlinarith [abs_sub p.1 p.2, mul_nonneg (pdf1_nonneg (diffDensity f) p.1) (pdf1_nonneg (diffDensity g) p.2)]
    have hsym_ab : (∫ p : ℝ × ℝ, |p.1 + p.2| * pdf1 (diffDensity f) p.1 * pdf1 (diffDensity g) p.2 ∂(volume.prod volume)) =
        ∫ p : ℝ × ℝ, |p.1 - p.2| * pdf1 (diffDensity f) p.1 * pdf1 (diffDensity g) p.2 ∂(volume.prod volume) := by
      rw [MeasureTheory.integral_prod _ hprod_ab_int, MeasureTheory.integral_prod _ hprod_sub_int]
      congr 1; funext a
      rw [← integral_neg_eq_self (fun b => |a + b| * pdf1 (diffDensity f) a * pdf1 (diffDensity g) b) volume]
      congr 1; funext b; rw [pdf1_diffDensity_even, sub_eq_add_neg]
    -- Compute `∫∫ min |a| |b| f_{ΔX}(a) f_{ΔY}(b) = H` via Tonelli on `t > 0`:
    have hmin_int : Integrable (fun p : ℝ × ℝ => min |p.1| |p.2| * pdf1 (diffDensity f) p.1 * pdf1 (diffDensity g) p.2)
        (volume.prod volume) := by
      refine (h1_Δf.mul_prod (pdf1_integrable (diffDensity g))).mono'
        ((((continuous_abs.comp continuous_fst).min (continuous_abs.comp continuous_snd)).aestronglyMeasurable.mul
          ((logConcave_measurable hΔf).comp measurable_fst).aestronglyMeasurable).mul
          ((logConcave_measurable hΔg).comp measurable_snd).aestronglyMeasurable)
        (Eventually.of_forall fun p => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (le_min (abs_nonneg _) (abs_nonneg _)) (pdf1_nonneg _ _)) (pdf1_nonneg _ _))]
      have hle : min |p.1| |p.2| ≤ |p.1| := min_le_left _ _
      have hnn : 0 ≤ pdf1 (diffDensity f) p.1 * pdf1 (diffDensity g) p.2 := mul_nonneg (pdf1_nonneg _ _) (pdf1_nonneg _ _)
      nlinarith
    have hmin_eq_H : (∫ p : ℝ × ℝ, min |p.1| |p.2| * pdf1 (diffDensity f) p.1 * pdf1 (diffDensity g) p.2 ∂(volume.prod volume)) =
        survivalOverlap f g := by
      suffices h : ENNReal.ofReal (∫ p : ℝ × ℝ, min |p.1| |p.2| * pdf1 (diffDensity f) p.1 * pdf1 (diffDensity g) p.2 ∂(volume.prod volume)) =
          ENNReal.ofReal (survivalOverlap f g) by
        exact (ENNReal.ofReal_eq_ofReal_iff
          (integral_nonneg fun p => mul_nonneg (mul_nonneg (le_min (abs_nonneg _) (abs_nonneg _)) (pdf1_nonneg _ _)) (pdf1_nonneg _ _))
          (survivalOverlap_pos hf hg).le).mp h
      rw [ofReal_integral_eq_lintegral_ofReal hmin_int (Eventually.of_forall fun p =>
          mul_nonneg (mul_nonneg (le_min (abs_nonneg _) (abs_nonneg _)) (pdf1_nonneg _ _)) (pdf1_nonneg _ _)),
        survivalOverlap, ofReal_integral_eq_lintegral_ofReal (survivalOverlap_integrable hf) (Eventually.of_forall fun t =>
          mul_nonneg (symSurv_nonneg f t) (symSurv_nonneg g t))]
      set μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
      have hpt : ∀ p : ℝ × ℝ, ENNReal.ofReal (min |p.1| |p.2| * pdf1 (diffDensity f) p.1 * pdf1 (diffDensity g) p.2) =
          ∫⁻ t : ℝ, (if t < |p.1| ∧ t < |p.2| then
            ENNReal.ofReal (pdf1 (diffDensity f) p.1 * pdf1 (diffDensity g) p.2) else 0) ∂μ := fun p => by
        have hset : (fun t => (Ioi (0 : ℝ)).indicator (fun t => if t < |p.1| ∧ t < |p.2| then
              ENNReal.ofReal (pdf1 (diffDensity f) p.1 * pdf1 (diffDensity g) p.2) else 0) t) =
            (Ioo 0 (min |p.1| |p.2|)).indicator (fun _ => ENNReal.ofReal (pdf1 (diffDensity f) p.1 * pdf1 (diffDensity g) p.2)) := by
          funext t; by_cases ht0 : 0 < t
          · by_cases htm : t < min |p.1| |p.2|
            · have hb : t < |p.1| ∧ t < |p.2| := lt_min_iff.mp htm
              simp [Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht0),
                Set.indicator_of_mem (show t ∈ Ioo 0 (min |p.1| |p.2|) from ⟨ht0, htm⟩), hb]
            · have hb : ¬(t < |p.1| ∧ t < |p.2|) := fun h => htm (lt_min h.1 h.2)
              simp [Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht0), hb]
          · simp [Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht0),
              Set.indicator_of_notMem (show t ∉ Ioo 0 (min |p.1| |p.2|) from fun h => ht0 h.1)]
        rw [← lintegral_indicator measurableSet_Ioi, hset, lintegral_indicator measurableSet_Ioo,
          lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
          ← ENNReal.ofReal_mul (mul_nonneg (pdf1_nonneg _ _) (pdf1_nonneg _ _))]
        congr 1; ring
      simp_rw [hpt]
      have hmeas3 : Measurable (fun r : (ℝ × ℝ) × ℝ =>
          if r.2 < |r.1.1| ∧ r.2 < |r.1.2| then
            ENNReal.ofReal (pdf1 (diffDensity f) r.1.1 * pdf1 (diffDensity g) r.1.2) else 0) := by
        have hS : MeasurableSet ({r : (ℝ × ℝ) × ℝ | r.2 < |r.1.1|} ∩ {r : (ℝ × ℝ) × ℝ | r.2 < |r.1.2|}) :=
          (measurableSet_lt measurable_snd (continuous_abs.measurable.comp (measurable_fst.comp measurable_fst))).inter
            (measurableSet_lt measurable_snd (continuous_abs.measurable.comp (measurable_snd.comp measurable_fst)))
        have heq : (fun r : (ℝ × ℝ) × ℝ => if r.2 < |r.1.1| ∧ r.2 < |r.1.2| then
              ENNReal.ofReal (pdf1 (diffDensity f) r.1.1 * pdf1 (diffDensity g) r.1.2) else 0) =
            ({r : (ℝ × ℝ) × ℝ | r.2 < |r.1.1|} ∩ {r : (ℝ × ℝ) × ℝ | r.2 < |r.1.2|}).indicator
              (fun r => ENNReal.ofReal (pdf1 (diffDensity f) r.1.1 * pdf1 (diffDensity g) r.1.2)) := by
          funext r; by_cases h : r.2 < |r.1.1| ∧ r.2 < |r.1.2| <;> simp [h]
        rw [heq]
        exact (ENNReal.measurable_ofReal.comp
          (((logConcave_measurable hΔf).comp (measurable_fst.comp measurable_fst)).mul
            ((logConcave_measurable hΔg).comp (measurable_snd.comp measurable_fst)))).indicator hS
      rw [← lintegral_prod _ hmeas3.aemeasurable, lintegral_prod_symm _ hmeas3.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have hht : 0 < t := ht
      have hfactor : (fun p : ℝ × ℝ => if t < |p.1| ∧ t < |p.2| then
            ENNReal.ofReal (pdf1 (diffDensity f) p.1 * pdf1 (diffDensity g) p.2) else 0) =
          fun p => (if t < |p.1| then ENNReal.ofReal (pdf1 (diffDensity f) p.1) else 0) *
            (if t < |p.2| then ENNReal.ofReal (pdf1 (diffDensity g) p.2) else 0) := by
        funext p; by_cases h1 : t < |p.1| <;> by_cases h2 : t < |p.2| <;>
          simp [h1, h2, ENNReal.ofReal_mul (pdf1_nonneg _ _)]
      rw [hfactor, lintegral_prod_mul
        (f := fun a => if t < |a| then ENNReal.ofReal (pdf1 (diffDensity f) a) else 0)
        (g := fun b => if t < |b| then ENNReal.ofReal (pdf1 (diffDensity g) b) else 0)
        ((ENNReal.measurable_ofReal.comp (logConcave_measurable hΔf)).indicator
          (measurableSet_lt (measurable_const (a := t)) continuous_abs.measurable) |>.aemeasurable.congr
          (Eventually.of_forall fun x => by by_cases h : t < |x| <;> simp [Set.indicator, h]))
        ((ENNReal.measurable_ofReal.comp (logConcave_measurable hΔg)).indicator
          (measurableSet_lt (measurable_const (a := t)) continuous_abs.measurable) |>.aemeasurable.congr
          (Eventually.of_forall fun x => by by_cases h : t < |x| <;> simp [Set.indicator, h])),
        ENNReal.ofReal_mul (symSurv_nonneg f t)]
      -- Each factor `∫⁻ a, (if t < |a| then ofReal (f_Δ(a)) else 0) = ofReal (symSurv f t)`:
      have hfac : ∀ (h : Density 1),
          (∫⁻ a : ℝ, if t < |a| then ENNReal.ofReal (pdf1 (diffDensity h) a) else 0) =
            ENNReal.ofReal (symSurv h t) := fun h => by
        have hdisj : Disjoint (Iio (-t)) (Ioi t) :=
          Set.disjoint_left.mpr fun x h1 h2 => by linarith [show x < -t from h1, show t < x from h2]
        have hset : (fun a : ℝ => if t < |a| then ENNReal.ofReal (pdf1 (diffDensity h) a) else 0) =
            (Iio (-t) ∪ Ioi t).indicator (fun a => ENNReal.ofReal (pdf1 (diffDensity h) a)) := by
          funext a; by_cases ha : t < |a|
          · have hmem : a ∈ Iio (-t) ∪ Ioi t := by
              rcases lt_abs.mp ha with h1 | h2
              · exact Or.inr h1
              · exact Or.inl (show a < -t by linarith)
            simp [Set.indicator_of_mem hmem, ha]
          · have hnot : a ∉ Iio (-t) ∪ Ioi t := by
              rintro (h1 | h2); · exact ha (lt_abs.mpr (Or.inr (by linarith [show a < -t from h1])))
              · exact ha (lt_abs.mpr (Or.inl h2))
            simp [Set.indicator_of_notMem hnot, ha]
        rw [hset, lintegral_indicator (measurableSet_Iio.union measurableSet_Ioi),
          lintegral_union measurableSet_Ioi hdisj]
        have hL_eq : (∫⁻ a in Iio (-t), ENNReal.ofReal (pdf1 (diffDensity h) a)) =
            ∫⁻ a in Ioi t, ENNReal.ofReal (pdf1 (diffDensity h) a) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (pdf1_integrable _).integrableOn (Eventually.of_forall (pdf1_nonneg _)),
            ← ofReal_integral_eq_lintegral_ofReal (pdf1_integrable _).integrableOn (Eventually.of_forall (pdf1_nonneg _))]
          congr 1
          rw [integral_comp_neg_Ioi_eq (pdf1 (diffDensity h)) t]
          exact setIntegral_congr_fun measurableSet_Ioi fun x _ => pdf1_diffDensity_even h x
        rw [hL_eq, ← two_mul,
          ← ofReal_integral_eq_lintegral_ofReal (pdf1_integrable _).integrableOn (Eventually.of_forall (pdf1_nonneg _)),
          ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
        rfl
      rw [hfac f, hfac g]
    -- Combine `(|a + b| + |a - b|) / 2 + min |a| |b| = |a| + |b|`:
    have hpt_id : ∀ p : ℝ × ℝ,
        (|p.1 + p.2| * pdf1 (diffDensity f) p.1 * pdf1 (diffDensity g) p.2 +
          |p.1 - p.2| * pdf1 (diffDensity f) p.1 * pdf1 (diffDensity g) p.2) +
        2 * (min |p.1| |p.2| * pdf1 (diffDensity f) p.1 * pdf1 (diffDensity g) p.2) =
        2 * ((|p.1| * pdf1 (diffDensity f) p.1) * pdf1 (diffDensity g) p.2 +
          pdf1 (diffDensity f) p.1 * (|p.2| * pdf1 (diffDensity g) p.2)) := fun p => by
      have habs : |p.1 + p.2| + |p.1 - p.2| = 2 * max |p.1| |p.2| := by
        rcases le_total 0 p.1 with h1 | h1 <;> rcases le_total 0 p.2 with h2 | h2
        · rw [abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg (by linarith)]
          rcases le_total p.1 p.2 with h12 | h12
          · rw [max_eq_right h12, abs_of_nonpos (by linarith)]; ring
          · rw [max_eq_left h12, abs_of_nonneg (by linarith)]; ring
        · rw [abs_of_nonneg h1, abs_of_nonpos h2, abs_of_nonneg (show 0 ≤ p.1 - p.2 by linarith)]
          rcases le_total p.1 (-p.2) with h12 | h12
          · rw [max_eq_right h12, abs_of_nonpos (show p.1 + p.2 ≤ 0 by linarith)]; ring
          · rw [max_eq_left h12, abs_of_nonneg (show 0 ≤ p.1 + p.2 by linarith)]; ring
        · rw [abs_of_nonpos h1, abs_of_nonneg h2, abs_of_nonpos (show p.1 - p.2 ≤ 0 by linarith)]
          rcases le_total (-p.1) p.2 with h12 | h12
          · rw [max_eq_right h12, abs_of_nonneg (show 0 ≤ p.1 + p.2 by linarith)]; ring
          · rw [max_eq_left h12, abs_of_nonpos (show p.1 + p.2 ≤ 0 by linarith)]; ring
        · rw [abs_of_nonpos h1, abs_of_nonpos h2, abs_of_nonpos (by linarith)]
          rcases le_total (-p.1) (-p.2) with h12 | h12
          · rw [max_eq_right h12, abs_of_nonneg (by linarith)]; ring
          · rw [max_eq_left h12, abs_of_nonpos (by linarith)]; ring
      have hmm : max |p.1| |p.2| + min |p.1| |p.2| = |p.1| + |p.2| := max_add_min |p.1| |p.2|
      have hcomb : |p.1 + p.2| + |p.1 - p.2| + 2 * min |p.1| |p.2| = 2 * (|p.1| + |p.2|) := by linarith
      calc (|p.1 + p.2| * pdf1 (diffDensity f) p.1 * pdf1 (diffDensity g) p.2 +
              |p.1 - p.2| * pdf1 (diffDensity f) p.1 * pdf1 (diffDensity g) p.2) +
            2 * (min |p.1| |p.2| * pdf1 (diffDensity f) p.1 * pdf1 (diffDensity g) p.2)
          = (|p.1 + p.2| + |p.1 - p.2| + 2 * min |p.1| |p.2|) * (pdf1 (diffDensity f) p.1 * pdf1 (diffDensity g) p.2) := by ring
        _ = 2 * (|p.1| + |p.2|) * (pdf1 (diffDensity f) p.1 * pdf1 (diffDensity g) p.2) := by rw [hcomb]
        _ = 2 * ((|p.1| * pdf1 (diffDensity f) p.1) * pdf1 (diffDensity g) p.2 +
              pdf1 (diffDensity f) p.1 * (|p.2| * pdf1 (diffDensity g) p.2)) := by ring
    have h12 : Integrable (fun p : ℝ × ℝ => |p.1 + p.2| * pdf1 (diffDensity f) p.1 * pdf1 (diffDensity g) p.2 +
        |p.1 - p.2| * pdf1 (diffDensity f) p.1 * pdf1 (diffDensity g) p.2) (volume.prod volume) :=
      hprod_ab_int.add hprod_sub_int
    have h3 : Integrable (fun p : ℝ × ℝ => 2 * (min |p.1| |p.2| * pdf1 (diffDensity f) p.1 * pdf1 (diffDensity g) p.2))
        (volume.prod volume) := hmin_int.const_mul 2
    have h4 : Integrable (fun p : ℝ × ℝ => (|p.1| * pdf1 (diffDensity f) p.1) * pdf1 (diffDensity g) p.2)
        (volume.prod volume) := h1_Δf.mul_prod (pdf1_integrable _)
    have h5 : Integrable (fun p : ℝ × ℝ => pdf1 (diffDensity f) p.1 * (|p.2| * pdf1 (diffDensity g) p.2))
        (volume.prod volume) := (pdf1_integrable _).mul_prod h1_Δg
    have hint_eq := integral_congr_ae (μ := volume.prod volume) (Eventually.of_forall hpt_id)
    rw [integral_add h12 h3, integral_add hprod_ab_int hprod_sub_int, integral_const_mul,
      integral_const_mul, integral_add h4 h5,
      integral_prod_mul (fun a => |a| * pdf1 (diffDensity f) a) (pdf1 (diffDensity g)),
      integral_prod_mul (pdf1 (diffDensity f)) (fun b => |b| * pdf1 (diffDensity g) b),
      pdf1_integral_one, pdf1_integral_one, mul_one, one_mul,
      ← giniMean_eq_integral_abs_diffDensity hf, ← giniMean_eq_integral_abs_diffDensity hg,
      ← hsym_ab, ← hGS_ab, hmin_eq_H] at hint_eq
    linarith
  exact ⟨hG_eq, hT_eq⟩

/-! ### Lemma 8 (`lem:crossing`): Single Crossing Inequality -/

set_option maxHeartbeats 800000 in
/-- **Lemma 8 (first part):** If `W` is a log-concave survival function on `[0, ∞)` with
`W 0 = 1` and `∫_0^∞ W = a > 0`, and `ω ≥ 0` is bounded and nonincreasing on `[0, ∞)`, then
`∫_0^∞ W ω ≥ ∫_0^∞ exp (-t / a) ω(t) dt`. -/
theorem single_crossing_survival {W ω : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a)
    (hW0 : W 0 = 1)
    (hW_nn : ∀ t, 0 ≤ t → 0 ≤ W t)
    (hW_lc : ConcaveOn ℝ {t : ℝ | 0 < W t} (fun t => Real.log (W t)))
    (hW_int : IntegrableOn W (Ioi (0 : ℝ)) volume)
    (hW_val : ∫ t in Ioi (0 : ℝ), W t = a)
    (hω_nn : ∀ t, 0 ≤ t → 0 ≤ ω t)
    (hω_bdd : ∃ C, ∀ t, 0 ≤ t → ω t ≤ C)
    (hω_ant : AntitoneOn ω (Ici (0 : ℝ))) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-t / a) * ω t ≤ ∫ t in Ioi (0 : ℝ), W t * ω t := by
  obtain ⟨C, hC⟩ := hω_bdd
  have hC0 : 0 ≤ C := (hω_nn 0 le_rfl).trans (hC 0 le_rfl)
  have hexp_int : IntegrableOn (fun t : ℝ => Real.exp (-t / a)) (Ioi (0 : ℝ)) volume := by
    have h := integrableOn_exp_mul_Ioi (a := -a⁻¹) (neg_lt_zero.mpr (inv_pos.mpr ha)) 0
    exact h.congr_fun (fun t _ => by show Real.exp (-a⁻¹ * t) = Real.exp (-t / a); rw [neg_mul, inv_mul_eq_div, neg_div]) measurableSet_Ioi
  have hexp_val : ∫ t in Ioi (0 : ℝ), Real.exp (-t / a) = a := by
    have h := integral_exp_mul_Ioi (a := -a⁻¹) (neg_lt_zero.mpr (inv_pos.mpr ha)) 0
    have heq : (∫ t in Ioi (0 : ℝ), Real.exp (-t / a)) = ∫ t in Ioi (0 : ℝ), Real.exp (-a⁻¹ * t) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ => by congr 1; ring
    rw [heq, h, mul_zero, Real.exp_zero]; field_simp [ha.ne']
  have hω_meas : AEStronglyMeasurable ω (volume.restrict (Ioi (0 : ℝ))) := by
    have h1 : Antitone (fun t => if 0 ≤ t then ω t else ω 0) := by
      intro s t hst; dsimp only; split_ifs with ht hs hs'
      · exact hω_ant hs ht hst
      · exact hω_ant self_mem_Ici ht (by linarith)
      · linarith
      · exact le_rfl
    exact h1.measurable.aestronglyMeasurable.congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [ite_eq_left (show 0 < t from ht).le])
  have hWω_int : IntegrableOn (fun t => W t * ω t) (Ioi (0 : ℝ)) volume :=
    (hW_int.const_mul C).mono' (hW_int.aestronglyMeasurable.mul hω_meas) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (hW_nn t (show 0 < t from ht).le) (hω_nn t (show 0 < t from ht).le))]
      nlinarith [hW_nn t (show 0 < t from ht).le, hC t (show 0 < t from ht).le])
  have heω_int : IntegrableOn (fun t => Real.exp (-t / a) * ω t) (Ioi (0 : ℝ)) volume :=
    (hexp_int.const_mul C).mono' ((Real.continuous_exp.comp (continuous_neg.div_const a)).aestronglyMeasurable.mul hω_meas) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hω_nn t (show 0 < t from ht).le))]
      nlinarith [Real.exp_pos (-t / a), hC t (show 0 < t from ht).le])
  -- Helper: if `0 ≤ t ≤ s` and `exp (-s / a) ≤ W s`, then `exp (-t / a) ≤ W t` (by concavity of `log W` on `[0, s]`):
  have hdown : ∀ s t : ℝ, 0 ≤ t → t ≤ s → Real.exp (-s / a) ≤ W s → Real.exp (-t / a) ≤ W t := by
    intro s t ht hts hWs
    rcases eq_or_lt_of_le (ht.trans hts) with rfl | hs_pos
    · have ht0 : t = 0 := le_antisymm hts ht
      subst ht0; rw [hW0]; norm_num
    · have h0_mem : (0 : ℝ) ∈ {x : ℝ | 0 < W x} := by change 0 < W 0; rw [hW0]; exact zero_lt_one
      have hs_mem : s ∈ {x : ℝ | 0 < W x} := lt_of_lt_of_le (Real.exp_pos _) hWs
      set θ := t / s
      have hθ0 : 0 ≤ θ := div_nonneg ht hs_pos.le
      have hθ1 : θ ≤ 1 := (div_le_one hs_pos).mpr hts
      have hcomb : (1 - θ) • (0 : ℝ) + θ • s = t := by
        simp only [smul_eq_mul, mul_zero, zero_add]; exact div_mul_cancel₀ t hs_pos.ne'
      have ht_mem : t ∈ {x : ℝ | 0 < W x} := hcomb ▸ hW_lc.1 h0_mem hs_mem (show 0 ≤ 1 - θ by linarith) hθ0 (by ring)
      have hlog := hW_lc.2 h0_mem hs_mem (show 0 ≤ 1 - θ by linarith) hθ0 (by ring)
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hlog
      dsimp only at hlog
      rw [hW0, Real.log_one, mul_zero, zero_add] at hlog
      have hlog_s : -s / a ≤ Real.log (W s) := by
        rw [← Real.log_exp (-s / a)]; exact Real.log_le_log (Real.exp_pos _) hWs
      have hlog_t : -t / a ≤ Real.log (W t) := by
        calc -t / a = θ * (-s / a) := by dsimp only [θ]; field_simp [hs_pos.ne', ha.ne']
          _ ≤ θ * Real.log (W s) := mul_le_mul_of_nonneg_left hlog_s hθ0
          _ ≤ Real.log (W t) := hlog
      rw [← Real.exp_log (show 0 < W t from ht_mem)]
      exact Real.exp_le_exp.mpr hlog_t
  -- Case split on whether `∃ t₁ > 0, W t₁ < exp (-t₁ / a)`:
  by_cases hall : ∀ t : ℝ, 0 ≤ t → Real.exp (-t / a) ≤ W t
  · exact setIntegral_mono_on heω_int hWω_int measurableSet_Ioi fun t ht =>
      mul_le_mul_of_nonneg_right (hall t (show 0 < t from ht).le) (hω_nn t (show 0 < t from ht).le)
  · push Not at hall
    obtain ⟨t₁, ht₁_nn, ht₁_lt⟩ := hall
    set S := {t : ℝ | 0 ≤ t ∧ Real.exp (-t / a) ≤ W t}
    have hS_ne : S.Nonempty := ⟨0, le_rfl, by rw [hW0]; norm_num⟩
    have hS_bdd : BddAbove S := ⟨t₁, fun s hs => by
      by_contra hgt; push Not at hgt
      exact not_lt.mpr (hdown s t₁ ht₁_nn hgt.le hs.2) ht₁_lt⟩
    set tstar := sSup S
    have htstar_nn : 0 ≤ tstar := le_csSup hS_bdd ⟨le_rfl, by rw [hW0]; norm_num⟩
    -- Show `(W t - exp (-t / a)) * (ω t - ω tstar) ≥ 0` for all `t > 0`:
    have hprod_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ (W t - Real.exp (-t / a)) * (ω t - ω tstar) := fun t ht => by
      have ht0 : 0 ≤ t := (show 0 < t from ht).le
      rcases lt_trichotomy t tstar with hlt | rfl | hgt
      · obtain ⟨s, hs, hts⟩ := exists_lt_of_lt_csSup hS_ne hlt
        exact mul_nonneg (sub_nonneg.mpr (hdown s t ht0 hts.le hs.2))
          (sub_nonneg.mpr (hω_ant ht0 htstar_nn hlt.le))
      · rw [sub_self, mul_zero]
      · have hnotS : t ∉ S := fun h => not_le.mpr hgt (le_csSup hS_bdd h)
        have hW_lt : W t < Real.exp (-t / a) := not_le.mp fun h => hnotS ⟨ht0, h⟩
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hW_lt.le)
          (sub_nonpos.mpr (hω_ant htstar_nn ht0 hgt.le))
    have hdiff_int : IntegrableOn (fun t => (W t - Real.exp (-t / a)) * (ω t - ω tstar)) (Ioi (0 : ℝ)) volume := by
      have heq : (fun t => (W t - Real.exp (-t / a)) * (ω t - ω tstar)) =
          fun t => (W t * ω t - Real.exp (-t / a) * ω t) - ω tstar * (W t - Real.exp (-t / a)) := by
        funext t; ring
      rw [heq]
      exact (hWω_int.sub heω_int).sub ((hW_int.sub hexp_int).const_mul (ω tstar))
    have h0_le : 0 ≤ ∫ t in Ioi (0 : ℝ), (W t - Real.exp (-t / a)) * (ω t - ω tstar) :=
      setIntegral_nonneg measurableSet_Ioi hprod_nn
    have heq_int : (∫ t in Ioi (0 : ℝ), (W t - Real.exp (-t / a)) * (ω t - ω tstar)) =
        (∫ t in Ioi (0 : ℝ), W t * ω t) - (∫ t in Ioi (0 : ℝ), Real.exp (-t / a) * ω t) := by
      have h1 : (fun t => (W t - Real.exp (-t / a)) * (ω t - ω tstar)) =
          fun t => (W t * ω t - Real.exp (-t / a) * ω t) - ω tstar * (W t - Real.exp (-t / a)) := by
        funext t; ring
      have hsub1 : IntegrableOn (fun t => W t * ω t - Real.exp (-t / a) * ω t) (Ioi (0 : ℝ)) volume :=
        hWω_int.sub heω_int
      have hsub2 : IntegrableOn (fun t => ω tstar * (W t - Real.exp (-t / a))) (Ioi (0 : ℝ)) volume :=
        (hW_int.sub hexp_int).const_mul _
      rw [h1, integral_sub hsub1 hsub2, integral_sub hWω_int heω_int, integral_const_mul,
        integral_sub hW_int hexp_int, hW_val, hexp_val, sub_self, mul_zero, sub_zero]
    linarith

/-- **Lemma 8 (consequence):** `H ≥ G_X G_Y / (G_X + G_Y)`. -/
theorem survivalOverlap_ge_harmonic {f g : Density 1}
    (hf : LogConcaveLineDensity f) (hg : LogConcaveLineDensity g) :
    giniMean f * giniMean g / (giniMean f + giniMean g) ≤ survivalOverlap f g := by
  obtain ⟨hU_int, hU_val⟩ := integral_symSurv_eq_giniMean hf
  obtain ⟨hV_int, hV_val⟩ := integral_symSurv_eq_giniMean hg
  have hGx : 0 < giniMean f := by
    have := survivalOverlap_pos hf hf
    have hle : survivalOverlap f f ≤ giniMean f := by
      rw [← hU_val]; unfold survivalOverlap
      exact setIntegral_mono_on (survivalOverlap_integrable hf) hU_int measurableSet_Ioi fun t ht => by
        nlinarith [symSurv_nonneg f t, symSurv_le_one f (show 0 < t from ht).le]
    linarith
  have hGy : 0 < giniMean g := by
    have := survivalOverlap_pos hg hg
    have hle : survivalOverlap g g ≤ giniMean g := by
      rw [← hV_val]; unfold survivalOverlap
      exact setIntegral_mono_on (survivalOverlap_integrable hg) hV_int measurableSet_Ioi fun t ht => by
        nlinarith [symSurv_nonneg g t, symSurv_le_one g (show 0 < t from ht).le]
    linarith
  -- Step 1: `H = ∫ U * V ≥ ∫ exp (-t / G_X) * V`:
  have h1 := single_crossing_survival hGx (symSurv_zero f) (fun t _ => symSurv_nonneg f t)
    (symSurv_logConcave hf) hU_int hU_val
    (fun t _ => symSurv_nonneg g t) ⟨1, fun t ht => symSurv_le_one g ht⟩
    (fun _ _ _ _ h => symSurv_antitone g h)
  -- Step 2: `∫ V * exp (-t / G_X) ≥ ∫ exp (-t / G_Y) * exp (-t / G_X)`:
  have h2 := single_crossing_survival (ω := fun t => Real.exp (-t / giniMean f))
    hGy (symSurv_zero g) (fun t _ => symSurv_nonneg g t)
    (symSurv_logConcave hg) hV_int hV_val
    (fun t _ => (Real.exp_pos _).le)
    ⟨1, fun t ht => Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hGx.le)⟩
    (fun s _ t _ hst => Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hGx.le))
  -- Step 3: evaluate `∫_0^∞ exp (-t / G_Y) * exp (-t / G_X) = G_X * G_Y / (G_X + G_Y)`:
  have h3 : ∫ t in Ioi (0 : ℝ), Real.exp (-t / giniMean g) * Real.exp (-t / giniMean f) =
      giniMean f * giniMean g / (giniMean f + giniMean g) := by
    have hrate : -((giniMean f)⁻¹ + (giniMean g)⁻¹) < 0 := by
      have : 0 < (giniMean f)⁻¹ + (giniMean g)⁻¹ := by positivity
      linarith
    have heq : (∫ t in Ioi (0 : ℝ), Real.exp (-t / giniMean g) * Real.exp (-t / giniMean f)) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-((giniMean f)⁻¹ + (giniMean g)⁻¹) * t) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ => by
        rw [← Real.exp_add]; congr 1; field_simp [hGx.ne', hGy.ne']; ring
    rw [heq, integral_exp_mul_Ioi hrate 0, mul_zero, Real.exp_zero]
    field_simp [hGx.ne', hGy.ne', (add_pos hGx hGy).ne']; ring
  have hcomm : (∫ t in Ioi (0 : ℝ), symSurv g t * Real.exp (-t / giniMean f)) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-t / giniMean f) * symSurv g t :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ => mul_comm _ _
  unfold survivalOverlap; linarith

/-! ### Lemma 9 (`lem:hazard`): Hazard-Rate Bounds -/

/-- Hazard rate `α(t) = -U'(t) / U(t) = 2 f_Δ(t) / U(t)` (set to `0` where `U(t) = 0`). -/
noncomputable def hazardRate (f : Density 1) (t : ℝ) : ℝ :=
  if symSurv f t = 0 then 0 else 2 * pdf1 (diffDensity f) t / symSurv f t

/-- If `U(t) = 0`, then `f_Δ(t) = 0` (by continuity and nonnegativity of `f_Δ`). -/
private lemma pdf1_diffDensity_eq_zero_of_symSurv_eq_zero {f : Density 1}
    (hf : LogConcaveLineDensity f) {t : ℝ} (h0 : symSurv f t = 0) :
    pdf1 (diffDensity f) t = 0 := by
  by_contra hne
  have hpos : 0 < pdf1 (diffDensity f) t := lt_of_le_of_ne (pdf1_nonneg _ t) (Ne.symm hne)
  have hcont := continuous_pdf1_diffDensity hf
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := t)) (pdf1 (diffDensity f) t / 2) (by linarith)
  have hlb : ∀ x ∈ Ioo t (t + δ), pdf1 (diffDensity f) t / 2 ≤ pdf1 (diffDensity f) x := fun x hx => by
    have hx1 : t < x := hx.1
    have hx2 : x < t + δ := hx.2
    have hd := hball (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
    rw [Real.dist_eq, abs_lt] at hd; linarith
  have htail_pos : 0 < tailFunc (diffDensity f) t := by
    unfold tailFunc
    calc (0 : ℝ) < (pdf1 (diffDensity f) t / 2) * δ := by positivity
      _ = ∫ _x in Ioo t (t + δ), pdf1 (diffDensity f) t / 2 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
            show t + δ - t = δ by ring, ENNReal.toReal_ofReal hδ.le, mul_comm]
      _ ≤ ∫ x in Ioo t (t + δ), pdf1 (diffDensity f) x :=
          setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
            (pdf1_integrable _).integrableOn measurableSet_Ioo hlb
      _ ≤ ∫ x in Ioi t, pdf1 (diffDensity f) x :=
          setIntegral_mono_set (pdf1_integrable _).integrableOn
            (Eventually.of_forall (pdf1_nonneg _)) (Eventually.of_forall fun _ h => h.1)
  unfold symSurv at h0; linarith

/-- Hazard rate is nondecreasing on `{t | 0 < symSurv f t}` (by concavity of `log U`). -/
lemma hazardRate_monotoneOn {f : Density 1} (hf : LogConcaveLineDensity f) :
    MonotoneOn (hazardRate f) {t : ℝ | 0 < symSurv f t} := by
  intro t₁ ht₁ t₂ ht₂ h12
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  -- `g(t) = log (symSurv f t)` is concave on `{0 < symSurv f}` with derivative `-hazardRate f t`:
  have hlc := symSurv_logConcave hf
  have hderiv : ∀ t ∈ {x : ℝ | 0 < symSurv f x},
      HasDerivAt (fun x => Real.log (symSurv f x)) (-hazardRate f t) t := fun t ht => by
    have ht_pos : 0 < symSurv f t := ht
    have hd := (symSurv_hasDerivAt hf t).log ht_pos.ne'
    refine hd.congr_deriv ?_
    unfold hazardRate; rw [ite_eq_right ht_pos.ne']; ring
  -- Secant slope comparison: `g'(t₂) ≤ (g(t₂) - g(t₁)) / (t₂ - t₁) ≤ g'(t₁)`!
  have hsec1 : (Real.log (symSurv f t₂) - Real.log (symSurv f t₁)) / (t₂ - t₁) ≤ -hazardRate f t₁ := by
    have htend_pos : Tendsto (fun h : ℝ => (Real.log (symSurv f (t₁ + h)) - Real.log (symSurv f t₁)) / h)
        (𝓝[>] 0) (𝓝 (-hazardRate f t₁)) := by
      have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp (hderiv t₁ ht₁)).mono_left
        (nhdsWithin_mono 0 (fun h (hh : h ∈ Ioi (0 : ℝ)) => (show 0 < h from hh).ne'))
      exact h1.congr (fun h => by simp [smul_eq_mul, div_eq_inv_mul])
    refine ge_of_tendsto htend_pos ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hlt)] with h hh
    set θ := h / (t₂ - t₁)
    have hθ0 : 0 < θ := div_pos hh.1 (sub_pos.mpr hlt)
    have hθ1 : θ < 1 := (div_lt_one (sub_pos.mpr hlt)).mpr hh.2
    have hcomb : (1 - θ) • t₁ + θ • t₂ = t₁ + h := by
      simp only [smul_eq_mul, θ]; field_simp [(sub_pos.mpr hlt).ne']; ring
    have hc := hlc.2 ht₁ ht₂ (show 0 ≤ 1 - θ by linarith) hθ0.le (by ring)
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hc
    have hdiff : θ * (Real.log (symSurv f t₂) - Real.log (symSurv f t₁)) ≤
        Real.log (symSurv f (t₁ + h)) - Real.log (symSurv f t₁) := by linarith
    rw [div_le_div_iff₀ (sub_pos.mpr hlt) hh.1]
    dsimp only [θ] at hdiff
    have := mul_le_mul_of_nonneg_right hdiff (sub_pos.mpr hlt).le
    rw [mul_right_comm, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at this
    linarith
  have hsec2 : -hazardRate f t₂ ≤ (Real.log (symSurv f t₂) - Real.log (symSurv f t₁)) / (t₂ - t₁) := by
    have htend_neg : Tendsto (fun h : ℝ => (Real.log (symSurv f t₂) - Real.log (symSurv f (t₂ - h))) / h)
        (𝓝[>] 0) (𝓝 (-hazardRate f t₂)) := by
      have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp (hderiv t₂ ht₂)).mono_left
        (nhdsWithin_mono 0 (fun h (hh : h ∈ Iio (0 : ℝ)) => (show h < 0 from hh).ne))
      have hneg : Tendsto (fun h : ℝ => -h) (𝓝[>] (0 : ℝ)) (𝓝[<] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun h (hh : 0 < h) => neg_lt_zero.mpr hh⟩
      have hcomp := h1.comp hneg
      exact hcomp.congr (fun h => by simp [smul_eq_mul, div_eq_inv_mul, sub_eq_add_neg]; ring)
    refine le_of_tendsto htend_neg ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hlt)] with h hh
    set θ := h / (t₂ - t₁)
    have hθ0 : 0 < θ := div_pos hh.1 (sub_pos.mpr hlt)
    have hθ1 : θ < 1 := (div_lt_one (sub_pos.mpr hlt)).mpr hh.2
    have hcomb : θ • t₁ + (1 - θ) • t₂ = t₂ - h := by
      simp only [smul_eq_mul, θ]; field_simp [(sub_pos.mpr hlt).ne']; ring
    have hc := hlc.2 ht₁ ht₂ hθ0.le (show 0 ≤ 1 - θ by linarith) (by ring)
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hc
    have hdiff : Real.log (symSurv f t₂) - Real.log (symSurv f (t₂ - h)) ≤
        θ * (Real.log (symSurv f t₂) - Real.log (symSurv f t₁)) := by linarith
    rw [div_le_div_iff₀ hh.1 (sub_pos.mpr hlt)]
    dsimp only [θ] at hdiff
    have := mul_le_mul_of_nonneg_right hdiff (sub_pos.mpr hlt).le
    rw [mul_right_comm, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at this
    linarith
  linarith

set_option maxHeartbeats 800000 in
/-- **Lemma 9 (`lem:hazard`):** With `a₁ = (∫_0^∞ 2 f_{ΔX} V) / H` and `a₂ = (∫_0^∞ U 2 f_{ΔY}) / H`:
`a₁ + a₂ = 1 / H`, `T_X ≤ a₁ ≤ 1 / G_X`, `T_Y ≤ a₂ ≤ 1 / G_Y`, and `T_{X+Y} ≥ H a₁ a₂`. -/
theorem hazard_bounds {f g : Density 1}
    (hf : LogConcaveLineDensity f) (hg : LogConcaveLineDensity g) :
    let H := survivalOverlap f g
    let a₁ := (∫ t in Ioi (0 : ℝ), (2 * pdf1 (diffDensity f) t) * symSurv g t) / H
    let a₂ := (∫ t in Ioi (0 : ℝ), symSurv f t * (2 * pdf1 (diffDensity g) t)) / H
    a₁ + a₂ = 1 / H ∧
    collisionFunc f ≤ a₁ ∧ a₁ ≤ 1 / giniMean f ∧
    collisionFunc g ≤ a₂ ∧ a₂ ≤ 1 / giniMean g ∧
    H * a₁ * a₂ ≤ collisionFunc (Bridge.convDensity f g) := by
  intro H a₁ a₂
  have hH_pos : 0 < H := survivalOverlap_pos hf hg
  have hΔf := logConcave_diffDensity hf
  have hΔg := logConcave_diffDensity hg
  obtain ⟨hU_int, hU_val⟩ := integral_symSurv_eq_giniMean hf
  obtain ⟨hV_int, hV_val⟩ := integral_symSurv_eq_giniMean hg
  have hGx : 0 < giniMean f := by
    have hle : H ≤ giniMean f := by
      rw [← hU_val]; exact setIntegral_mono_on (survivalOverlap_integrable hf) hU_int measurableSet_Ioi fun t ht => by
        nlinarith [symSurv_nonneg f t, symSurv_le_one g (show 0 < t from ht).le]
    linarith
  have hGy : 0 < giniMean g := by
    have hle : H ≤ giniMean g := by
      rw [← hV_val]; exact setIntegral_mono_on (survivalOverlap_integrable hf) hV_int measurableSet_Ioi fun t ht => by
        nlinarith [symSurv_nonneg g t, symSurv_le_one f (show 0 < t from ht).le]
    linarith
  have hint1 : IntegrableOn (fun t => (2 * pdf1 (diffDensity f) t) * symSurv g t) (Ioi (0 : ℝ)) volume :=
    ((pdf1_integrable _).integrableOn.const_mul 2).mono'
      (((continuous_const.mul (continuous_pdf1_diffDensity hf)).aestronglyMeasurable).mul
        (symSurv_antitone g).measurable.aestronglyMeasurable) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pdf1_nonneg _ _)) (symSurv_nonneg g t))]
      nlinarith [pdf1_nonneg (diffDensity f) t, symSurv_le_one g (show 0 < t from ht).le])
  have hint2 : IntegrableOn (fun t => symSurv f t * (2 * pdf1 (diffDensity g) t)) (Ioi (0 : ℝ)) volume :=
    ((pdf1_integrable _).integrableOn.const_mul 2).mono'
      ((symSurv_antitone f).measurable.aestronglyMeasurable.mul
        ((continuous_const.mul (continuous_pdf1_diffDensity hg)).aestronglyMeasurable)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (symSurv_nonneg f t) (mul_nonneg (by norm_num) (pdf1_nonneg _ _)))]
      nlinarith [pdf1_nonneg (diffDensity g) t, symSurv_le_one f (show 0 < t from ht).le])
  -- 1. `a₁ + a₂ = 1 / H` by FTC on `-U * V`:
  have hsum : a₁ + a₂ = 1 / H := by
    have hftc : ∫ t in Ioi (0 : ℝ), ((2 * pdf1 (diffDensity f) t) * symSurv g t +
        symSurv f t * (2 * pdf1 (diffDensity g) t)) = 1 := by
      have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun t => -(symSurv f t * symSurv g t))
          ((2 * pdf1 (diffDensity f) t) * symSurv g t + symSurv f t * (2 * pdf1 (diffDensity g) t)) t := fun t _ =>
        (((symSurv_hasDerivAt hf t).mul (symSurv_hasDerivAt hg t)).neg).congr_deriv (by ring)
      have hlim : Tendsto (fun t => -(symSurv f t * symSurv g t)) atTop (𝓝 0) := by
        simpa using ((symSurv_tendsto_zero f).mul (symSurv_tendsto_zero g)).neg
      have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd (hint1.add hint2) hlim
      rw [symSurv_zero, symSurv_zero, mul_one, zero_sub, neg_neg] at h
      exact h
    dsimp only [a₁, a₂]
    rw [← add_div, ← integral_add hint1 hint2, hftc]
  -- 2. Lower bounds `T_X ≤ a₁` and `T_Y ≤ a₂`:
  have hα0 : hazardRate f 0 = collisionFunc f := by
    unfold hazardRate; rw [symSurv_zero, ite_eq_right one_ne_zero, div_one, two_mul_pdf1_diffDensity_zero]
  have hβ0 : hazardRate g 0 = collisionFunc g := by
    unfold hazardRate; rw [symSurv_zero, ite_eq_right one_ne_zero, div_one, two_mul_pdf1_diffDensity_zero]
  have hpt_α : ∀ t : ℝ, 0 ≤ t → collisionFunc f * symSurv f t ≤ 2 * pdf1 (diffDensity f) t := fun t ht => by
    by_cases hU0 : symSurv f t = 0
    · rw [hU0, mul_zero]; exact mul_nonneg (by norm_num) (pdf1_nonneg _ _)
    · have hU_pos : 0 < symSurv f t := lt_of_le_of_ne (symSurv_nonneg f t) (Ne.symm hU0)
      have h0_pos : (0 : ℝ) ∈ {x : ℝ | 0 < symSurv f x} := by change 0 < symSurv f 0; rw [symSurv_zero]; exact zero_lt_one
      have hmono := hazardRate_monotoneOn hf h0_pos hU_pos ht
      rw [hα0] at hmono; unfold hazardRate at hmono; rw [ite_eq_right hU0] at hmono
      exact (le_div_iff₀ hU_pos).mp hmono
  have hpt_β : ∀ t : ℝ, 0 ≤ t → collisionFunc g * symSurv g t ≤ 2 * pdf1 (diffDensity g) t := fun t ht => by
    by_cases hV0 : symSurv g t = 0
    · rw [hV0, mul_zero]; exact mul_nonneg (by norm_num) (pdf1_nonneg _ _)
    · have hV_pos : 0 < symSurv g t := lt_of_le_of_ne (symSurv_nonneg g t) (Ne.symm hV0)
      have h0_pos : (0 : ℝ) ∈ {x : ℝ | 0 < symSurv g x} := by change 0 < symSurv g 0; rw [symSurv_zero]; exact zero_lt_one
      have hmono := hazardRate_monotoneOn hg h0_pos hV_pos ht
      rw [hβ0] at hmono; unfold hazardRate at hmono; rw [ite_eq_right hV0] at hmono
      exact (le_div_iff₀ hV_pos).mp hmono
  have ha1_lo : collisionFunc f ≤ a₁ := by
    dsimp only [a₁]; rw [le_div_iff₀ hH_pos]
    calc collisionFunc f * H = ∫ t in Ioi (0 : ℝ), collisionFunc f * (symSurv f t * symSurv g t) :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ t in Ioi (0 : ℝ), (2 * pdf1 (diffDensity f) t) * symSurv g t :=
          setIntegral_mono_on ((survivalOverlap_integrable hf).const_mul _) hint1 measurableSet_Ioi fun t ht => by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hpt_α t (show 0 < t from ht).le) (symSurv_nonneg g t)
  have ha2_lo : collisionFunc g ≤ a₂ := by
    dsimp only [a₂]; rw [le_div_iff₀ hH_pos]
    calc collisionFunc g * H = ∫ t in Ioi (0 : ℝ), collisionFunc g * (symSurv f t * symSurv g t) :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ t in Ioi (0 : ℝ), symSurv f t * (2 * pdf1 (diffDensity g) t) :=
          setIntegral_mono_on ((survivalOverlap_integrable hf).const_mul _) hint2 measurableSet_Ioi fun t ht => by
            have h1 := mul_le_mul_of_nonneg_left (hpt_β t (show 0 < t from ht).le) (symSurv_nonneg f t)
            linarith
  -- 3. Upper bounds `a₁ ≤ 1 / G_X` and `a₂ ≤ 1 / G_Y` via `chebyshev_assoc_opp`:
  -- Helper: given `f, g`, prove `(∫_0^∞ 2 f_{ΔX} V) / H ≤ 1 / G_X` by Chebyshev on `μ_X = G_X⁻¹ • U dλ`:
  have hupper_gen : ∀ (p q : Density 1) (hp : LogConcaveLineDensity p) (hq : LogConcaveLineDensity q),
      (∫ t in Ioi (0 : ℝ), (2 * pdf1 (diffDensity p) t) * symSurv q t) / survivalOverlap p q ≤ 1 / giniMean p := by
    intro p q hp hq
    obtain ⟨hUp_int, hUp_val⟩ := integral_symSurv_eq_giniMean hp
    have hHp := survivalOverlap_pos hp hq
    have hGp : 0 < giniMean p := by
      have hle : survivalOverlap p q ≤ giniMean p := by
        rw [← hUp_val]; exact setIntegral_mono_on (survivalOverlap_integrable hp) hUp_int measurableSet_Ioi fun t ht => by
          nlinarith [symSurv_nonneg p t, symSurv_le_one q (show 0 < t from ht).le]
      linarith
    -- Define the probability measure `μp = (volume.restrict (Ioi 0)).withDensity (fun t => ofReal (symSurv p t / G_p))`:
    set wp : ℝ → ℝ := fun t => symSurv p t / giniMean p
    set μp : Measure ℝ := (volume.restrict (Ioi (0 : ℝ))).withDensity (fun t => ENNReal.ofReal (wp t))
    have hwp_nn : ∀ t, 0 ≤ wp t := fun t => div_nonneg (symSurv_nonneg p t) hGp.le
    have hwp_meas : Measurable (fun t => ENNReal.ofReal (wp t)) :=
      ENNReal.measurable_ofReal.comp ((symSurv_antitone p).measurable.div_const _)
    haveI : IsProbabilityMeasure μp := ⟨by
      dsimp only [μp]
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal (hUp_int.div_const _) (Eventually.of_forall hwp_nn),
        integral_div, hUp_val, div_self hGp.ne', ENNReal.ofReal_one]⟩
    -- Notice `μp` is concentrated on `Ioi 0 ∩ {t | 0 < symSurv p t}`:
    have hsupp : ∀ᵐ t ∂μp, 0 < symSurv p t := by
      dsimp only [μp]; rw [ae_withDensity_iff hwp_meas]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ hne
      by_contra hle; push Not at hle
      have h0 : symSurv p t = 0 := le_antisymm hle (symSurv_nonneg p t)
      apply hne; dsimp only [wp]; rw [h0, zero_div, ENNReal.ofReal_zero]
    -- Extend `hazardRate p` to a monotone function on all of `ℝ` (equal to `hazardRate p` on `{0 < symSurv p}`):
    -- Actually, we can just apply `chebyshev_assoc_opp` to `φ` and `ψ` on `μp` where `φ t = hazardRate p t`
    -- on `{0 < symSurv p}`? Wait: `chebyshev_assoc_opp` requires `Monotone φ` on all of `ℝ` (or a.e.? Let's check!).
    -- Even better: define `φ t = if t < 0 then 0 else if 0 < symSurv p t then hazardRate p t else ⨆ s ∈ {x | 0 < symSurv p x}, hazardRate p s`?
    -- Wait: `hazardRate p` might be unbounded! Instead, restrict `μp`? No, we don't even need `chebyshev_assoc_opp` on all of `ℝ`:
    -- Direct 6-line double-integral proof of Chebyshev on `μp`!
    -- `∫∫ (α(s) - α(t)) * (V(s) - V(t)) d(μp × μp) ≤ 0` because for `μp × μp`-a.e. `(s, t)`, `s, t ∈ {0 < U}`!
    have hα_prod : ∀ᵐ x : ℝ × ℝ ∂(μp.prod μp), (hazardRate p x.1 - hazardRate p x.2) * (symSurv q x.1 - symSurv q x.2) ≤ 0 := by
      have h1 := Measure.quasiMeasurePreserving_fst (μ := μp) (ν := μp) |>.ae hsupp
      have h2 := Measure.quasiMeasurePreserving_snd (μ := μp) (ν := μp) |>.ae hsupp
      filter_upwards [h1, h2] with x hx1 hx2
      rcases le_total x.1 x.2 with hle | hle
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hazardRate_monotoneOn hp hx1 hx2 hle))
          (sub_nonneg.mpr (symSurv_antitone q hle))
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hazardRate_monotoneOn hp hx2 hx1 hle))
          (sub_nonpos.mpr (symSurv_antitone q hle))
    -- Integrability of `α`, `V`, `α * V` under `μp` (via `integral_withDensity_eq_integral_toReal_smul`):
    have hα_int_μp : Integrable (hazardRate p) μp := by
      dsimp only [μp]
      rw [integrable_withDensity_iff_integrable_smul₀' hwp_meas.aemeasurable (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have hcongr : (fun t => (ENNReal.ofReal (wp t)).toReal • hazardRate p t) =
          fun t => (2 * pdf1 (diffDensity p) t) / giniMean p := by
        funext t; rw [ENNReal.toReal_ofReal (hwp_nn t), smul_eq_mul]
        dsimp only [wp]; unfold hazardRate
        by_cases h0 : symSurv p t = 0
        · rw [h0, zero_div, zero_mul, pdf1_diffDensity_eq_zero_of_symSurv_eq_zero hp h0]; ring
        · rw [ite_eq_right h0]; field_simp [h0, hGp.ne']
      rw [hcongr]
      exact ((pdf1_integrable _).integrableOn.const_mul 2).div_const _
    have hV_int_μp : Integrable (symSurv q) μp := by
      dsimp only [μp]
      rw [integrable_withDensity_iff_integrable_smul₀' hwp_meas.aemeasurable (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have hcongr : (fun t => (ENNReal.ofReal (wp t)).toReal • symSurv q t) =
          fun t => (symSurv p t * symSurv q t) / giniMean p := by
        funext t; rw [ENNReal.toReal_ofReal (hwp_nn t), smul_eq_mul]; dsimp only [wp]; ring
      rw [hcongr]; exact (survivalOverlap_integrable hp).div_const _
    have hαV_int_μp : Integrable (fun t => hazardRate p t * symSurv q t) μp := by
      dsimp only [μp]
      rw [integrable_withDensity_iff_integrable_smul₀' hwp_meas.aemeasurable (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have hcongr : (fun t => (ENNReal.ofReal (wp t)).toReal • (hazardRate p t * symSurv q t)) =
          fun t => ((2 * pdf1 (diffDensity p) t) * symSurv q t) / giniMean p := by
        funext t; rw [ENNReal.toReal_ofReal (hwp_nn t), smul_eq_mul]
        dsimp only [wp]; unfold hazardRate
        by_cases h0 : symSurv p t = 0
        · rw [h0, zero_div, zero_mul, pdf1_diffDensity_eq_zero_of_symSurv_eq_zero hp h0]; ring
        · rw [ite_eq_right h0]; field_simp [h0, hGp.ne']
      rw [hcongr]
      have hint_pq : IntegrableOn (fun t => (2 * pdf1 (diffDensity p) t) * symSurv q t) (Ioi (0 : ℝ)) volume :=
        ((pdf1_integrable _).integrableOn.const_mul 2).mono'
          (((continuous_const.mul (continuous_pdf1_diffDensity hp)).aestronglyMeasurable).mul
            (symSurv_antitone q).measurable.aestronglyMeasurable) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pdf1_nonneg _ _)) (symSurv_nonneg q t))]
          nlinarith [pdf1_nonneg (diffDensity p) t, symSurv_le_one q (show 0 < t from ht).le])
      exact hint_pq.div_const _
    -- Evaluate `∫ (α(s) - α(t))(V(s) - V(t)) d(μp × μp) ≤ 0` ⇒ `∫ α V dμp ≤ (∫ α dμp)(∫ V dμp)`:
    have hcheb : ∫ t, hazardRate p t * symSurv q t ∂μp ≤ (∫ t, hazardRate p t ∂μp) * (∫ t, symSurv q t ∂μp) := by
      have h1 : Integrable (fun x : ℝ × ℝ => (hazardRate p x.1 * symSurv q x.1) * (1 : ℝ)) (μp.prod μp) :=
        hαV_int_μp.mul_prod (integrable_const 1)
      have h2 : Integrable (fun x : ℝ × ℝ => hazardRate p x.1 * symSurv q x.2) (μp.prod μp) :=
        hα_int_μp.mul_prod hV_int_μp
      have h3 : Integrable (fun x : ℝ × ℝ => symSurv q x.1 * hazardRate p x.2) (μp.prod μp) :=
        hV_int_μp.mul_prod hα_int_μp
      have h4 : Integrable (fun x : ℝ × ℝ => (1 : ℝ) * (hazardRate p x.2 * symSurv q x.2)) (μp.prod μp) :=
        (integrable_const 1).mul_prod hαV_int_μp
      have hexp : (fun x : ℝ × ℝ => (hazardRate p x.1 - hazardRate p x.2) * (symSurv q x.1 - symSurv q x.2)) =
          fun x => ((hazardRate p x.1 * symSurv q x.1) * 1 - hazardRate p x.1 * symSurv q x.2) -
            (symSurv q x.1 * hazardRate p x.2 - 1 * (hazardRate p x.2 * symSurv q x.2)) := by
        funext x; ring
      have h12 : Integrable (fun x : ℝ × ℝ => hazardRate p x.1 * symSurv q x.1 * 1 - hazardRate p x.1 * symSurv q x.2) (μp.prod μp) :=
        h1.sub h2
      have h34 : Integrable (fun x : ℝ × ℝ => symSurv q x.1 * hazardRate p x.2 - 1 * (hazardRate p x.2 * symSurv q x.2)) (μp.prod μp) :=
        h3.sub h4
      have hnonpos : ∫ x : ℝ × ℝ, (hazardRate p x.1 - hazardRate p x.2) * (symSurv q x.1 - symSurv q x.2) ∂(μp.prod μp) ≤ 0 :=
        integral_nonpos_of_ae hα_prod
      rw [hexp, integral_sub h12 h34, integral_sub h1 h2, integral_sub h3 h4,
        integral_prod_mul (f := fun t => hazardRate p t * symSurv q t) (g := fun _ => (1 : ℝ)),
        integral_prod_mul (hazardRate p) (symSurv q),
        integral_prod_mul (symSurv q) (hazardRate p),
        integral_prod_mul (f := fun _ => (1 : ℝ)) (g := fun t => hazardRate p t * symSurv q t)] at hnonpos
      simp only [integral_const, probReal_univ, one_smul, mul_one, one_mul] at hnonpos
      linarith
    -- Compute the 3 integrals under `μp`:
    have hI_α : ∫ t, hazardRate p t ∂μp = 1 / giniMean p := by
      dsimp only [μp]
      rw [integral_withDensity_eq_integral_toReal_smul₀ hwp_meas.aemeasurable (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have hcongr : (fun t => (ENNReal.ofReal (wp t)).toReal • hazardRate p t) =
          fun t => (2 * pdf1 (diffDensity p) t) / giniMean p := by
        funext t; rw [ENNReal.toReal_ofReal (hwp_nn t), smul_eq_mul]
        dsimp only [wp]; unfold hazardRate
        by_cases h0 : symSurv p t = 0
        · rw [h0, zero_div, zero_mul, pdf1_diffDensity_eq_zero_of_symSurv_eq_zero hp h0]; ring
        · rw [ite_eq_right h0]; field_simp [h0, hGp.ne']
      rw [hcongr, integral_div, integral_const_mul]
      have h1 : 2 * ∫ t in Ioi (0 : ℝ), pdf1 (diffDensity p) t = 1 := symSurv_zero p
      rw [h1]
    have hI_V : ∫ t, symSurv q t ∂μp = survivalOverlap p q / giniMean p := by
      dsimp only [μp]
      rw [integral_withDensity_eq_integral_toReal_smul₀ hwp_meas.aemeasurable (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have hcongr : (fun t => (ENNReal.ofReal (wp t)).toReal • symSurv q t) =
          fun t => (symSurv p t * symSurv q t) / giniMean p := by
        funext t; rw [ENNReal.toReal_ofReal (hwp_nn t), smul_eq_mul]; dsimp only [wp]; ring
      rw [hcongr, integral_div]; rfl
    have hI_αV : ∫ t, hazardRate p t * symSurv q t ∂μp =
        (∫ t in Ioi (0 : ℝ), (2 * pdf1 (diffDensity p) t) * symSurv q t) / giniMean p := by
      dsimp only [μp]
      rw [integral_withDensity_eq_integral_toReal_smul₀ hwp_meas.aemeasurable (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have hcongr : (fun t => (ENNReal.ofReal (wp t)).toReal • (hazardRate p t * symSurv q t)) =
          fun t => ((2 * pdf1 (diffDensity p) t) * symSurv q t) / giniMean p := by
        funext t; rw [ENNReal.toReal_ofReal (hwp_nn t), smul_eq_mul]
        dsimp only [wp]; unfold hazardRate
        by_cases h0 : symSurv p t = 0
        · rw [h0, zero_div, zero_mul, pdf1_diffDensity_eq_zero_of_symSurv_eq_zero hp h0]; ring
        · rw [ite_eq_right h0]; field_simp [h0, hGp.ne']
      rw [hcongr, integral_div]
    rw [hI_αV, hI_α, hI_V] at hcheb
    rw [div_le_iff₀ hHp]
    have hmul := mul_le_mul_of_nonneg_right hcheb hGp.le
    rw [div_mul_cancel₀ _ hGp.ne', mul_div_assoc', div_mul_cancel₀ _ hGp.ne'] at hmul
    simpa [mul_comm] using hmul
  have ha1_hi : a₁ ≤ 1 / giniMean f := hupper_gen f g hf hg
  have ha2_hi : a₂ ≤ 1 / giniMean g := by
    have h := hupper_gen g f hg hf
    have hcomm1 : (∫ t in Ioi (0 : ℝ), (2 * pdf1 (diffDensity g) t) * symSurv f t) =
        ∫ t in Ioi (0 : ℝ), symSurv f t * (2 * pdf1 (diffDensity g) t) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ => mul_comm _ _
    have hcomm2 : survivalOverlap g f = H :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ => mul_comm _ _
    rw [hcomm1, hcomm2] at h; exact h
  -- 4. Collision bound `H * a₁ * a₂ ≤ T_S` by Chebyshev on `ν = H⁻¹ • (U * V dλ)`:
  have hT_ge : H * a₁ * a₂ ≤ collisionFunc (Bridge.convDensity f g) := by
    rw [(sum_survival_identities hf hg).2]
    set wν : ℝ → ℝ := fun t => (symSurv f t * symSurv g t) / H
    set ν : Measure ℝ := (volume.restrict (Ioi (0 : ℝ))).withDensity (fun t => ENNReal.ofReal (wν t))
    have hwν_nn : ∀ t, 0 ≤ wν t := fun t => div_nonneg (mul_nonneg (symSurv_nonneg f t) (symSurv_nonneg g t)) hH_pos.le
    have hwν_meas : Measurable (fun t => ENNReal.ofReal (wν t)) :=
      ENNReal.measurable_ofReal.comp (((symSurv_antitone f).measurable.mul (symSurv_antitone g).measurable).div_const _)
    haveI : IsProbabilityMeasure ν := ⟨by
      dsimp only [ν]
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal ((survivalOverlap_integrable hf).div_const _) (Eventually.of_forall hwν_nn),
        integral_div, show ∫ t in Ioi (0 : ℝ), symSurv f t * symSurv g t = H from rfl,
        div_self hH_pos.ne', ENNReal.ofReal_one]⟩
    have hsupp : ∀ᵐ t ∂ν, 0 < symSurv f t ∧ 0 < symSurv g t := by
      dsimp only [ν]; rw [ae_withDensity_iff hwν_meas]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ hne
      constructor <;> (by_contra hle; push Not at hle; apply hne; dsimp only [wν])
      · rw [le_antisymm hle (symSurv_nonneg f t), zero_mul, zero_div, ENNReal.ofReal_zero]
      · rw [le_antisymm hle (symSurv_nonneg g t), mul_zero, zero_div, ENNReal.ofReal_zero]
    have hαβ_prod : ∀ᵐ x : ℝ × ℝ ∂(ν.prod ν), 0 ≤ (hazardRate f x.1 - hazardRate f x.2) * (hazardRate g x.1 - hazardRate g x.2) := by
      have h1 := Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν) |>.ae hsupp
      have h2 := Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν) |>.ae hsupp
      filter_upwards [h1, h2] with x hx1 hx2
      rcases le_total x.1 x.2 with hle | hle
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (hazardRate_monotoneOn hf hx1.1 hx2.1 hle))
          (sub_nonpos.mpr (hazardRate_monotoneOn hg hx1.2 hx2.2 hle))
      · exact mul_nonneg
          (sub_nonneg.mpr (hazardRate_monotoneOn hf hx2.1 hx1.1 hle))
          (sub_nonneg.mpr (hazardRate_monotoneOn hg hx2.2 hx1.2 hle))
    have hα_int_ν : Integrable (hazardRate f) ν := by
      dsimp only [ν]
      rw [integrable_withDensity_iff_integrable_smul₀' hwν_meas.aemeasurable (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have hcongr : (fun t => (ENNReal.ofReal (wν t)).toReal • hazardRate f t) =
          fun t => ((2 * pdf1 (diffDensity f) t) * symSurv g t) / H := by
        funext t; rw [ENNReal.toReal_ofReal (hwν_nn t), smul_eq_mul]
        dsimp only [wν]; unfold hazardRate
        by_cases h0 : symSurv f t = 0
        · rw [h0, zero_mul, zero_div, zero_mul, pdf1_diffDensity_eq_zero_of_symSurv_eq_zero hf h0]; ring
        · rw [ite_eq_right h0]; field_simp [h0, hH_pos.ne']
      rw [hcongr]; exact hint1.div_const _
    have hβ_int_ν : Integrable (hazardRate g) ν := by
      dsimp only [ν]
      rw [integrable_withDensity_iff_integrable_smul₀' hwν_meas.aemeasurable (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have hcongr : (fun t => (ENNReal.ofReal (wν t)).toReal • hazardRate g t) =
          fun t => (symSurv f t * (2 * pdf1 (diffDensity g) t)) / H := by
        funext t; rw [ENNReal.toReal_ofReal (hwν_nn t), smul_eq_mul]
        dsimp only [wν]; unfold hazardRate
        by_cases h0 : symSurv g t = 0
        · rw [h0, mul_zero, zero_div, zero_mul, pdf1_diffDensity_eq_zero_of_symSurv_eq_zero hg h0]; ring
        · rw [ite_eq_right h0]; field_simp [h0, hH_pos.ne']
      rw [hcongr]; exact hint2.div_const _
    have hαβ_int_ν : Integrable (fun t => hazardRate f t * hazardRate g t) ν := by
      dsimp only [ν]
      rw [integrable_withDensity_iff_integrable_smul₀' hwν_meas.aemeasurable (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have hcongr : (fun t => (ENNReal.ofReal (wν t)).toReal • (hazardRate f t * hazardRate g t)) =
          fun t => ((2 * pdf1 (diffDensity f) t) * (2 * pdf1 (diffDensity g) t)) / H := by
        funext t; rw [ENNReal.toReal_ofReal (hwν_nn t), smul_eq_mul]
        dsimp only [wν]; unfold hazardRate
        by_cases hf0 : symSurv f t = 0
        · rw [hf0, zero_mul, zero_div, zero_mul, pdf1_diffDensity_eq_zero_of_symSurv_eq_zero hf hf0]; ring
        · by_cases hg0 : symSurv g t = 0
          · rw [hg0, mul_zero, zero_div, zero_mul, pdf1_diffDensity_eq_zero_of_symSurv_eq_zero hg hg0]; ring
          · rw [ite_eq_right hf0, ite_eq_right hg0]; field_simp [hf0, hg0, hH_pos.ne']
      rw [hcongr]
      have hint_TS : IntegrableOn (fun t => (2 * pdf1 (diffDensity f) t) * (2 * pdf1 (diffDensity g) t)) (Ioi (0 : ℝ)) volume :=
        ((pdf1_integrable _).integrableOn.const_mul (4 * supPdf (diffDensity g))).mono'
          (((continuous_const.mul (continuous_pdf1_diffDensity hf)).mul
            (continuous_const.mul (continuous_pdf1_diffDensity hg))).aestronglyMeasurable) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pdf1_nonneg _ _)) (mul_nonneg (by norm_num) (pdf1_nonneg _ _)))]
          nlinarith [pdf1_le_supPdf hΔg t, pdf1_nonneg (diffDensity f) t])
      exact hint_TS.div_const _
    have hcheb : (∫ t, hazardRate f t ∂ν) * (∫ t, hazardRate g t ∂ν) ≤ ∫ t, hazardRate f t * hazardRate g t ∂ν := by
      have h1 : Integrable (fun x : ℝ × ℝ => (hazardRate f x.1 * hazardRate g x.1) * (1 : ℝ)) (ν.prod ν) :=
        hαβ_int_ν.mul_prod (integrable_const 1)
      have h2 : Integrable (fun x : ℝ × ℝ => hazardRate f x.1 * hazardRate g x.2) (ν.prod ν) :=
        hα_int_ν.mul_prod hβ_int_ν
      have h3 : Integrable (fun x : ℝ × ℝ => hazardRate g x.1 * hazardRate f x.2) (ν.prod ν) :=
        hβ_int_ν.mul_prod hα_int_ν
      have h4 : Integrable (fun x : ℝ × ℝ => (1 : ℝ) * (hazardRate f x.2 * hazardRate g x.2)) (ν.prod ν) :=
        (integrable_const 1).mul_prod hαβ_int_ν
      have hexp : (fun x : ℝ × ℝ => (hazardRate f x.1 - hazardRate f x.2) * (hazardRate g x.1 - hazardRate g x.2)) =
          fun x => ((hazardRate f x.1 * hazardRate g x.1) * 1 - hazardRate f x.1 * hazardRate g x.2) -
            (hazardRate g x.1 * hazardRate f x.2 - 1 * (hazardRate f x.2 * hazardRate g x.2)) := by
        funext x; ring
      have h12 : Integrable (fun x : ℝ × ℝ => hazardRate f x.1 * hazardRate g x.1 * 1 - hazardRate f x.1 * hazardRate g x.2) (ν.prod ν) :=
        h1.sub h2
      have h34 : Integrable (fun x : ℝ × ℝ => hazardRate g x.1 * hazardRate f x.2 - 1 * (hazardRate f x.2 * hazardRate g x.2)) (ν.prod ν) :=
        h3.sub h4
      have hnonneg : 0 ≤ ∫ x : ℝ × ℝ, (hazardRate f x.1 - hazardRate f x.2) * (hazardRate g x.1 - hazardRate g x.2) ∂(ν.prod ν) :=
        integral_nonneg_of_ae hαβ_prod
      rw [hexp, integral_sub h12 h34, integral_sub h1 h2, integral_sub h3 h4,
        integral_prod_mul (f := fun t => hazardRate f t * hazardRate g t) (g := fun _ => (1 : ℝ)),
        integral_prod_mul (hazardRate f) (hazardRate g),
        integral_prod_mul (hazardRate g) (hazardRate f),
        integral_prod_mul (f := fun _ => (1 : ℝ)) (g := fun t => hazardRate f t * hazardRate g t)] at hnonneg
      simp only [integral_const, probReal_univ, one_smul, mul_one, one_mul] at hnonneg
      linarith
    have hI_α : ∫ t, hazardRate f t ∂ν = a₁ := by
      dsimp only [ν, a₁]
      rw [integral_withDensity_eq_integral_toReal_smul₀ hwν_meas.aemeasurable (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have hcongr : (fun t => (ENNReal.ofReal (wν t)).toReal • hazardRate f t) =
          fun t => ((2 * pdf1 (diffDensity f) t) * symSurv g t) / H := by
        funext t; rw [ENNReal.toReal_ofReal (hwν_nn t), smul_eq_mul]
        dsimp only [wν]; unfold hazardRate
        by_cases h0 : symSurv f t = 0
        · rw [h0, zero_mul, zero_div, zero_mul, pdf1_diffDensity_eq_zero_of_symSurv_eq_zero hf h0]; ring
        · rw [ite_eq_right h0]; field_simp [h0, hH_pos.ne']
      rw [hcongr, integral_div]
    have hI_β : ∫ t, hazardRate g t ∂ν = a₂ := by
      dsimp only [ν, a₂]
      rw [integral_withDensity_eq_integral_toReal_smul₀ hwν_meas.aemeasurable (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have hcongr : (fun t => (ENNReal.ofReal (wν t)).toReal • hazardRate g t) =
          fun t => (symSurv f t * (2 * pdf1 (diffDensity g) t)) / H := by
        funext t; rw [ENNReal.toReal_ofReal (hwν_nn t), smul_eq_mul]
        dsimp only [wν]; unfold hazardRate
        by_cases h0 : symSurv g t = 0
        · rw [h0, mul_zero, zero_div, zero_mul, pdf1_diffDensity_eq_zero_of_symSurv_eq_zero hg h0]; ring
        · rw [ite_eq_right h0]; field_simp [h0, hH_pos.ne']
      rw [hcongr, integral_div]
    have hI_αβ : ∫ t, hazardRate f t * hazardRate g t ∂ν =
        (∫ t in Ioi (0 : ℝ), (2 * pdf1 (diffDensity f) t) * (2 * pdf1 (diffDensity g) t)) / H := by
      dsimp only [ν]
      rw [integral_withDensity_eq_integral_toReal_smul₀ hwν_meas.aemeasurable (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have hcongr : (fun t => (ENNReal.ofReal (wν t)).toReal • (hazardRate f t * hazardRate g t)) =
          fun t => ((2 * pdf1 (diffDensity f) t) * (2 * pdf1 (diffDensity g) t)) / H := by
        funext t; rw [ENNReal.toReal_ofReal (hwν_nn t), smul_eq_mul]
        dsimp only [wν]; unfold hazardRate
        by_cases hf0 : symSurv f t = 0
        · rw [hf0, zero_mul, zero_div, zero_mul, pdf1_diffDensity_eq_zero_of_symSurv_eq_zero hf hf0]; ring
        · by_cases hg0 : symSurv g t = 0
          · rw [hg0, mul_zero, zero_div, zero_mul, pdf1_diffDensity_eq_zero_of_symSurv_eq_zero hg hg0]; ring
          · rw [ite_eq_right hf0, ite_eq_right hg0]; field_simp [hf0, hg0, hH_pos.ne']
      rw [hcongr, integral_div]
    rw [hI_α, hI_β, hI_αβ] at hcheb
    have hmul := mul_le_mul_of_nonneg_left hcheb hH_pos.le
    rw [mul_div_cancel₀ _ hH_pos.ne'] at hmul
    linarith
  exact ⟨hsum, ha1_lo, ha1_hi, ha2_lo, ha2_hi, hT_ge⟩

end InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstant
