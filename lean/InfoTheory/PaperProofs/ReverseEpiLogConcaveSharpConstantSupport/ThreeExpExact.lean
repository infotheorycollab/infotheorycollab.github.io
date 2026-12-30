import InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstantSupport.KSumAsymptotics

/-!
# Proposition 3 (Part 2): Exact Three-Summand Alternating Exponential and Enclosure

This module establishes the closed form and certified rational enclosure in Proposition 3:
- `expIntOne z = ∫ w in Ioi z, exp (-w) / w`,
- `threeExpAlt = E₁ - E₂ + E₃` has density `(1/4) e^z` on `(-∞, 0]` and `(1/4)(2z+1) e^{-z}` on `(0, ∞)`,
- `diffEntropy threeExpAlt = 1 + log 4 - (√e / 2) E₁(1/2)`,
- `N(E₁ - E₂ + E₃) / (3 N(E₁)) = (16/3) exp(-√e E₁(1/2)) ∈ (2.1192, 2.1193)`,
- `ksumConstant k > 2.1192` for all `k ≥ 3`,
- `ksum_reverse_epi`: full summary of Proposition 3.
-/

open InfoTheory MeasureTheory Set Real Filter Topology

namespace InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstant

/-- The exponential integral `E₁(z) = ∫_z^∞ e^{-w} / w dw`. -/
noncomputable def expIntOne (z : ℝ) : ℝ :=
  ∫ w in Ioi z, Real.exp (-w) / w

/-- The three-summand alternating exponential sum `E₁ - E₂ + E₃`. -/
noncomputable def threeExpAlt : Density 1 :=
  Bridge.convDensity (Bridge.convDensity standardExponential reflectedExponential) standardExponential

lemma integrableOn_exp_neg_div_Ioi {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun w : ℝ => Real.exp (-w) / w) (Ioi z) volume := by
  refine ((integrableOn_exp_neg_Ioi z).div_const z).mono'
    (((Real.continuous_exp.comp continuous_neg).measurable.div measurable_id).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
  have hw0 : 0 < w := lt_trans hz hw
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le hw0.le)]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le hz (le_of_lt hw)

/-- Exact density of `E₁ - E₂ + E₃`: `(1/4) e^z` for `z ≤ 0` and `(1/4)(2z+1) e^{-z}` for `z > 0`. -/
theorem pdf1_threeExp_alt (z : ℝ) :
    pdf1 threeExpAlt z =
      if z ≤ 0 then (1 / 4 : ℝ) * Real.exp z
      else (1 / 4 : ℝ) * (2 * z + 1) * Real.exp (-z) := by
  unfold threeExpAlt pdf1
  rw [Bridge.convDensity_pdf_eq]
  have hlap : ∀ x : ℝ, (Bridge.convDensity standardExponential reflectedExponential).pdf (fun _ => x) =
      Real.exp (-|x|) / 2 := opposite_exponential_convolution_pdf
  simp_rw [hlap]
  have hexp_int_Iio : ∀ a : ℝ, ∫ x in Iio a, Real.exp (2 * x) = Real.exp (2 * a) / 2 := fun a => by
    rw [← integral_Iic_eq_integral_Iio]
    have h1 := integral_comp_neg_Ioi (c := -a) (f := fun u : ℝ => Real.exp (2 * u))
    rw [neg_neg] at h1
    rw [← h1]
    have h2 : ∫ u in Ioi (-a), Real.exp (2 * -u) = ∫ u in Ioi (-a), Real.exp (-2 * u) :=
      setIntegral_congr_fun measurableSet_Ioi fun u _ => by ring_nf
    rw [h2]
    have := integral_exp_mul_Ioi (a := (-2 : ℝ)) (by norm_num) (-a)
    simpa [neg_div, div_neg, neg_neg, mul_neg, neg_mul] using this
  by_cases hz : z ≤ 0
  · rw [if_pos hz]
    have hpt : (fun x : ℝ => Real.exp (-|x|) / 2 * standardExponential.pdf (fun _ => z - x)) =
        (Iio z).indicator (fun x => (Real.exp (-z) / 2) * Real.exp (2 * x)) := by
      funext x
      change Real.exp (-|x|) / 2 * (Ioi (0 : ℝ)).indicator (fun u => Real.exp (-u)) (z - x) = _
      by_cases hx : x < z
      · have hzx : z - x ∈ Ioi (0 : ℝ) := sub_pos.mpr hx
        rw [Set.indicator_of_mem (show x ∈ Iio z from hx), Set.indicator_of_mem hzx,
          abs_of_neg (lt_of_lt_of_le hx hz), neg_neg]
        have hexp : Real.exp x * Real.exp (-(z - x)) = Real.exp (-z) * Real.exp (2 * x) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        linarith [hexp]
      · have hzx : z - x ∉ Ioi (0 : ℝ) := by change ¬(0 < z - x); linarith
        rw [Set.indicator_of_notMem (show x ∉ Iio z from hx), Set.indicator_of_notMem hzx, mul_zero]
    rw [hpt, integral_indicator measurableSet_Iio, integral_const_mul, hexp_int_Iio z]
    have hexp : Real.exp (-z) * Real.exp (2 * z) = Real.exp z := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-z) / 2 * (Real.exp (2 * z) / 2)
        = (1 / 4 : ℝ) * (Real.exp (-z) * Real.exp (2 * z)) := by ring
      _ = (1 / 4 : ℝ) * Real.exp z := by rw [hexp]
  · rw [if_neg hz]
    have hz0 : 0 < z := lt_of_not_ge hz
    have hpt : (fun x : ℝ => Real.exp (-|x|) / 2 * standardExponential.pdf (fun _ => z - x)) =
        fun x => (Iio (0 : ℝ)).indicator (fun t => (Real.exp (-z) / 2) * Real.exp (2 * t)) x +
          (Ico (0 : ℝ) z).indicator (fun _ => Real.exp (-z) / 2) x := by
      funext x
      change Real.exp (-|x|) / 2 * (Ioi (0 : ℝ)).indicator (fun u => Real.exp (-u)) (z - x) = _
      by_cases hx0 : x < 0
      · have hzx : z - x ∈ Ioi (0 : ℝ) := by change 0 < z - x; linarith
        rw [Set.indicator_of_mem hzx, Set.indicator_of_mem (show x ∈ Iio (0 : ℝ) from hx0),
          Set.indicator_of_notMem (show x ∉ Ico (0 : ℝ) z from fun h => not_le.mpr hx0 h.1),
          add_zero, abs_of_neg hx0, neg_neg]
        have hexp : Real.exp x * Real.exp (-(z - x)) = Real.exp (-z) * Real.exp (2 * x) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        linarith [hexp]
      · push Not at hx0
        rw [Set.indicator_of_notMem (show x ∉ Iio (0 : ℝ) from not_lt.mpr hx0), zero_add]
        by_cases hxz : x < z
        · have hzx : z - x ∈ Ioi (0 : ℝ) := sub_pos.mpr hxz
          rw [Set.indicator_of_mem hzx, Set.indicator_of_mem (show x ∈ Ico (0 : ℝ) z from ⟨hx0, hxz⟩),
            abs_of_nonneg hx0]
          have hexp : Real.exp (-x) * Real.exp (-(z - x)) = Real.exp (-z) := by
            rw [← Real.exp_add]; congr 1; ring
          linarith [hexp]
        · have hzx : z - x ∉ Ioi (0 : ℝ) := by change ¬(0 < z - x); linarith
          rw [Set.indicator_of_notMem hzx, Set.indicator_of_notMem (show x ∉ Ico (0 : ℝ) z from fun h => hxz h.2), mul_zero]
    have hint1 : Integrable ((Iio (0 : ℝ)).indicator (fun t => (Real.exp (-z) / 2) * Real.exp (2 * t))) volume := by
      refine IntegrableOn.integrable_indicator ?_ measurableSet_Iio
      have h := (integrableOn_exp_mul_Ioi (a := (-2 : ℝ)) (by norm_num) 0).comp_neg
      have h' : IntegrableOn (fun t : ℝ => Real.exp (2 * t)) (Iio 0) volume := by
        refine (h.congr_fun (fun t _ => by ring_nf) (by simp)).mono_set ?_
        intro t ht; simp [Set.mem_Iio.mp ht]
      exact h'.const_mul _
    have hint2 : Integrable ((Ico (0 : ℝ) z).indicator (fun _ => Real.exp (-z) / 2)) volume :=
      (integrableOn_const (hs := measure_Ico_lt_top.ne)).integrable_indicator measurableSet_Ico
    rw [hpt, integral_add hint1 hint2, integral_indicator measurableSet_Iio, integral_indicator measurableSet_Ico,
      integral_const_mul, hexp_int_Iio 0, setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le hz0.le]
    simp only [mul_zero, Real.exp_zero, sub_zero]
    ring

/-- Exact differential entropy of `E₁ - E₂ + E₃`:
`h(E₁ - E₂ + E₃) = 1 + log 4 - (√e / 2) E₁(1/2)`. -/
theorem diffEntropy_threeExp_alt :
    diffEntropy threeExpAlt = 1 + Real.log 4 - Real.sqrt (Real.exp 1) / 2 * expIntOne (1 / 2) := by
  rw [diffEntropy_eq_integral_pdf1]
  have hxm_int : ∀ m : ℕ, IntegrableOn (fun x : ℝ => x ^ m * Real.exp (-x)) (Ioi (0 : ℝ)) volume := fun m => by
    have h := Real.GammaIntegral_convergent (s := (m : ℝ) + 1) (by positivity)
    refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [Real.rpow_natCast, add_sub_cancel_right]; ring
  have hxm_val : ∀ m : ℕ, ∫ x in Ioi (0 : ℝ), x ^ m * Real.exp (-x) = (m.factorial : ℝ) := fun m => by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (m : ℝ) + 1) (r := 1) (by positivity) (by norm_num)
    rw [Real.Gamma_nat_eq_factorial m, div_self one_ne_zero, Real.one_rpow, one_mul] at h
    refine (setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_).trans h
    simp only [one_mul, add_sub_cancel_right, Real.rpow_natCast]
  -- Split `ℝ = Iic 0 ∪ Ioi 0`:
  have hlc : LogConcaveLineDensity threeExpAlt :=
    logConcave_conv (logConcave_conv logConcaveLineDensity_standardExponential logConcaveLineDensity_reflectedExponential)
      logConcaveLineDensity_standardExponential
  have htot_int : Integrable (fun x : ℝ => if pdf1 threeExpAlt x ≤ 0 then 0 else -pdf1 threeExpAlt x * Real.log (pdf1 threeExpAlt x)) volume :=
    logConcave_entropy_integrable hlc
  have hsplit : (∫ x in Iic (0 : ℝ), if pdf1 threeExpAlt x ≤ 0 then 0 else -pdf1 threeExpAlt x * Real.log (pdf1 threeExpAlt x)) +
      (∫ x in Ioi (0 : ℝ), if pdf1 threeExpAlt x ≤ 0 then 0 else -pdf1 threeExpAlt x * Real.log (pdf1 threeExpAlt x)) =
      ∫ x : ℝ, if pdf1 threeExpAlt x ≤ 0 then 0 else -pdf1 threeExpAlt x * Real.log (pdf1 threeExpAlt x) := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi htot_int.integrableOn htot_int.integrableOn,
      Set.Iic_union_Ioi, setIntegral_univ]
  rw [← hsplit]
  -- Left half `Iic 0`: `(1/4) log 4 + 1/4`:
  have hleft : (∫ x in Iic (0 : ℝ), if pdf1 threeExpAlt x ≤ 0 then 0 else -pdf1 threeExpAlt x * Real.log (pdf1 threeExpAlt x)) =
      (1 / 4 : ℝ) * Real.log 4 + 1 / 4 := by
    have h1 : (∫ x in Iic (0 : ℝ), if pdf1 threeExpAlt x ≤ 0 then 0 else -pdf1 threeExpAlt x * Real.log (pdf1 threeExpAlt x)) =
        ∫ x in Iio (0 : ℝ), ((1 / 4 : ℝ) * Real.log 4 * Real.exp x - (1 / 4 : ℝ) * (x * Real.exp x)) := by
      rw [integral_Iic_eq_integral_Iio]
      refine setIntegral_congr_fun measurableSet_Iio fun x hx => ?_
      have hx0 : x ≤ 0 := le_of_lt hx
      rw [pdf1_threeExp_alt x, if_pos hx0]
      have hpos : 0 < (1 / 4 : ℝ) * Real.exp x := by positivity
      rw [if_neg (not_le.mpr hpos), Real.log_mul (by norm_num) (Real.exp_ne_zero _),
        Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub, Real.log_exp]
      ring
    rw [h1]
    have hneg := integral_comp_neg_Ioi (c := (0 : ℝ))
      (f := fun u : ℝ => (1 / 4 : ℝ) * Real.log 4 * Real.exp u - (1 / 4 : ℝ) * (u * Real.exp u))
    rw [neg_zero] at hneg
    rw [← integral_Iic_eq_integral_Iio, ← hneg]
    have h2 : (∫ x in Ioi (0 : ℝ), ((1 / 4 : ℝ) * Real.log 4 * Real.exp (-x) - (1 / 4 : ℝ) * (-x * Real.exp (-x)))) =
        ∫ u in Ioi (0 : ℝ), ((1 / 4 : ℝ) * Real.log 4 * Real.exp (-u) + (1 / 4 : ℝ) * (u * Real.exp (-u))) :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
    rw [h2]
    have hi0 : IntegrableOn (fun u : ℝ => (1 / 4 : ℝ) * Real.log 4 * Real.exp (-u)) (Ioi 0) volume :=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    have hi1 : IntegrableOn (fun u : ℝ => (1 / 4 : ℝ) * (u * Real.exp (-u))) (Ioi 0) volume :=
      ((hxm_int 1).congr_fun (fun u _ => by simp) measurableSet_Ioi).const_mul _
    rw [integral_add hi0 hi1, integral_const_mul, integral_const_mul, integral_exp_neg_Ioi_zero]
    have hx1 : ∫ u in Ioi (0 : ℝ), u * Real.exp (-u) = 1 := by
      simpa using hxm_val 1
    rw [hx1]; ring
  -- Key integral `I = ∫_{Ioi 0} (2z+1) e^{-z} log(2z+1) = 2 + 2 √e E₁(1/2)` via FTC on `F(z) = -(2z+3) e^{-z} log(2z+1)`:
  have hI_int : IntegrableOn (fun z : ℝ => (2 * z + 1) * Real.exp (-z) * Real.log (2 * z + 1)) (Ioi 0) volume := by
    have hdom : IntegrableOn (fun z : ℝ => 4 * (z ^ 2 * Real.exp (-z)) + 2 * (z * Real.exp (-z))) (Ioi 0) volume :=
      ((hxm_int 2).const_mul 4).add (((hxm_int 1).congr_fun (fun z _ => by simp) measurableSet_Ioi).const_mul 2)
    refine hdom.mono'
      (((((continuous_const.mul continuous_id).add continuous_const).mul
        (Real.continuous_exp.comp continuous_neg)).measurable.mul
        (Real.measurable_log.comp ((continuous_const.mul continuous_id).add continuous_const).measurable)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hz0 : 0 < z := hz
    have h2z1 : 1 < 2 * z + 1 := by linarith
    have hlog_nn : 0 ≤ Real.log (2 * z + 1) := Real.log_nonneg h2z1.le
    have hlog_le : Real.log (2 * z + 1) ≤ 2 * z := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 2 * z + 1 by linarith)]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le) hlog_nn)]
    have hle : (2 * z + 1) * Real.exp (-z) * Real.log (2 * z + 1) ≤ (2 * z + 1) * Real.exp (-z) * (2 * z) :=
      mul_le_mul_of_nonneg_left hlog_le (mul_nonneg (by linarith) (Real.exp_pos _).le)
    linarith [hle]
  have hfrac_int : IntegrableOn (fun z : ℝ => Real.exp (-z) / (2 * z + 1)) (Ioi 0) volume := by
    refine (integrableOn_exp_neg_Ioi 0).mono'
      (((Real.continuous_exp.comp continuous_neg).measurable.div
        ((continuous_const.mul continuous_id).add continuous_const).measurable).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hz0 : 0 < z := hz
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le (by linarith))]
    exact div_le_self (Real.exp_pos _).le (by linarith)
  have hfrac_eq : ∫ z in Ioi (0 : ℝ), Real.exp (-z) / (2 * z + 1) =
      (Real.sqrt (Real.exp 1) / 2) * expIntOne (1 / 2) := by
    unfold expIntOne
    have hshift : ∫ z in Ioi (0 : ℝ), Real.exp (-(z + 1 / 2)) / (z + 1 / 2) =
        ∫ w in Ioi (1 / 2 : ℝ), Real.exp (-w) / w := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
        ← integral_add_right_eq_self (μ := volume) ((Ioi (1 / 2 : ℝ)).indicator (fun w => Real.exp (-w) / w)) (1 / 2)]
      congr 1; funext z
      by_cases hz : 0 < z
      · rw [Set.indicator_of_mem (show z ∈ Ioi (0 : ℝ) from hz),
          Set.indicator_of_mem (show z + 1 / 2 ∈ Ioi (1 / 2 : ℝ) by change (1 / 2 : ℝ) < z + 1 / 2; linarith)]
      · rw [Set.indicator_of_notMem (show z ∉ Ioi (0 : ℝ) from hz),
          Set.indicator_of_notMem (show z + 1 / 2 ∉ Ioi (1 / 2 : ℝ) by change ¬((1 / 2 : ℝ) < z + 1 / 2); linarith)]
    rw [← hshift, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
    have hz0 : 0 < z := hz
    have hsq : Real.sqrt (Real.exp 1) = Real.exp (1 / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; norm_num
    rw [hsq]
    have hexp : Real.exp (1 / 2) * Real.exp (-(z + 1 / 2)) = Real.exp (-z) := by
      rw [← Real.exp_add]; congr 1; ring
    have hden : 2 * (z + 1 / 2) = 2 * z + 1 := by ring
    calc Real.exp (-z) / (2 * z + 1)
        = (Real.exp (1 / 2) * Real.exp (-(z + 1 / 2))) / (2 * (z + 1 / 2)) := by rw [hexp, hden]
      _ = Real.exp (1 / 2) / 2 * (Real.exp (-(z + 1 / 2)) / (z + 1 / 2)) := by
          field_simp [(by linarith : z + 1 / 2 ≠ 0)]
  have hI_val : ∫ z in Ioi (0 : ℝ), (2 * z + 1) * Real.exp (-z) * Real.log (2 * z + 1) =
      2 + 2 * Real.sqrt (Real.exp 1) * expIntOne (1 / 2) := by
    set F : ℝ → ℝ := fun z => -(2 * z + 3) * Real.exp (-z) * Real.log (2 * z + 1)
    have hF_deriv : ∀ z ∈ Ioi (0 : ℝ), HasDerivAt F
        ((2 * z + 1) * Real.exp (-z) * Real.log (2 * z + 1) - 2 * Real.exp (-z) -
          4 * (Real.exp (-z) / (2 * z + 1))) z := fun z hz => by
      have hz0 : 0 < z := hz
      have h2z1 : 2 * z + 1 ≠ 0 := by linarith
      have h1 : HasDerivAt (fun t : ℝ => -(2 * t + 3)) (-2) z := by
        have h' : HasDerivAt (fun t : ℝ => -2 * t - 3) (-2) z := by
          simpa using ((hasDerivAt_id z).const_mul (-2)).sub_const 3
        refine h'.congr_of_eventuallyEq (Eventually.of_forall fun t => by ring)
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-z)) z := by
        simpa using (hasDerivAt_id z).neg.exp
      have h3 : HasDerivAt (fun t : ℝ => Real.log (2 * t + 1)) (2 / (2 * z + 1)) z := by
        have := (((hasDerivAt_id z).const_mul 2).add_const 1).log h2z1
        simpa using this
      refine ((h1.mul h2).mul h3).congr_deriv ?_
      simp only [Pi.mul_apply]; field_simp [h2z1]; ring
    have hF_cont : ContinuousWithinAt F (Ici 0) 0 := by
      have hcont : ContinuousAt F 0 := by
        refine ((((continuousAt_const.mul continuousAt_id).add continuousAt_const).neg).mul
          (Real.continuous_exp.continuousAt.comp continuousAt_id.neg)).mul ?_
        exact (Real.continuousAt_log (by norm_num)).comp ((continuousAt_const.mul continuousAt_id).add continuousAt_const)
      exact hcont.continuousWithinAt
    have hF_inf : Tendsto F atTop (𝓝 0) := by
      have hdom : Tendsto (fun z : ℝ => 6 * (z ^ 2 * Real.exp (-z)) + 6 * (z * Real.exp (-z))) atTop (𝓝 0) := by
        have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul 6
        have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul 6
        simpa using h2.add h1
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
      have hz0 : 0 < z := by linarith
      have hlog_nn : 0 ≤ Real.log (2 * z + 1) := Real.log_nonneg (by linarith)
      have hlog_le : Real.log (2 * z + 1) ≤ 2 * z := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < 2 * z + 1 by linarith)]
      rw [Real.norm_eq_abs]
      have hF_neg : F z = -((2 * z + 3) * Real.exp (-z) * Real.log (2 * z + 1)) := by dsimp only [F]; ring
      rw [hF_neg, abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le) hlog_nn)]
      have h1 : (2 * z + 3) * Real.exp (-z) * Real.log (2 * z + 1) ≤ (2 * z + 3) * Real.exp (-z) * (2 * z) :=
        mul_le_mul_of_nonneg_left hlog_le (mul_nonneg (by linarith) (Real.exp_pos _).le)
      nlinarith [Real.exp_pos (-z)]
    have h12 : IntegrableOn (fun z : ℝ => (2 * z + 1) * Real.exp (-z) * Real.log (2 * z + 1) - 2 * Real.exp (-z)) (Ioi 0) volume :=
      hI_int.sub ((integrableOn_exp_neg_Ioi 0).const_mul 2)
    have hint_diff : IntegrableOn (fun z : ℝ => (2 * z + 1) * Real.exp (-z) * Real.log (2 * z + 1) -
        2 * Real.exp (-z) - 4 * (Real.exp (-z) / (2 * z + 1))) (Ioi 0) volume :=
      h12.sub (hfrac_int.const_mul 4)
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hF_cont hF_deriv hint_diff hF_inf
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, sub_zero,
      integral_sub h12 (hfrac_int.const_mul 4),
      integral_sub hI_int ((integrableOn_exp_neg_Ioi 0).const_mul 2),
      integral_const_mul, integral_const_mul, integral_exp_neg_Ioi_zero, hfrac_eq] at hftc
    linarith
  -- Right half `Ioi 0`: `(3/4) log 4 + 5/4 - (1/4) I`:
  have hright : (∫ x in Ioi (0 : ℝ), if pdf1 threeExpAlt x ≤ 0 then 0 else -pdf1 threeExpAlt x * Real.log (pdf1 threeExpAlt x)) =
      (3 / 4 : ℝ) * Real.log 4 + 5 / 4 - (1 / 4 : ℝ) * (2 + 2 * Real.sqrt (Real.exp 1) * expIntOne (1 / 2)) := by
    have h1 : (∫ x in Ioi (0 : ℝ), if pdf1 threeExpAlt x ≤ 0 then 0 else -pdf1 threeExpAlt x * Real.log (pdf1 threeExpAlt x)) =
        ∫ z in Ioi (0 : ℝ), (((1 / 4 : ℝ) * Real.log 4 * (2 * (z * Real.exp (-z)) + Real.exp (-z)) +
          (1 / 4 : ℝ) * (2 * (z ^ 2 * Real.exp (-z)) + z * Real.exp (-z))) -
          (1 / 4 : ℝ) * ((2 * z + 1) * Real.exp (-z) * Real.log (2 * z + 1))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
      have hz0 : 0 < z := hz
      rw [pdf1_threeExp_alt z, if_neg (not_le.mpr hz0)]
      have hpos : 0 < (1 / 4 : ℝ) * (2 * z + 1) * Real.exp (-z) := by positivity
      rw [if_neg (not_le.mpr hpos), Real.log_mul (by positivity) (Real.exp_ne_zero _),
        Real.log_mul (by norm_num) (by linarith), Real.log_div one_ne_zero (by norm_num),
        Real.log_one, zero_sub, Real.log_exp]
      ring
    rw [h1]
    have hi1 : IntegrableOn (fun z : ℝ => z * Real.exp (-z)) (Ioi 0) volume :=
      (hxm_int 1).congr_fun (fun z _ => by simp) measurableSet_Ioi
    have hi2 : IntegrableOn (fun z : ℝ => z ^ 2 * Real.exp (-z)) (Ioi 0) volume := hxm_int 2
    have hA : IntegrableOn (fun z : ℝ => (1 / 4 : ℝ) * Real.log 4 * (2 * (z * Real.exp (-z)) + Real.exp (-z))) (Ioi 0) volume :=
      ((hi1.const_mul 2).add (integrableOn_exp_neg_Ioi 0)).const_mul _
    have hB : IntegrableOn (fun z : ℝ => (1 / 4 : ℝ) * (2 * (z ^ 2 * Real.exp (-z)) + z * Real.exp (-z))) (Ioi 0) volume :=
      ((hi2.const_mul 2).add hi1).const_mul _
    have hAB : IntegrableOn (fun z : ℝ => (1 / 4 : ℝ) * Real.log 4 * (2 * (z * Real.exp (-z)) + Real.exp (-z)) +
        (1 / 4 : ℝ) * (2 * (z ^ 2 * Real.exp (-z)) + z * Real.exp (-z))) (Ioi 0) volume := hA.add hB
    rw [integral_sub hAB (hI_int.const_mul _), integral_add hA hB,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_add (hi1.const_mul 2) (integrableOn_exp_neg_Ioi 0),
      integral_add (hi2.const_mul 2) hi1,
      integral_const_mul, integral_const_mul, integral_exp_neg_Ioi_zero, hI_val]
    have hv1 : ∫ z in Ioi (0 : ℝ), z * Real.exp (-z) = 1 := by simpa using hxm_val 1
    have hv2 : ∫ z in Ioi (0 : ℝ), z ^ 2 * Real.exp (-z) = 2 := by simpa [Nat.factorial] using hxm_val 2
    rw [hv1, hv2]; ring
  rw [hleft, hright]; ring

/-- Closed-form ratio for `E₁ - E₂ + E₃`:
`N(E₁ - E₂ + E₃) / (3 N(E₁)) = (16/3) exp(-√e E₁(1/2))`. -/
theorem threeExp_alt_ratio :
    entropyPower threeExpAlt / (3 * entropyPower standardExponential) =
      (16 / 3 : ℝ) * Real.exp (-Real.sqrt (Real.exp 1) * expIntOne (1 / 2)) := by
  unfold entropyPower; simp only [Nat.cast_one, div_one, diffEntropy_threeExp_alt, diffEntropy_standardExponential]
  have h2pie : 2 * Real.pi * Real.exp 1 ≠ 0 := by positivity
  have h1 : 2 * (1 + Real.log 4 - Real.sqrt (Real.exp 1) / 2 * expIntOne (1 / 2)) =
      2 + Real.log 16 + (-Real.sqrt (Real.exp 1) * expIntOne (1 / 2)) := by
    have hlog16 : Real.log (16 : ℝ) = 2 * Real.log 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  rw [h1, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 16)]
  have hexp2 : Real.exp (2 * 1) = Real.exp 2 := by ring_nf
  rw [hexp2]
  field_simp [h2pie, Real.exp_ne_zero 2]

/-! ### Certified rational enclosure for `(16/3) exp(-√e E₁(1/2)) ∈ (2.1192, 2.1193)` -/

/-- 7-term Taylor lower bound for `exp t` on `[0, 1]`. -/
private noncomputable def taylorExpLo (t : ℝ) : ℝ :=
  1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 720

/-- 7-term Taylor upper bound for `exp t` on `[0, 1]`. -/
private noncomputable def taylorExpHi (t : ℝ) : ℝ :=
  taylorExpLo t + t ^ 7 / 2520

private lemma taylorExp_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    taylorExpLo t ≤ Real.exp t ∧ Real.exp t ≤ taylorExpHi t := by
  have hlo : taylorExpLo t ≤ Real.exp t := by
    have h := Real.sum_le_exp_of_nonneg ht0 7
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at h
    unfold taylorExpLo; linarith
  have hhi : Real.exp t ≤ taylorExpHi t := by
    have h := Real.exp_bound (x := t) (n := 7) (by rw [abs_of_nonneg ht0]; exact ht1) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at h
    rw [abs_of_nonneg ht0] at h
    have hle := (abs_le.mp h).2
    unfold taylorExpHi taylorExpLo
    have hrem : t ^ 7 * ((7 : ℝ) + 1) / (5040 * 7) ≤ t ^ 7 / 2520 := by
      have : t ^ 7 ≥ 0 := pow_nonneg ht0 7
      nlinarith
    linarith
  exact ⟨hlo, hhi⟩

private lemma exp_neg_div32 (w rlo rhi lo hi : ℝ)
    (hw0 : 0 ≤ w) (hw12 : w ≤ 12) (hrlo_nn : 0 ≤ rlo)
    (hrlo : rlo ≤ taylorExpLo (w / 32))
    (hrhi : taylorExpHi (w / 32) ≤ rhi)
    (hlo : lo * rhi ^ 32 ≤ 1)
    (hhi : 1 ≤ hi * rlo ^ 32) :
    lo ≤ Real.exp (-w) ∧ Real.exp (-w) ≤ hi := by
  have ht0 : 0 ≤ w / 32 := by linarith
  have ht1 : w / 32 ≤ 1 := by linarith
  obtain ⟨h1, h2⟩ := taylorExp_bounds ht0 ht1
  have hexp_eq : Real.exp w = Real.exp (w / 32) ^ 32 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hpow_lo : rlo ^ 32 ≤ Real.exp w := by
    rw [hexp_eq]; exact pow_le_pow_left₀ hrlo_nn (hrlo.trans h1) 32
  have hpow_hi : Real.exp w ≤ rhi ^ 32 := by
    rw [hexp_eq]; exact pow_le_pow_left₀ (Real.exp_pos _).le (h2.trans hrhi) 32
  have hlo' : lo ≤ Real.exp (-w) := by
    by_cases hlo_pos : 0 ≤ lo
    · refine le_of_mul_le_mul_right ?_ (Real.exp_pos w)
      calc lo * Real.exp w ≤ lo * rhi ^ 32 := mul_le_mul_of_nonneg_left hpow_hi hlo_pos
        _ ≤ 1 := hlo
        _ = Real.exp (-w) * Real.exp w := by rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero w)]
    · exact le_trans (le_of_not_ge hlo_pos) (Real.exp_pos _).le
  have hhi' : Real.exp (-w) ≤ hi := by
    have hhi_nn : 0 ≤ hi := by
      by_contra h; push Not at h
      have h32 : 0 ≤ rlo ^ 32 := pow_nonneg hrlo_nn 32
      nlinarith
    refine le_of_mul_le_mul_right ?_ (Real.exp_pos w)
    calc Real.exp (-w) * Real.exp w = 1 := by rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero w)]
      _ ≤ hi * rlo ^ 32 := hhi
      _ ≤ hi * Real.exp w := mul_le_mul_of_nonneg_left hpow_lo hhi_nn
  exact ⟨hlo', hhi'⟩

/-- Fourth derivative of `g(w) = exp (-w) / w` is `e^{-w}(1/w + 4/w^2 + 12/w^3 + 24/w^4 + 24/w^5)`. -/
private noncomputable def gE1 (w : ℝ) : ℝ := Real.exp (-w) / w
private noncomputable def gE1_1 (w : ℝ) : ℝ := -Real.exp (-w) * (1 / w + 1 / w ^ 2)
private noncomputable def gE1_2 (w : ℝ) : ℝ := Real.exp (-w) * (1 / w + 2 / w ^ 2 + 2 / w ^ 3)
private noncomputable def gE1_3 (w : ℝ) : ℝ := -Real.exp (-w) * (1 / w + 3 / w ^ 2 + 6 / w ^ 3 + 6 / w ^ 4)
private noncomputable def gE1_4 (w : ℝ) : ℝ := Real.exp (-w) * (1 / w + 4 / w ^ 2 + 12 / w ^ 3 + 24 / w ^ 4 + 24 / w ^ 5)

private lemma hasDerivAt_gE1 {w : ℝ} (hw : 0 < w) : HasDerivAt gE1 (gE1_1 w) w := by
  have h1 : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-w)) w := by simpa using (hasDerivAt_id w).neg.exp
  refine (h1.div (hasDerivAt_id w) hw.ne').congr_deriv ?_
  unfold gE1_1; dsimp only [id_eq]; field_simp [hw.ne']; ring

private lemma hasDerivAt_gE1_1 {w : ℝ} (hw : 0 < w) : HasDerivAt gE1_1 (gE1_2 w) w := by
  have h1 : HasDerivAt (fun t => -Real.exp (-t)) (Real.exp (-w)) w := by
    have := (hasDerivAt_id w).neg.exp.neg
    simpa [Pi.neg_def] using this
  have h2 : HasDerivAt (fun t : ℝ => 1 / t + 1 / t ^ 2) (-1 / w ^ 2 - 2 / w ^ 3) w := by
    have ha := (hasDerivAt_const w (1 : ℝ)).div (hasDerivAt_id w) hw.ne'
    have hb := (hasDerivAt_const w (1 : ℝ)).div (hasDerivAt_pow 2 w) (pow_ne_zero 2 hw.ne')
    refine (ha.add hb).congr_deriv ?_; dsimp only [id_eq]; field_simp [hw.ne']; ring
  refine (h1.mul h2).congr_deriv ?_
  unfold gE1_2; field_simp [hw.ne']; ring

private lemma hasDerivAt_gE1_2 {w : ℝ} (hw : 0 < w) : HasDerivAt gE1_2 (gE1_3 w) w := by
  have h1 : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-w)) w := by simpa using (hasDerivAt_id w).neg.exp
  have h2 : HasDerivAt (fun t : ℝ => 1 / t + 2 / t ^ 2 + 2 / t ^ 3) (-1 / w ^ 2 - 4 / w ^ 3 - 6 / w ^ 4) w := by
    have ha := (hasDerivAt_const w (1 : ℝ)).div (hasDerivAt_id w) hw.ne'
    have hb := (hasDerivAt_const w (2 : ℝ)).div (hasDerivAt_pow 2 w) (pow_ne_zero 2 hw.ne')
    have hc := (hasDerivAt_const w (2 : ℝ)).div (hasDerivAt_pow 3 w) (pow_ne_zero 3 hw.ne')
    refine ((ha.add hb).add hc).congr_deriv ?_; dsimp only [id_eq]; field_simp [hw.ne']; ring
  refine (h1.mul h2).congr_deriv ?_
  unfold gE1_3; field_simp [hw.ne']; ring

private lemma hasDerivAt_gE1_3 {w : ℝ} (hw : 0 < w) : HasDerivAt gE1_3 (gE1_4 w) w := by
  have h1 : HasDerivAt (fun t => -Real.exp (-t)) (Real.exp (-w)) w := by
    have := (hasDerivAt_id w).neg.exp.neg
    simpa [Pi.neg_def] using this
  have h2 : HasDerivAt (fun t : ℝ => 1 / t + 3 / t ^ 2 + 6 / t ^ 3 + 6 / t ^ 4)
      (-1 / w ^ 2 - 6 / w ^ 3 - 18 / w ^ 4 - 24 / w ^ 5) w := by
    have ha := (hasDerivAt_const w (1 : ℝ)).div (hasDerivAt_id w) hw.ne'
    have hb := (hasDerivAt_const w (3 : ℝ)).div (hasDerivAt_pow 2 w) (pow_ne_zero 2 hw.ne')
    have hc := (hasDerivAt_const w (6 : ℝ)).div (hasDerivAt_pow 3 w) (pow_ne_zero 3 hw.ne')
    have hd := (hasDerivAt_const w (6 : ℝ)).div (hasDerivAt_pow 4 w) (pow_ne_zero 4 hw.ne')
    refine (((ha.add hb).add hc).add hd).congr_deriv ?_; dsimp only [id_eq]; field_simp [hw.ne']; ring
  refine (h1.mul h2).congr_deriv ?_
  unfold gE1_4; field_simp [hw.ne']; ring

set_option maxHeartbeats 800000 in
/-- Simpson's rule on `[a, b]` for `gE1(w) = exp(-w)/w`:
`0 ≤ ((b - a)/6)(g(a) + 4g(m) + g(b)) - ∫_{Ioc a b} g ≤ ((b - a)^5 / 2880) g^{(4)}(a)`. -/
private lemma simpson_gE1_bounds {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ((b - a) / 6) * (gE1 a + 4 * gE1 ((a + b) / 2) + gE1 b) - ((b - a) ^ 5 / 2880) * gE1_4 a ≤
      ∫ w in Ioc a b, gE1 w ∧
    ∫ w in Ioc a b, gE1 w ≤
      ((b - a) / 6) * (gE1 a + 4 * gE1 ((a + b) / 2) + gE1 b) := by
  set m := (a + b) / 2
  set h := (b - a) / 2
  have hh : 0 < h := by dsimp only [h]; linarith
  have hm_sub : m - h = a := by dsimp only [m, h]; ring
  have hm_add : m + h = b := by dsimp only [m, h]; ring
  -- Peano kernel `P(u) = (h - u)^3 * (h + 3u) / 72` and even sum `F(u) = g(m+u) + g(m-u)`:
  set P : ℝ → ℝ := fun u => (h - u) ^ 3 * (h + 3 * u) / 72
  set P1 : ℝ → ℝ := fun u => -u * (h - u) ^ 2 / 6
  set P2 : ℝ → ℝ := fun u => (h - u) * (3 * u - h) / 6
  set P3 : ℝ → ℝ := fun u => 2 * h / 3 - u
  set F : ℝ → ℝ := fun u => gE1 (m + u) + gE1 (m - u)
  set F1 : ℝ → ℝ := fun u => gE1_1 (m + u) - gE1_1 (m - u)
  set F2 : ℝ → ℝ := fun u => gE1_2 (m + u) + gE1_2 (m - u)
  set F3 : ℝ → ℝ := fun u => gE1_3 (m + u) - gE1_3 (m - u)
  set F4 : ℝ → ℝ := fun u => gE1_4 (m + u) + gE1_4 (m - u)
  set H : ℝ → ℝ := fun u => P3 u * F u - P2 u * F1 u + P1 u * F2 u - P u * F3 u
  have hH_deriv : ∀ u ∈ uIcc 0 h, HasDerivAt H (-F u - P u * F4 u) u := fun u hu => by
    rw [uIcc_of_le hh.le] at hu
    have hmu1 : 0 < m + u := by linarith [hu.1, hm_sub]
    have hmu2 : 0 < m - u := by linarith [hu.2, hm_sub]
    have dsubh : HasDerivAt (fun t : ℝ => h - t) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub h
    have dP : HasDerivAt P (P1 u) u := by
      have d1 := dsubh.pow 3
      have d2 : HasDerivAt (fun t : ℝ => h + 3 * t) 3 u := by
        simpa using ((hasDerivAt_id u).const_mul 3).const_add h
      refine ((d1.mul d2).div_const 72).congr_deriv ?_; simp only [Pi.pow_apply]; dsimp only [P1]; ring
    have dP1 : HasDerivAt P1 (P2 u) u := by
      have d1 : HasDerivAt (fun t : ℝ => -t) (-1) u := (hasDerivAt_id u).neg
      have d2 := dsubh.pow 2
      refine ((d1.mul d2).div_const 6).congr_deriv ?_; simp only [Pi.pow_apply]; dsimp only [P2]; ring
    have dP2 : HasDerivAt P2 (P3 u) u := by
      have d2 : HasDerivAt (fun t : ℝ => 3 * t - h) 3 u := by
        simpa using ((hasDerivAt_id u).const_mul 3).sub_const h
      refine ((dsubh.mul d2).div_const 6).congr_deriv ?_; dsimp only [P3]; ring
    have dP3 : HasDerivAt P3 (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (2 * h / 3)
    have dp : HasDerivAt (fun t : ℝ => m + t) 1 u := (hasDerivAt_id u).const_add m
    have dm : HasDerivAt (fun t : ℝ => m - t) (-1) u := by simpa using (hasDerivAt_id u).const_sub m
    have dF : HasDerivAt F (F1 u) u := by
      refine (((hasDerivAt_gE1 hmu1).comp u dp).add ((hasDerivAt_gE1 hmu2).comp u dm)).congr_deriv ?_
      dsimp only [F1]; ring
    have dF1 : HasDerivAt F1 (F2 u) u := by
      refine (((hasDerivAt_gE1_1 hmu1).comp u dp).sub ((hasDerivAt_gE1_1 hmu2).comp u dm)).congr_deriv ?_
      dsimp only [F2]; ring
    have dF2 : HasDerivAt F2 (F3 u) u := by
      refine (((hasDerivAt_gE1_2 hmu1).comp u dp).add ((hasDerivAt_gE1_2 hmu2).comp u dm)).congr_deriv ?_
      dsimp only [F3]; ring
    have dF3 : HasDerivAt F3 (F4 u) u := by
      refine (((hasDerivAt_gE1_3 hmu1).comp u dp).sub ((hasDerivAt_gE1_3 hmu2).comp u dm)).congr_deriv ?_
      dsimp only [F4]; ring
    have dH := (((dP3.mul dF).sub (dP2.mul dF1)).add (dP1.mul dF2)).sub (dP.mul dF3)
    refine dH.congr_deriv ?_; ring
  have hF_cont : ContinuousOn F (uIcc 0 h) := by
    rw [uIcc_of_le hh.le]
    intro u hu
    have hmu1 : 0 < m + u := by linarith [hu.1, hm_sub]
    have hmu2 : 0 < m - u := by linarith [hu.2, hm_sub]
    exact (((hasDerivAt_gE1 hmu1).continuousAt.comp (continuousAt_const.add continuousAt_id)).add
      ((hasDerivAt_gE1 hmu2).continuousAt.comp (continuousAt_const.sub continuousAt_id))).continuousWithinAt
  have hPF4_cont : ContinuousOn (fun u => P u * F4 u) (uIcc 0 h) := by
    rw [uIcc_of_le hh.le]
    intro u hu
    have hmu1 : 0 < m + u := by linarith [hu.1, hm_sub]
    have hmu2 : 0 < m - u := by linarith [hu.2, hm_sub]
    have hP_c : ContinuousAt P u := ((((continuousAt_const.sub continuousAt_id).pow 3).mul
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id))).div_const 72)
    have hg4_c' : ∀ w > 0, ContinuousAt gE1_4 w := fun w hw => by
      unfold gE1_4
      refine (Real.continuous_exp.continuousAt.comp continuousAt_id.neg).mul ?_
      refine ((((continuousAt_const.div continuousAt_id hw.ne').add
        (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hw.ne'))).add
        (continuousAt_const.div (continuousAt_id.pow 3) (pow_ne_zero 3 hw.ne'))).add
        (continuousAt_const.div (continuousAt_id.pow 4) (pow_ne_zero 4 hw.ne'))).add
        (continuousAt_const.div (continuousAt_id.pow 5) (pow_ne_zero 5 hw.ne'))
    exact (hP_c.mul (((hg4_c' (m + u) hmu1).comp (continuousAt_const.add continuousAt_id)).add
      ((hg4_c' (m - u) hmu2).comp (continuousAt_const.sub continuousAt_id)))).continuousWithinAt
  have hFneg_int : IntervalIntegrable (fun u => -F u) volume 0 h :=
    ContinuousOn.intervalIntegrable (fun u hu => (hF_cont u hu).neg)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv
    (hFneg_int.sub hPF4_cont.intervalIntegrable)
  rw [intervalIntegral.integral_sub hFneg_int hPF4_cont.intervalIntegrable,
    intervalIntegral.integral_neg] at hftc
  have hH_diff : H 0 - H h = ((b - a) / 6) * (gE1 a + 4 * gE1 m + gE1 b) := by
    have hH0 : H 0 = (4 * h / 3) * gE1 m := by
      dsimp only [H, P, P1, P2, P3, F, F1, F2, F3]; simp; ring
    have hHh : H h = -(h / 3) * (gE1 b + gE1 a) := by
      dsimp only [H, P, P1, P2, P3, F, F1, F2, F3]; rw [hm_add, hm_sub]; ring
    rw [hH0, hHh]; dsimp only [h]; ring
  have hF_int : ∫ u in (0 : ℝ)..h, F u = ∫ w in Ioc a b, gE1 w := by
    have hg_cont : ContinuousOn gE1 (Icc a b) := fun w hw =>
      (hasDerivAt_gE1 (lt_of_lt_of_le ha hw.1)).continuousAt.continuousWithinAt
    have h1 : ∫ u in (0 : ℝ)..h, gE1 (m + u) = ∫ w in m..b, gE1 w := by
      have := intervalIntegral.integral_comp_add_left (f := gE1) (a := (0 : ℝ)) (b := h) m
      rwa [add_zero, hm_add] at this
    have h2 : ∫ u in (0 : ℝ)..h, gE1 (m - u) = ∫ w in a..m, gE1 w := by
      have := intervalIntegral.integral_comp_sub_left (f := gE1) (a := (0 : ℝ)) (b := h) m
      rwa [sub_zero, hm_sub] at this
    have hi1 : IntervalIntegrable (fun u => gE1 (m + u)) volume 0 h := by
      refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hh.le]
      exact hg_cont.comp (continuousOn_const.add continuousOn_id) fun u hu => ⟨by linarith [hu.1, hm_sub], by linarith [hu.2, hm_add]⟩
    have hi2 : IntervalIntegrable (fun u => gE1 (m - u)) volume 0 h := by
      refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hh.le]
      exact hg_cont.comp (continuousOn_const.sub continuousOn_id) fun u hu => ⟨by linarith [hu.2, hm_sub], by linarith [hu.1, hm_add]⟩
    dsimp only [F]
    rw [intervalIntegral.integral_add hi1 hi2, h1, h2, add_comm,
      intervalIntegral.integral_add_adjacent_intervals
        ((hg_cont.mono (by rw [uIcc_of_le (by linarith [hm_sub] : a ≤ m)]; exact fun x hx => ⟨hx.1, by linarith [hx.2, hm_add]⟩)).intervalIntegrable)
        ((hg_cont.mono (by rw [uIcc_of_le (by linarith [hm_add] : m ≤ b)]; exact fun x hx => ⟨by linarith [hx.1, hm_sub], hx.2⟩)).intervalIntegrable),
      intervalIntegral.integral_of_le hab.le]
  have hrem_eq : ((b - a) / 6) * (gE1 a + 4 * gE1 m + gE1 b) - ∫ w in Ioc a b, gE1 w =
      ∫ u in (0 : ℝ)..h, P u * F4 u := by linarith [hftc, hH_diff, hF_int]
  have hrem_nn : 0 ≤ ∫ u in (0 : ℝ)..h, P u * F4 u := by
    refine intervalIntegral.integral_nonneg hh.le fun u hu => ?_
    have hP_nn : 0 ≤ P u := by
      dsimp only [P]
      have : 0 ≤ h - u := by linarith [hu.2]
      have : 0 ≤ h + 3 * u := by linarith [hu.1]
      positivity
    have hmu1 : 0 < m + u := by linarith [hu.1, hm_sub]
    have hmu2 : 0 < m - u := by linarith [hu.2, hm_sub]
    have hF4_nn : 0 ≤ F4 u := by dsimp only [F4, gE1_4]; positivity
    exact mul_nonneg hP_nn hF4_nn
  have hrem_ub : ∫ u in (0 : ℝ)..h, P u * F4 u ≤ ((b - a) ^ 5 / 2880) * gE1_4 a := by
    have hg4_anti : ∀ w : ℝ, a ≤ w → gE1_4 w ≤ gE1_4 a := fun w hw => by
      have hw0 : 0 < w := lt_of_lt_of_le ha hw
      unfold gE1_4
      refine mul_le_mul (Real.exp_le_exp.mpr (by linarith)) ?_ (by positivity) (Real.exp_pos _).le
      have h1 : 1 / w ≤ 1 / a := one_div_le_one_div_of_le ha hw
      have h2 : 4 / w ^ 2 ≤ 4 / a ^ 2 := div_le_div_of_nonneg_left (by norm_num) (pow_pos ha 2) (pow_le_pow_left₀ ha.le hw 2)
      have h3 : 12 / w ^ 3 ≤ 12 / a ^ 3 := div_le_div_of_nonneg_left (by norm_num) (pow_pos ha 3) (pow_le_pow_left₀ ha.le hw 3)
      have h4 : 24 / w ^ 4 ≤ 24 / a ^ 4 := div_le_div_of_nonneg_left (by norm_num) (pow_pos ha 4) (pow_le_pow_left₀ ha.le hw 4)
      have h5 : 24 / w ^ 5 ≤ 24 / a ^ 5 := div_le_div_of_nonneg_left (by norm_num) (pow_pos ha 5) (pow_le_pow_left₀ ha.le hw 5)
      linarith
    have hP_int : ∫ u in (0 : ℝ)..h, P u = h ^ 5 / 180 := by
      have hd : ∀ u ∈ uIcc 0 h, HasDerivAt
          (fun t => (h ^ 4 * t - 2 * h ^ 2 * t ^ 3 + 2 * h * t ^ 4 - (3 / 5 : ℝ) * t ^ 5) / 72)
          (P u) u := fun u _ => by
        have d1 := ((hasDerivAt_id u).const_mul (h ^ 4)).sub ((hasDerivAt_pow 3 u).const_mul (2 * h ^ 2))
        have d2 := d1.add ((hasDerivAt_pow 4 u).const_mul (2 * h))
        have d3 := (d2.sub ((hasDerivAt_pow 5 u).const_mul (3 / 5 : ℝ))).div_const 72
        refine d3.congr_deriv ?_; dsimp only [P]; ring
      have hc : ContinuousOn P (uIcc 0 h) := by
        dsimp only [P]; fun_prop
      have hPint : IntervalIntegrable P volume 0 h := hc.intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hPint]; ring
    have hPF4_int : IntervalIntegrable (fun u => P u * F4 u) volume 0 h := hPF4_cont.intervalIntegrable
    have hP2_int : IntervalIntegrable (fun u => P u * (2 * gE1_4 a)) volume 0 h :=
      (by dsimp only [P]; fun_prop : ContinuousOn (fun u => P u * (2 * gE1_4 a)) (uIcc 0 h)).intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on hh.le hPF4_int hP2_int
      fun u hu => by
        have hP_nn : 0 ≤ P u := by
          dsimp only [P]
          have h1 : 0 ≤ h - u := by linarith [hu.2]
          have h2 : 0 ≤ h + 3 * u := by linarith [hu.1]
          positivity
        have hF4_le : F4 u ≤ 2 * gE1_4 a := by
          dsimp only [F4]
          have h1 := hg4_anti (m + u) (by linarith [hu.1, hm_sub])
          have h2 := hg4_anti (m - u) (by linarith [hu.2, hm_sub])
          linarith
        exact mul_le_mul_of_nonneg_left hF4_le hP_nn
    rw [intervalIntegral.integral_mul_const, hP_int] at hmono
    have hconst : h ^ 5 / 180 * (2 * gE1_4 a) = ((b - a) ^ 5 / 2880) * gE1_4 a := by dsimp only [h]; ring
    linarith [hmono, hconst]
  exact ⟨by linarith [hrem_eq, hrem_ub], by linarith [hrem_eq, hrem_nn]⟩

private lemma simpson_interval_step (a b la ha lm hm lb hb ilo ihi : ℝ)
    (ha_pos : 0 < a) (hab : a < b)
    (hEa : la ≤ Real.exp (-a) ∧ Real.exp (-a) ≤ ha)
    (hEm : lm ≤ Real.exp (-((a + b) / 2)) ∧ Real.exp (-((a + b) / 2)) ≤ hm)
    (hEb : lb ≤ Real.exp (-b) ∧ Real.exp (-b) ≤ hb)
    (hlo : ilo ≤ ((b - a) / 6) * (la / a + 4 * lm / ((a + b) / 2) + lb / b) -
      ((b - a) ^ 5 / 2880) * (ha * (1 / a + 4 / a ^ 2 + 12 / a ^ 3 + 24 / a ^ 4 + 24 / a ^ 5)))
    (hhi : ((b - a) / 6) * (ha / a + 4 * hm / ((a + b) / 2) + hb / b) ≤ ihi) :
    ilo ≤ ∫ w in Ioc a b, Real.exp (-w) / w ∧ ∫ w in Ioc a b, Real.exp (-w) / w ≤ ihi := by
  obtain ⟨hs_lo, hs_hi⟩ := simpson_gE1_bounds ha_pos hab
  have hgE1_eq : ∫ w in Ioc a b, gE1 w = ∫ w in Ioc a b, Real.exp (-w) / w := rfl
  rw [hgE1_eq] at hs_lo hs_hi
  have hm_pos : 0 < (a + b) / 2 := by linarith
  have hb_pos : 0 < b := by linarith
  have hga_lo : la / a ≤ gE1 a := div_le_div_of_nonneg_right hEa.1 ha_pos.le
  have hga_hi : gE1 a ≤ ha / a := div_le_div_of_nonneg_right hEa.2 ha_pos.le
  have hgm_lo : lm / ((a + b) / 2) ≤ gE1 ((a + b) / 2) := div_le_div_of_nonneg_right hEm.1 hm_pos.le
  have hgm_hi : gE1 ((a + b) / 2) ≤ hm / ((a + b) / 2) := div_le_div_of_nonneg_right hEm.2 hm_pos.le
  have hgb_lo : lb / b ≤ gE1 b := div_le_div_of_nonneg_right hEb.1 hb_pos.le
  have hgb_hi : gE1 b ≤ hb / b := div_le_div_of_nonneg_right hEb.2 hb_pos.le
  have hg4_hi : gE1_4 a ≤ ha * (1 / a + 4 / a ^ 2 + 12 / a ^ 3 + 24 / a ^ 4 + 24 / a ^ 5) :=
    mul_le_mul_of_nonneg_right hEa.2 (by positivity)
  have hba : 0 ≤ (b - a) / 6 := by linarith
  have hba5 : 0 ≤ (b - a) ^ 5 / 2880 := by positivity
  have h1 : ((b - a) / 6) * (la / a + 4 * lm / ((a + b) / 2) + lb / b) ≤
      ((b - a) / 6) * (gE1 a + 4 * gE1 ((a + b) / 2) + gE1 b) := by
    refine mul_le_mul_of_nonneg_left ?_ hba
    have : 4 * lm / ((a + b) / 2) = 4 * (lm / ((a + b) / 2)) := by ring
    linarith
  have h2 : ((b - a) / 6) * (gE1 a + 4 * gE1 ((a + b) / 2) + gE1 b) ≤
      ((b - a) / 6) * (ha / a + 4 * hm / ((a + b) / 2) + hb / b) := by
    refine mul_le_mul_of_nonneg_left ?_ hba
    have : 4 * hm / ((a + b) / 2) = 4 * (hm / ((a + b) / 2)) := by ring
    linarith
  have h3 : ((b - a) ^ 5 / 2880) * gE1_4 a ≤
      ((b - a) ^ 5 / 2880) * (ha * (1 / a + 4 / a ^ 2 + 12 / a ^ 3 + 24 / a ^ 4 + 24 / a ^ 5)) :=
    mul_le_mul_of_nonneg_left hg4_hi hba5
  exact ⟨by linarith [hlo, h1, h3, hs_lo], by linarith [hhi, h2, hs_hi]⟩

private lemma integral_Ioc_add_Ioc {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hi1 : IntegrableOn (fun w : ℝ => Real.exp (-w) / w) (Ioc a b) volume)
    (hi2 : IntegrableOn (fun w : ℝ => Real.exp (-w) / w) (Ioc b c) volume) :
    ∫ w in Ioc a c, Real.exp (-w) / w =
      (∫ w in Ioc a b, Real.exp (-w) / w) + ∫ w in Ioc b c, Real.exp (-w) / w := by
  rw [← Set.Ioc_union_Ioc_eq_Ioc hab hbc, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi1 hi2]

set_option maxHeartbeats 1600000 in
/-- Certified enclosure `0.55976315 ≤ E₁(1/2) ≤ 0.5597845` via 20-interval Simpson's rule. -/
lemma expIntOne_half_bounds :
    (11195263 / 20000000 : ℝ) ≤ expIntOne (1 / 2) ∧ expIntOne (1 / 2) ≤ (5597845 / 10000000 : ℝ) := by
  have hint_all : ∀ a b : ℝ, (1 / 2 : ℝ) ≤ a → a ≤ b →
      IntegrableOn (fun w : ℝ => Real.exp (-w) / w) (Ioc a b) volume := fun a b ha _ =>
    (integrableOn_exp_neg_div_Ioi (show (0 : ℝ) < 1 / 4 by norm_num)).mono_set
      fun w hw => show (1 / 4 : ℝ) < w by linarith [hw.1]
  have hE00 := exp_neg_div32 (1 / 2 : ℝ) (10157477 / 10000000 : ℝ) (101574771 / 100000000 : ℝ) (3032653 / 5000000 : ℝ) (6065309 / 10000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hE01 := exp_neg_div32 (29 / 50 : ℝ) (4073161 / 4000000 : ℝ) (50914513 / 50000000 : ℝ) (2799491 / 5000000 : ℝ) (1119797 / 2000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hE02 := exp_neg_div32 (33 / 50 : ℝ) (25520979 / 25000000 : ℝ) (102083917 / 100000000 : ℝ) (40379 / 78125 : ℝ) (1033703 / 2000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hE03 := exp_neg_div32 (3 / 4 : ℝ) (102371431 / 100000000 : ℝ) (12796429 / 12500000 : ℝ) (944733 / 2000000 : ℝ) (4723667 / 10000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hE04 := exp_neg_div32 (17 / 20 : ℝ) (51345921 / 50000000 : ℝ) (102691843 / 100000000 : ℝ) (4274149 / 10000000 : ℝ) (4274151 / 10000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hE05 := exp_neg_div32 (24 / 25 : ℝ) (103045453 / 100000000 : ℝ) (51522727 / 50000000 : ℝ) (59827 / 156250 : ℝ) (382893 / 1000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hE06 := exp_neg_div32 (27 / 25 : ℝ) (103432599 / 100000000 : ℝ) (517163 / 500000 : ℝ) (1697977 / 5000000 : ℝ) (848989 / 2500000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hE07 := exp_neg_div32 (61 / 50 : ℝ) (25971527 / 25000000 : ℝ) (103886109 / 100000000 : ℝ) (29523 / 100000 : ℝ) (1476151 / 5000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hE08 := exp_neg_div32 (69 / 50 : ℝ) (104406839 / 100000000 : ℝ) (2610171 / 2500000 : ℝ) (503157 / 2000000 : ℝ) (1257893 / 5000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hE09 := exp_neg_div32 (39 / 25 : ℝ) (52497891 / 50000000 : ℝ) (104995783 / 100000000 : ℝ) (26267 / 125000 : ℝ) (1050681 / 5000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hE10 := exp_neg_div32 (89 / 50 : ℝ) (21144023 / 20000000 : ℝ) (26430029 / 25000000 : ℝ) (1686381 / 10000000 : ℝ) (843191 / 5000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hE11 := exp_neg_div32 (51 / 25 : ℝ) (10658259 / 10000000 : ℝ) (106582591 / 100000000 : ℝ) (1300287 / 10000000 : ℝ) (20317 / 156250 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hE12 := exp_neg_div32 (47 / 20 : ℝ) (107620127 / 100000000 : ℝ) (3363129 / 3125000 : ℝ) (953691 / 10000000 : ℝ) (238423 / 2500000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hE13 := exp_neg_div32 (11 / 4 : ℝ) (108973821 / 100000000 : ℝ) (54486911 / 50000000 : ℝ) (319639 / 5000000 : ℝ) (639279 / 10000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hE14 := exp_neg_div32 (13 / 4 : ℝ) (110689909 / 100000000 : ℝ) (11068991 / 10000000 : ℝ) (193871 / 5000000 : ℝ) (387743 / 10000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hE15 := exp_neg_div32 (77 / 20 : ℝ) (28196231 / 25000000 : ℝ) (4511397 / 4000000 : ℝ) (212797 / 10000000 : ℝ) (106399 / 5000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hE16 := exp_neg_div32 (23 / 5 : ℝ) (57729771 / 50000000 : ℝ) (115459543 / 100000000 : ℝ) (50259 / 5000000 : ℝ) (100519 / 10000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hE17 := exp_neg_div32 (28 / 5 : ℝ) (119124621 / 100000000 : ℝ) (59562311 / 50000000 : ℝ) (18489 / 5000000 : ℝ) (36979 / 10000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hE18 := exp_neg_div32 (7 : ℝ) (12445201 / 10000000 : ℝ) (31113003 / 25000000 : ℝ) (4559 / 5000000 : ℝ) (9119 / 10000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hE19 := exp_neg_div32 (9 : ℝ) (132478473 / 100000000 : ℝ) (132478479 / 100000000 : ℝ) (617 / 5000000 : ℝ) (247 / 2000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hE20 := exp_neg_div32 (12 : ℝ) (145499119 / 100000000 : ℝ) (72749581 / 50000000 : ℝ) (61 / 10000000 : ℝ) (31 / 5000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hM00 := exp_neg_div32 (27 / 50 : ℝ) (50850909 / 50000000 : ℝ) (101701819 / 100000000 : ℝ) (5827481 / 10000000 : ℝ) (1456871 / 2500000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hI00 := simpson_interval_step (1 / 2 : ℝ) (29 / 50 : ℝ) (3032653 / 5000000 : ℝ) (6065309 / 10000000 : ℝ) (5827481 / 10000000 : ℝ) (1456871 / 2500000 : ℝ) (2799491 / 5000000 : ℝ) (1119797 / 2000000 : ℝ) (4329993 / 50000000 : ℝ) (8660079 / 100000000 : ℝ) (by norm_num) (by norm_num) hE00 (by rw [show ((1 / 2 : ℝ) + (29 / 50 : ℝ)) / 2 = (27 / 50 : ℝ) by norm_num]; exact hM00) hE01 (by norm_num) (by norm_num)
  have hM01 := exp_neg_div32 (31 / 50 : ℝ) (101956391 / 100000000 : ℝ) (12744549 / 12500000 : ℝ) (5379443 / 10000000 : ℝ) (1075889 / 2000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hI01 := simpson_interval_step (29 / 50 : ℝ) (33 / 50 : ℝ) (2799491 / 5000000 : ℝ) (1119797 / 2000000 : ℝ) (5379443 / 10000000 : ℝ) (1075889 / 2000000 : ℝ) (40379 / 78125 : ℝ) (1033703 / 2000000 : ℝ) (3479351 / 50000000 : ℝ) (1739687 / 25000000 : ℝ) (by norm_num) (by norm_num) hE01 (by rw [show ((29 / 50 : ℝ) + (33 / 50 : ℝ)) / 2 = (31 / 50 : ℝ) by norm_num]; exact hM01) hE02 (by norm_num) (by norm_num)
  have hM02 := exp_neg_div32 (141 / 200 : ℝ) (102227573 / 100000000 : ℝ) (51113787 / 50000000 : ℝ) (1235271 / 2500000 : ℝ) (2470543 / 5000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hI02 := simpson_interval_step (33 / 50 : ℝ) (3 / 4 : ℝ) (40379 / 78125 : ℝ) (1033703 / 2000000 : ℝ) (1235271 / 2500000 : ℝ) (2470543 / 5000000 : ℝ) (944733 / 2000000 : ℝ) (4723667 / 10000000 : ℝ) (6324533 / 100000000 : ℝ) (197643 / 3125000 : ℝ) (by norm_num) (by norm_num) hE02 (by rw [show ((33 / 50 : ℝ) + (3 / 4 : ℝ)) / 2 = (141 / 200 : ℝ) by norm_num]; exact hM02) hE03 (by norm_num) (by norm_num)
  have hM03 := exp_neg_div32 (4 / 5 : ℝ) (12816439 / 12500000 : ℝ) (102531513 / 100000000 : ℝ) (561661 / 1250000 : ℝ) (449329 / 1000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hI03 := simpson_interval_step (3 / 4 : ℝ) (17 / 20 : ℝ) (944733 / 2000000 : ℝ) (4723667 / 10000000 : ℝ) (561661 / 1250000 : ℝ) (449329 / 1000000 : ℝ) (4274149 / 10000000 : ℝ) (4274151 / 10000000 : ℝ) (5632143 / 100000000 : ℝ) (5632181 / 100000000 : ℝ) (by norm_num) (by norm_num) hE03 (by rw [show ((3 / 4 : ℝ) + (17 / 20 : ℝ)) / 2 = (4 / 5 : ℝ) by norm_num]; exact hM03) hE04 (by norm_num) (by norm_num)
  have hM04 := exp_neg_div32 (181 / 200 : ℝ) (6429281 / 6250000 : ℝ) (102868497 / 100000000 : ℝ) (4045417 / 10000000 : ℝ) (202271 / 500000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hI04 := simpson_interval_step (17 / 20 : ℝ) (24 / 25 : ℝ) (4274149 / 10000000 : ℝ) (4274151 / 10000000 : ℝ) (4045417 / 10000000 : ℝ) (202271 / 500000 : ℝ) (59827 / 156250 : ℝ) (382893 / 1000000 : ℝ) (2465559 / 50000000 : ℝ) (308197 / 6250000 : ℝ) (by norm_num) (by norm_num) hE04 (by rw [show ((17 / 20 : ℝ) + (24 / 25 : ℝ)) / 2 = (181 / 200 : ℝ) by norm_num]; exact hM04) hE05 (by norm_num) (by norm_num)
  have hM05 := exp_neg_div32 (51 / 50 : ℝ) (25809711 / 25000000 : ℝ) (20647769 / 20000000 : ℝ) (3605949 / 10000000 : ℝ) (3605951 / 10000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hI05 := simpson_interval_step (24 / 25 : ℝ) (27 / 25 : ℝ) (59827 / 156250 : ℝ) (382893 / 1000000 : ℝ) (3605949 / 10000000 : ℝ) (3605951 / 10000000 : ℝ) (1697977 / 5000000 : ℝ) (848989 / 2500000 : ℝ) (4254743 / 100000000 : ℝ) (1063693 / 25000000 : ℝ) (by norm_num) (by norm_num) hE05 (by rw [show ((24 / 25 : ℝ) + (27 / 25 : ℝ)) / 2 = (51 / 50 : ℝ) by norm_num]; exact hM05) hE06 (by norm_num) (by norm_num)
  have hM06 := exp_neg_div32 (23 / 20 : ℝ) (20731821 / 20000000 : ℝ) (51829553 / 50000000 : ℝ) (3166367 / 10000000 : ℝ) (3166369 / 10000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hI06 := simpson_interval_step (27 / 25 : ℝ) (61 / 50 : ℝ) (1697977 / 5000000 : ℝ) (848989 / 2500000 : ℝ) (3166367 / 10000000 : ℝ) (3166369 / 10000000 : ℝ) (29523 / 100000 : ℝ) (1476151 / 5000000 : ℝ) (967029 / 25000000 : ℝ) (3868149 / 100000000 : ℝ) (by norm_num) (by norm_num) hE06 (by rw [show ((27 / 25 : ℝ) + (61 / 50 : ℝ)) / 2 = (23 / 20 : ℝ) by norm_num]; exact hM06) hE07 (by norm_num) (by norm_num)
  have hM07 := exp_neg_div32 (13 / 10 : ℝ) (26036537 / 25000000 : ℝ) (104146149 / 100000000 : ℝ) (2725317 / 10000000 : ℝ) (2725319 / 10000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hI07 := simpson_interval_step (61 / 50 : ℝ) (69 / 50 : ℝ) (29523 / 100000 : ℝ) (1476151 / 5000000 : ℝ) (2725317 / 10000000 : ℝ) (2725319 / 10000000 : ℝ) (503157 / 2000000 : ℝ) (1257893 / 5000000 : ℝ) (1683789 / 50000000 : ℝ) (1683807 / 50000000 : ℝ) (by norm_num) (by norm_num) hE07 (by rw [show ((61 / 50 : ℝ) + (69 / 50 : ℝ)) / 2 = (13 / 10 : ℝ) by norm_num]; exact hM07) hE08 (by norm_num) (by norm_num)
  have hM08 := exp_neg_div32 (147 / 100 : ℝ) (104700897 / 100000000 : ℝ) (52350449 / 50000000 : ℝ) (1149627 / 5000000 : ℝ) (459851 / 2000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hI08 := simpson_interval_step (69 / 50 : ℝ) (39 / 25 : ℝ) (503157 / 2000000 : ℝ) (1257893 / 5000000 : ℝ) (1149627 / 5000000 : ℝ) (459851 / 2000000 : ℝ) (26267 / 125000 : ℝ) (1050681 / 5000000 : ℝ) (353491 / 12500000 : ℝ) (2827961 / 100000000 : ℝ) (by norm_num) (by norm_num) hE08 (by rw [show ((69 / 50 : ℝ) + (39 / 25 : ℝ)) / 2 = (147 / 100 : ℝ) by norm_num]; exact hM08) hE09 (by norm_num) (by norm_num)
  have hM09 := exp_neg_div32 (167 / 100 : ℝ) (52678663 / 50000000 : ℝ) (105357327 / 100000000 : ℝ) (188247 / 1000000 : ℝ) (235309 / 1250000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hI09 := simpson_interval_step (39 / 25 : ℝ) (89 / 50 : ℝ) (26267 / 125000 : ℝ) (1050681 / 5000000 : ℝ) (188247 / 1000000 : ℝ) (235309 / 1250000 : ℝ) (1686381 / 10000000 : ℝ) (843191 / 5000000 : ℝ) (155907 / 6250000 : ℝ) (2494561 / 100000000 : ℝ) (by norm_num) (by norm_num) hE09 (by rw [show ((39 / 25 : ℝ) + (89 / 50 : ℝ)) / 2 = (167 / 100 : ℝ) by norm_num]; exact hM09) hE10 (by norm_num) (by norm_num)
  have hM10 := exp_neg_div32 (191 / 100 : ℝ) (106150477 / 100000000 : ℝ) (53075239 / 50000000 : ℝ) (1480803 / 10000000 : ℝ) (296161 / 2000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hI10 := simpson_interval_step (89 / 50 : ℝ) (51 / 25 : ℝ) (1686381 / 10000000 : ℝ) (843191 / 5000000 : ℝ) (1480803 / 10000000 : ℝ) (296161 / 2000000 : ℝ) (1300287 / 10000000 : ℝ) (20317 / 156250 : ℝ) (31727 / 1562500 : ℝ) (406117 / 20000000 : ℝ) (by norm_num) (by norm_num) hE10 (by rw [show ((89 / 50 : ℝ) + (51 / 25 : ℝ)) / 2 = (191 / 100 : ℝ) by norm_num]; exact hM10) hE11 (by norm_num) (by norm_num)
  have hM11 := exp_neg_div32 (439 / 200 : ℝ) (53550051 / 50000000 : ℝ) (107100103 / 100000000 : ℝ) (222717 / 2000000 : ℝ) (556793 / 5000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hI11 := simpson_interval_step (51 / 25 : ℝ) (47 / 20 : ℝ) (1300287 / 10000000 : ℝ) (20317 / 156250 : ℝ) (222717 / 2000000 : ℝ) (556793 / 5000000 : ℝ) (953691 / 10000000 : ℝ) (238423 / 2500000 : ℝ) (1587411 / 100000000 : ℝ) (793739 / 50000000 : ℝ) (by norm_num) (by norm_num) hE11 (by rw [show ((51 / 25 : ℝ) + (47 / 20 : ℝ)) / 2 = (439 / 200 : ℝ) by norm_num]; exact hM11) hE12 (by norm_num) (by norm_num)
  have hM12 := exp_neg_div32 (51 / 20 : ℝ) (108294859 / 100000000 : ℝ) (5414743 / 5000000 : ℝ) (48801 / 625000 : ℝ) (780817 / 10000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hI12 := simpson_interval_step (47 / 20 : ℝ) (11 / 4 : ℝ) (953691 / 10000000 : ℝ) (238423 / 2500000 : ℝ) (48801 / 625000 : ℝ) (780817 / 10000000 : ℝ) (319639 / 5000000 : ℝ) (639279 / 10000000 : ℝ) (620979 / 50000000 : ℝ) (1242069 / 100000000 : ℝ) (by norm_num) (by norm_num) hE12 (by rw [show ((47 / 20 : ℝ) + (11 / 4 : ℝ)) / 2 = (51 / 20 : ℝ) by norm_num]; exact hM12) hE13 (by norm_num) (by norm_num)
  have hM13 := exp_neg_div32 (3 : ℝ) (54914257 / 50000000 : ℝ) (21965703 / 20000000 : ℝ) (49787 / 1000000 : ℝ) (497871 / 10000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hI13 := simpson_interval_step (11 / 4 : ℝ) (13 / 4 : ℝ) (319639 / 5000000 : ℝ) (639279 / 10000000 : ℝ) (49787 / 1000000 : ℝ) (497871 / 10000000 : ℝ) (193871 / 5000000 : ℝ) (387743 / 10000000 : ℝ) (211547 / 25000000 : ℝ) (846333 / 100000000 : ℝ) (by norm_num) (by norm_num) hE13 (by rw [show ((11 / 4 : ℝ) + (13 / 4 : ℝ)) / 2 = (3 : ℝ) by norm_num]; exact hM13) hE14 (by norm_num) (by norm_num)
  have hM14 := exp_neg_div32 (71 / 20 : ℝ) (111732507 / 100000000 : ℝ) (27933127 / 25000000 : ℝ) (143623 / 5000000 : ℝ) (287247 / 10000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hI14 := simpson_interval_step (13 / 4 : ℝ) (77 / 20 : ℝ) (193871 / 5000000 : ℝ) (387743 / 10000000 : ℝ) (143623 / 5000000 : ℝ) (287247 / 10000000 : ℝ) (212797 / 10000000 : ℝ) (106399 / 5000000 : ℝ) (31131 / 6250000 : ℝ) (498237 / 100000000 : ℝ) (by norm_num) (by norm_num) hE14 (by rw [show ((13 / 4 : ℝ) + (77 / 20 : ℝ)) / 2 = (71 / 20 : ℝ) by norm_num]; exact hM14) hE15 (by norm_num) (by norm_num)
  have hM15 := exp_neg_div32 (169 / 40 : ℝ) (114114397 / 100000000 : ℝ) (57057199 / 50000000 : ℝ) (146253 / 10000000 : ℝ) (73127 / 5000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hI15 := simpson_interval_step (77 / 20 : ℝ) (23 / 5 : ℝ) (212797 / 10000000 : ℝ) (106399 / 5000000 : ℝ) (146253 / 10000000 : ℝ) (73127 / 5000000 : ℝ) (50259 / 5000000 : ℝ) (100519 / 10000000 : ℝ) (269331 / 100000000 : ℝ) (269487 / 100000000 : ℝ) (by norm_num) (by norm_num) hE15 (by rw [show ((77 / 20 : ℝ) + (23 / 5 : ℝ)) / 2 = (169 / 40 : ℝ) by norm_num]; exact hM15) hE16 (by norm_num) (by norm_num)
  have hM16 := exp_neg_div32 (51 / 10 : ℝ) (23455553 / 20000000 : ℝ) (58638883 / 50000000 : ℝ) (60967 / 10000000 : ℝ) (7621 / 1250000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hI16 := simpson_interval_step (23 / 5 : ℝ) (28 / 5 : ℝ) (50259 / 5000000 : ℝ) (100519 / 10000000 : ℝ) (60967 / 10000000 : ℝ) (7621 / 1250000 : ℝ) (18489 / 5000000 : ℝ) (36979 / 10000000 : ℝ) (1983 / 1562500 : ℝ) (127123 / 100000000 : ℝ) (by norm_num) (by norm_num) hE16 (by rw [show ((23 / 5 : ℝ) + (28 / 5 : ℝ)) / 2 = (51 / 10 : ℝ) by norm_num]; exact hM16) hE17 (by norm_num) (by norm_num)
  have hM17 := exp_neg_div32 (63 / 10 : ℝ) (60879591 / 50000000 : ℝ) (7609949 / 6250000 : ℝ) (18363 / 10000000 : ℝ) (4591 / 2500000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hI17 := simpson_interval_step (28 / 5 : ℝ) (7 : ℝ) (18489 / 5000000 : ℝ) (36979 / 10000000 : ℝ) (18363 / 10000000 : ℝ) (4591 / 2500000 : ℝ) (4559 / 5000000 : ℝ) (9119 / 10000000 : ℝ) (11343 / 25000000 : ℝ) (22827 / 50000000 : ℝ) (by norm_num) (by norm_num) hE17 (by rw [show ((28 / 5 : ℝ) + (7 : ℝ)) / 2 = (63 / 10 : ℝ) by norm_num]; exact hM17) hE18 (by norm_num) (by norm_num)
  have hM18 := exp_neg_div32 (8 : ℝ) (6420127 / 5000000 : ℝ) (128402543 / 100000000 : ℝ) (1677 / 5000000 : ℝ) (671 / 2000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hI18 := simpson_interval_step (7 : ℝ) (9 : ℝ) (4559 / 5000000 : ℝ) (9119 / 10000000 : ℝ) (1677 / 5000000 : ℝ) (671 / 2000000 : ℝ) (617 / 5000000 : ℝ) (247 / 2000000 : ℝ) (5057 / 50000000 : ℝ) (1299 / 12500000 : ℝ) (by norm_num) (by norm_num) hE18 (by rw [show ((7 : ℝ) + (9 : ℝ)) / 2 = (8 : ℝ) by norm_num]; exact hM18) hE19 (by norm_num) (by norm_num)
  have hM19 := exp_neg_div32 (21 / 2 : ℝ) (69418121 / 50000000 : ℝ) (138836259 / 100000000 : ℝ) (11 / 400000 : ℝ) (69 / 2500000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num) (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)
  have hI19 := simpson_interval_step (9 : ℝ) (12 : ℝ) (617 / 5000000 : ℝ) (247 / 2000000 : ℝ) (11 / 400000 : ℝ) (69 / 2500000 : ℝ) (61 / 10000000 : ℝ) (31 / 5000000 : ℝ) (523 / 50000000 : ℝ) (619 / 50000000 : ℝ) (by norm_num) (by norm_num) hE19 (by rw [show ((9 : ℝ) + (12 : ℝ)) / 2 = (21 / 2 : ℝ) by norm_num]; exact hM19) hE20 (by norm_num) (by norm_num)
  have hsum : ∫ w in Ioc (1 / 2 : ℝ) 12, Real.exp (-w) / w =
      (∫ w in Ioc (1 / 2 : ℝ) (29 / 50), Real.exp (-w) / w) +
      (∫ w in Ioc (29 / 50 : ℝ) (33 / 50), Real.exp (-w) / w) +
      (∫ w in Ioc (33 / 50 : ℝ) (3 / 4), Real.exp (-w) / w) +
      (∫ w in Ioc (3 / 4 : ℝ) (17 / 20), Real.exp (-w) / w) +
      (∫ w in Ioc (17 / 20 : ℝ) (24 / 25), Real.exp (-w) / w) +
      (∫ w in Ioc (24 / 25 : ℝ) (27 / 25), Real.exp (-w) / w) +
      (∫ w in Ioc (27 / 25 : ℝ) (61 / 50), Real.exp (-w) / w) +
      (∫ w in Ioc (61 / 50 : ℝ) (69 / 50), Real.exp (-w) / w) +
      (∫ w in Ioc (69 / 50 : ℝ) (39 / 25), Real.exp (-w) / w) +
      (∫ w in Ioc (39 / 25 : ℝ) (89 / 50), Real.exp (-w) / w) +
      (∫ w in Ioc (89 / 50 : ℝ) (51 / 25), Real.exp (-w) / w) +
      (∫ w in Ioc (51 / 25 : ℝ) (47 / 20), Real.exp (-w) / w) +
      (∫ w in Ioc (47 / 20 : ℝ) (11 / 4), Real.exp (-w) / w) +
      (∫ w in Ioc (11 / 4 : ℝ) (13 / 4), Real.exp (-w) / w) +
      (∫ w in Ioc (13 / 4 : ℝ) (77 / 20), Real.exp (-w) / w) +
      (∫ w in Ioc (77 / 20 : ℝ) (23 / 5), Real.exp (-w) / w) +
      (∫ w in Ioc (23 / 5 : ℝ) (28 / 5), Real.exp (-w) / w) +
      (∫ w in Ioc (28 / 5 : ℝ) 7, Real.exp (-w) / w) +
      (∫ w in Ioc (7 : ℝ) 9, Real.exp (-w) / w) +
      (∫ w in Ioc (9 : ℝ) 12, Real.exp (-w) / w) := by
    rw [integral_Ioc_add_Ioc (b := 9) (by norm_num) (by norm_num) (hint_all _ _ (by norm_num) (by norm_num)) (hint_all _ _ (by norm_num) (by norm_num)),
      integral_Ioc_add_Ioc (b := 7) (by norm_num) (by norm_num) (hint_all _ _ (by norm_num) (by norm_num)) (hint_all _ _ (by norm_num) (by norm_num)),
      integral_Ioc_add_Ioc (b := 28 / 5) (by norm_num) (by norm_num) (hint_all _ _ (by norm_num) (by norm_num)) (hint_all _ _ (by norm_num) (by norm_num)),
      integral_Ioc_add_Ioc (b := 23 / 5) (by norm_num) (by norm_num) (hint_all _ _ (by norm_num) (by norm_num)) (hint_all _ _ (by norm_num) (by norm_num)),
      integral_Ioc_add_Ioc (b := 77 / 20) (by norm_num) (by norm_num) (hint_all _ _ (by norm_num) (by norm_num)) (hint_all _ _ (by norm_num) (by norm_num)),
      integral_Ioc_add_Ioc (b := 13 / 4) (by norm_num) (by norm_num) (hint_all _ _ (by norm_num) (by norm_num)) (hint_all _ _ (by norm_num) (by norm_num)),
      integral_Ioc_add_Ioc (b := 11 / 4) (by norm_num) (by norm_num) (hint_all _ _ (by norm_num) (by norm_num)) (hint_all _ _ (by norm_num) (by norm_num)),
      integral_Ioc_add_Ioc (b := 47 / 20) (by norm_num) (by norm_num) (hint_all _ _ (by norm_num) (by norm_num)) (hint_all _ _ (by norm_num) (by norm_num)),
      integral_Ioc_add_Ioc (b := 51 / 25) (by norm_num) (by norm_num) (hint_all _ _ (by norm_num) (by norm_num)) (hint_all _ _ (by norm_num) (by norm_num)),
      integral_Ioc_add_Ioc (b := 89 / 50) (by norm_num) (by norm_num) (hint_all _ _ (by norm_num) (by norm_num)) (hint_all _ _ (by norm_num) (by norm_num)),
      integral_Ioc_add_Ioc (b := 39 / 25) (by norm_num) (by norm_num) (hint_all _ _ (by norm_num) (by norm_num)) (hint_all _ _ (by norm_num) (by norm_num)),
      integral_Ioc_add_Ioc (b := 69 / 50) (by norm_num) (by norm_num) (hint_all _ _ (by norm_num) (by norm_num)) (hint_all _ _ (by norm_num) (by norm_num)),
      integral_Ioc_add_Ioc (b := 61 / 50) (by norm_num) (by norm_num) (hint_all _ _ (by norm_num) (by norm_num)) (hint_all _ _ (by norm_num) (by norm_num)),
      integral_Ioc_add_Ioc (b := 27 / 25) (by norm_num) (by norm_num) (hint_all _ _ (by norm_num) (by norm_num)) (hint_all _ _ (by norm_num) (by norm_num)),
      integral_Ioc_add_Ioc (b := 24 / 25) (by norm_num) (by norm_num) (hint_all _ _ (by norm_num) (by norm_num)) (hint_all _ _ (by norm_num) (by norm_num)),
      integral_Ioc_add_Ioc (b := 17 / 20) (by norm_num) (by norm_num) (hint_all _ _ (by norm_num) (by norm_num)) (hint_all _ _ (by norm_num) (by norm_num)),
      integral_Ioc_add_Ioc (b := 3 / 4) (by norm_num) (by norm_num) (hint_all _ _ (by norm_num) (by norm_num)) (hint_all _ _ (by norm_num) (by norm_num)),
      integral_Ioc_add_Ioc (b := 33 / 50) (by norm_num) (by norm_num) (hint_all _ _ (by norm_num) (by norm_num)) (hint_all _ _ (by norm_num) (by norm_num)),
      integral_Ioc_add_Ioc (b := 29 / 50) (by norm_num) (by norm_num) (hint_all _ _ (by norm_num) (by norm_num)) (hint_all _ _ (by norm_num) (by norm_num))]
  -- Split `Ioi (1/2) = Ioc (1/2) 12 ∪ Ioi 12`:
  have hsplit_tail : expIntOne (1 / 2) =
      (∫ w in Ioc (1 / 2 : ℝ) 12, Real.exp (-w) / w) + ∫ w in Ioi (12 : ℝ), Real.exp (-w) / w := by
    unfold expIntOne
    have hu : Ioi (1 / 2 : ℝ) = Ioc (1 / 2 : ℝ) 12 ∪ Ioi (12 : ℝ) := (Set.Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
    have hdisj : Disjoint (Ioc (1 / 2 : ℝ) 12) (Ioi (12 : ℝ)) := Set.disjoint_left.mpr fun x hx1 hx2 => not_lt.mpr hx1.2 hx2
    rw [hu, setIntegral_union hdisj measurableSet_Ioi (hint_all _ _ (by norm_num) (by norm_num))
      (integrableOn_exp_neg_div_Ioi (by norm_num))]
  have htail_nn : 0 ≤ ∫ w in Ioi (12 : ℝ), Real.exp (-w) / w :=
    setIntegral_nonneg measurableSet_Ioi fun w hw => div_nonneg (Real.exp_pos _).le (by linarith [Set.mem_Ioi.mp hw])
  have htail_ub : ∫ w in Ioi (12 : ℝ), Real.exp (-w) / w ≤ (31 / 5000000 : ℝ) / 12 := by
    calc ∫ w in Ioi (12 : ℝ), Real.exp (-w) / w
        ≤ ∫ w in Ioi (12 : ℝ), Real.exp (-w) / 12 := by
          refine setIntegral_mono_on (integrableOn_exp_neg_div_Ioi (by norm_num))
            ((integrableOn_exp_neg_Ioi 12).div_const 12) measurableSet_Ioi fun w hw => ?_
          exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) (le_of_lt hw)
      _ = Real.exp (-12) / 12 := by rw [integral_div, integral_exp_neg_Ioi 12]
      _ ≤ (31 / 5000000 : ℝ) / 12 := div_le_div_of_nonneg_right hE20.2 (by norm_num)
  constructor <;> linarith [hsplit_tail, hsum, htail_nn, htail_ub,
    hI00.1, hI01.1, hI02.1, hI03.1, hI04.1, hI05.1, hI06.1, hI07.1, hI08.1, hI09.1,
    hI10.1, hI11.1, hI12.1, hI13.1, hI14.1, hI15.1, hI16.1, hI17.1, hI18.1, hI19.1,
    hI00.2, hI01.2, hI02.2, hI03.2, hI04.2, hI05.2, hI06.2, hI07.2, hI08.2, hI09.2,
    hI10.2, hI11.2, hI12.2, hI13.2, hI14.2, hI15.2, hI16.2, hI17.2, hI18.2, hI19.2]

/-- Certified rational enclosure:
`(16 / 3) * exp(-√e * E₁(1/2)) ∈ (2.1192, 2.1193)`. -/
theorem threeExp_alt_ratio_bounds :
    (21192 / 10000 : ℝ) < (16 / 3 : ℝ) * Real.exp (-Real.sqrt (Real.exp 1) * expIntOne (1 / 2)) ∧
    (16 / 3 : ℝ) * Real.exp (-Real.sqrt (Real.exp 1) * expIntOne (1 / 2)) < (21193 / 10000 : ℝ) := by
  -- Bounds on `√e = exp(1/2)`:
  have hsqe : Real.sqrt (Real.exp 1) = Real.exp (1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; norm_num
  obtain ⟨hsq_lo_t, hsq_hi_t⟩ := taylorExp_bounds (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hsq_lo : (1648719 / 1000000 : ℝ) ≤ Real.sqrt (Real.exp 1) := by
    rw [hsqe]; unfold taylorExpLo at hsq_lo_t; norm_num at hsq_lo_t; linarith
  have hsq_hi : Real.sqrt (Real.exp 1) ≤ (1648725 / 1000000 : ℝ) := by
    rw [hsqe]; unfold taylorExpHi taylorExpLo at hsq_hi_t; norm_num at hsq_hi_t; linarith
  obtain ⟨hE_lo, hE_hi⟩ := expIntOne_half_bounds
  -- Product `u = √e * E₁(1/2) ∈ [0.922892, 0.922931]`:
  have hu_lo : (922892 / 1000000 : ℝ) ≤ Real.sqrt (Real.exp 1) * expIntOne (1 / 2) := by
    have h := mul_le_mul hsq_lo hE_lo (by norm_num) (by positivity)
    linarith
  have hu_hi : Real.sqrt (Real.exp 1) * expIntOne (1 / 2) ≤ (922931 / 1000000 : ℝ) := by
    have h := mul_le_mul hsq_hi hE_hi (by linarith) (by norm_num)
    linarith
  -- Bounds on `exp(-u)` via `exp_neg_div32` at `922931/1000000` and `922892/1000000`:
  have hexp_lo := (exp_neg_div32 (922931 / 1000000) (51463077 / 50000000) (20585231 / 20000000)
    (158941 / 400000) (3973527 / 10000000)
    (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num)
    (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)).1
  have hexp_hi := (exp_neg_div32 (922892 / 1000000) (25731507 / 25000000) (102926029 / 100000000)
    (3973681 / 10000000) (3973683 / 10000000)
    (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExpLo; norm_num)
    (by unfold taylorExpHi taylorExpLo; norm_num) (by norm_num) (by norm_num)).2
  have h1 : (158941 / 400000 : ℝ) ≤ Real.exp (-Real.sqrt (Real.exp 1) * expIntOne (1 / 2)) :=
    hexp_lo.trans (Real.exp_le_exp.mpr (by linarith))
  have h2 : Real.exp (-Real.sqrt (Real.exp 1) * expIntOne (1 / 2)) ≤ (3973683 / 10000000 : ℝ) :=
    (Real.exp_le_exp.mpr (by linarith)).trans hexp_hi
  constructor <;> linarith

/-- **Proposition 3 (`prop:ksum`):** full summary for `k ≥ 2` summands. -/
theorem ksum_reverse_epi :
    (∀ k : ℕ, 1 ≤ k → ksumConstant k ≤ ksumConstant (k + 1)) ∧
    (∀ k : ℕ, ksumConstant k ≤ 2 * Real.pi / Real.exp 1) ∧
    Tendsto ksumConstant atTop (𝓝 (2 * Real.pi / Real.exp 1)) ∧
    diffEntropy threeExpAlt = 1 + Real.log 4 - Real.sqrt (Real.exp 1) / 2 * expIntOne (1 / 2) ∧
    entropyPower threeExpAlt / (3 * entropyPower standardExponential) =
      (16 / 3 : ℝ) * Real.exp (-Real.sqrt (Real.exp 1) * expIntOne (1 / 2)) ∧
    (21192 / 10000 : ℝ) < entropyPower threeExpAlt / (3 * entropyPower standardExponential) ∧
    entropyPower threeExpAlt / (3 * entropyPower standardExponential) < (21193 / 10000 : ℝ) ∧
    (∀ k : ℕ, 3 ≤ k → (21192 / 10000 : ℝ) < ksumConstant k) := by
  refine ⟨fun k hk => ksumConstant_mono hk, ksumConstant_le_two_pi_div_e, ksumConstant_tendsto,
    diffEntropy_threeExp_alt, threeExp_alt_ratio,
    by rw [threeExp_alt_ratio]; exact threeExp_alt_ratio_bounds.1,
    by rw [threeExp_alt_ratio]; exact threeExp_alt_ratio_bounds.2, ?_⟩
  have h3 : (21192 / 10000 : ℝ) < ksumConstant 3 := by
    let fs : Fin 3 → Density 1 := ![standardExponential, reflectedExponential, standardExponential]
    have hfs : ∀ i : Fin 3, LogConcaveLineDensity (fs i) := fun i => by
      fin_cases i
      · exact logConcaveLineDensity_standardExponential
      · exact logConcaveLineDensity_reflectedExponential
      · exact logConcaveLineDensity_standardExponential
    have hconv : convTuple 2 fs = threeExpAlt := by
      simp [convTuple, threeExpAlt, fs]
    have hden : ∑ i : Fin 3, entropyPower (fs i) = 3 * entropyPower standardExponential := by
      rw [Fin.sum_univ_three]
      have href : entropyPower reflectedExponential = entropyPower standardExponential := by
        unfold entropyPower; rw [diffEntropy_reflectedExponential, diffEntropy_standardExponential]
      simp only [fs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, href]
      ring
    have hbdd : BddAbove {r : ℝ | ∃ (gs : Fin 3 → Density 1),
        (∀ i, LogConcaveLineDensity (gs i)) ∧
        r = entropyPower (convTuple 2 gs) / ∑ i : Fin 3, entropyPower (gs i)} :=
      ⟨2 * Real.pi / Real.exp 1, by
        rintro _ ⟨gs, hgs, rfl⟩
        have hd : 0 < ∑ i : Fin 3, entropyPower (gs i) :=
          Finset.sum_pos (fun i _ => entropyPower_pos (gs i)) Finset.univ_nonempty
        exact (div_le_iff₀ hd).mpr (entropyPower_convTuple_le 2 gs hgs)⟩
    have hle : entropyPower threeExpAlt / (3 * entropyPower standardExponential) ≤ ksumConstant 3 := by
      rw [← hconv, ← hden]
      exact le_csSup hbdd ⟨fs, hfs, rfl⟩
    have hgt : (21192 / 10000 : ℝ) < entropyPower threeExpAlt / (3 * entropyPower standardExponential) := by
      rw [threeExp_alt_ratio]; exact threeExp_alt_ratio_bounds.1
    linarith
  intro k hk
  have hmono_le : ∀ n : ℕ, ksumConstant 3 ≤ ksumConstant (3 + n) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      exact ih.trans (ksumConstant_mono (by omega))
  have hk_eq : k = 3 + (k - 3) := by omega
  rw [hk_eq]
  exact lt_of_lt_of_le h3 (hmono_le (k - 3))

end InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstant
