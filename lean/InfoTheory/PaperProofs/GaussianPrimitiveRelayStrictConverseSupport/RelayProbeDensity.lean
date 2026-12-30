import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.Pinning

/-! Density of the Gaussian probe's marginal law. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- The probe density is the average of the Gaussian observation density over the input law. -/
noncomputable def awgnMargDensity {n : ℕ} (μ : Measure (V n)) (t : ℝ) (a : V n) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (gd 1 (a - Real.sqrt t • z)) ∂μ

theorem measurable_awgnDensity {n : ℕ} (t : ℝ) :
    Measurable (fun p : V n × V n => ENNReal.ofReal (gd 1 (p.2 - Real.sqrt t • p.1))) :=
  ((measurable_gd 1).comp (measurable_snd.sub
    ((measurable_const (a := Real.sqrt t)).smul measurable_fst))).ennreal_ofReal

theorem measurable_awgnMargDensity {n : ℕ} (μ : Measure (V n)) [IsFiniteMeasure μ] (t : ℝ) :
    Measurable (awgnMargDensity μ t) :=
  (measurable_awgnDensity t).lintegral_prod_left'

/-- The density is positive everywhere because each Gaussian component is positive. -/
theorem awgnMargDensity_pos {n : ℕ} (μ : Measure (V n)) [IsProbabilityMeasure μ]
    (t : ℝ) (a : V n) : 0 < awgnMargDensity μ t a := by
  let d (z : V n) := ENNReal.ofReal (gd 1 (a - Real.sqrt t • z))
  have hd : Measurable d :=
    ((measurable_gd 1).comp ((measurable_const (a := a)).sub
      ((measurable_const (a := Real.sqrt t)).smul measurable_id))).ennreal_ofReal
  change 0 < ∫⁻ z, d z ∂μ
  have hSupport : Function.support d = Set.univ := by
    ext z
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (ENNReal.ofReal_pos.mpr (gd_pos zero_lt_one (a - Real.sqrt t • z))).ne'
  have hμ : 0 < μ (Function.support d) := by
    rw [hSupport, measure_univ]
    exact zero_lt_one
  exact (lintegral_pos_iff_support (μ := μ) (f := d) hd).2 hμ

/-- The probe density is bounded by the maximum of the standard Gaussian density. -/
theorem awgnMargDensity_le {n : ℕ} (μ : Measure (V n)) [IsProbabilityMeasure μ]
    (t : ℝ) (a : V n) : awgnMargDensity μ t a ≤ ENNReal.ofReal (gd 1 (0 : V n)) := by
  have hLe (z : V n) : gd 1 z ≤ gd 1 (0 : V n) := by
    unfold gd
    rw [nsq_zero]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hz := nsq_nonneg z
    linarith
  calc
    _ ≤ ∫⁻ _ : V n, ENNReal.ofReal (gd 1 (0 : V n)) ∂μ :=
      lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (hLe _)
    _ = _ := by simp

private theorem awgnMargDensity_lintegral {n : ℕ}
    (μ : Measure (V n)) [IsProbabilityMeasure μ] (t : ℝ)
    {F : V n → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, ∫⁻ a, F (Real.sqrt t • z + a) ∂(gam n 1) ∂μ) =
      ∫⁻ a, awgnMargDensity μ t a * F a := by
  let g (z a : V n) := ENNReal.ofReal (gd 1 (a - Real.sqrt t • z))
  let H (z a : V n) := g z a * F a
  have hH : Measurable (Function.uncurry H) :=
    (measurable_awgnDensity t).mul (hF.comp measurable_snd)
  have hShift (z : V n) :
      (∫⁻ a, F (Real.sqrt t • z + a) ∂(gam n 1)) = ∫⁻ a, H z a := by
    rw [lintegral_gam_shift_one _ hF]
    exact lintegral_congr fun a => mul_comm (F a) (g z a)
  have hAverage (a : V n) : (∫⁻ z, H z a ∂μ) = awgnMargDensity μ t a * F a := by
    have hD : Measurable (fun z : V n => g z a) :=
      ((measurable_gd 1).comp ((measurable_const (a := a)).sub
        ((measurable_const (a := Real.sqrt t)).smul measurable_id))).ennreal_ofReal
    exact lintegral_mul_const (μ := μ) (F a) hD
  calc
    _ = ∫⁻ z, ∫⁻ a, H z a ∂(volume : Measure (V n)) ∂μ := lintegral_congr hShift
    _ = ∫⁻ a, ∫⁻ z, H z a ∂μ ∂(volume : Measure (V n)) :=
      lintegral_lintegral_swap (μ := μ) (ν := (volume : Measure (V n))) (f := H) hH.aemeasurable
    _ = _ := lintegral_congr hAverage

/-- The output law of the Gaussian probe has the mixture density. -/
theorem awgnMarg_eq_withDensity {n : ℕ} (μ : Measure (V n)) [IsProbabilityMeasure μ] (t : ℝ) :
    awgnMarg μ t = volume.withDensity (awgnMargDensity μ t) := by
  let Y (p : V n × V n) := Real.sqrt t • p.1 + p.2
  have hY : Measurable Y :=
    ((measurable_const (a := Real.sqrt t)).smul measurable_fst).add measurable_snd
  have hJ : awgnMarg μ t = (μ.prod (gam n 1)).map Y := by
    rw [awgnMarg, awgnJoint, Measure.map_map measurable_snd (measurable_fst.prodMk hY)]
    rfl
  rw [hJ]
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hFY : Measurable (fun p : V n × V n => F (Y p)) := hF.comp hY
  rw [lintegral_map hF hY, lintegral_prod _ hFY.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_awgnMargDensity μ t) hF]
  exact awgnMargDensity_lintegral μ t hF

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
