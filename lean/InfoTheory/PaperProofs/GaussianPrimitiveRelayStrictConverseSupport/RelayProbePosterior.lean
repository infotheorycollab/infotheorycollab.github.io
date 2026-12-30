import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeDensity
import Mathlib.Probability.Kernel.WithDensity

/-! Bayes' rule for the Gaussian probe, as a disintegration of its joint law. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- The posterior density relative to the input law. -/
noncomputable def awgnPosteriorRatio {n : ℕ} (μ : Measure (V n)) (t : ℝ)
    (a z : V n) : ℝ≥0∞ :=
  ENNReal.ofReal (gd 1 (a - Real.sqrt t • z)) / awgnMargDensity μ t a

theorem measurable_awgnPosteriorRatio {n : ℕ} (μ : Measure (V n)) [IsFiniteMeasure μ] (t : ℝ) :
    Measurable (Function.uncurry (awgnPosteriorRatio μ t)) :=
  ((measurable_awgnDensity t).comp measurable_swap).div
    ((measurable_awgnMargDensity μ t).comp measurable_fst)

private theorem awgnMargDensity_ne_top {n : ℕ} (μ : Measure (V n)) [IsProbabilityMeasure μ]
    (t : ℝ) (a : V n) : awgnMargDensity μ t a ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (awgnMargDensity_le μ t a)

/-- The conditional input law given a Gaussian observation. -/
noncomputable def awgnPosterior {n : ℕ} (μ : Measure (V n)) [IsProbabilityMeasure μ]
    (t : ℝ) : Kernel (V n) (V n) :=
  (Kernel.const (V n) μ).withDensity (awgnPosteriorRatio μ t)

theorem awgnPosterior_apply {n : ℕ} (μ : Measure (V n)) [IsProbabilityMeasure μ] (t : ℝ) (a : V n) :
    awgnPosterior μ t a = μ.withDensity (awgnPosteriorRatio μ t a) := by
  rw [awgnPosterior, Kernel.withDensity_apply _ (measurable_awgnPosteriorRatio μ t), Kernel.const_apply]

instance {n : ℕ} (μ : Measure (V n)) [IsProbabilityMeasure μ] (t : ℝ) :
    IsMarkovKernel (awgnPosterior μ t) := by
  refine ⟨fun a => ⟨?_⟩⟩
  rw [awgnPosterior_apply, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  let d := awgnMargDensity μ t a
  let g (z : V n) := ENNReal.ofReal (gd 1 (a - Real.sqrt t • z))
  have hMeas : Measurable g :=
    ((measurable_gd 1).comp ((measurable_const (a := a)).sub
      ((measurable_const (a := Real.sqrt t)).smul measurable_id))).ennreal_ofReal
  change (∫⁻ z, g z / d ∂μ) = 1
  simp_rw [div_eq_mul_inv]
  exact (lintegral_mul_const (μ := μ) d⁻¹ hMeas).trans
    (ENNReal.mul_inv_cancel (awgnMargDensity_pos μ t a).ne' (awgnMargDensity_ne_top μ t a))

/-- The posterior kernel gives the actual joint law when composed with the probe marginal. -/
theorem awgnJoint_swap_eq_awgnPosterior {n : ℕ} (μ : Measure (V n)) [IsProbabilityMeasure μ] (t : ℝ) :
    (awgnJoint μ t).map Prod.swap = awgnMarg μ t ⊗ₘ awgnPosterior μ t := by
  let T (p : V n × V n) := (p.1, Real.sqrt t • p.1 + p.2)
  have hT : Measurable T := measurable_fst.prodMk
    (((measurable_const (a := Real.sqrt t)).smul measurable_fst).add measurable_snd)
  have hJoint : IsProbabilityMeasure (awgnJoint μ t) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (awgnMarg μ t) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 hJoint
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  let H (p : V n × V n) := ENNReal.ofReal (gd 1 (p.2 - Real.sqrt t • p.1)) * F (p.2, p.1)
  have hH : Measurable H := (measurable_awgnDensity t).mul (hF.comp measurable_swap)
  have hFT : Measurable (fun p => F (Prod.swap (T p))) := hF.comp (measurable_swap.comp hT)
  have hInner : Measurable (fun a => ∫⁻ z, F (a, z) ∂(awgnPosterior μ t a)) :=
    hF.lintegral_kernel_prod_right'
  change (∫⁻ p, F p ∂(((μ.prod (gam n 1)).map T).map Prod.swap)) = _
  rw [Measure.map_map measurable_swap hT, lintegral_map hF (measurable_swap.comp hT)]
  change (∫⁻ p, F (Prod.swap (T p)) ∂(μ.prod (gam n 1))) = _
  rw [lintegral_prod _ hFT.aemeasurable, Measure.lintegral_compProd hF, awgnMarg_eq_withDensity μ t,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_awgnMargDensity μ t) hInner]
  change (∫⁻ z, ∫⁻ a, F (Real.sqrt t • z + a, z) ∂(gam n 1) ∂μ) =
    ∫⁻ a, awgnMargDensity μ t a * (∫⁻ z, F (a, z) ∂(awgnPosterior μ t a))
  calc
    _ = ∫⁻ z, ∫⁻ a, H (z, a) ∂(volume : Measure (V n)) ∂μ := by
      refine lintegral_congr fun z => ?_
      have hFz : Measurable (fun a : V n => F (a, z)) :=
        hF.comp measurable_prodMk_right
      rw [lintegral_gam_shift_one (Real.sqrt t • z) hFz]
      exact lintegral_congr fun a => mul_comm _ _
    _ = ∫⁻ p, H p ∂(μ.prod volume) := (lintegral_prod _ hH.aemeasurable).symm
    _ = ∫⁻ a, ∫⁻ z, H (z, a) ∂μ ∂(volume : Measure (V n)) :=
      lintegral_prod_symm _ hH.aemeasurable
    _ = _ := by
      refine lintegral_congr fun a => ?_
      have hFibre : Measurable (fun z => F (a, z)) := hF.comp measurable_prodMk_left
      have hD : Measurable (fun z : V n => ENNReal.ofReal (gd 1 (a - Real.sqrt t • z))) :=
        ((measurable_gd 1).comp ((measurable_const (a := a)).sub
          ((measurable_const (a := Real.sqrt t)).smul measurable_id))).ennreal_ofReal
      have hRatio : Measurable (awgnPosteriorRatio μ t a) := hD.div measurable_const
      rw [awgnPosterior_apply, lintegral_withDensity_eq_lintegral_mul _ hRatio hFibre,
        ← lintegral_const_mul _ (hRatio.mul hFibre)]
      refine lintegral_congr fun z => ?_
      let d := awgnMargDensity μ t a
      let g := ENNReal.ofReal (gd 1 (a - Real.sqrt t • z))
      change g * F (a, z) = d * (g / d * F (a, z))
      rw [div_eq_mul_inv, show d * (g * d⁻¹ * F (a, z)) = (d * d⁻¹) * (g * F (a, z)) by ac_rfl,
        ENNReal.mul_inv_cancel (awgnMargDensity_pos μ t a).ne' (awgnMargDensity_ne_top μ t a), one_mul]

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
