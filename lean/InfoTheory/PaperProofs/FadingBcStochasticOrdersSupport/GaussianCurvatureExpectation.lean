import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianCurvatureIdentity
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianGainTangent
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Filter
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- Fubini representation of actual expected Gaussian gain capacity. -/
theorem gaussian_gain_curvature_expectation (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (hpos : ∀ᵐ s ∂μ, 0 ≤ s) {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun t => (a^2/(1+a*t)^2) * (∫ s, min s t ∂μ)) (Ioi 0) ∧
    (∫ s, Real.log (1+a*s) ∂μ) =
      ∫ t in Ioi (0 : ℝ), (a^2/(1+a*t)^2) * (∫ s, min s t ∂μ) := by
  let η := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
  let k := fun t : ℝ => a^2/(1+a*t)^2
  let f := fun z : ℝ × ℝ => min z.1 z.2 * k z.2
  have hk : Integrable k η := (gaussian_curvature_tail ha (le_refl (0 : ℝ))).1
  have hbound : Integrable (fun z : ℝ × ℝ => z.1 * k z.2) (μ.prod η) := hμ.mul_prod hk
  have hfmeas : Measurable f := by
    unfold f k
    fun_prop
  have hboth : ∀ᵐ z ∂μ.prod η, 0 ≤ z.1 ∧ 0 < z.2 := by
    have hset : MeasurableSet {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 < z.2} := by
      change MeasurableSet ({z : ℝ × ℝ | 0 ≤ z.1} ∩ {z : ℝ × ℝ | 0 < z.2})
      apply MeasurableSet.inter
      · exact measurableSet_le measurable_const measurable_fst
      · exact measurableSet_lt measurable_const measurable_snd
    apply (Measure.ae_prod_iff_ae_ae hset).mpr
    filter_upwards [hpos] with s hs
    have ht : ∀ᵐ t ∂η, t ∈ Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
    filter_upwards [ht] with t ht
    exact ⟨hs,ht⟩
  have hf : Integrable f (μ.prod η) := by
    apply hbound.mono' hfmeas.aestronglyMeasurable
    filter_upwards [hboth] with z hz
    have hk0 : 0 ≤ k z.2 := by dsimp [k]; positivity
    have hm : 0 ≤ min z.1 z.2 := le_min hz.1 hz.2.le
    change ‖min z.1 z.2 * k z.2‖ ≤ z.1 * k z.2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hm hk0)]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) hk0
  have hs : (∫ s, ∫ t, f (s,t) ∂η ∂μ) = ∫ s, Real.log (1+a*s) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hpos] with s hs
    simpa [f,k,η] using (gaussian_log_min_curvature ha hs).2
  have ht (t : ℝ) : (∫ s, f (s,t) ∂μ) = k t * (∫ s, min s t ∂μ) := by
    dsimp [f]
    rw [integral_mul_const, mul_comm]
  constructor
  · exact hf.integral_prod_right.congr (ae_of_all _ ht)
  · rw [← hs, integral_integral_swap (f := fun s t => f (s,t)) hf]
    exact integral_congr_ae (ae_of_all _ ht)

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``gaussian_gain_curvature_expectation).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "gaussian_gain_curvature_expectation depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.FadingBcStochasticOrders
