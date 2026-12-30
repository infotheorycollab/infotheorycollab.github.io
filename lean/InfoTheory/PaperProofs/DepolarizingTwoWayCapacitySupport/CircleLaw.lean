import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Carleman
open MeasureTheory Metric
open scoped ENNReal

/-- Normalized arclength on the unit circle. -/
def circleLaw : Measure ℂ :=
  ENNReal.ofReal ((2*π)⁻¹) •
    (volume.restrict (Set.Ioc 0 (2*π))).map (circleMap 0 1)

theorem circle_int {f : ℂ → ℝ} (hf : Measurable f) :
    ∫ z, f z ∂circleLaw = Real.circleAverage f 0 1 := by
  rw [circleLaw,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    integral_map (by fun_prop) hf.aestronglyMeasurable, Real.circleAverage_def,
    intervalIntegral.integral_of_le (by positivity)]

theorem circle_mem : ∀ᵐ z ∂circleLaw, z ∈ sphere (0:ℂ) 1 := by
  apply Measure.ae_smul_measure
  refine (ae_map_iff (by fun_prop) isClosed_sphere.measurableSet).2 ?_
  exact Filter.Eventually.of_forall fun θ => by
    simp [norm_circleMap_zero]

theorem circle_avoid (w : ℂ) : ∀ᵐ z ∂circleLaw, z ≠ w := by
  apply Measure.ae_smul_measure
  refine (ae_map_iff (by fun_prop) (measurableSet_eq_fun measurable_id measurable_const).compl).2 ?_
  apply ae_restrict_of_ae
  exact measure_eq_zero_iff_ae_notMem.mp
    (((Set.countable_singleton w).preimage_circleMap 0 (one_ne_zero : (1:ℝ) ≠ 0)).measure_zero _)

instance : IsProbabilityMeasure circleLaw := by
  constructor
  rw [circleLaw,smul_apply,Measure.map_apply (by fun_prop) MeasurableSet.univ,
    Set.preimage_univ,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Ioc,
    sub_zero,smul_eq_mul,← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ (by positivity),
    ENNReal.ofReal_one]

theorem circle_integrable {f : ℂ → ℝ} (hf : Measurable f) (hi : CircleIntegrable f 0 1) :
    Integrable f circleLaw := by
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  apply (integrable_map_measure hf.aestronglyMeasurable (by fun_prop)).2
  exact hi.1

theorem log_integrable (w : ℂ) : Integrable (fun z : ℂ => Real.log ‖z-w‖) circleLaw := by
  apply circle_integrable (by fun_prop)
  exact MeromorphicOn.circleIntegrable_log_norm (f := fun z => z-w) (by fun_prop)

end Carleman

open Lean in
run_cmd do
  for n in #[``Carleman.circle_int, ``Carleman.circle_mem, ``Carleman.circle_avoid, ``Carleman.circle_integrable, ``Carleman.log_integrable] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
