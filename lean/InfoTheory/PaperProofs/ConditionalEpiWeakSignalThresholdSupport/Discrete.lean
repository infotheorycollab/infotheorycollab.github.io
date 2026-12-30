import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.RareMass
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open Set
namespace Rare
variable {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

def weights : Measure ℕ := Measure.count.withDensity fun j => ENNReal.ofReal (mass j)
def discrete : Measure ℝ := weights.map location

instance weights_probability : IsProbabilityMeasure weights := by
  constructor
  rw [weights,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,lintegral_count,
    ← ENNReal.ofReal_tsum_of_nonneg normalized.1 normalized.2.summable,normalized.2.tsum_eq,
    ENNReal.ofReal_one]

theorem singleton (j : ℕ) : weights.real {j} = mass j := by
  rw [measureReal_def,weights,withDensity_apply _ (measurableSet_singleton _),lintegral_singleton]
  simp [ENNReal.toReal_ofReal (normalized.1 j)]

instance discrete_probability : IsProbabilityMeasure discrete :=
  (Measure.isProbabilityMeasure_map_iff (μ := weights) (measurable_of_countable location).aemeasurable).mpr inferInstance

theorem discrete_second : Integrable (fun x => ‖x‖^2) discrete := by
  refine (integrable_map_measure (by fun_prop) (measurable_of_countable location).aemeasurable).mpr ?_
  rw [weights,integrable_withDensity_iff_integrable_smul' (measurable_of_countable _)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),integrable_count_iff]
  refine second_series.congr fun j => ?_
  simp [ENNReal.toReal_ofReal (normalized.1 j),smul_eq_mul,
    abs_of_nonneg (normalized.1 j),Real.norm_eq_abs]

theorem discrete_tail {j : ℕ} (hj : 0 < j) :
    (4*(j:ℝ)^2 * radius j ^ 2)⁻¹ ≤ discrete.real (Ici (radius j)) := by
  have he : (4*(j:ℝ)^2 * radius j ^ 2)⁻¹ = weights.real {j} := by
    rw [singleton,mass,if_neg hj.ne'];rfl
  rw [he,measureReal_def,discrete,measureReal_def,Measure.map_apply
    (measurable_of_countable _) measurableSet_Ici]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
  exact Set.singleton_subset_iff.mpr (by simp [location,hj.ne'])

end Rare

open Lean in
run_cmd do
  for n in #[``Rare.weights_probability, ``Rare.singleton, ``Rare.discrete_probability, ``Rare.discrete_second, ``Rare.discrete_tail] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
