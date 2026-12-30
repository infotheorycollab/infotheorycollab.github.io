import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.AmbientPoissonSplit
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! A Markov kernel implementing thinning and independent addition on Poisson rows. -/

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal NNReal unitInterval

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

open InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

private noncomputable def bernoulliConfigurationKernel (p : I) :
    Kernel ℕ (PoissonCellConfiguration Bool) :=
  ⟨fun n => (Measure.pi (fun _ : Fin n => bernoulliMeasure true false p)).map (Sigma.mk n),
    Measurable.of_discrete⟩

private theorem measurable_bool_configuration_mk (n : ℕ) :
    Measurable (Sigma.mk (β := fun k : ℕ => Fin k → Bool) n) := by
  intro s hs
  exact (MeasurableSpace.measurableSet_iInf.mp hs) n

private instance (p : I) : IsMarkovKernel (bernoulliConfigurationKernel p) where
  isProbabilityMeasure n := by
    change IsProbabilityMeasure
      ((Measure.pi (fun _ : Fin n => bernoulliMeasure true false p)).map
        (Sigma.mk (β := fun k : ℕ => Fin k → Bool) n))
    exact ⟨by rw [Measure.map_apply (measurable_bool_configuration_mk n) MeasurableSet.univ,
      preimage_univ, measure_univ]⟩

private theorem bernoulliConfigurationKernel_comp_poisson (p : I) (r : ℝ≥0) :
    bernoulliConfigurationKernel p ∘ₘ poissonMeasure r =
      poissonConfigurationLaw r (bernoulliMeasure true false p) := by
  rw [Measure.comp_eq_sum_of_countable]
  rfl

private noncomputable def selectedCount (x : PoissonCellConfiguration Bool) : ℕ :=
  (poissonConfigurationSplitCount ({true} : Set Bool) x).1

private theorem selectedCount_measurable : Measurable selectedCount :=
  measurable_fst.comp (poissonConfigurationSplitCount_measurable (measurableSet_singleton true))

private noncomputable def poissonThinningKernel (p : I) : Kernel ℕ ℕ :=
  (bernoulliConfigurationKernel p).map selectedCount

private instance (p : I) : IsMarkovKernel (poissonThinningKernel p) where
  isProbabilityMeasure n := by
    rw [poissonThinningKernel, Kernel.map_apply _ selectedCount_measurable]
    exact ⟨by rw [Measure.map_apply selectedCount_measurable MeasurableSet.univ,
      preimage_univ, measure_univ]⟩

private theorem thinningKernel_comp_poisson (p : I) (r : ℝ≥0) :
    poissonThinningKernel p ∘ₘ poissonMeasure r = poissonMeasure (r * toNNReal p) := by
  let ν := bernoulliMeasure true false p
  have hp : ν.real ({true} : Set Bool) = p :=
    bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) (by simp) (by simp)
  have hsplit := poisson_configuration_split_count_map ν r (measurableSet_singleton true)
  have h := congrArg (Measure.map Prod.fst) hsplit
  rw [Measure.map_map measurable_fst (poissonConfigurationSplitCount_measurable (measurableSet_singleton true)),
    Measure.map_fst_prod, measure_univ, one_smul] at h
  let p' : I := ⟨ν.real ({true} : Set Bool), measureReal_nonneg, measureReal_le_one⟩
  change (poissonConfigurationLaw r ν).map selectedCount = poissonMeasure (r * toNNReal p') at h
  have hpp : p' = p := Subtype.ext hp
  rw [hpp] at h
  rw [poissonThinningKernel, ← Measure.map_comp _ _ selectedCount_measurable,
    bernoulliConfigurationKernel_comp_poisson]
  exact h

private noncomputable def poissonAdditionKernel (s : ℝ≥0) : Kernel ℕ ℕ :=
  ⟨fun n => (poissonMeasure s).map (fun k => n + k), Measurable.of_discrete⟩

private instance (s : ℝ≥0) : IsMarkovKernel (poissonAdditionKernel s) where
  isProbabilityMeasure n := by
    change IsProbabilityMeasure ((poissonMeasure s).map (fun k => n + k))
    exact ⟨by rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ,
      preimage_univ, measure_univ]⟩

private theorem additionKernel_comp_poisson (r s : ℝ≥0) :
    poissonAdditionKernel s ∘ₘ poissonMeasure r = poissonMeasure (r + s) := by
  rw [← poissonMeasure_conv_poissonMeasure, Measure.conv]
  ext E hE
  rw [Measure.map_apply Measurable.of_discrete hE, Measure.prod_apply (Measurable.of_discrete hE),
    Measure.bind_apply hE (Kernel.aemeasurable _)]
  apply lintegral_congr
  intro n
  exact Measure.map_apply Measurable.of_discrete hE

/-- Retain each count independently with probability `p`, then add an
independent Poisson count of mean `s`. -/
noncomputable def poissonAffineKernel (p : I) (s : ℝ≥0) : Kernel ℕ ℕ :=
  poissonAdditionKernel s ∘ₖ poissonThinningKernel p

instance (p : I) (s : ℝ≥0) : IsMarkovKernel (poissonAffineKernel p s) := by
  unfold poissonAffineKernel
  infer_instance

theorem poissonAffineKernel_comp_poisson (p : I) (r s : ℝ≥0) :
    poissonAffineKernel p s ∘ₘ poissonMeasure r = poissonMeasure (r * toNNReal p + s) := by
  rw [poissonAffineKernel, ← Measure.comp_assoc, thinningKernel_comp_poisson,
    additionKernel_comp_poisson]

run_cmd do
  let result := ``poissonAffineKernel_comp_poisson
  let extra := (← Lean.collectAxioms result).filter
    (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
