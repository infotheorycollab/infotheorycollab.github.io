import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ProjectionShiftDPI
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
/-- Adding independent noise cannot reduce signal entropy, under finite reference costs. -/
theorem independent_shift_signal_entropy_le {Γ : Type*} [MeasurableSpace Γ]
    {d : ℕ} (μ : Measure Γ) [IsProbabilityMeasure μ]
    (ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure ν]
    (b : Γ → Fin d → ℝ) (hb : Measurable b)
    (hm : ∀ i, Integrable (fun x => (x i)^2) (μ.map b))
    (hk : klDiv (μ.map b) (vectorGaussian (0 : Fin d → ℝ) 1) ≠ ⊤)
    (ht : ∀ i, Integrable (fun z => (z.2 i)^2)
      (conditionalTranslate (ν.prod (μ.map b)) id))
    (hkt : conditionalReferenceKL (conditionalTranslate (ν.prod (μ.map b)) id)
      (vectorGaussian (0 : Fin d → ℝ) 1) ≠ ⊤) :
    canonicalDensityEntropy volume (μ.map b) ≤
      canonicalDensityEntropy volume (conditionalTranslate (μ.prod ν) b).snd := by
  let σ := μ.map b
  haveI : IsProbabilityMeasure σ := (Measure.isProbabilityMeasure_map_iff hb.aemeasurable).mpr inferInstance
  have hh := independent_shift_information_canonical ν σ id measurable_id hm ht hk hkt
  have hn : 0 ≤ (jointMutualInformation (conditionalTranslate (ν.prod σ) id)).toReal := ENNReal.toReal_nonneg
  have heq : (conditionalTranslate (ν.prod σ) id).snd = (conditionalTranslate (μ.prod ν) b).snd := by
    have hp := Measure.map_prod_map μ ν hb measurable_id
    rw [Measure.map_id] at hp
    change σ.prod ν = (μ.prod ν).map (Prod.map b id) at hp
    have hs : (σ.prod ν).map Prod.swap = ν.prod σ := Measure.prod_swap
    unfold conditionalTranslate Measure.snd
    rw [Measure.map_map measurable_snd (by fun_prop), ← hs,
      Measure.map_map (by fun_prop) measurable_swap,
      Measure.map_map measurable_snd (by fun_prop), hp,
      Measure.map_map (by fun_prop) (hb.prodMap measurable_id)]
    congr 1
    funext z
    simp [Function.comp_def, Prod.map, add_comm]
  change (jointMutualInformation (conditionalTranslate (ν.prod σ) id)).toReal = _ at hh
  rw [heq] at hh
  linarith
open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``independent_shift_signal_entropy_le).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "independent_shift_signal_entropy_le depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
