import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.FiniteObservation
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.BorelPolygon

/-! Quantizing an auxiliary without changing the channel input marginal. -/

open Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]

private theorem map_auxiliary_channel (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (ρ : Measure (U × ℂ)) (f : U → V) (hf : Measurable f) :
    ((Kernel.id ∥ₖ fadingReceiverKernel μ) ∘ₘ ρ.map (Prod.map f id)) =
      ((Kernel.id ∥ₖ fadingReceiverKernel μ) ∘ₘ ρ).map (Prod.map f id) := by
  rw [← Measure.deterministic_comp_eq_map (hf.prodMap measurable_id),
    ← Measure.deterministic_comp_eq_map (hf.prodMap measurable_id),
    ← Kernel.deterministic_parallelComp_deterministic,
    ← Kernel.deterministic_parallelComp_deterministic,
    Measure.comp_assoc, Measure.comp_assoc, Kernel.parallelComp_comp_parallelComp,
    Kernel.parallelComp_comp_parallelComp]
  change ((Kernel.id ∘ₖ Kernel.deterministic f hf) ∥ₖ
      (fadingReceiverKernel μ ∘ₖ Kernel.id)) ∘ₘ ρ =
    ((Kernel.deterministic f hf ∘ₖ Kernel.id) ∥ₖ
      (Kernel.id ∘ₖ fadingReceiverKernel μ)) ∘ₘ ρ
  rw [Kernel.id_comp, Kernel.comp_id, Kernel.comp_id, Kernel.id_comp]

private theorem pushforward_input (ρ : Measure (U × ℂ)) (f : U → V) (hf : Measurable f) :
    (ρ.map (Prod.map f id)).snd = ρ.snd := by
  unfold Measure.snd
  rw [Measure.map_map measurable_snd (hf.prodMap measurable_id)]
  rfl

private theorem prefix_information_le {A B Y : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Y]
    (J : Measure (A × Y)) [IsFiniteMeasure J] (f : A → B) (hf : Measurable f) :
    jointInformation (J.map (Prod.map f id)) ≤ jointInformation J := by
  have hm : Measurable (Prod.map f (id : Y → Y)) := hf.prodMap measurable_id
  have hfst : (J.map (Prod.map f id)).fst = J.fst.map f := by
    unfold Measure.fst
    rw [Measure.map_map measurable_fst hm, Measure.map_map hf measurable_fst]
    rfl
  have hsnd : (J.map (Prod.map f id)).snd = J.snd := by
    unfold Measure.snd
    rw [Measure.map_map measurable_snd hm]
    rfl
  have hprod := Measure.map_prod_map J.fst J.snd hf (measurable_id : Measurable (id : Y → Y))
  rw [Measure.map_id] at hprod
  rw [jointInformation, jointInformation, hfst, hsnd, hprod]
  exact klDiv_map_le _ _ hm

/-- The conditional input kernel after any measurable coarsening of U
has exactly the original unconditional input law. -/
theorem fading_coarsen_input (ρ : Measure U) [IsProbabilityMeasure ρ]
    (P : Kernel U ℂ) [IsMarkovKernel P] (f : U → V) (hf : Measurable f) :
    let J := (ρ ⊗ₘ P).map (Prod.map f id)
    J.condKernel ∘ₘ J.fst = P ∘ₘ ρ := by
  intro J
  rw [← Measure.snd_compProd, J.disintegrate J.condKernel]
  exact (pushforward_input _ _ hf).trans (Measure.snd_compProd _ _)

/-- Coarsening U increases the conditional input information for the
strong receiver. Only finiteness of the original input information is used. -/
theorem fading_coarsen_conditional (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (ρ : Measure U) [IsProbabilityMeasure ρ] (P : Kernel U ℂ) [IsMarkovKernel P]
    (f : U → V) (hf : Measurable f)
    (hfin : fadingAuxiliaryInformation μ ((P ∘ₘ ρ).map (fun x => (x,x))) ≠ ∞) :
    let J := (ρ ⊗ₘ P).map (Prod.map f id)
    fadingConditionalInformation μ ρ P ≤ fadingConditionalInformation μ J.fst J.condKernel := by
  intro J
  have hJ : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff (hf.prodMap measurable_id).aemeasurable).mpr inferInstance
  have h := fading_information_chain μ J.fst J.condKernel
  rw [show J.condKernel ∘ₘ J.fst = P ∘ₘ ρ from fading_coarsen_input ρ P f hf,
    J.disintegrate J.condKernel] at h
  have hu : fadingAuxiliaryInformation μ J ≤ fadingAuxiliaryInformation μ (ρ ⊗ₘ P) := by
    unfold fadingAuxiliaryInformation J
    rw [map_auxiliary_channel μ _ f hf]
    exact prefix_information_le _ f hf
  have huf : fadingAuxiliaryInformation μ J ≠ ∞ := by
    rw [h] at hfin
    exact (ENNReal.add_ne_top.mp hfin).1
  apply (ENNReal.add_le_add_iff_left huf).mp
  rw [← h, fading_information_chain]
  exact add_le_add hu le_rfl

/-- Quantizing only U recovers the weak receiver's physical coherent
information in the limit. -/
theorem fadingBits_information_tendsto [MeasurableSpace.CountablyGenerated U]
    (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (J : Measure (U × ℂ)) [IsProbabilityMeasure J]
    (hfin : fadingAuxiliaryInformation μ J ≠ ∞) :
    Tendsto (fun n => fadingAuxiliaryInformation μ (J.map (Prod.map (fadingBits n) id)))
      atTop (𝓝 (fadingAuxiliaryInformation μ J)) := by
  unfold fadingAuxiliaryInformation
  refine (jointInformation_fadingBits_tendsto
    ((Kernel.id ∥ₖ fadingReceiverKernel μ) ∘ₘ J) hfin).congr (fun n => ?_)
  rw [map_auxiliary_channel μ J _ (measurable_fadingBits n)]

open Lean in
run_cmd do
  for result in #[``fading_coarsen_input, ``fading_coarsen_conditional,
      ``fadingBits_information_tendsto] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
