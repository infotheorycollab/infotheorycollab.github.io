import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! The selected word in the ideal iid book experiment has the input law. -/

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

variable {J U G : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
  [MeasurableSpace U] [MeasurableSpace G]

theorem measurable_selectedWord : Measurable (fun p : J × (J → U) => p.2 p.1) :=
  measurable_from_prod_countable_right fun j => measurable_pi_apply j

/-- An independent index into an iid book selects a word with the common
row law, including when the index represents a message and bin pair. -/
theorem ideal_selectedWord_law (ν : Measure J) [IsProbabilityMeasure ν]
    (μ : Measure U) [IsProbabilityMeasure μ] :
    (ν.prod (Measure.pi fun _ : J => μ)).map (fun p => p.2 p.1) = μ := by
  ext s hs
  rw [Measure.map_apply measurable_selectedWord hs,
    Measure.prod_apply (measurable_selectedWord hs)]
  have he (j : J) : (Measure.pi fun _ : J => μ) ((Function.eval j) ⁻¹' s) = μ s :=
    (measurePreserving_eval (fun _ : J => μ) j).measure_preimage hs.nullMeasurableSet
  change (∫⁻ j, (Measure.pi fun _ : J => μ) ((Function.eval j) ⁻¹' s) ∂ν) = _
  simp [he]

/-- The selected word and the subsequently sampled state or observation have
exactly the law obtained by applying the physical kernel to one input word. -/
theorem ideal_selectedWord_observation (ν : Measure J) [IsProbabilityMeasure ν]
    (μ : Measure U) [IsProbabilityMeasure μ] (K : Kernel U G) [IsMarkovKernel K] :
    ((ν.prod (Measure.pi fun _ : J => μ)) ⊗ₘ K.comap _ measurable_selectedWord).map
      (fun p => (p.1.2 p.1.1, p.2)) = μ ⊗ₘ K := by
  let ev := fun p : J × (J → U) => p.2 p.1
  have hev : Measurable ev := measurable_selectedWord
  have hpair : Measurable (fun p : (J × (J → U)) × G => (ev p.1, p.2)) :=
    (hev.comp measurable_fst).prodMk measurable_snd
  let book := ν.prod (Measure.pi fun _ : J => μ)
  have hlaw : book.map ev = μ := ideal_selectedWord_law ν μ
  change ((book ⊗ₘ K.comap ev hev).map (fun p => (ev p.1, p.2))) = μ ⊗ₘ K
  ext s hs
  rw [Measure.map_apply hpair hs, Measure.compProd_apply (hpair hs),
    Measure.compProd_apply hs]
  conv_rhs =>
    rw [← hlaw, lintegral_map (Kernel.measurable_kernel_prodMk_left (κ := K) hs) hev]
  rfl

open Lean in
run_cmd do
  for result in #[``measurable_selectedWord, ``ideal_selectedWord_law, ``ideal_selectedWord_observation] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
