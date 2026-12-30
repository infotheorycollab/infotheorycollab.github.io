import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.IdealBookReorder
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.ConditionalNoise

/-! Fixed-book ideal receiver laws with the chosen index retained. -/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

noncomputable section

private abbrev V (n : ℕ) := Fin n → ℝ

variable {M J N Y : Type*} [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M]
    [Fintype J] [Nonempty J] [MeasurableSpace J] [MeasurableSingletonClass J]
    [MeasurableSpace N] [MeasurableSpace Y] {n : ℕ}

/-- A fixed ideal book followed by independent receiver noise is the
experiment with an independent index and the receiver row of its word. -/
theorem idealBookReceiver_law (U : Measure M) [IsProbabilityMeasure U]
    (ν : Measure J) [IsProbabilityMeasure ν] (d : ℝ) (v : NNReal) (w : M × J → V n)
    (σ : Measure N) [IsProbabilityMeasure σ] {f : (V n × V n) × N → Y} (hf : Measurable f) :
    let ideal := (U ⊗ₘ idealBookStateKernel ν d v w).map MeasurableEquiv.prodAssoc.symm
    (ideal.prod σ).map (fun p => ((p.1.1.1,p.1.2),f ((w (p.1.1.1,p.1.2),p.1.1.2),p.2))) =
      (U.prod ν) ⊗ₘ (conditionalNoiseKernel (gaussianAffineRows d v) σ f).comap
        w (measurable_of_countable w) := by
  intro ideal
  let E : ((M × V n) × J) ≃ᵐ ((M × J) × V n) := bookStateIndexEquiv
  let K := (gaussianAffineRows d v).comap w (measurable_of_countable w)
  let g := fun p : ((M × J) × V n) × N => f ((w p.1.1,p.1.2),p.2)
  have hg : Measurable g := hf.comp
    ((((measurable_of_countable w).comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hRet : Measurable (fun p : ((M × J) × V n) × N => (p.1.1,g p)) :=
    (measurable_fst.comp measurable_fst).prodMk hg
  have hMap := Measure.map_prod_map ideal σ E.measurable (measurable_id : Measurable (id : N → N))
  rw [Measure.map_id, show ideal.map E = (U.prod ν) ⊗ₘ K from
    idealBookState_reorder U ν d v w] at hMap
  calc
    _ = (((U.prod ν) ⊗ₘ K).prod σ).map (fun p => (p.1.1,g p)) := by
      rw [hMap, Measure.map_map hRet (E.measurable.prodMap measurable_id)]
      rfl
    _ = (U.prod ν) ⊗ₘ conditionalNoiseKernel K σ g :=
      conditionalNoiseKernel_joint (U.prod ν) K σ hg
    _ = _ := by
      congr 1
      ext1 i
      rw [conditionalNoiseKernel_apply K σ hg, Kernel.comap_apply, Kernel.comap_apply,
        conditionalNoiseKernel_apply (gaussianAffineRows d v) σ hf]

open Lean in
run_cmd do
  let ax ← Lean.collectAxioms ``idealBookReceiver_law
  let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "idealBookReceiver_law depends on disallowed axioms: {extra}"

end

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
