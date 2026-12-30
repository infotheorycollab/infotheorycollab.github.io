import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.Prod

/-! Appending independent receiver noise and retaining the conditional input. -/

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

variable {X G N Y : Type*} [MeasurableSpace X] [MeasurableSpace G]
    [MeasurableSpace N] [MeasurableSpace Y]

/-- Draw the conditional state, add independent noise and observe a
measurable function of all three primitive variables. -/
noncomputable def conditionalNoiseKernel (K : Kernel X G) (ν : Measure N)
    (f : (X × G) × N → Y) : Kernel X Y :=
  (((Kernel.id : Kernel X X) ×ₖ K) ×ₖ Kernel.const X ν).map f

theorem conditionalNoiseKernel_markov (K : Kernel X G) [IsMarkovKernel K]
    (ν : Measure N) [IsProbabilityMeasure ν] {f : (X × G) × N → Y} (hf : Measurable f) :
    IsMarkovKernel (conditionalNoiseKernel K ν f) := by
  unfold conditionalNoiseKernel
  exact Kernel.IsMarkovKernel.map _ hf

/-- Each conditional row is the physical state/noise experiment at the
specified input value. -/
theorem conditionalNoiseKernel_apply (K : Kernel X G) [IsMarkovKernel K]
    (ν : Measure N) [IsProbabilityMeasure ν] {f : (X × G) × N → Y} (hf : Measurable f) (x : X) :
    conditionalNoiseKernel K ν f x = ((K x).prod ν).map (fun p => f ((x,p.1),p.2)) := by
  unfold conditionalNoiseKernel
  rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod]
  have hm := Measure.map_prod_map (K x) ν (measurable_prodMk_left (x := x)) measurable_id
  rw [Measure.map_id] at hm
  rw [hm, Measure.map_map hf (measurable_prodMk_left.prodMap measurable_id)]
  rfl

/-- The mixture over inputs and the explicit primitive noise experiment
give the same joint law with the input retained. -/
theorem conditionalNoiseKernel_joint (μ : Measure X) [IsProbabilityMeasure μ]
    (K : Kernel X G) [IsMarkovKernel K] (ν : Measure N) [IsProbabilityMeasure ν]
    {f : (X × G) × N → Y} (hf : Measurable f) :
    ((μ ⊗ₘ K).prod ν).map (fun p => (p.1.1,f p)) = μ ⊗ₘ conditionalNoiseKernel K ν f := by
  have hg : Measurable (fun p : (X × G) × N => (p.1.1,f p)) :=
    (measurable_fst.comp measurable_fst).prodMk hf
  haveI : IsMarkovKernel (conditionalNoiseKernel K ν f) := conditionalNoiseKernel_markov K ν hf
  ext s hs
  rw [Measure.map_apply hg hs, Measure.prod_apply (hg hs), Measure.lintegral_compProd,
    Measure.compProd_apply hs]
  swap
  · exact measurable_measure_prodMk_left (hg hs)
  apply lintegral_congr
  intro x
  rw [conditionalNoiseKernel_apply K ν hf, Measure.map_apply (by fun_prop) (measurable_prodMk_left hs),
    Measure.prod_apply ((measurable_prodMk_left hs).preimage (by fun_prop))]
  rfl

/-- Changing observation noise by a measurable map can be performed
before attaching it to a conditional state. -/
theorem conditionalNoiseKernel_map_noise {N' : Type*} [MeasurableSpace N']
    (K : Kernel X G) [IsMarkovKernel K] (ν : Measure N) [IsProbabilityMeasure ν]
    {g : N → N'} (hg : Measurable g) {f : (X × G) × N' → Y} (hf : Measurable f) :
    conditionalNoiseKernel K ν (fun p => f (p.1,g p.2)) = conditionalNoiseKernel K (ν.map g) f := by
  haveI : IsProbabilityMeasure (ν.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  have hF : Measurable (fun p : (X × G) × N => f (p.1,g p.2)) :=
    hf.comp (measurable_fst.prodMk (hg.comp measurable_snd))
  ext1 x
  rw [conditionalNoiseKernel_apply K ν hF, conditionalNoiseKernel_apply K (ν.map g) hf]
  have h := Measure.map_prod_map (K x) ν (measurable_id : Measurable (id : G → G)) hg
  rw [Measure.map_id] at h
  have hfx : Measurable (fun p : G × N' => f ((x,p.1),p.2)) := hf.comp (by fun_prop)
  rw [h, Measure.map_map hfx (measurable_id.prodMap hg)] <;> rfl

open Lean in
run_cmd do
  for decl in #[``conditionalNoiseKernel, ``conditionalNoiseKernel_markov,
      ``conditionalNoiseKernel_apply, ``conditionalNoiseKernel_joint,
      ``conditionalNoiseKernel_map_noise] do
    let ax ← Lean.collectAxioms decl
    let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
