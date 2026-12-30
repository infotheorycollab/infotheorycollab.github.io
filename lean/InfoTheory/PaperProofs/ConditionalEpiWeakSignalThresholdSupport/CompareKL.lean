import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Signal
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open scoped RealInnerProductSpace
namespace Ent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {V P Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

open ProbabilityTheory Weak

theorem swap_kl (M N : Measure (E × E)) [IsProbabilityMeasure M] [IsProbabilityMeasure N] :
    klDiv (M.map Prod.swap) (N.map Prod.swap) = klDiv M N := by
  refine le_antisymm (klDiv_map_le _ _ measurable_swap) ?_
  have hu := klDiv_map_le (M.map Prod.swap) (N.map Prod.swap) measurable_swap
  rw [Measure.map_map measurable_swap measurable_swap,Measure.map_map measurable_swap measurable_swap,
    show (Prod.swap ∘ Prod.swap : E × E → E × E) = id from rfl, Measure.map_id,Measure.map_id] at hu
  exact hu

theorem marginal_chain (M : Measure (E × E)) [IsProbabilityMeasure M] (Q : Measure E)
    [IsProbabilityMeasure Q] :
    klDiv M (M.fst.prod Q) = klDiv M.snd Q + pairInfo M := by
  let T := M.map Prod.swap
  have hh := klDiv_compProd_eq_add T.fst Q T.condKernel (Kernel.const E M.fst)
  rw [T.disintegrate T.condKernel,Measure.compProd_const,Measure.compProd_const] at hh
  unfold T at hh
  rw [Measure.fst_map_swap,← Measure.prod_swap (μ := M.fst) (ν := Q),
    ← Measure.prod_swap (μ := M.fst) (ν := M.snd),swap_kl,swap_kl] at hh
  exact hh

end Ent

open Lean in
run_cmd do
  for n in #[``Ent.swap_kl, ``Ent.marginal_chain] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
