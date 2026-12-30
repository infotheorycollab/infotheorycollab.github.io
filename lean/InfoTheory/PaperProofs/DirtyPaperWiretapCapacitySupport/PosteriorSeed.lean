import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! Realizing the posterior encoder with an independent uniform seed. -/

open MeasureTheory ProbabilityTheory Function unitInterval Set
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

/-- The joint law obtained from a measurable seed sampler with the stated
conditional row distributions. -/
theorem kernel_seed_law {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) [IsMarkovKernel K] (draw : X → I → Y) (hd : Measurable (uncurry draw))
    (hK : ∀ x, volume.map (draw x) = K x) (μ : Measure X) [IsProbabilityMeasure μ] :
    (μ.prod volume).map (fun p => (p.1, draw p.1 p.2)) = μ ⊗ₘ K := by
  have hm : Measurable (fun p : X × I => (p.1, draw p.1 p.2)) := measurable_fst.prodMk hd
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs), Measure.compProd_apply hs]
  apply lintegral_congr
  intro a
  rw [← hK a, Measure.map_apply (Measurable.of_uncurry_left hd) (measurable_prodMk_left hs)]
  rfl

/-- Sampling from a Markov kernel using an independent uniform seed gives
the joint input–output law of the kernel for every input probability law. -/
theorem posterior_independent_seed {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Nonempty Y] [StandardBorelSpace Y] (K : Kernel X Y) [IsMarkovKernel K] :
    ∃ draw : X → I → Y, Measurable (uncurry draw) ∧
      ∀ μ : Measure X, IsProbabilityMeasure μ →
        (μ.prod volume).map (fun p => (p.1, draw p.1 p.2)) = μ ⊗ₘ K := by
  obtain ⟨draw, hd, hK⟩ := K.exists_measurable_map_eq_unitInterval
  exact ⟨draw, hd, fun μ hμ => @kernel_seed_law _ _ _ _ K _ draw hd
    hK μ hμ⟩

open Lean in
run_cmd do
  for decl in #[``kernel_seed_law, ``posterior_independent_seed] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
