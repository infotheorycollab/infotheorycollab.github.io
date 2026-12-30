import Mathlib.Probability.Kernel.Disintegration.StandardBorel

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open MeasureTheory ProbabilityTheory
variable {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]

/-- Lift a coupling on statistics to the underlying sample space by sampling
the second coordinate from its conditional distribution given the statistic. -/
theorem lift_coupling (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → E}
    (hX : Measurable X) (C : Measure (E × E)) (hf : C.fst = P.map X) :
    ∃ M : Measure (Ω × E), M.fst = P ∧ M.map (fun z => (X z.1,z.2)) = C := by
  haveI : IsProbabilityMeasure C :=
    ⟨by rw [← Measure.fst_univ,hf,Measure.map_apply hX MeasurableSet.univ,
      Set.preimage_univ,measure_univ]⟩
  refine ⟨P ⊗ₘ C.condKernel.comap X hX, Measure.fst_compProd _ _, ?_⟩
  have he : P.map X ⊗ₘ C.condKernel = C := by
    rw [← hf, Measure.disintegrate]
  apply Eq.trans _ he
  ext s hs
  have hm : Measurable (fun z : Ω × E => (X z.1,z.2)) := (hX.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs), Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hX]
  rfl

run_cmd do
  for result in #[``lift_coupling] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
