import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeInnovationDivergence

/-! Two KL decompositions of the joint law before and after one Gaussian probe. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

private theorem klDiv_prod_reference_split {E O : Type*} [MeasurableSpace E] [MeasurableSpace O]
    [StandardBorelSpace O] [Nonempty O] (J : Measure (E × O)) [IsProbabilityMeasure J]
    (ν : Measure E) [IsProbabilityMeasure ν] (γ : Measure O) [IsProbabilityMeasure γ] :
    klDiv J (ν.prod γ) = klDiv J.fst ν + klDiv J (J.fst.prod γ) := by
  haveI : IsProbabilityMeasure J.fst :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have h := klDiv_compProd_eq_add J.fst ν J.condKernel (Kernel.const E γ)
  rw [J.disintegrate J.condKernel, Measure.compProd_const, Measure.compProd_const] at h
  exact h

/-- Splitting the joint divergence first over history and input, or first over history
and the new output, gives the divergence cost of the new output plus the increment
of its information about the input. -/
theorem relayProbeInnovation_kl_balance {F E O : Type*}
    [MeasurableSpace F] [MeasurableSpace E] [MeasurableSpace O]
    [StandardBorelSpace E] [StandardBorelSpace O] [Nonempty E] [Nonempty O]
    (J : Measure ((F × E) × O)) [IsProbabilityMeasure J]
    (ρ : Measure F) [IsProbabilityMeasure ρ] (μ : Measure E) [IsProbabilityMeasure μ]
    (γ : Measure O) [IsProbabilityMeasure γ] :
    let T := fun p : (F × E) × O => ((p.1.1, p.2), p.1.2)
    let S := J.map T
    klDiv J.fst (ρ.prod μ) + klDiv J (J.fst.prod γ) =
      klDiv S.fst (ρ.prod γ) + klDiv S (S.fst.prod μ) := by
  let T (p : (F × E) × O) := ((p.1.1, p.2), p.1.2)
  let U (p : (F × O) × E) := ((p.1.1, p.2), p.1.2)
  let S := J.map T
  let Q := (ρ.prod μ).prod γ
  let P := (ρ.prod γ).prod μ
  have hT : Measurable T :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)
  have hU : Measurable U :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)
  have hMap : Q.map T = P := by
    let e : (F × E) × O ≃ᵐ F × (E × O) := MeasurableEquiv.prodAssoc
    let f : (F × O) × E ≃ᵐ F × (O × E) := MeasurableEquiv.prodAssoc
    let V := Prod.map (id : F → F) (Prod.swap : E × O → O × E)
    have hV : Measurable V := measurable_fst.prodMk (measurable_swap.comp measurable_snd)
    have hFn : T = f.symm ∘ V ∘ e := by funext p; rfl
    change Q.map T = P
    rw [hFn, ← Measure.map_map f.symm.measurable (hV.comp e.measurable),
      ← Measure.map_map hV e.measurable,
      show Q.map e = ρ.prod (μ.prod γ) from (measurePreserving_prodAssoc ρ μ γ).map_eq,
      ← Measure.map_prod_map _ _ measurable_id measurable_swap, Measure.map_id, Measure.prod_swap]
    exact (measurePreserving_prodAssoc ρ γ μ).symm.map_eq
  haveI : IsProbabilityMeasure S :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  have hK : klDiv J Q = klDiv S P := by
    refine le_antisymm ?_ ?_
    · have h := klDiv_map_le (J.map T) (Q.map T) hU
      rw [Measure.map_map hU hT, Measure.map_map hU hT, show U ∘ T = id by funext p; cases p; rfl,
        Measure.map_id, Measure.map_id, hMap] at h
      exact h
    · simpa only [hMap] using klDiv_map_le J Q hT
  exact (klDiv_prod_reference_split J (ρ.prod μ) γ).symm.trans
    (hK.trans (klDiv_prod_reference_split S (ρ.prod γ) μ))

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
