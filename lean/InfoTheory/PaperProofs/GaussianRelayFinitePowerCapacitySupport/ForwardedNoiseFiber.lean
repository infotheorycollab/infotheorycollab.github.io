import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.ConditionalInformationChain

/-! The forwarded-noise penalty decomposed over the auxiliary law. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity

open MimoIcConstantDof

private theorem conditionalReferenceKL_conditioning_equiv {Γ Δ E : Type*}
    [MeasurableSpace Γ] [MeasurableSpace Δ] [MeasurableSpace E]
    (P : Measure (Γ × E)) [IsProbabilityMeasure P] (Q : Measure E) [IsProbabilityMeasure Q]
    (e : Γ ≃ᵐ Δ) : conditionalReferenceKL (P.map (Prod.map e id)) Q = conditionalReferenceKL P Q := by
  let T := P.map (Prod.map e id)
  have he : Measurable (Prod.map e id : Γ × E → Δ × E) := e.measurable.prodMap measurable_id
  have he' : Measurable (Prod.map e.symm id : Δ × E → Γ × E) := e.symm.measurable.prodMap measurable_id
  have : IsProbabilityMeasure T := (Measure.isProbabilityMeasure_map_iff he.aemeasurable).mpr inferInstance
  refine le_antisymm (conditionalReferenceKL_coarsen P Q e e.measurable) ?_
  have h := conditionalReferenceKL_coarsen T Q e.symm e.symm.measurable
  have hMap : T.map (Prod.map e.symm id) = P := by
    dsimp only [T]
    rw [Measure.map_map he' he]
    have hId : Prod.map e.symm id ∘ Prod.map e id = (id : Γ × E → Γ × E) := by
      funext p
      exact Prod.ext (e.symm_apply_apply p.1) rfl
    rw [hId, Measure.map_id]
  rw [hMap] at h
  exact h

/-- The exact fiber formula for the forwarded relay noise in Appendix A.
The equality holds also when the common value is infinite. -/
theorem forwarded_noise_penalty_eq_fiber_kl {Ω V E : Type*}
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] [MeasurableSpace Ω]
    [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V]
    (γ : Measure E) [IsProbabilityMeasure γ] (μ : Measure Ω) [IsProbabilityMeasure μ] (x zr : Ω → E) (v : Ω → V)
    (hx : Measurable x) (hzr : Measurable zr) (hv : Measurable v)
    (hInd : IndepFun x zr μ) (hLaw : μ.map zr = γ) :
    let κ := condDistrib (fun p ↦ (x p, zr p)) v μ
    conditionalMutualInformation μ v zr x =
      ∫⁻ t, conditionalReferenceKL (κ t) γ ∂(μ.map v) := by
  intro κ
  let Q := γ
  let U := μ.map (fun p ↦ (x p, zr p))
  let P := μ.map (fun p ↦ ((x p, v p), zr p))
  let J := μ.map (fun p ↦ ((v p, x p), zr p))
  let e : E × V ≃ᵐ V × E := MeasurableEquiv.prodComm
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff ((hx.prodMk hv).prodMk hzr).aemeasurable).mpr inferInstance
  have hAdd := conditionalMutualInformation_add_referenceKL μ v zr x hv hzr hx Q
  change conditionalMutualInformation μ v zr x + conditionalReferenceKL U Q = conditionalReferenceKL P Q at hAdd
  have hU : U = (μ.map x).prod Q :=
    (hInd.map_prod_eq_prod_map_map hx.aemeasurable hzr.aemeasurable).trans (congrArg (fun q ↦ (μ.map x).prod q) hLaw)
  have hX : IsProbabilityMeasure (μ.map x) := (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).mpr inferInstance
  have hZero : conditionalReferenceKL U Q = 0 := by
    rw [conditionalReferenceKL, hU, Measure.fst_prod, InformationTheory.klDiv_self]
  have hSwap : J = P.map (Prod.map e id) := by
    dsimp only [P, J]
    rw [Measure.map_map (e.measurable.prodMap measurable_id) ((hx.prodMk hv).prodMk hzr)]
    rfl
  have hRef : conditionalReferenceKL J Q = conditionalReferenceKL P Q := by
    rw [hSwap, conditionalReferenceKL_conditioning_equiv]
  have hJ : J = ((μ.map v) ⊗ₘ κ).map MeasurableEquiv.prodAssoc.symm := by
    dsimp only [κ]
    rw [compProd_map_condDistrib hv.aemeasurable (hx.prodMk hzr).aemeasurable,
      Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable (hv.prodMk (hx.prodMk hzr))]
    rfl
  have : IsProbabilityMeasure (μ.map v) := (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).mpr inferInstance
  rw [hZero, add_zero, ← hRef, hJ, conditionalReferenceKL_eq_mean_of_kernel] at hAdd
  exact hAdd

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
