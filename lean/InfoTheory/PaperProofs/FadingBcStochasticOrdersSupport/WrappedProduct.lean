import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.WrappedScalar

/-! Two independent real channels carry the sum of their two informations. -/

open MeasureTheory ProbabilityTheory InformationTheory
open InfoTheory.PaperProofs.MimoIcConstantDof
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

def wrapInterleave (A B : Type*) [MeasurableSpace A] [MeasurableSpace B] :
    ((A × B) × (A × B)) ≃ᵐ ((A × A) × (B × B)) where
  toFun z := ((z.1.1,z.2.1),(z.1.2,z.2.2))
  invFun z := ((z.1.1,z.2.1),(z.1.2,z.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := ((measurable_fst.comp measurable_fst).prodMk
    (measurable_fst.comp measurable_snd)).prodMk ((measurable_snd.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_snd))
  measurable_invFun := ((measurable_fst.comp measurable_fst).prodMk
    (measurable_fst.comp measurable_snd)).prodMk ((measurable_snd.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_snd))

theorem wrapInterleave_preserving (μ : Measure A) (ν : Measure B)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving (wrapInterleave A B) ((μ.prod ν).prod (μ.prod ν))
      ((μ.prod μ).prod (ν.prod ν)) := by
  let S : B × (A × B) → A × (B × B) := fun z => (z.2.1,z.1,z.2.2)
  have hswap : MeasurePreserving (Prod.map Prod.swap (id : B → B))
      ((ν.prod μ).prod ν) ((μ.prod ν).prod ν) := by
    refine ⟨measurable_swap.prodMap measurable_id, ?_⟩
    rw [← Measure.map_prod_map _ _ measurable_swap measurable_id,Measure.prod_swap,Measure.map_id]
  have hS : MeasurePreserving S (ν.prod (μ.prod ν)) (μ.prod (ν.prod ν)) :=
    (measurePreserving_prodAssoc μ ν ν).comp
      (hswap.comp (measurePreserving_prodAssoc ν μ ν).symm)
  have hJS : MeasurePreserving (Prod.map (id : A → A) S)
      (μ.prod (ν.prod (μ.prod ν))) (μ.prod (μ.prod (ν.prod ν))) := by
    refine ⟨measurable_id.prodMap hS.measurable, ?_⟩
    rw [← Measure.map_prod_map _ _ measurable_id hS.measurable, Measure.map_id,hS.map_eq]
  exact (measurePreserving_prodAssoc μ μ (ν.prod ν)).symm.comp
    (hJS.comp (measurePreserving_prodAssoc μ ν (μ.prod ν)))

private theorem kl_two (μ ν : Measure A) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    klDiv (μ.prod μ) (ν.prod ν) = klDiv μ ν + klDiv μ ν := by
  have h := klDiv_compProd_eq_add μ ν (Kernel.const A μ) (Kernel.const A ν)
  rwa [Measure.compProd_const,Measure.compProd_const,Measure.compProd_const,
    klDiv_prod_common_left] at h

theorem wrapInterleave_information (J : Measure (A × B)) [IsProbabilityMeasure J] :
    jointInformation ((J.prod J).map (wrapInterleave A B)) =
      jointInformation J + jointInformation J := by
  let e := wrapInterleave A B
  have hf : ((J.prod J).map e).fst = J.fst.prod J.fst := by
    unfold Measure.fst
    rw [Measure.map_map measurable_fst e.measurable,
      Measure.map_prod_map _ _ measurable_fst measurable_fst]
    rfl
  have hs : ((J.prod J).map e).snd = J.snd.prod J.snd := by
    unfold Measure.snd
    rw [Measure.map_map measurable_snd e.measurable,
      Measure.map_prod_map _ _ measurable_snd measurable_snd]
    rfl
  have he := (wrapInterleave_preserving J.fst J.snd).map_eq
  change jointInformation ((J.prod J).map e) = _
  rw [jointInformation,hf,hs,← he]
  exact (flash_klDiv_map_equiv _ _ e).trans (kl_two J (J.fst.prod J.snd))

theorem wrap_swap_information (J : Measure (A × B)) [IsProbabilityMeasure J] :
    jointInformation (J.map Prod.swap) = jointInformation J := by
  rw [jointInformation,Measure.fst_map_swap,Measure.snd_map_swap,← Measure.prod_swap]
  exact flash_klDiv_map_equiv J (J.fst.prod J.snd) MeasurableEquiv.prodComm

open Lean in
run_cmd do
  for decl in [``wrapInterleave,``wrapInterleave_preserving,``wrapInterleave_information,
      ``wrap_swap_information] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
