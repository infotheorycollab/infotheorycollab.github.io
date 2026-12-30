import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.OperationalInformation

/-! Conditional on the Gaussian cloud center, both the signal and the
fixed-gain noisy observation are translates of the inner layer. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

private instance : IsProbabilityMeasure circularNoise := by
  unfold circularNoise
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

private theorem translated_pair (J : Measure (ℂ × ℂ)) [IsFiniteMeasure J] (a b : ℂ) :
    jointInformation (J.map (fun z => (a+z.1,b+z.2))) = jointInformation J := by
  let f := MeasurableEquiv.addLeft a
  let g := MeasurableEquiv.addLeft b
  change jointInformation (J.map (f.prodCongr g)) = _
  have hfst : (J.map (f.prodCongr g)).fst = J.fst.map f := by
    unfold Measure.fst
    rw [Measure.map_map measurable_fst (f.prodCongr g).measurable,
      Measure.map_map f.measurable measurable_fst]
    rfl
  have hsnd : (J.map (f.prodCongr g)).snd = J.snd.map g := by
    unfold Measure.snd
    rw [Measure.map_map measurable_snd (f.prodCongr g).measurable,
      Measure.map_map g.measurable measurable_snd]
    rfl
  have hp := Measure.map_prod_map J.fst J.snd f.measurable g.measurable
  rw [jointInformation, jointInformation, hfst, hsnd, hp]
  exact flash_klDiv_map_equiv _ _ (f.prodCongr g)

private theorem diagonal_gain (ν : Measure ℂ) [IsProbabilityMeasure ν] (g : ℂ) :
    fixedGainJointKernel (ν.map (fun x => (x,x))) g =
      (ν.prod circularNoise).map (fun z => (z.1,g*z.1+z.2)) := by
  have hd : Measurable (fun x : ℂ => (x,x)) := by fun_prop
  have hp := Measure.map_prod_map ν circularNoise hd (measurable_id : Measurable (id : ℂ → ℂ))
  rw [Measure.map_id] at hp
  rw [fixedGainJointKernel_apply, hp, Measure.map_map (by fun_prop) (hd.prodMap measurable_id)]
  rfl

theorem fading_shift_input (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (v : ℂ) :
    fadingAuxiliaryInformation μ ((ν.map (fun x => v+x)).map (fun x => (x,x))) =
      fadingAuxiliaryInformation μ (ν.map (fun x => (x,x))) := by
  have hv : Measurable (fun x : ℂ => v+x) := by fun_prop
  have hd : Measurable (fun x : ℂ => (x,x)) := by fun_prop
  haveI : IsProbabilityMeasure (ν.map (fun x => v+x)) :=
    (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).mpr inferInstance
  haveI : IsProbabilityMeasure (ν.map (fun x => (x,x))) :=
    (Measure.isProbabilityMeasure_map_iff hd.aemeasurable).mpr inferInstance
  haveI : IsProbabilityMeasure ((ν.map (fun x => v+x)).map (fun x => (x,x))) :=
    (Measure.isProbabilityMeasure_map_iff hd.aemeasurable).mpr inferInstance
  rw [fadingAuxiliaryInformation_eq_lintegral, fadingAuxiliaryInformation_eq_lintegral]
  apply lintegral_congr
  intro g
  have hp := Measure.map_prod_map ν circularNoise hv (measurable_id : Measurable (id : ℂ → ℂ))
  rw [Measure.map_id] at hp
  let J := (ν.prod circularNoise).map (fun z => (z.1,g*z.1+z.2))
  haveI : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  rw [diagonal_gain, diagonal_gain, ← translated_pair J v (g*v)]
  unfold J
  rw [hp, Measure.map_map (by fun_prop) (hv.prodMap measurable_id),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 2
  funext z
  simp [mul_add,add_assoc]

/-- Given the cloud center and the inner sign, the input is the sum of
the center and an inner sample drawn from the sign's conditional law. -/
noncomputable def hybridKernel (κ : Kernel Bool ℂ) : Kernel (ℂ × Bool) ℂ :=
  ((Kernel.id : Kernel ℂ ℂ) ∥ₖ κ).map (fun z => z.1+z.2)

instance (κ : Kernel Bool ℂ) [IsMarkovKernel κ] : IsMarkovKernel (hybridKernel κ) :=
  Kernel.IsMarkovKernel.map _ (by fun_prop)

theorem hybridKernel_input (ν : Measure ℂ) [IsProbabilityMeasure ν] (η : Measure Bool)
    [IsProbabilityMeasure η] (κ : Kernel Bool ℂ) [IsMarkovKernel κ] :
    hybridKernel κ ∘ₘ (ν.prod η) =
      (ν.prod (κ ∘ₘ η)).map (fun z => z.1+z.2) := by
  rw [hybridKernel, ← Measure.map_comp _ _ (by fun_prop), ← Measure.compProd_const,
    Measure.parallelComp_comp_compProd, Kernel.comp_const, Measure.compProd_const]

theorem hybridKernel_conditional (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (η : Measure Bool) [IsProbabilityMeasure η] (κ : Kernel Bool ℂ) [IsMarkovKernel κ] :
    fadingConditionalInformation μ (ν.prod η) (hybridKernel κ) =
      fadingConditionalInformation μ η κ := by
  let f := fun b => fadingAuxiliaryInformation μ ((κ b).map (fun x => (x,x)))
  have hf : Measurable f := measurable_of_countable _
  calc
    _ = ∫⁻ z, f z.2 ∂ν.prod η := by
      apply lintegral_congr
      intro z
      rw [hybridKernel, Kernel.map_apply _ (by fun_prop), Kernel.parallelComp_apply,
        Kernel.id_apply, Measure.dirac_prod, Measure.map_map (by fun_prop) measurable_prodMk_left]
      exact fading_shift_input μ (κ z.2) z.1
    _ = ∫⁻ b, f b ∂(ν.prod η).snd := (lintegral_map hf measurable_snd).symm
    _ = _ := by rw [Measure.snd_prod]; rfl

open Lean in
run_cmd do
  for decl in [``fading_shift_input, ``hybridKernel, ``hybridKernel_input,
      ``hybridKernel_conditional] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
