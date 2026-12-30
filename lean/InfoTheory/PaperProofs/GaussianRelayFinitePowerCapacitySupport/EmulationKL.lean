import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.ConditionalInformationChain

/-! A change-of-measure bound for simulating an observation from a second observation. -/
noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity

open MimoIcConstantDof GaussianDhtAffineBridge
variable {Ω X T Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [MeasurableSpace T] [MeasurableSpace Y]

theorem compProd_push_input (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → X)
    (hf : Measurable f) (K : Kernel X Y) [IsMarkovKernel K] :
    (μ ⊗ₘ K.comap f hf).map (Prod.map f id) = (μ.map f) ⊗ₘ K := by
  have : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
  erw [lintegral_map hg (hf.prodMap measurable_id),
    Measure.lintegral_compProd (hg.comp (hf.prodMap measurable_id)),
    Measure.lintegral_compProd hg, lintegral_map hg.lintegral_kernel_prod_right' hf]
  rfl

private theorem independent_reference (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure T) [IsProbabilityMeasure ν] (Q : Kernel T Y) [IsMarkovKernel Q] :
    ((μ.prod ν) ⊗ₘ (Q.comap Prod.snd measurable_snd)).map (fun p ↦ (p.1.1, p.2)) =
      μ.prod (ν ⊗ₘ Q).snd := by
  have h : Measurable (fun p : (X × T) × Y ↦ (p.1.1, p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
  erw [lintegral_map hg h, Measure.lintegral_compProd (hg.comp h),
    lintegral_prod _ (hg.comp h).lintegral_kernel_prod_right'.aemeasurable,
    lintegral_prod _ hg.aemeasurable]
  apply lintegral_congr
  intro x
  have hx : Measurable (fun y ↦ g (x,y)) := hg.comp measurable_prodMk_left
  erw [Measure.snd, lintegral_map hx measurable_snd,
    Measure.lintegral_compProd (hx.comp measurable_snd)]
  rfl

variable [StandardBorelSpace X] [StandardBorelSpace Y] [Nonempty Y]

/-- Relative entropy of an arbitrary simulator is an upper bound on the
information lost when replacing the output by its proposed input. -/
theorem emulation_joint_bound (J : Measure ((X × T) × Y)) [IsProbabilityMeasure J]
    (Q : Kernel T Y) [IsMarkovKernel Q] :
    jointMutualInformation (J.map (fun p ↦ (p.1.1, p.2))) ≤
      jointMutualInformation J.fst + klDiv J (J.fst ⊗ₘ Q.comap Prod.snd measurable_snd) := by
  let f (p : (X × T) × Y) := (p.1.1, p.2)
  have hf : Measurable f := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have : IsProbabilityMeasure (J.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have h := klDiv_compProd_eq_add J.fst (J.fst.fst.prod J.fst.snd)
    J.condKernel (Q.comap Prod.snd measurable_snd)
  rw [Measure.disintegrate] at h
  have hD := klDiv_map_le J ((J.fst.fst.prod J.fst.snd) ⊗ₘ Q.comap Prod.snd measurable_snd) hf
  rw [h, show f = (fun p ↦ (p.1.1, p.2)) from rfl, independent_reference] at hD
  have hX : (J.map f).map Prod.fst = J.fst.fst := by
    unfold Measure.fst
    rw [Measure.map_map measurable_fst hf, Measure.map_map measurable_fst measurable_fst]
    rfl
  have hI := jointMutualInformation_le_klDiv_prod (J.map f) (J.fst.snd ⊗ₘ Q).snd
  rw [hX] at hI
  exact hI.trans hD

/-- A common latent law can be used to couple the true and reference channels.
No absolute continuity or finiteness hypotheses are needed. -/
theorem emulation_cost_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Ω → X) (t : Ω → T) (hx : Measurable x) (ht : Measurable t)
    (K : Kernel Ω Y) [IsMarkovKernel K] (Q : Kernel T Y) [IsMarkovKernel Q] :
    jointMutualInformation ((μ ⊗ₘ K).map (fun p ↦ (x p.1, p.2))) ≤
      jointMutualInformation (μ.map (fun p ↦ (x p, t p))) +
      ∫⁻ p, klDiv (K p) (Q (t p)) ∂μ := by
  let f (p : Ω) := (x p, t p)
  have hf : Measurable f := hx.prodMk ht
  let J := (μ ⊗ₘ K).map (Prod.map f id)
  have hm : Measurable (Prod.map f id : Ω × Y → (X × T) × Y) := hf.prodMap measurable_id
  have : IsProbabilityMeasure J := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hF : J.fst = μ.map f := by
    unfold J Measure.fst
    rw [Measure.map_map measurable_fst hm]
    have h := Measure.map_map hf (measurable_fst (α := Ω) (β := Y)) (μ := μ ⊗ₘ K)
    change ((μ ⊗ₘ K).fst.map f) = _ at h
    rw [Measure.fst_compProd] at h
    exact h.symm
  have hMap : J.map (fun p ↦ (p.1.1, p.2)) = (μ ⊗ₘ K).map (fun p ↦ (x p.1, p.2)) := by
    unfold J
    rw [Measure.map_map (by fun_prop) hm]
    rfl
  have hI := emulation_joint_bound J Q
  rw [hMap, hF] at hI
  refine hI.trans (add_le_add le_rfl ?_)
  let R : Kernel (X × T) Y := Q.comap Prod.snd measurable_snd
  have hD := klDiv_map_le (μ ⊗ₘ K) (μ ⊗ₘ R.comap f hf) hm
  rw [compProd_push_input, klDiv_common_marginal_eq_lintegral] at hD
  exact hD

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
