import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.ContinuousInformation
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MutualReferenceEntropy

/-! Conditional information as a difference of two fixed-reference entropy costs. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity

open MimoIcConstantDof GaussianDhtAffineBridge

variable {Ω X Y V : Type*} [MeasurableSpace Ω]
  [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
  [MeasurableSpace V]

omit [Nonempty X] in
/-- Conditional reference divergence averages over a further conditioning variable. -/
theorem conditionalReferenceKL_eq_mean_of_kernel (γ : Measure V) [IsProbabilityMeasure γ]
    (κ : Kernel V (X × Y)) [IsMarkovKernel κ] (Q : Measure Y) [IsProbabilityMeasure Q] :
    conditionalReferenceKL ((γ ⊗ₘ κ).map MeasurableEquiv.prodAssoc.symm) Q =
      ∫⁻ t, conditionalReferenceKL (κ t) Q ∂γ := by
  let A := κ.fst
  let G := κ.condKernel
  have hDis : A ⊗ₖ G = κ := Kernel.disintegrate κ G
  have hLaw : (γ ⊗ₘ κ).map MeasurableEquiv.prodAssoc.symm = (γ ⊗ₘ A) ⊗ₘ G := by
    rw [← Measure.compProd_assoc, hDis]
  rw [conditionalReferenceKL, hLaw, Measure.fst_compProd, ← Measure.compProd_const,
    klDiv_common_marginal_eq_lintegral]
  simp only [Kernel.const_apply]
  rw [Measure.lintegral_compProd
    (by simpa only [Kernel.const_apply] using measurable_conditional_kl G (Kernel.const (V × X) Q))]
  apply lintegral_congr
  intro t
  have h : κ t = (A t) ⊗ₘ G.sectR t := by
    conv_lhs => rw [← hDis]
    exact Kernel.compProd_apply_eq_compProd_sectR A G t
  change _ = klDiv (κ t) ((A t).prod Q)
  rw [h, ← Measure.compProd_const, klDiv_common_marginal_eq_lintegral]
  rfl

set_option maxHeartbeats 1000000 in
/-- The chain rule for conditional information with a common output reference. -/
theorem conditionalMutualInformation_add_referenceKL
    (μ : Measure Ω) [IsProbabilityMeasure μ] (x : Ω → X) (y : Ω → Y) (v : Ω → V)
    (hx : Measurable x) (hy : Measurable y) (hv : Measurable v)
    (Q : Measure Y) [IsProbabilityMeasure Q] :
    let U := μ.map (fun p ↦ (v p, y p))
    let P := μ.map (fun p ↦ ((v p, x p), y p))
    conditionalMutualInformation μ x y v + conditionalReferenceKL U Q = conditionalReferenceKL P Q := by
  intro U P
  let γ := μ.map v
  let κ := condDistrib (fun p ↦ (x p, y p)) v μ
  let A := κ.fst
  have : IsProbabilityMeasure γ := (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure U :=
    (Measure.isProbabilityMeasure_map_iff (hv.prodMk hy).aemeasurable).mpr inferInstance
  have hP : P = (γ ⊗ₘ κ).map MeasurableEquiv.prodAssoc.symm := by
    dsimp only [κ, γ]
    rw [compProd_map_condDistrib hv.aemeasurable (hx.prodMk hy).aemeasurable,
      Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable (hv.prodMk (hx.prodMk hy))]
    rfl
  have hU : U.fst = γ := Measure.fst_map_prodMk₀ hv.aemeasurable hy.aemeasurable
  have hX : condDistrib x v μ =ᵐ[γ] A := by
    rw [show A = κ.map Prod.fst from Kernel.fst_eq κ]
    change condDistrib (Prod.fst ∘ (fun p ↦ (x p, y p))) v μ =ᵐ[μ.map v] κ.map Prod.fst
    exact condDistrib_comp (μ := μ) hv.aemeasurable (hx.prodMk hy).aemeasurable measurable_fst
  have hY : condDistrib y v μ =ᵐ[γ] κ.snd := by
    rw [Kernel.snd_eq]
    change condDistrib (Prod.snd ∘ (fun p ↦ (x p, y p))) v μ =ᵐ[μ.map v] κ.map Prod.snd
    exact condDistrib_comp (μ := μ) hv.aemeasurable (hx.prodMk hy).aemeasurable measurable_snd
  have hCond : condDistrib y v μ = U.condKernel := rfl
  have hReferenceU : conditionalReferenceKL U Q = ∫⁻ t, klDiv (κ.snd t) Q ∂γ := by
    rw [conditionalReferenceKL_eq_lintegral, ← hCond, hU]
    exact lintegral_congr_ae (hY.mono fun _ ht ↦ congrArg (fun P ↦ klDiv P Q) ht)
  have hReferenceP : conditionalReferenceKL P Q =
      ∫⁻ t, conditionalReferenceKL (κ t) Q ∂γ := by
    rw [hP]
    exact conditionalReferenceKL_eq_mean_of_kernel γ κ Q
  have hFiber (t : V) :
      jointMutualInformation (κ t) + klDiv (κ.snd t) Q = conditionalReferenceKL (κ t) Q := by
    rw [Kernel.snd_apply]
    exact jointMutualInformation_add_klDiv_output (κ t) Q
  have hMI : conditionalMutualInformation μ x y v = ∫⁻ t, jointMutualInformation (κ t) ∂γ := by
    apply lintegral_congr_ae
    filter_upwards [hX, hY] with t htX htY
    change klDiv (κ t) ((condDistrib x v μ t).prod (condDistrib y v μ t)) = _
    rw [htX, htY]
    rfl
  have hMeas : Measurable (fun t ↦ jointMutualInformation (κ t)) := by
    simpa only [Kernel.prod_apply, jointMutualInformation, Kernel.fst_apply, Kernel.snd_apply] using
      measurable_conditional_kl κ (κ.fst ×ₖ κ.snd)
  rw [hMI, hReferenceU, hReferenceP, ← lintegral_add_left hMeas]
  exact lintegral_congr hFiber

/-- The conditional information difference in nats for finite reference costs. -/
theorem conditionalMutualInformation_eq_reference_entropy_difference
    (μ : Measure Ω) [IsProbabilityMeasure μ] (x : Ω → X) (y : Ω → Y) (v : Ω → V)
    (hx : Measurable x) (hy : Measurable y) (hv : Measurable v)
    (Q : Measure Y) [IsProbabilityMeasure Q] (c : Y → ℝ)
    (hFinite : conditionalReferenceKL (μ.map (fun p ↦ ((v p, x p), y p))) Q ≠ ⊤) :
    let U := μ.map (fun p ↦ (v p, y p))
    let P := μ.map (fun p ↦ ((v p, x p), y p))
    conditionalMutualInformation μ x y v ≠ ⊤ ∧
      (conditionalMutualInformation μ x y v).toReal =
        conditionalReferenceEntropy U Q c - conditionalReferenceEntropy P Q c := by
  intro U P
  have h := conditionalMutualInformation_add_referenceKL μ x y v hx hy hv Q
  change conditionalMutualInformation μ x y v + conditionalReferenceKL U Q = conditionalReferenceKL P Q at h
  have hBoth : conditionalMutualInformation μ x y v ≠ ⊤ ∧ conditionalReferenceKL U Q ≠ ⊤ :=
    ENNReal.add_ne_top.mp (h.symm ▸ hFinite)
  have hReal := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add hBoth.1 hBoth.2] at hReal
  have hOutput : U.snd = P.snd := by
    unfold U P Measure.snd
    rw [Measure.map_map measurable_snd (hv.prodMk hy),
      Measure.map_map measurable_snd ((hv.prodMk hx).prodMk hy)]
    rfl
  refine ⟨hBoth.1, ?_⟩
  unfold conditionalReferenceEntropy
  rw [hOutput]
  linarith

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
