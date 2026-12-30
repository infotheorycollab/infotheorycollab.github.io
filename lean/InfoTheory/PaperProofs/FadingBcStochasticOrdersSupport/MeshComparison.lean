import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.OperationalInformation
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.IndependentShiftEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AuxiliaryOutput

/-! Data processing for the sum of two conditionally independent
observations of functions of the same latent input. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

private theorem mesh_measurable_kl (K : Kernel ℂ ℂ) [IsMarkovKernel K]
    (M : Measure ℂ) [IsProbabilityMeasure M] :
    Measurable (fun x => klDiv (K x) M) := by
  let D := Kernel.const ℂ (Measure.dirac (0:ℂ))
  have h := measurable_coherentKernelKL (D ×ₖ K) (D ×ₖ Kernel.const ℂ M)
  simpa only [Kernel.prod_apply,D,Kernel.const_apply,
    MimoIcConstantDof.klDiv_prod_common_left] using h

private theorem mesh_kl_product (P Q R S : Measure ℂ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure R] [IsProbabilityMeasure S] :
    klDiv (P.prod R) (Q.prod S) = klDiv P Q + klDiv R S := by
  have h := klDiv_compProd_eq_add P Q (Kernel.const ℂ R) (Kernel.const ℂ S)
  simpa only [Measure.compProd_const,MimoIcConstantDof.klDiv_prod_common_left] using h

private theorem mesh_joint_information (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (K : Kernel ℂ ℂ) [IsMarkovKernel K] {f : ℂ → ℂ} (hf : Measurable f) :
    jointInformation (ν.map f ⊗ₘ K) =
      ∫⁻ x, klDiv (K (f x)) (K ∘ₘ ν.map f) ∂ν := by
  haveI : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  unfold jointInformation
  rw [Measure.fst_compProd,Measure.snd_compProd,← Measure.compProd_const,
    GaussianDhtAffineBridge.klDiv_common_marginal_eq_lintegral]
  simp only [Kernel.const_apply]
  exact lintegral_map (mesh_measurable_kl K _) hf

/-- The three observations may depend on different functions of the common input.
In particular the target need not determine either constituent. -/
theorem mesh_joint_comparison (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (W K R : Kernel ℂ ℂ) [IsMarkovKernel W] [IsMarkovKernel K] [IsMarkovKernel R]
    {e f g : ℂ → ℂ} {T : ℂ × ℂ → ℂ}
    (he : Measurable e) (hf : Measurable f) (hg : Measurable g) (ht : Measurable T)
    (hw : ∀ x, W (e x) = ((K (f x)).prod (R (g x))).map T) :
    jointInformation (ν.map e ⊗ₘ W) ≤
      jointInformation (ν.map f ⊗ₘ K) + jointInformation (ν.map g ⊗ₘ R) := by
  haveI : IsProbabilityMeasure (ν.map e) :=
    (Measure.isProbabilityMeasure_map_iff he.aemeasurable).mpr inferInstance
  haveI : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  haveI : IsProbabilityMeasure (ν.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  let M := K ∘ₘ ν.map f
  let N := R ∘ₘ ν.map g
  let Q := (M.prod N).map T
  haveI : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff ht.aemeasurable).mpr inferInstance
  rw [mesh_joint_information ν K hf,mesh_joint_information ν R hg,
    ← lintegral_add_left (show Measurable (fun x => klDiv (K (f x)) (K ∘ₘ ν.map f)) from (mesh_measurable_kl K M).comp hf)]
  refine (MimoIcConstantDof.jointMutualInformation_le_klDiv_prod (ν.map e ⊗ₘ W) Q).trans ?_
  change klDiv _ ((ν.map e ⊗ₘ W).fst.prod Q) ≤ _
  rw [Measure.fst_compProd,← Measure.compProd_const,
    GaussianDhtAffineBridge.klDiv_common_marginal_eq_lintegral]
  simp only [Kernel.const_apply]
  rw [lintegral_map (mesh_measurable_kl W Q) he]
  refine lintegral_mono fun x => ?_
  rw [hw]
  exact (klDiv_map_le ((K (f x)).prod (R (g x))) (M.prod N) ht).trans_eq
    (mesh_kl_product _ _ _ _)

open Lean in
run_cmd do
  let decl := ``mesh_joint_comparison
  let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
