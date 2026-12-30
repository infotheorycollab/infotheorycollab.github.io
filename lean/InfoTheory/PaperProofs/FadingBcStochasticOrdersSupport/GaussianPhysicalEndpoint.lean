import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianCircularEndpoint
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.OperationalInformation

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ProbabilityTheory ENNReal NNReal
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- A constant auxiliary carries no information at either coherent receiver. -/
theorem constant_cloud_zero (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    fadingAuxiliaryInformation μ ((Measure.dirac ()).prod ν) = 0 := by
  refine le_antisymm ?_ bot_le
  refine (jointInformation_parallelComp_le ((Measure.dirac ()).prod ν) (fadingReceiverKernel μ)).trans ?_
  simp only [jointInformation, Measure.fst_prod, Measure.snd_prod, klDiv_self, le_refl]

/-- The physical constant-cloud endpoint for arbitrary fading. The input is
the complex law with independent centered coordinates of variance P/2.
The diagonal joint law computes total information, separately from the cloud. -/
theorem gaussian_physical_endpoint (μ₁ μ₂ : Measure ℂ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hm : Integrable id (μ₁.map (fun h : ℂ => ‖h‖^2))) (P : ℝ≥0) (hp : 0 < P) :
    let ν := circularPowerInput P
    let U := Measure.dirac ()
    let κ := Kernel.const Unit ν
    let C := ENNReal.ofReal (∫ s, Real.log (1+s*(P : ℝ)) ∂μ₁.map (fun h : ℂ => ‖h‖^2))
    κ ∘ₘ U = ν ∧ Integrable (fun x => ‖x‖^2) ν ∧ (∫ x, ‖x‖^2 ∂ν) = (P : ℝ) ∧
      fadingAuxiliaryInformation μ₁ (U ⊗ₘ κ) = 0 ∧
      fadingAuxiliaryInformation μ₂ (U ⊗ₘ κ) = 0 ∧
      fadingAuxiliaryInformation μ₁ (ν.map (fun x => (x,x))) = C ∧
      fadingConditionalInformation μ₁ U κ = C := by
  dsimp only
  have hi : Integrable (fun x => ‖x‖^2) (circularPowerInput P) := by
    by_contra hn
    exact (NNReal.coe_pos.mpr hp).ne' ((circularPowerInput_power P).symm.trans (integral_undef hn))
  refine ⟨?_,hi,circularPowerInput_power P,?_,?_,circularPowerInput_coherent P μ₁ hm,?_⟩
  · rw [Measure.const_comp, measure_univ, one_smul]
  · rw [Measure.compProd_const, constant_cloud_zero]
  · rw [Measure.compProd_const, constant_cloud_zero]
  · rw [fadingConditionalInformation, lintegral_dirac, Kernel.const_apply,
      circularPowerInput_coherent P μ₁ hm]

open Lean in
run_cmd do
  for decl in [``constant_cloud_zero, ``gaussian_physical_endpoint] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.FadingBcStochasticOrders
