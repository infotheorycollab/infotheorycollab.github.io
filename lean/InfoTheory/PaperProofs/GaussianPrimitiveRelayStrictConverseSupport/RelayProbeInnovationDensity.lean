import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeInnovationDivergence
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeConditionalKL

/-! The joint divergence integrates the conditional innovation's relative entropy. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

private theorem relayProbeInnovation_absolutelyContinuous {F : Type*}
    [MeasurableSpace F] {n : ℕ} (κ : Kernel F (V n)) [IsMarkovKernel κ]
    {m : F → V n} (hm : Measurable m) {u : ℝ} (hu : 0 ≤ u) (f : F) :
    relayProbeInnovationKernel κ m u f ≪ gam n 1 := by
  let T (z : V n) := z - m f
  have hT : Measurable T := measurable_id.sub measurable_const
  let μ := (κ f).map T
  haveI : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  have hK : relayProbeInnovationKernel κ m u f = awgnMarg μ (u ^ 2) :=
    relayProbeInnovationKernel_eq_awgnMarg κ hm hu f
  rw [hK, awgnMarg_eq_withDensity μ (u ^ 2)]
  apply (withDensity_absolutelyContinuous _ _).trans
  rw [gam_eq_withDensity zero_lt_one]
  exact withDensity_absolutelyContinuous' (measurable_gd 1).ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (gd_pos zero_lt_one x)).ne')

/-- A statewise absolutely continuous probability kernel has measurable relative
entropy with respect to another probability kernel. -/
private theorem measurable_klDiv_kernel_of_ac {F E : Type*}
    [MeasurableSpace F] [MeasurableSpace E] [MeasurableSpace.CountableOrCountablyGenerated F E]
    (κ η : Kernel F E) [IsMarkovKernel κ] [IsMarkovKernel η]
    (hAc : ∀ f, κ f ≪ η f) : Measurable (fun f => klDiv (κ f) (η f)) := by
  let L (r : ℝ≥0∞) := ENNReal.ofReal (klFun r.toReal)
  let g (p : F × E) := L (κ.rnDeriv η p.1 p.2)
  have hg : Measurable g :=
    (show Measurable L from by dsimp [L]; fun_prop).comp (κ.measurable_rnDeriv η)
  have hEq (f : F) : klDiv (κ f) (η f) = ∫⁻ a, g (f, a) ∂(η f) := by
    rw [klDiv_eq_lintegral_klFun_of_ac (hAc f)]
    refine lintegral_congr_ae ?_
    filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := f)] with a ha
    exact congrArg L ha.symm
  simp_rw [hEq]
  exact hg.lintegral_kernel_prod_right'

/-- The statewise KL cost of the innovation is measurable with respect to the
old relay state and continuous probe history. -/
theorem measurable_relayProbeInnovation_klDiv {F : Type*} [MeasurableSpace F] {n : ℕ}
    (κ : Kernel F (V n)) [IsMarkovKernel κ] {m : F → V n} (hm : Measurable m)
    {u : ℝ} (hu : 0 ≤ u) :
    Measurable (fun f => klDiv (relayProbeInnovationKernel κ m u f) (gam n 1)) := by
  let K := relayProbeInnovationKernel κ m u
  let Q := Kernel.const F (gam n 1)
  haveI : IsMarkovKernel K := relayProbeInnovationKernel_isMarkov κ hm u
  change Measurable (fun f => klDiv (K f) (Q f))
  exact measurable_klDiv_kernel_of_ac K Q (relayProbeInnovation_absolutelyContinuous κ hm hu)

/-- A common first marginal and a measurable conditional density identify the joint
relative entropy with the extended-real integral of conditional relative entropies. -/
theorem klDiv_compProd_eq_lintegral_of_density {F E : Type*}
    [MeasurableSpace F] [MeasurableSpace E]
    (ρ : Measure F) [IsProbabilityMeasure ρ] (κ η : Kernel F E)
    [IsMarkovKernel κ] [IsMarkovKernel η] {d : F → E → ℝ≥0∞}
    (hd : Measurable (Function.uncurry d)) (hκ : κ = η.withDensity d) :
    klDiv (ρ ⊗ₘ κ) (ρ ⊗ₘ η) = ∫⁻ f, klDiv (κ f) (η f) ∂ρ := by
  let P := ρ ⊗ₘ κ
  let Q := ρ ⊗ₘ η
  let L (r : ℝ≥0∞) := ENNReal.ofReal (klFun r.toReal)
  let g (p : F × E) := L (d p.1 p.2)
  haveI : IsSFiniteKernel (η.withDensity d) := hκ ▸ (inferInstance : IsSFiniteKernel κ)
  have hP : P = Q.withDensity (Function.uncurry d) := by
    change ρ ⊗ₘ κ = _
    rw [hκ]
    exact Measure.compProd_withDensity hd
  have hAC : P ≪ Q := hP.symm ▸ withDensity_absolutelyContinuous _ _
  have hDeriv : P.rnDeriv Q =ᵐ[Q] Function.uncurry d := by
    rw [hP]
    exact Measure.rnDeriv_withDensity Q hd
  have hFun : (fun p => ENNReal.ofReal (klFun ((P.rnDeriv Q) p).toReal)) =ᵐ[Q] g :=
    hDeriv.mono fun _ h => congrArg L h
  have hg : Measurable g := by
    change Measurable (L ∘ Function.uncurry d)
    exact (show Measurable L from by dsimp [L]; fun_prop).comp hd
  change klDiv P Q = _
  rw [klDiv_eq_lintegral_klFun_of_ac hAC, lintegral_congr_ae hFun]
  change (∫⁻ p, g p ∂(ρ ⊗ₘ η)) = _
  rw [Measure.lintegral_compProd hg]
  refine lintegral_congr fun f => ?_
  have hf : Measurable (d f) := hd.comp measurable_prodMk_left
  have hCell : κ f = (η f).withDensity (d f) := by
    conv_lhs => rw [hκ, Kernel.withDensity_apply _ hd]
  have hCellAC : κ f ≪ η f := hCell.symm ▸ withDensity_absolutelyContinuous _ _
  have hCellR : (κ f).rnDeriv (η f) =ᵐ[η f] d f := by
    rw [hCell]
    exact Measure.rnDeriv_withDensity _ hf
  rw [klDiv_eq_lintegral_klFun_of_ac hCellAC]
  exact lintegral_congr_ae (hCellR.mono fun _ h => congrArg L h.symm)

/-- The divergence of the state–innovation law to independent standard Gaussian
output is exactly the integrated conditional divergence used by transport. -/
theorem relayProbeInnovation_joint_kl_eq_lintegral {F : Type*} [MeasurableSpace F] {n : ℕ}
    (ρ : Measure F) [IsProbabilityMeasure ρ] (κ : Kernel F (V n)) [IsMarkovKernel κ]
    {m : F → V n} (hm : Measurable m) {u : ℝ} (hu : 0 ≤ u) :
    let K := relayProbeInnovationKernel κ m u
    klDiv (ρ ⊗ₘ K) (ρ.prod (gam n 1)) = ∫⁻ f, klDiv (K f) (gam n 1) ∂ρ := by
  let K := relayProbeInnovationKernel κ m u
  let Q := Kernel.const F (gam n 1)
  haveI : IsMarkovKernel K := relayProbeInnovationKernel_isMarkov κ hm u
  have hAc (f : F) : K f ≪ Q f := relayProbeInnovation_absolutelyContinuous κ hm hu f
  have hK : K = Q.withDensity (K.rnDeriv Q) :=
    Kernel.ext fun f => (Kernel.withDensity_rnDeriv_eq (hAc f)).symm
  rw [← Measure.compProd_const]
  exact klDiv_compProd_eq_lintegral_of_density ρ K Q (d := K.rnDeriv Q)
    (K.measurable_rnDeriv Q) hK

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
