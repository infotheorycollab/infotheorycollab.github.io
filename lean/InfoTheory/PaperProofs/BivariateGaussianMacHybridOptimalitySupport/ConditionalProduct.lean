import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! Conditional means and cross moments for two independent private observations. -/

noncomputable section

open MeasureTheory
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

/-- Conditioning on the public coordinate amounts to integrating the independent
private coordinate against its original probability measure. -/
theorem condExp_private_integral {W V : Type*} [mW : MeasurableSpace W] [MeasurableSpace V]
    {μ : Measure W} {ν : Measure V} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : W × V → ℝ} (hF : Measurable F) (hInt : Integrable F (μ.prod ν)) :
    (μ.prod ν)[F | mW.comap Prod.fst] =ᵐ[μ.prod ν]
      fun z => ∫ v, F (z.1, v) ∂ν := by
  let G : W → ℝ := fun w => ∫ v, F (w, v) ∂ν
  have hG : Integrable G μ := hInt.integral_prod_left
  have hMeas : StronglyMeasurable G := hF.stronglyMeasurable.integral_prod_right'
  have hFst : @Measurable (W × V) W (mW.comap Prod.fst) mW Prod.fst :=
    Measurable.of_comap_le le_rfl
  refine (ae_eq_condExp_of_forall_setIntegral_eq measurable_fst.comap_le hInt
    (fun _ _ _ => (hG.comp_fst ν).integrableOn) ?_
    (hMeas.comp_measurable hFst).aestronglyMeasurable).symm
  rintro s ⟨t, ht, rfl⟩ _
  have hSet : Prod.fst ⁻¹' t = t ×ˢ (Set.univ : Set V) := by
    ext x
    simp
  change (∫ z in Prod.fst ⁻¹' t, G z.1 ∂μ.prod ν) = ∫ z in Prod.fst ⁻¹' t, F z ∂μ.prod ν
  rw [hSet, setIntegral_prod F (hInt.integrableOn (s := t ×ˢ Set.univ)),
    Measure.restrict_univ, ← Measure.prod_restrict, Measure.restrict_univ, integral_fun_fst]
  simp [G]

/-- For conditionally separate private observations, integrating their product
over the private coordinates gives the product of their conditional means. -/
theorem condExp_private_product {W U V : Type*} [mW : MeasurableSpace W]
    [MeasurableSpace U] [MeasurableSpace V]
    {μ : Measure W} {ν : Measure U} {ξ : Measure V}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
    {X : W × U → ℝ} {Y : W × V → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hX2 : MemLp (fun z : W × (U × V) => X (z.1, z.2.1)) 2 (μ.prod (ν.prod ξ)))
    (hY2 : MemLp (fun z : W × (U × V) => Y (z.1, z.2.2)) 2 (μ.prod (ν.prod ξ))) :
    let law := μ.prod (ν.prod ξ)
    let publicInfo := mW.comap (Prod.fst : W × (U × V) → W)
    law[fun z => X (z.1, z.2.1) * Y (z.1, z.2.2) | publicInfo] =ᵐ[law]
      law[fun z => X (z.1, z.2.1) | publicInfo] * law[fun z => Y (z.1, z.2.2) | publicInfo] := by
  dsimp only
  have hXF : Measurable (fun z : W × (U × V) => X (z.1, z.2.1)) :=
    hX.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hYF : Measurable (fun z : W × (U × V) => Y (z.1, z.2.2)) :=
    hY.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hProdInt : Integrable (fun z : W × (U × V) => X (z.1, z.2.1) * Y (z.1, z.2.2))
      (μ.prod (ν.prod ξ)) := memLp_one_iff_integrable.mp (hX2.mul hY2)
  filter_upwards [condExp_private_integral (hXF.mul hYF) hProdInt,
    condExp_private_integral hXF (hX2.integrable one_le_two),
    condExp_private_integral hYF (hY2.integrable one_le_two)] with z hXYz hXz hYz
  change (μ.prod (ν.prod ξ))[(fun x : W × (U × V) => X (x.1, x.2.1)) *
    (fun x => Y (x.1, x.2.2)) | mW.comap Prod.fst] z = _
  rw [hXYz, Pi.mul_apply, hXz, hYz]
  simp only [Pi.mul_apply]
  rw [integral_prod_mul (fun u : U => X (z.1, u)) (fun v : V => Y (z.1, v)),
    integral_fun_fst (fun u : U => X (z.1, u)), integral_fun_snd (fun v : V => Y (z.1, v))]
  simp

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
