import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeInnovation

/-! An innovation coupling preserves independence from earlier coupling draws. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- Extending a conditional experiment with draws from a kernel of the state alone
leaves the experiment input and the new draws conditionally independent. -/
theorem compProd_state_independent_extension {F E H : Type*}
    [MeasurableSpace F] [MeasurableSpace E] [MeasurableSpace H]
    (ρ : Measure F) [IsProbabilityMeasure ρ] (κ : Kernel F E) [IsMarkovKernel κ]
    (χ : Kernel F H) [IsMarkovKernel χ] :
    ((ρ ⊗ₘ κ) ⊗ₘ χ.comap Prod.fst measurable_fst).map MeasurableEquiv.prodAssoc =
      ρ ⊗ₘ (κ ×ₖ χ) := by
  have hKernel : κ ⊗ₖ χ.comap Prod.fst measurable_fst = κ ×ₖ χ := by
    ext f s hs
    rw [Kernel.compProd_apply_eq_compProd_sectR, Kernel.prod_apply]
    have hSect : (χ.comap Prod.fst measurable_fst).sectR f = Kernel.const E (χ f) := by
      ext e q hq
      rfl
    rw [hSect, Measure.compProd_const]
  rw [Measure.compProd_assoc', hKernel]

/-- Sample the earlier draws and the innovation independently given the existing
history. A coupling drawn from the history and current innovation alone has standard
Gaussian law jointly independent of the history and those earlier draws. -/
theorem relayProbeInnovation_coupled_independent {F H : Type*} {n : ℕ}
    [MeasurableSpace F] [MeasurableSpace H]
    (ρ : Measure F) [IsProbabilityMeasure ρ]
    (χ : Kernel F H) [IsMarkovKernel χ] (κ : Kernel F (V n)) [IsMarkovKernel κ]
    (η : Kernel (F × V n) (V n)) [IsMarkovKernel η]
    (hGaussian : ∀ᵐ f ∂ρ, (κ f).bind (fun v => η (f, v)) = gam n 1) :
    let T := fun p : F × (H × V n) => (p.1, p.2.2)
    let hT := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    let ν := (ρ ⊗ₘ (χ ×ₖ κ)) ⊗ₘ η.comap T hT
    ν.map (fun p => ((p.1.1, p.1.2.1), p.2)) = (ρ ⊗ₘ χ).prod (gam n 1) := by
  let T (p : F × (H × V n)) := (p.1, p.2.2)
  have hT : Measurable T := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  let R : Kernel (F × (H × V n)) (V n) := η.comap T hT
  let A (p : (F × (H × V n)) × V n) := ((p.1.1, p.1.2.1), p.2)
  have hA : Measurable A :=
    ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd
  change (((ρ ⊗ₘ (χ ×ₖ κ)) ⊗ₘ R).map A) = (ρ ⊗ₘ χ).prod (gam n 1)
  refine Measure.ext_of_lintegral _ fun G hG => ?_
  let L (p : F × (H × V n)) := ∫⁻ g, G ((p.1, p.2.1), g) ∂(R p)
  have hAG : Measurable (fun p => G (A p)) := hG.comp hA
  have hL : Measurable L := hAG.lintegral_kernel_prod_right'
  rw [lintegral_map hG hA, Measure.lintegral_compProd hAG]
  change (∫⁻ p, L p ∂(ρ ⊗ₘ (χ ×ₖ κ))) = _
  rw [Measure.lintegral_compProd hL, lintegral_prod _ hG.aemeasurable,
    Measure.lintegral_compProd hG.lintegral_prod_right']
  refine lintegral_congr_ae ?_
  filter_upwards [hGaussian] with f hf
  have hF : Measurable (fun p : H × V n => L (f, p)) := hL.comp measurable_prodMk_left
  rw [Kernel.prod_apply, lintegral_prod _ hF.aemeasurable]
  refine lintegral_congr fun h => ?_
  have hGfh : Measurable (fun g => G ((f, h), g)) := hG.comp measurable_prodMk_left
  have hηf : Measurable (fun v => η (f, v)) := η.measurable.comp measurable_prodMk_left
  change (∫⁻ v, ∫⁻ g, G ((f, h), g) ∂(η (f, v)) ∂(κ f)) =
    ∫⁻ g, G ((f, h), g) ∂(gam n 1)
  rw [← Measure.lintegral_bind hηf.aemeasurable hGfh.aemeasurable, hf]

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
