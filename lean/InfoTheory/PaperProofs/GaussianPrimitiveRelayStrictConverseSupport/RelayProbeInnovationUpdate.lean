import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeInnovationIndependence

/-! Appending the new coupled Gaussian to the earlier coupling draws. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- Given the old history and the newest innovation, sample the earlier draws from
the old history and the new draw from its coupling kernel. The new draw is independent
of the old history and the earlier draws. -/
theorem relayProbeInnovation_coupled_product {F H : Type*} {n : ℕ}
    [MeasurableSpace F] [MeasurableSpace H]
    (ρ : Measure F) [IsProbabilityMeasure ρ]
    (χ : Kernel F H) [IsMarkovKernel χ] (κ : Kernel F (V n)) [IsMarkovKernel κ]
    (η : Kernel (F × V n) (V n)) [IsMarkovKernel η]
    (hGaussian : ∀ᵐ f ∂ρ, (κ f).bind (fun a => η (f, a)) = gam n 1) :
    ((ρ ⊗ₘ κ) ⊗ₘ (χ.comap Prod.fst measurable_fst ×ₖ η)).map
        (fun p => ((p.1.1, p.2.1), p.2.2)) =
      (ρ ⊗ₘ χ).prod (gam n 1) := by
  let R (p : (F × V n) × (H × V n)) := ((p.1.1, p.2.1), p.2.2)
  have hR : Measurable R :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
  refine Measure.ext_of_lintegral _ fun L hL => ?_
  have hLR : Measurable (fun p => L (R p)) := hL.comp hR
  have hLNG : Measurable (fun p : F × V n =>
      ∫⁻ q, L ((p.1, q.1), q.2) ∂((χ.comap Prod.fst measurable_fst ×ₖ η) p)) :=
    hLR.lintegral_kernel_prod_right'
  have hLG : Measurable (fun p : F × H => ∫⁻ g, L (p, g) ∂(gam n 1)) :=
    hL.lintegral_prod_right'
  rw [lintegral_map hL hR, Measure.lintegral_compProd hLR,
    Measure.lintegral_compProd hLNG, lintegral_prod _ hL.aemeasurable,
    Measure.lintegral_compProd hLG]
  refine lintegral_congr_ae ?_
  filter_upwards [hGaussian] with f hf
  have hMeas : Measurable (fun p : H × V n => L ((f, p.1), p.2)) :=
    hL.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hIter : Measurable (fun p : V n × H => ∫⁻ g, L ((f, p.2), g) ∂(η (f, p.1))) := by
    let τ : Kernel (V n × H) (V n) :=
      η.comap (fun p => (f, p.1)) (measurable_const.prodMk measurable_fst)
    have hI : Measurable (fun p : (V n × H) × V n => L ((f, p.1.2), p.2)) :=
      hL.comp ((measurable_const.prodMk (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
    exact hI.lintegral_kernel_prod_right' (κ := τ)
  simp_rw [Kernel.prod_apply, Kernel.comap_apply, lintegral_prod _ hMeas.aemeasurable]
  rw [lintegral_lintegral_swap hIter.aemeasurable]
  refine lintegral_congr fun h => ?_
  have hη : Measurable (fun a : V n => η (f, a)) := η.measurable.comp measurable_prodMk_left
  have hLfh : Measurable (fun g : V n => L ((f, h), g)) := hL.comp measurable_prodMk_left
  rw [← Measure.lintegral_bind hη.aemeasurable hLfh.aemeasurable, hf]

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
