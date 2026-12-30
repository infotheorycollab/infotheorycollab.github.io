import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryStateStatistics
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeInnovationIndependence
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeTransportStep
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayAuxiliaryMoments

/-! Covariances with an innovation draw sampled only from the observed history. -/

open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- If the conditional law of the new draw is standard Gaussian given the old
history, the draw is jointly independent of the old history. -/
theorem relayProbeInnovation_draw_oldHistory_law {O : Type*} [MeasurableSpace O]
    {n : ℕ} (ρ : Measure O) [IsProbabilityMeasure ρ]
    (κ : Kernel O (V n)) [IsMarkovKernel κ]
    (η : Kernel (O × V n) (V n)) [IsMarkovKernel η]
    (hGaussian : ∀ᵐ o ∂ρ, (κ o).bind (fun a => η (o, a)) = gam n 1) :
    ((ρ ⊗ₘ κ) ⊗ₘ η).map (fun p => (p.1.1, p.2)) = ρ.prod (gam n 1) := by
  let T (p : (O × V n) × V n) := (p.1.1, p.2)
  have hT : Measurable T := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  refine Measure.ext_of_lintegral _ fun L hL => ?_
  have hLT : Measurable (fun p => L (T p)) := hL.comp hT
  have hI : Measurable (fun p : O × V n => ∫⁻ g, L (p.1, g) ∂(η p)) :=
    hLT.lintegral_kernel_prod_right'
  rw [lintegral_map hL hT, Measure.lintegral_compProd hLT, Measure.lintegral_compProd hI,
    lintegral_prod _ hL.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hGaussian] with o ho
  have hLₒ : Measurable (fun g => L (o, g)) := hL.comp measurable_prodMk_left
  have hηₒ : Measurable (fun a => η (o, a)) := η.measurable.comp measurable_prodMk_left
  change (∫⁻ a, ∫⁻ g, L (o, g) ∂(η (o, a)) ∂(κ o)) = ∫⁻ g, L (o, g) ∂(gam n 1)
  rw [← Measure.lintegral_bind hηₒ.aemeasurable hLₒ.aemeasurable, ho]

/-- Extending the experiment by a draw from its observable state preserves the
correlation with the input after replacing the input by its posterior mean. -/
theorem relayProbeCoupledDraw_correlation_mean {Ω O : Type*}
    [MeasurableSpace Ω] [MeasurableSpace O] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {obs : Ω → O} (hObs : Measurable obs)
    {Z : Ω → V n} (hZ : Measurable Z) (κ χ : Kernel O (V n))
    [IsMarkovKernel κ] [IsMarkovKernel χ] {m : O → V n} (hm : Measurable m)
    (hJoint : μ.map (fun p => (obs p, Z p)) = (μ.map obs) ⊗ₘ κ)
    (hCoord : ∀ᵐ o ∂(μ.map obs), ∀ i : Fin n, Integrable (fun z : V n => z i) (κ o))
    (hMean : ∀ᵐ o ∂(μ.map obs), ∀ i : Fin n, (∫ z : V n, z i ∂(κ o)) = m o i)
    (iZ : Integrable (fun p => nsq (Z p)) μ)
    (iM : Integrable (fun p => nsq (m (obs p))) μ)
    (iG : Integrable (fun p => nsq p.2) (μ ⊗ₘ χ.comap obs hObs)) :
    let P := μ ⊗ₘ χ.comap obs hObs
    (∫ p, dot (Z p.1) p.2 ∂P) = ∫ p, dot (m (obs p.1)) p.2 ∂P := by
  let ρ := μ.map obs
  let P := μ ⊗ₘ χ.comap obs hObs
  let U (p : Ω) := (obs p, Z p)
  let T : Ω × V n → O × V n × V n := fun p => (obs p.1, Z p.1, p.2)
  let W (p : Ω × V n) := (obs p.1, p.2)
  let J := ρ ⊗ₘ (κ ×ₖ χ)
  let Q := ρ ⊗ₘ χ
  have hU : Measurable U := hObs.prodMk hZ
  have hT : Measurable T := (hObs.comp measurable_fst).prodMk
    ((hZ.comp measurable_fst).prodMk measurable_snd)
  have hW : Measurable W := (hObs.comp measurable_fst).prodMk measurable_snd
  haveI : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hObs.aemeasurable).2 inferInstance
  have hLaw : P.map T = J := by
    let R := χ.comap Prod.fst (measurable_fst : Measurable (Prod.fst : O × V n → O))
    have hR : R.comap U hU = χ.comap obs hObs := by
      apply Kernel.ext
      intro p
      rfl
    have hUI : Measurable (Prod.map U (id : V n → V n)) :=
      (hU.comp measurable_fst).prodMk measurable_snd
    change P.map (MeasurableEquiv.prodAssoc ∘ Prod.map U id) = J
    rw [← Measure.map_map MeasurableEquiv.prodAssoc.measurable hUI]
    have hMap : P.map (Prod.map U (id : V n → V n)) = (ρ ⊗ₘ κ) ⊗ₘ R := by
      change (μ ⊗ₘ χ.comap obs hObs).map _ = _
      rw [← hR, map_state_compProd_comap μ R hU, hJoint]
    rw [hMap]
    exact compProd_state_independent_extension ρ κ χ
  have hOut : P.map W = Q := map_state_compProd_comap μ χ hObs
  have hFst : P.map Prod.fst = μ := Measure.fst_compProd _ _
  have iZ' : Integrable (fun p : Ω × V n => nsq (Z p.1)) P :=
    (integrable_map_measure (measurable_nsq.comp hZ).aestronglyMeasurable
      measurable_fst.aemeasurable).1 (hFst.symm ▸ iZ)
  have iM' : Integrable (fun p : Ω × V n => nsq (m (obs p.1))) P :=
    (integrable_map_measure (measurable_nsq.comp (hm.comp hObs)).aestronglyMeasurable
      measurable_fst.aemeasurable).1 (hFst.symm ▸ iM)
  have hDot : Measurable (fun p : O × V n × V n => dot p.2.1 p.2.2) :=
    measurable_dot.comp measurable_snd
  have hMeanDot : Measurable (fun p : O × V n => dot (m p.1) p.2) :=
    measurable_dot.comp ((hm.comp measurable_fst).prodMk measurable_snd)
  have iDot : Integrable (fun p : O × V n × V n => dot p.2.1 p.2.2) J := by
    rw [← hLaw]
    exact (integrable_map_measure hDot.aestronglyMeasurable hT.aemeasurable).2
      (integrable_dot_of_square (hZ.comp measurable_fst) measurable_snd iZ' iG)
  have iMean : Integrable (fun p : O × V n => dot (m p.1) p.2) Q := by
    rw [← hOut]
    exact (integrable_map_measure hMeanDot.aestronglyMeasurable hW.aemeasurable).2
      (integrable_dot_of_square (hm.comp (hObs.comp measurable_fst)) measurable_snd iM' iG)
  change (∫ p, dot (Z p.1) p.2 ∂P) = _
  calc
    _ = ∫ p : O × V n × V n, dot p.2.1 p.2.2 ∂J := by
      rw [← hLaw, integral_map hT.aemeasurable hDot.aestronglyMeasurable]
    _ = ∫ p : O × V n, dot (m p.1) p.2 ∂Q :=
      integral_dot_state_mean_of_product ρ κ χ m hCoord hMean iDot iMean
    _ = _ := by rw [← hOut, integral_map hW.aemeasurable hMeanDot.aestronglyMeasurable]

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
