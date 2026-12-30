import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeInnovationHistoryUpdate
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeInnovationMoments
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayAuxiliaryMoments

/-! The new centered observation has the predicted covariance with the prior residual. -/

open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- On the actual longer history the centered observation has finite second
moment, and its covariance with the old residual is the residual power scaled
by the probe amplitude. -/
theorem relayProbeHistory_centered_fresh_moments {F : Type*} [MeasurableSpace F]
    [Countable F] [MeasurableSingletonClass F] {n j : ℕ}
    (ρ : Measure F) [IsProbabilityMeasure ρ] (κ : Kernel F (V n)) [IsMarkovKernel κ]
    (u : ℝ) {m : F × (Fin j → V n) → V n} (hm : Measurable m)
    (hRisk : Integrable (fun p => nsq (p.2.1 - m (p.1, p.2.2)))
      (relayProbeHistoryStateJoint ρ κ j u)) :
    let J := relayProbeHistoryStateJoint ρ κ j u
    let J' := relayProbeHistoryStateJoint ρ κ (j + 1) u
    let e := relayProbeStateHistoryCenteredEquiv hm u
    let A (p : F × V n × (Fin (j + 1) → V n)) := (e (p.1, p.2.2)).2
    let R (p : F × V n × (Fin (j + 1) → V n)) := p.2.1 - m (e (p.1, p.2.2)).1
    Integrable (fun p => nsq (A p)) J' ∧
      (∫ p, dot (R p) (A p) ∂J') = u * ∫ p, nsq (p.2.1 - m (p.1, p.2.2)) ∂J := by
  let H := Fin j → V n
  let H' := Fin (j + 1) → V n
  let J := relayProbeHistoryStateJoint ρ κ j u
  let J' := relayProbeHistoryStateJoint ρ κ (j + 1) u
  let e := relayProbeStateHistoryCenteredEquiv hm u
  let E : H' ≃ᵐ V n × H := MeasurableEquiv.piFinSuccAbove (fun _ => V n) 0
  let Obs (p : F × V n × H') := (p.1, p.2.2)
  let T (p : (F × V n × H) × V n) :=
    (p.1.1, p.1.2.1, relayProbeHistoryCons (u • p.1.2.1 + p.2) p.1.2.2)
  let X (p : F × V n × H) := p.2.1 - m (p.1, p.2.2)
  let A (p : F × V n × H') := (e (Obs p)).2
  let R (p : F × V n × H') := p.2.1 - m (e (Obs p)).1
  let γ := gam n 1
  haveI : IsProbabilityMeasure J := by
    let W (p : (F × V n) × H) := (p.1.1, p.1.2, fun i => u • p.1.2 + p.2 i)
    have hW : Measurable W := (measurable_fst.comp measurable_fst).prodMk
      ((measurable_relayProbeHistoryShift u).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 inferInstance
  have hObs : Measurable Obs := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hT : Measurable T := (measurable_fst.comp measurable_fst).prodMk
    ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk (E.symm.measurable.comp
      ((((measurable_const (a := u)).smul (measurable_fst.comp
        (measurable_snd.comp measurable_fst))).add measurable_snd).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_fst)))))
  have hX : Measurable X := (measurable_fst.comp measurable_snd).sub
    (hm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hA : Measurable A := measurable_snd.comp (e.measurable.comp hObs)
  have hR : Measurable R := (measurable_fst.comp measurable_snd).sub
    (hm.comp (measurable_fst.comp (e.measurable.comp hObs)))
  have hLaw : J' = (J.prod γ).map T := (relayProbeHistoryStateJoint_succ ρ κ u).symm
  have hE (p : (F × V n × H) × V n) :
      e (Obs (T p)) = ((p.1.1, p.1.2.2), u • X p.1 + p.2) := by
    change ((p.1.1, (E (E.symm (u • p.1.2.1 + p.2, p.1.2.2))).2),
      (E (E.symm (u • p.1.2.1 + p.2, p.1.2.2))).1 -
        u • m (p.1.1, (E (E.symm (u • p.1.2.1 + p.2, p.1.2.2))).2)) = _
    rw [E.apply_symm_apply]
    dsimp [X]
    rw [smul_sub]
    congr 1
    abel
  have hEqA (p : (F × V n × H) × V n) : A (T p) = u • X p.1 + p.2 :=
    congrArg Prod.snd (hE p)
  have hEqR (p : (F × V n × H) × V n) : R (T p) = X p.1 := by
    change p.1.2.1 - m (e (Obs (T p))).1 = X p.1
    rw [hE]
  have iX : Integrable (fun p : (F × V n × H) × V n => nsq (u • X p.1)) (J.prod γ) := by
    simp_rw [nsq_smul]
    exact (hRisk.comp_fst γ).const_mul _
  have iA : Integrable (fun p : (F × V n × H) × V n => nsq (u • X p.1 + p.2))
      (J.prod γ) :=
    integrable_square_add (((measurable_const (a := u)).smul hX).comp measurable_fst)
      measurable_snd iX (integrable_nsq_gam_one.comp_snd J)
  have hDot : Measurable (fun p => dot (R p) (A p)) := measurable_dot.comp (hR.prodMk hA)
  change Integrable (fun p => nsq (A p)) J' ∧
    (∫ p, dot (R p) (A p) ∂J') = u * ∫ p, nsq (X p) ∂J
  rw [hLaw, integral_map hT.aemeasurable hDot.aestronglyMeasurable]
  refine ⟨(integrable_map_measure (measurable_nsq.comp hA).aestronglyMeasurable
    hT.aemeasurable).2 ?_, ?_⟩
  · exact iA.congr (ae_of_all _ fun p => (congrArg nsq (hEqA p)).symm)
  · simp_rw [hEqA, hEqR]
    exact relayProbeInnovation_signal_correlation hX hRisk u

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
