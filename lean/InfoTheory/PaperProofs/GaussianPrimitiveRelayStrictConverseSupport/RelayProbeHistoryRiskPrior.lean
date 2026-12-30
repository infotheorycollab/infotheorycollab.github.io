import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryMeanPrior
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryRisk
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeZeroRisk

/-! Finite second moments and exact risk of the posterior mean at every relay history length. -/

open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

/-- The true posterior mean has a finite squared error, both in each relay cell
and on the full finite-prior experiment. Its normalized cost is the scalar probe
risk at the accumulated SNR, including time zero. -/
theorem relayProbeHistory_residual_prior [NeZero M] [NeZero K]
    (hinj : Function.Injective c.x) (S : ℝ) (j : ℕ) {u : ℝ} (hu : 0 ≤ u)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let t := (j : ℝ) * u ^ 2
    let ρ := (priorLaw n π).map (fun p => (p.1, c.J S p))
    let κ := c.relaySliceKernel S
    let g (p : (Fin M × Fin K) × V n × (Fin j → V n)) :=
      nsq (p.2.1 - c.relayProbeStateMean S t (p.1, relayProbeHistoryStatistic p.2.2))
    let J := relayProbeHistoryStateJoint ρ κ j u
    (∀ f, Integrable (fun p : V n × (Fin j → V n) => g (f, p))
      (relayProbeHistoryJoint j (κ f) u)) ∧ Integrable g J ∧
      (1 / (n : ℝ)) * (∫ p, g p ∂J) = c.relayProbeMeanRisk_prior S t π := by
  let t := (j : ℝ) * u ^ 2
  let F := Fin M × Fin K
  let H := Fin j → V n
  let ρ := (priorLaw n π).map (fun p => (p.1, c.J S p))
  let κ := c.relaySliceKernel S
  let J := relayProbeHistoryStateJoint ρ κ j u
  let P (f : F) := relayProbeHistoryJoint j (κ f) u
  let K := Kernel.ofFunOfCountable P
  let obs (p : F × V n × H) := (p.1, relayProbeHistoryStatistic p.2.2)
  let g (p : F × V n × H) := nsq (p.2.1 - c.relayProbeStateMean S t (obs p))
  have hT : Real.sqrt t = Real.sqrt (j : ℝ) * u := relayProbeHistory_sqrt_snr j hu
  have hObs : Measurable obs := measurable_fst.prodMk
    (measurable_relayProbeHistoryStatistic.comp (measurable_snd.comp measurable_snd))
  have hg : Measurable g := measurable_nsq.comp ((measurable_fst.comp measurable_snd).sub
    ((c.measurable_relayProbeStateMean S t).comp hObs))
  haveI : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_fst.prodMk (c.measurable_J S)).aemeasurable).2 inferInstance
  haveI : IsMarkovKernel K := ⟨fun f => by
    change IsProbabilityMeasure (P f)
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_relayProbeHistoryShift u).aemeasurable).2 inferInstance⟩
  have hJ : J = ρ ⊗ₘ K := relayProbeHistoryStateJoint_eq_compProd ρ κ j u
  by_cases hj : 0 < j
  · have hInt (f : F) : Integrable (fun p : V n × H => g (f, p)) (P f) :=
      (relayProbeHistory_mmse_eq hj (κ f) hT (c.relaySlice_sq_integrable S f)).1
    have hG : Integrable g J := by
      rw [hJ]
      exact (Measure.integrable_compProd_iff hg.aestronglyMeasurable).2
        ⟨ae_of_all _ hInt, Integrable.of_finite⟩
    exact ⟨hInt, hG, c.relayProbeHistory_meanRisk_prior hinj S hj hT π⟩
  · have h0 : j = 0 := Nat.eq_zero_of_not_pos hj
    subst j
    have ht : t = 0 := by simp [t]
    have hCell (f : F) : Integrable (fun p : V n × (Fin 0 → V n) => g (f, p)) (P f) ∧
        (∫ p : V n × (Fin 0 → V n), g (f, p) ∂(P f)) = awgnMMSE (κ f) t := by
      change Integrable (fun p : V n × (Fin 0 → V n) => nsq (p.1 -
        c.relayProbeStateMean S t (f, relayProbeHistoryStatistic p.2))) (P f) ∧
        (∫ p : V n × (Fin 0 → V n), nsq (p.1 -
          c.relayProbeStateMean S t (f, relayProbeHistoryStatistic p.2)) ∂(P f)) = _
      rw [ht]
      exact relayProbeHistory_zero_meanRisk (κ f) u (c.relaySlice_sq_integrable S f)
    have hG : Integrable g (ρ ⊗ₘ K) :=
      (Measure.integrable_compProd_iff hg.aestronglyMeasurable).2
        ⟨ae_of_all _ fun f => (hCell f).1, Integrable.of_finite⟩
    have hG' : Integrable g J := hJ.symm ▸ hG
    refine ⟨fun f => (hCell f).1, hG', ?_⟩
    change (1 / (n : ℝ)) * (∫ p, g p ∂J) = _
    rw [hJ, Measure.integral_compProd hG, c.relayProbeMeanRisk_eq_fibreAverage hinj S t π]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun f => (hCell f).2)

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
