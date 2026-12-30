import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryCovariance
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeFinalTransportAggregate
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryStateEntropy
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayPriorAuxiliary
import Mathlib.Data.Fin.Rev

/-! The finite transport sum bound for the actual relay prior. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

set_option maxHeartbeats 600000 in
/-- For every nonempty finite probe family, the actual Gaussian correlation
supremum is bounded below by the right-endpoint risk sum and the terminal
conditional entropy power. -/
theorem relayProbe_finiteTransport_prior [NeZero M] [NeZero K]
    (hCT : ConditionalGaussianT2) (hIM : VectorIMMSE) (hinj : Function.Injective c.x)
    (hn : 0 < n) (S : ℝ) (π : Measure (Fin M)) [IsProbabilityMeasure π]
    {k : ℕ} (hk : 0 < k) {u : ℝ} (hu : 0 < u) :
    let t (j : ℕ) := (j : ℝ) * u ^ 2
    (∑ i : Fin k, u ^ 2 * c.relayProbeMeanRisk_prior S (t (i.1 + 1)) π ^ 2) +
        c.relayProbeInitialEntropyPower S π * Real.exp (-c.relayProbeInformation_prior S (t k) π) ≤
      (sSup (c.relayPriorCorrelations S π)) ^ 2 := by
  let F := Fin M × Fin K
  let H (j : ℕ) := Fin j → V n
  let O (j : ℕ) := F × H j
  let Ω (j : ℕ) := F × V n × H j
  let t (j : ℕ) := (j : ℝ) * u ^ 2
  let ρ := (priorLaw n π).map (fun p => (p.1, c.J S p))
  let κ := c.relaySliceKernel S
  let J (j : ℕ) := relayProbeHistoryStateJoint ρ κ j u
  let obs (j : ℕ) (p : Ω j) : O j := (p.1, p.2.2)
  let σ (j : ℕ) := (J j).map (obs j)
  let μ (j : ℕ) := relayProbeHistoryStatePosterior (j := j) κ (t j)
  let m (j : ℕ) (p : O j) :=
    c.relayProbeStateMean S (t j) (p.1, relayProbeHistoryStatistic p.2)
  let b (j : ℕ) := u * c.relayProbeMeanRisk_prior S (t j) π
  have hObs (j : ℕ) : Measurable (obs j) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hm (j : ℕ) : Measurable (m j) := (c.measurable_relayProbeStateMean S (t j)).comp
    (measurable_fst.prodMk (measurable_relayProbeHistoryStatistic.comp measurable_snd))
  let χ (j : ℕ) := relayProbeInnovationKernel (μ j) (m j) u
  have hρ : Measurable (fun p : Fin M × V n × V n => (p.1, c.J S p)) :=
    measurable_fst.prodMk (c.measurable_J S)
  haveI : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hρ.aemeasurable).2 inferInstance
  haveI (j : ℕ) : IsProbabilityMeasure (J j) := by
    let W (p : (F × V n) × H j) := (p.1.1, p.1.2, fun i => u • p.1.2 + p.2 i)
    have hW : Measurable W := (measurable_fst.comp measurable_fst).prodMk
      ((measurable_relayProbeHistoryShift u).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 inferInstance
  haveI (j : ℕ) : IsProbabilityMeasure (σ j) :=
    (Measure.isProbabilityMeasure_map_iff (hObs j).aemeasurable).2 inferInstance
  haveI (j : ℕ) : IsMarkovKernel (χ j) :=
    relayProbeInnovationKernel_isMarkov _ (hm j) u
  choose η hη hGaussian hNewest using
    fun j => c.relayProbeHistory_correlation_prior hCT hIM hinj hn S j hu π
  have hTransition (j : ℕ) :
      (σ (j + 1)).map (relayProbeStateHistoryCenteredEquiv (hm j) u) = σ j ⊗ₘ χ j :=
    relayProbeHistoryState_transition_innovation ρ κ hu.le (hm j)
  let G (j : ℕ) := relayProbeCoupledDraws u m hm η j
  haveI (j : ℕ) : IsMarkovKernel (G j) := relayProbeCoupledDraws_markov u m hm η hη j
  let U (p : Ω k) := (obs k p, p.2.1)
  let Q := (J k).map U
  have hU : Measurable U := (hObs k).prodMk (measurable_fst.comp measurable_snd)
  haveI : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure Q.fst :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have hσ : Q.fst = σ k := by
    change ((J k).map U).map Prod.fst = _
    rw [Measure.map_map measurable_fst hU] <;> rfl
  have hInput (j : ℕ) :
      (J j).map (fun p => (p.1, p.2.1)) = ρ ⊗ₘ κ := relayProbeHistoryStateJoint_map_input ρ κ u
  let s := (Prod.fst : O k → F)
  let Read (p : O k × V n) := (s p.1, p.2)
  have hRead : Measurable Read :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hBase : Q.map Read = ρ ⊗ₘ κ := by
    change ((J k).map U).map Read = _
    rw [Measure.map_map hRead hU]
    exact hInput k
  have hInit : (σ 0).map Prod.fst = ρ := by
    let U₀ (p : Ω 0) := (p.1, p.2.1)
    have hU₀ : Measurable U₀ :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have h := congrArg (fun P : Measure (F × V n) => P.map Prod.fst) (hInput 0)
    change ((J 0).map U₀).map Prod.fst = (ρ ⊗ₘ κ).fst at h
    rw [Measure.fst_compProd, Measure.map_map measurable_fst hU₀] at h
    change ((J 0).map (obs 0)).map Prod.fst = _
    rw [Measure.map_map measurable_fst (hObs 0)]
    exact h
  have hOldGauss : (Q.fst ⊗ₘ G k).map (fun p => (s p.1, p.2)) =
      ρ.prod (relayProbeHistoryNoise n k) := by
    rw [hσ]
    exact relayProbeCoupledDraws_independent u m hm η hη σ χ ρ hInit hTransition hGaussian k
  have hDis : Q = Q.fst ⊗ₘ μ k := relayProbeHistoryStateJoint_eq_posterior_all ρ κ k hu.le
  let ζ := J k ⊗ₘ (G k).comap (obs k) (hObs k)
  let W := Prod.map U (id : H k → H k)
  have hW : Measurable W := (hU.comp measurable_fst).prodMk measurable_snd
  have hOldMap : ζ.map W = Q ⊗ₘ (G k).comap Prod.fst measurable_fst := by
    let K := (G k).comap Prod.fst (measurable_fst : Measurable (Prod.fst : O k × V n → O k))
    have hK : K.comap U hU = (G k).comap (obs k) (hObs k) :=
      Kernel.ext fun _ => rfl
    change (J k ⊗ₘ (G k).comap (obs k) (hObs k)).map W = Q ⊗ₘ K
    rw [← hK]
    exact map_state_compProd_comap (J k) K hU
  have hNewest' := relayProbeCoupledDraws_covariance_family ρ κ u m hm η hη b hNewest k
  let Old := Q ⊗ₘ (G k).comap Prod.fst measurable_fst
  have hOldCorr (i : Fin k) :
      b (k - i.1) ≤ (1 / (n : ℝ)) * ∫ p, dot p.1.2 (p.2 i) ∂Old := by
    let g (p : (O k × V n) × H k) := dot p.1.2 (p.2 i)
    have hg : Measurable g := measurable_dot.comp
      ((measurable_snd.comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
    change b (k - i.1) ≤
      (1 / (n : ℝ)) * ∫ p, g p ∂(Q ⊗ₘ (G k).comap Prod.fst measurable_fst)
    rw [← hOldMap, integral_map hW.aemeasurable hg.aestronglyMeasurable]
    exact hNewest' i
  have hTK : Real.sqrt (t k) = Real.sqrt (k : ℝ) * u := relayProbeHistory_sqrt_snr k hu.le
  obtain ⟨ν, hν, hNewGauss, hNewCorr⟩ := c.relayProbeHistory_finalCoupling hCT hn S hk hTK π
  haveI : IsMarkovKernel ν := hν
  let a := Real.sqrt (c.relayProbeInitialEntropyPower S π *
    Real.exp (-c.relayProbeInformation_prior S (t k) π))
  let New := Q ⊗ₘ ν
  have hJointCor : stateGaussianJointCorrelations ρ κ = c.relayPriorCorrelations S π :=
    stateGaussianJointCorrelations_eq ρ κ
  have hBdd : BddAbove (stateGaussianJointCorrelations ρ κ) := by
    rw [hJointCor]
    exact ⟨1, fun _ hr => c.relayPriorCorrelations_le_one hn S π hr⟩
  have hb (i : Fin k) : 0 ≤ b (k - i.1) := by
    unfold b relayProbeMeanRisk_prior
    exact mul_nonneg hu.le (mul_nonneg (by positivity) (integral_nonneg fun _ => nsq_nonneg _))
  have iZ : Integrable (fun p : O k × V n => nsq p.2) Q := by
    let Z (p : F × V n) := nsq p.2
    let Y (p : Fin M × V n × V n) := ((p.1, c.J S p), c.Z S p)
    have hY : Measurable Y := hρ.prodMk (c.measurable_Z S)
    have hZ : Measurable Z := measurable_nsq.comp measurable_snd
    have hBQ : Q.map Read = (priorLaw n π).map Y := by
      rw [hBase, c.relaySlice_jointLaw_prior S π]
    have iY := (integrable_map_measure hZ.aestronglyMeasurable hY.aemeasurable).2
      (c.relay_output_sq_integrable_prior S π)
    exact (integrable_map_measure hZ.aestronglyMeasurable hRead.aemeasurable).1
      (hBQ.symm ▸ iY)
  have hOG : Old.map Prod.snd = relayProbeHistoryNoise n k := by
    have hQG := map_state_compProd_comap Q (G k) (measurable_fst : Measurable
      (Prod.fst : O k × V n → O k))
    let R (p : O k × H k) := (s p.1, p.2)
    have hR : Measurable R := (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have h := congrArg (fun P : Measure (F × H k) => P.map Prod.snd) hOldGauss
    change ((Q.fst ⊗ₘ G k).map R).map Prod.snd = (ρ.prod (relayProbeHistoryNoise n k)).map Prod.snd at h
    rw [Measure.map_snd_prod, measure_univ, one_smul, Measure.map_map measurable_snd hR] at h
    change ((Q.fst ⊗ₘ G k).map Prod.snd) = _ at h
    let V := Prod.map (Prod.fst : O k × V n → O k) (id : H k → H k)
    have hV : Measurable V := (measurable_fst.comp measurable_fst).prodMk measurable_snd
    change Old.map V = Q.fst ⊗ₘ G k at hQG
    rw [← hQG, Measure.map_map measurable_snd hV] at h
    exact h
  have hNG : New.map Prod.snd = gam n 1 := by
    have h := relayProbeInnovation_draw_oldHistory_law Q.fst (μ k) ν hNewGauss
    rw [← hDis] at h
    let R (p : (O k × V n) × V n) := (p.1.1, p.2)
    have hR : Measurable R := (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have h' := congrArg (fun P : Measure (O k × V n) => P.map Prod.snd) h
    change (New.map R).map Prod.snd = (Q.fst.prod (gam n 1)).map Prod.snd at h'
    rw [Measure.map_snd_prod, measure_univ, one_smul, Measure.map_map measurable_snd hR] at h'
    exact h'
  have liftSq {D : Type} [MeasurableSpace D] (K' : Kernel (O k × V n) D)
      [IsMarkovKernel K'] :
      Integrable (fun p : (O k × V n) × D => nsq p.1.2) (Q ⊗ₘ K') := by
    have hFst : (Q ⊗ₘ K').map Prod.fst = Q := Measure.fst_compProd Q K'
    have iSq : Integrable (fun p : O k × V n => nsq p.2) ((Q ⊗ₘ K').map Prod.fst) := by
      rw [hFst]
      exact iZ
    exact (integrable_map_measure (measurable_nsq.comp measurable_snd).aestronglyMeasurable
      measurable_fst.aemeasurable).1 iSq
  have iOld (i : Fin k) : Integrable (fun p => dot p.1.2 (p.2 i)) Old := by
    have hEval := (measurePreserving_eval (fun _ : Fin k => gam n 1) i).map_eq
    have iEval : Integrable (fun h : H k => nsq (h i)) (relayProbeHistoryNoise n k) :=
      (integrable_map_measure measurable_nsq.aestronglyMeasurable
        (measurable_pi_apply i).aemeasurable).1 (hEval.symm ▸ integrable_nsq_gam_one)
    have iG := (integrable_map_measure (measurable_nsq.comp (measurable_pi_apply i)).aestronglyMeasurable
      measurable_snd.aemeasurable).1 (hOG.symm ▸ iEval)
    exact integrable_dot_of_square (measurable_snd.comp measurable_fst)
      ((measurable_pi_apply i).comp measurable_snd)
      (liftSq ((G k).comap Prod.fst measurable_fst)) iG
  have iNew : Integrable (fun p => dot p.1.2 p.2) New := by
    have iG := (integrable_map_measure measurable_nsq.aestronglyMeasurable
      measurable_snd.aemeasurable).1 (hNG.symm ▸ integrable_nsq_gam_one)
    exact integrable_dot_of_square (measurable_snd.comp measurable_fst) measurable_snd (liftSq ν) iG
  have hSum := stateGaussianJointCorrelations_final_step ρ κ Q (μ k) hDis
    (measurable_fst : Measurable s) hBase (G k) ν hNewGauss hOldGauss iOld iNew
    hb (Real.sqrt_nonneg _) hOldCorr hNewCorr hBdd
  have hsq : a ^ 2 = c.relayProbeInitialEntropyPower S π *
      Real.exp (-c.relayProbeInformation_prior S (t k) π) :=
    Real.sq_sqrt (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
  have hReindex : (∑ i : Fin k, b (k - i.1) ^ 2) =
      ∑ i : Fin k, u ^ 2 * c.relayProbeMeanRisk_prior S (t (i.1 + 1)) π ^ 2 := by
    rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin k => b (k - i.1) ^ 2)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hIdx : k - (Fin.revPerm i).1 = i.1 + 1 := by
      change k - i.rev.1 = i.1 + 1
      rw [Fin.val_rev]
      have hi := i.isLt
      omega
    rw [hIdx]
    change (u * c.relayProbeMeanRisk_prior S (t (i.1 + 1)) π) ^ 2 = _
    rw [mul_pow]
  rw [hReindex, hsq, hJointCor] at hSum
  exact hSum

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
