import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistorySufficiency
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeProjection

/-! The actual minimum squared risk of a history equals the scalar AWGN risk. -/

open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- The conditional-mean risk in a finite Gaussian probe history agrees with the
one-probe risk at its accumulated SNR. -/
theorem relayProbeHistory_mmse_eq {n j : ℕ} (hj : 0 < j)
    (μ : Measure (V n)) [IsProbabilityMeasure μ] {t u : ℝ}
    (hu : Real.sqrt t = Real.sqrt (j : ℝ) * u)
    (hSq : Integrable (nsq : V n → ℝ) μ) :
    let H := relayProbeHistoryJoint j μ u
    let e (a : V n) := WithLp.ofLp (∫ z, (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n))
      ∂awgnPosterior μ t a)
    Integrable (fun p => nsq (p.1 - e (relayProbeHistoryStatistic p.2))) H ∧
      sInf {r : ℝ | ∃ est : (Fin j → V n) → V n, Measurable est ∧
        Integrable (fun p => nsq (p.1 - est p.2)) H ∧
        r = ∫ p, nsq (p.1 - est p.2) ∂H} = awgnMMSE μ t := by
  let H := relayProbeHistoryJoint j μ u
  let A := awgnJoint μ t
  let U (p : V n × (Fin j → V n)) := (p.1, fun i => u • p.1 + p.2 i)
  let D (p : V n × V n) := (p.1, Real.sqrt t • p.1 + p.2)
  let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
  let dec := (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → V n)
  let est (a : V n) := dec (∫ z, enc z ∂(awgnPosterior μ t a))
  have hEnc : Measurable enc := (show Continuous enc from by dsimp [enc]; fun_prop).measurable
  have hDec : Measurable dec := (show Continuous dec from by dsimp [dec]; fun_prop).measurable
  have hEst : Measurable est :=
    hDec.comp (hEnc.stronglyMeasurable.integral_kernel (κ := awgnPosterior μ t)).measurable
  have hU : Measurable U := measurable_relayProbeHistoryShift u
  have hD : Measurable D :=
    measurable_fst.prodMk (((measurable_const (a := Real.sqrt t)).smul measurable_fst).add measurable_snd)
  haveI : IsProbabilityMeasure H :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure A :=
    (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).2 inferInstance
  have hHFst : H.map Prod.fst = μ := by
    change ((μ.prod (relayProbeHistoryNoise n j)).map U).map Prod.fst = μ
    rw [Measure.map_map measurable_fst hU]
    change (μ.prod (relayProbeHistoryNoise n j)).map Prod.fst = μ
    simp [Measure.map_fst_prod]
  have hAFst : A.map Prod.fst = μ := by
    change ((μ.prod (gam n 1)).map D).map Prod.fst = μ
    rw [Measure.map_map measurable_fst hD]
    change (μ.prod (gam n 1)).map Prod.fst = μ
    simp [Measure.map_fst_prod]
  have hHSq : Integrable (fun p : V n × (Fin j → V n) => nsq p.1) H :=
    (integrable_map_measure (μ := H) measurable_nsq.aestronglyMeasurable
      measurable_fst.aemeasurable).1 (hHFst.symm ▸ hSq)
  have hASq : Integrable (fun p : V n × V n => nsq p.1) A :=
    (integrable_map_measure (μ := A) measurable_nsq.aestronglyMeasurable
      measurable_fst.aemeasurable).1 (hAFst.symm ▸ hSq)
  have hNorm (z : V n) : ‖enc z‖ ^ 2 = nsq z := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have hMemH : MemLp (fun p : V n × (Fin j → V n) => enc p.1) 2 H := by
    apply (memLp_two_iff_integrable_sq_norm (hEnc.comp measurable_fst).aestronglyMeasurable).2
    simpa only [Function.comp_apply, hNorm] using hHSq
  have hMemA : MemLp (fun p : V n × V n => enc p.1) 2 A := by
    apply (memLp_two_iff_integrable_sq_norm (hEnc.comp measurable_fst).aestronglyMeasurable).2
    simpa only [Function.comp_apply, hNorm] using hASq
  have hHMean : H[fun p => enc p.1 | (inferInstance : MeasurableSpace (Fin j → V n)).comap Prod.snd] =ᵐ[H] fun p =>
      ∫ z, enc z ∂awgnPosterior μ t (relayProbeHistoryStatistic p.2) :=
    relayProbeHistory_condExp_statistic hj μ hu hEnc.stronglyMeasurable (hMemH.integrable (by norm_num))
  have hAJ : A.map Prod.swap = A.map Prod.snd ⊗ₘ awgnPosterior μ t :=
    awgnJoint_swap_eq_awgnPosterior μ t
  have hAP := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (μ := A)
    measurable_snd measurable_fst hAJ
  have hAMean : A[fun p => enc p.1 | (inferInstance : MeasurableSpace (V n)).comap Prod.snd] =ᵐ[A] fun p => ∫ z, enc z ∂awgnPosterior μ t p.2 := by
    refine (condExp_ae_eq_integral_condDistrib measurable_snd measurable_fst.aemeasurable
      hEnc.stronglyMeasurable (hMemA.integrable (by norm_num))).trans ?_
    filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hAP] with p hp
    rw [hp]
  obtain ⟨estH, _, hEstH, _, hEstMean⟩ :=
    block_sqError_inf_minimizer (μ := H) measurable_fst hHSq measurable_snd
  have iHist : Integrable (fun p => nsq (p.1 - est (relayProbeHistoryStatistic p.2))) H := by
    refine hEstH.congr ?_
    filter_upwards [hHMean] with p hp
    rw [hEstMean p]
    exact congrArg (fun z => nsq (p.1 - dec z)) hp
  refine ⟨iHist, ?_⟩
  have hMH := block_sqError_inf_eq_conditionalMean (μ := H) measurable_fst hHSq measurable_snd
  have hMA := block_sqError_inf_eq_conditionalMean (μ := A) measurable_fst hASq measurable_snd
  change awgnMMSE μ t = (∫ p, nsq (p.1 - dec ((A[fun p => enc p.1 | (inferInstance : MeasurableSpace (V n)).comap Prod.snd]) p)) ∂A) at hMA
  calc
    _ = ∫ p : V n × (Fin j → V n),
        nsq (p.1 - dec ((H[fun q => enc q.1 |
          (inferInstance : MeasurableSpace (Fin j → V n)).comap Prod.snd]) p)) ∂H := hMH
    _ = ∫ p : V n × (Fin j → V n), nsq (p.1 - est (relayProbeHistoryStatistic p.2)) ∂H := by
      refine integral_congr_ae ?_
      filter_upwards [hHMean] with p hp
      exact congrArg (fun z => nsq (p.1 - dec z)) hp
    _ = ∫ p : V n × V n, nsq (p.1 - est p.2) ∂A :=
      relayProbeHistory_sqError_statistic hj μ hu hEst
    _ = ∫ p : V n × V n,
        nsq (p.1 - dec ((A[fun q => enc q.1 |
          (inferInstance : MeasurableSpace (V n)).comap Prod.snd]) p)) ∂A := by
      refine integral_congr_ae ?_
      filter_upwards [hAMean] with p hp
      exact congrArg (fun z => nsq (p.1 - dec z)) hp.symm
    _ = _ := hMA.symm

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
