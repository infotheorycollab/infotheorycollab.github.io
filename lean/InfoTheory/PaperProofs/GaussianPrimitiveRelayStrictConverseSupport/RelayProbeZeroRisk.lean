import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryZero
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbePosteriorMoments
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryMeanPrior

/-! Zero-SNR risk is the variance of the initial relay cell distribution. -/

open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- At zero probe SNR the minimum square error is the squared distance from the
initial input mean, averaged over the input law. -/
theorem awgnMMSE_zero_mean {n : ℕ} (μ : Measure (V n)) [IsProbabilityMeasure μ]
    (hSq : Integrable (nsq : V n → ℝ) μ) :
    let e := WithLp.ofLp (∫ z, (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n)) ∂μ)
    awgnMMSE μ 0 = ∫ z, nsq (z - e) ∂μ := by
  let A := awgnJoint μ 0
  let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
  let dec := (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → V n)
  let e := dec (∫ z, enc z ∂μ)
  have hA : A = μ.prod (gam n 1) := awgnJoint_zero μ
  haveI : IsProbabilityMeasure A := hA.symm ▸ inferInstanceAs (IsProbabilityMeasure (μ.prod (gam n 1)))
  have hSqA : Integrable (fun p : V n × V n => nsq p.1) A := by
    rw [hA]
    exact hSq.comp_fst _
  have hEnc : StronglyMeasurable enc := (show Continuous enc from by dsimp [enc]; fun_prop).stronglyMeasurable
  have hNorm (z : V n) : ‖enc z‖ ^ 2 = nsq z := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have hLp : MemLp (fun p : V n × V n => enc p.1) 2 A := by
    apply (memLp_two_iff_integrable_sq_norm (hEnc.comp_measurable measurable_fst).aestronglyMeasurable).2
    simpa only [Function.comp_apply, hNorm] using hSqA
  have hJoint : A.map Prod.swap = A.map Prod.snd ⊗ₘ awgnPosterior μ 0 :=
    awgnJoint_swap_eq_awgnPosterior μ 0
  have hK := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (μ := A)
    measurable_snd measurable_fst hJoint
  have hMean : A[fun p => enc p.1 | (inferInstance : MeasurableSpace (V n)).comap Prod.snd] =ᵐ[A]
      fun _ => ∫ z, enc z ∂μ := by
    refine (condExp_ae_eq_integral_condDistrib measurable_snd measurable_fst.aemeasurable
      hEnc (hLp.integrable (by norm_num))).trans ?_
    filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hK] with p hp
    rw [hp, awgnPosterior_zero]
  have hMM := block_sqError_inf_eq_conditionalMean (μ := A) measurable_fst hSqA measurable_snd
  have hC : Measurable (fun z => nsq (z - e)) := measurable_nsq.comp (measurable_id.sub measurable_const)
  have hProj : A.map Prod.fst = μ := by rw [hA, Measure.map_fst_prod, measure_univ, one_smul]
  calc
    _ = ∫ p : V n × V n,
        nsq (p.1 - dec ((A[fun q => enc q.1 | (inferInstance : MeasurableSpace (V n)).comap Prod.snd]) p))
        ∂A := hMM
    _ = ∫ p : V n × V n, nsq (p.1 - e) ∂A := by
      refine integral_congr_ae ?_
      filter_upwards [hMean] with p hp
      exact congrArg (fun z => nsq (p.1 - dec z)) hp
    _ = ∫ z, nsq (z - e) ∂(A.map Prod.fst) :=
      (integral_map measurable_fst.aemeasurable hC.aestronglyMeasurable).symm
    _ = _ := by rw [hProj]

/-- The empty observed history has the same centered squared error as the zero-SNR
scalar probe, whose independent noise does not change the posterior. -/
theorem relayProbeHistory_zero_meanRisk {n : ℕ} (μ : Measure (V n))
    [IsProbabilityMeasure μ] (u : ℝ) (hSq : Integrable (nsq : V n → ℝ) μ) :
    let H := relayProbeHistoryJoint 0 μ u
    let e (a : V n) := WithLp.ofLp (∫ z, (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n))
      ∂awgnPosterior μ 0 a)
    Integrable (fun p => nsq (p.1 - e (relayProbeHistoryStatistic p.2))) H ∧
      (∫ p, nsq (p.1 - e (relayProbeHistoryStatistic p.2)) ∂H) = awgnMMSE μ 0 := by
  let H := relayProbeHistoryJoint 0 μ u
  let e := WithLp.ofLp (∫ z, (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n)) ∂μ)
  have hProj : H.map Prod.fst = μ := by
    change ((μ.prod (relayProbeHistoryNoise n 0)).map
      (fun p => (p.1, fun i => u • p.1 + p.2 i))).map Prod.fst = μ
    rw [Measure.map_map measurable_fst (measurable_relayProbeHistoryShift u)]
    change (μ.prod (relayProbeHistoryNoise n 0)).map Prod.fst = μ
    simp [Measure.map_fst_prod]
  have hC : Measurable (fun z => nsq (z - e)) :=
    measurable_nsq.comp (measurable_id.sub measurable_const)
  have hE := awgnPosterior_centered_nsq_integrable μ 0 0 e hSq
  rw [awgnPosterior_zero] at hE
  simp only [awgnPosterior_zero]
  refine ⟨(integrable_map_measure hC.aestronglyMeasurable measurable_fst.aemeasurable).1
    (hProj.symm ▸ hE), ?_⟩
  change (∫ p : V n × (Fin 0 → V n), nsq (p.1 - e) ∂H) = _
  rw [← integral_map measurable_fst.aemeasurable hC.aestronglyMeasurable, hProj]
  exact (awgnMMSE_zero_mean μ hSq).symm

namespace RelayCode

/-- The operational probe's normalized conditional mean error is the average of
the cellwise minimum errors. -/
theorem relayProbeMeanRisk_eq_fibreAverage {n M K : ℕ} (c : RelayCode n M K)
    [NeZero M] [NeZero K] (hinj : Function.Injective c.x) (S t : ℝ)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    c.relayProbeMeanRisk_prior S t π =
      (1 / (n : ℝ)) * (∫ f, awgnMMSE (c.relaySliceKernel S f) t
        ∂((priorLaw n π).map (fun p => (p.1, c.J S p)))) := by
  let obs (p : Fin M × V n × V n) := ((c.x p.1, c.J S p), c.relayProbe S t p)
  have hProbe : Measurable (c.relayProbe S t) :=
    ((measurable_const (a := Real.sqrt t)).smul (c.measurable_Z S)).add
      (measurable_snd.comp measurable_snd)
  have hObs : Measurable obs :=
    (((measurable_of_finite c.x).comp measurable_fst).prodMk (c.measurable_J S)).prodMk hProbe
  unfold relayProbeMeanRisk_prior relayProbeMean_prior
  rw [← block_sqError_inf_eq_conditionalMean (c.measurable_Z S)
    (c.relay_output_sq_integrable_prior S π) hObs]
  rw [c.relayProbe_risk_eq_fibreAverage hinj S t π]

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
