import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryStateZero
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbePosteriorMoments
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryMeanPrior

/-! The conditional expectation and coordinate moments on the actual relay history. -/

open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- The posterior determines conditional expectations on the full history, including
the initial history with no probes. -/
theorem relayProbeHistoryState_condExp_all {F : Type*} [MeasurableSpace F]
    [Countable F] [MeasurableSingletonClass F] {n : ℕ}
    (ρ : Measure F) [IsProbabilityMeasure ρ] (κ : Kernel F (V n)) [IsMarkovKernel κ]
    (j : ℕ) {u : ℝ} (hu : 0 ≤ u)
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {f : V n → B} (hf : StronglyMeasurable f)
    (hInt : Integrable (fun p => f p.2.1) (relayProbeHistoryStateJoint ρ κ j u)) :
    let J := relayProbeHistoryStateJoint ρ κ j u
    let X := fun p : F × V n × (Fin j → V n) => (p.1, p.2.2)
    let m := (inferInstance : MeasurableSpace (F × (Fin j → V n))).comap X
    J[fun p => f p.2.1 | m] =ᵐ[J] fun p =>
      ∫ z, f z ∂relayProbeHistoryStatePosterior κ ((j : ℝ) * u ^ 2) (X p) := by
  let J := relayProbeHistoryStateJoint ρ κ j u
  let X (p : F × V n × (Fin j → V n)) := (p.1, p.2.2)
  let Z (p : F × V n × (Fin j → V n)) := p.2.1
  let R := relayProbeHistoryStatePosterior (j := j) κ ((j : ℝ) * u ^ 2)
  let U (p : F × V n × (Fin j → V n)) := (X p, Z p)
  have hX : Measurable X := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hZ : Measurable Z := measurable_fst.comp measurable_snd
  have hU : Measurable U := hX.prodMk hZ
  haveI : IsProbabilityMeasure J := by
    let W (p : (F × V n) × (Fin j → V n)) :=
      (p.1.1, p.1.2, fun i => u • p.1.2 + p.2 i)
    have hW : Measurable W := (measurable_fst.comp measurable_fst).prodMk
      ((measurable_relayProbeHistoryShift u).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 inferInstance
  have hFst : (J.map U).fst = J.map X := by
    change (J.map U).map Prod.fst = _
    rw [Measure.map_map measurable_fst hU] <;> rfl
  have hJoint : J.map U = J.map X ⊗ₘ R := by
    rw [← hFst]
    exact relayProbeHistoryStateJoint_eq_posterior_all ρ κ j hu
  have hPost := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (μ := J) hX hZ hJoint
  have hPostPull := ae_of_ae_map hX.aemeasurable hPost
  refine (condExp_ae_eq_integral_condDistrib hX hZ.aemeasurable hf hInt).trans ?_
  filter_upwards [hPostPull] with p hp
  have hK : condDistrib Z X J (X p) = R (X p) := hp
  rw [hK]

/-- The Euclidean Bochner mean has the coordinate expectations of the actual
posterior. Each of these coordinate expectations is finite. -/
theorem RelayCode.relayProbeHistory_mean_coord {n M K j : ℕ} (c : RelayCode n M K)
    [NeZero K] (S t : ℝ) (p : (Fin M × Fin K) × (Fin j → V n)) (i : Fin n) :
    let Q := relayProbeHistoryStatePosterior (c.relaySliceKernel S) t p
    Integrable (fun z : V n => z i) Q ∧
      (∫ z : V n, z i ∂Q) = c.relayProbeStateMean S t
        (p.1, relayProbeHistoryStatistic p.2) i := by
  let μ := c.relaySliceKernel S p.1
  let a := relayProbeHistoryStatistic p.2
  let Q := awgnPosterior μ t a
  let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
  let coord := (PiLp.proj 2 (fun _ : Fin n => ℝ) i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  have hSq := c.relaySlice_sq_integrable S p.1
  have hEnc : StronglyMeasurable enc := (show Continuous enc from by dsimp [enc]; fun_prop).stronglyMeasurable
  have hNorm (z : V n) : ‖enc z‖ ^ 2 = nsq z := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have hLp : MemLp enc 2 Q := by
    apply (memLp_two_iff_integrable_sq_norm hEnc.aestronglyMeasurable).2
    simp_rw [hNorm]
    exact awgnPosterior_nsq_integrable μ t a hSq
  change Integrable (fun z : V n => z i) Q ∧
    (∫ z : V n, coord (enc z) ∂Q) = coord (∫ z, enc z ∂Q)
  exact ⟨awgnPosterior_coord_integrable μ t a i hSq, coord.integral_comp_comm (hLp.integrable (by norm_num))⟩

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
