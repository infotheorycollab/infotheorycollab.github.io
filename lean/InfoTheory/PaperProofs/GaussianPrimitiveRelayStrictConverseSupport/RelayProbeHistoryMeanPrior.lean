import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryStateStatistics

/-! Identifying the operational relay history risk with the printed scalar-probe risk. -/

open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

/-- The posterior mean of the relay output at the state and scalar probe output. -/
noncomputable def relayProbeStateMean (S t : ℝ) (a : (Fin M × Fin K) × V n) : V n :=
  WithLp.ofLp (∫ z, (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n))
    ∂relayProbeStatePosterior (c.relaySliceKernel S) t a)

theorem measurable_relayProbeStateMean (S t : ℝ) : Measurable (c.relayProbeStateMean S t) := by
  let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
  let dec := (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → V n)
  have hEnc : StronglyMeasurable enc := (show Continuous enc from by dsimp [enc]; fun_prop).stronglyMeasurable
  have hDec : Measurable dec := (show Continuous dec from by dsimp [dec]; fun_prop).measurable
  exact hDec.comp (hEnc.integral_kernel (κ := relayProbeStatePosterior (c.relaySliceKernel S) t)).measurable

/-- The complete-history posterior mean has exactly the normalized mean squared
risk of the ordinary probe at accumulated SNR on the actual relay probability space. -/
theorem relayProbeHistory_meanRisk_prior [NeZero M] [NeZero K]
    (hinj : Function.Injective c.x) (S : ℝ) {j : ℕ} (hj : 0 < j) {t u : ℝ}
    (hu : Real.sqrt t = Real.sqrt (j : ℝ) * u) (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let μ := priorLaw n π
    let ρ := μ.map (fun p => (p.1, c.J S p))
    let J := relayProbeHistoryStateJoint ρ (c.relaySliceKernel S) j u
    (1 / (n : ℝ)) * (∫ p, nsq (p.2.1 - c.relayProbeStateMean S t
      (p.1, relayProbeHistoryStatistic p.2.2)) ∂J) = c.relayProbeMeanRisk_prior S t π := by
  let H := Fin j → V n
  let F := Fin M × Fin K
  let Ω := Fin M × V n × V n
  let μ := priorLaw n π
  let ρ := μ.map (fun p => (p.1, c.J S p))
  let κ := c.relaySliceKernel S
  let J := relayProbeHistoryStateJoint ρ κ j u
  let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
  let dec := (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → V n)
  let est := c.relayProbeStateMean S t
  let obs (p : Ω) := ((p.1, c.J S p), c.relayProbe S t p)
  let obsX (p : Ω) := ((c.x p.1, c.J S p), c.relayProbe S t p)
  let U (p : F × V n × V n) := ((p.1, p.2.2), p.2.1)
  let T (p : F × V n × H) := ((p.1, relayProbeHistoryStatistic p.2.2), p.2.1)
  let W (p : Ω) := (obs p, c.Z S p)
  let Compress (p : F × V n × H) := (p.1, p.2.1, relayProbeHistoryStatistic p.2.2)
  let B (p : Ω) := ((p.1, c.J S p), c.Z S p, c.relayProbe S t p)
  have hZ : Measurable (c.Z S) := c.measurable_Z S
  have hProbe : Measurable (c.relayProbe S t) :=
    ((measurable_const (a := Real.sqrt t)).smul hZ).add (measurable_snd.comp measurable_snd)
  have hRelay : Measurable (fun p : Ω => (p.1, c.J S p)) := measurable_fst.prodMk (c.measurable_J S)
  have hObs : Measurable obs := hRelay.prodMk hProbe
  have hW : Measurable W := hObs.prodMk hZ
  have hU : Measurable U := (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
    (measurable_fst.comp measurable_snd)
  have hV : Measurable Compress := measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    (measurable_relayProbeHistoryStatistic.comp (measurable_snd.comp measurable_snd)))
  have hB : Measurable B := hRelay.prodMk (hZ.prodMk hProbe)
  haveI : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hRelay.aemeasurable).2 inferInstance
  have hMap : J.map T = μ.map W := by
    change J.map (U ∘ Compress) = μ.map (U ∘ B)
    rw [← Measure.map_map hU hV, ← Measure.map_map hU hB,
      c.relayProbeHistory_stateStatistic_prior S hj hu π]
  have hWFst : (μ.map W).fst = μ.map obs := by
    change (μ.map W).map Prod.fst = _
    rw [Measure.map_map measurable_fst hW] <;> rfl
  have hPosterior : μ.map W = (μ.map obs) ⊗ₘ relayProbeStatePosterior κ t := by
    rw [← hWFst, ← hMap]
    exact relayProbeHistoryState_disintegrate_statistic hj ρ κ hu
  have hPost := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (μ := μ) hObs hZ hPosterior
  have hEnc : StronglyMeasurable enc := (show Continuous enc from by dsimp [enc]; fun_prop).stronglyMeasurable
  have hNorm (z : V n) : ‖enc z‖ ^ 2 = nsq z := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have hLp : MemLp (fun p => enc (c.Z S p)) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm (hEnc.comp_measurable hZ).aestronglyMeasurable).2
    change Integrable (fun p : Ω => ‖enc (c.Z S p)‖ ^ 2) μ
    simp_rw [hNorm]
    exact c.relay_output_sq_integrable_prior S π
  have hA := condExp_ae_eq_integral_condDistrib hObs hZ.aemeasurable hEnc (hLp.integrable (by norm_num))
  let ex : ((Fin M × Fin K) × V n) → ((V n × Fin K) × V n) :=
    fun p => ((c.x p.1.1, p.1.2), p.2)
  let em : MeasurableEmbedding c.x :=
    ⟨hinj, measurable_of_finite c.x, fun {s} _ => (s.toFinite.image c.x).measurableSet⟩
  let back (p : (V n × Fin K) × V n) := ((em.invFun p.1.1, p.1.2), p.2)
  have hEx : Measurable ex :=
    (((measurable_of_finite c.x).comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  have hBack : Measurable back :=
    ((em.measurable_invFun.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  have hObsX : obsX = ex ∘ obs := rfl
  have hObsBack : obs = back ∘ obsX := by
    funext p
    simp [back, obsX, obs, em.leftInverse_invFun p.1]
  have hSigma : MeasurableSpace.comap obsX inferInstance = MeasurableSpace.comap obs inferInstance := by
    apply le_antisymm
    · rw [hObsX, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hEx.comap_le
    · rw [hObsBack, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hBack.comap_le
  have hEstAE : (fun p => est (obs p)) =ᵐ[μ] c.relayProbeMean_prior S t π := by
    filter_upwards [hA, ae_of_ae_map hObs.aemeasurable hPost] with p hp hKernel
    change est (obs p) = dec ((μ[enc ∘ c.Z S | MeasurableSpace.comap obsX inferInstance]) p)
    rw [hSigma]
    change dec (∫ z, enc z ∂relayProbeStatePosterior κ t (obs p)) = _
    have hp' : (μ[enc ∘ c.Z S | MeasurableSpace.comap obs inferInstance]) p =
        ∫ z, enc z ∂condDistrib (c.Z S) obs μ (obs p) := hp
    have hKernel' : condDistrib (c.Z S) obs μ (obs p) =
        relayProbeStatePosterior κ t (obs p) := hKernel
    rw [hp', hKernel']
  change (1 / (n : ℝ)) * (∫ p, nsq (p.2.1 - est (p.1, relayProbeHistoryStatistic p.2.2)) ∂J) = _
  rw [c.relayProbeHistory_riskStatistic_prior S hj hu π (c.measurable_relayProbeStateMean S t)]
  unfold relayProbeMeanRisk_prior
  congr 1
  exact integral_congr_ae (hEstAE.mono fun p hp => congrArg (fun a => nsq (c.Z S p - a)) hp)

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
