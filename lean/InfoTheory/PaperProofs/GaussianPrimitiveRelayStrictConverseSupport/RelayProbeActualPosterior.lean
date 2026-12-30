import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeCodewordCompression
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryStateStatistics

/-! Disintegration of the actual relay output conditional on the codeword, index, and probe. -/

open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

/-- The normal scalar-probe posterior disintegrates the joint experiment before
any relabelling of its finite state. -/
theorem relayProbeScalarJoint_prior_disintegrate [NeZero M] [NeZero K]
    (S t : ℝ) (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let μ := priorLaw n π
    let obs (p : Fin M × V n × V n) := ((p.1, c.J S p), c.relayProbe S t p)
    μ.map (fun p => (obs p, c.Z S p)) =
      (μ.map obs) ⊗ₘ relayProbeStatePosterior (c.relaySliceKernel S) t := by
  let μ := priorLaw n π
  let κ := c.relaySliceKernel S
  let F := Fin M × Fin K
  let ρ := μ.map (fun p => (p.1, c.J S p))
  let u := Real.sqrt t
  let obs (p : Fin M × V n × V n) := ((p.1, c.J S p), c.relayProbe S t p)
  let X (p : Fin M × V n × V n) := (obs p, c.Z S p)
  let J := relayProbeHistoryStateJoint ρ κ 1 u
  let Compress (p : F × V n × (Fin 1 → V n)) := (p.1, p.2.1, relayProbeHistoryStatistic p.2.2)
  let T (p : F × V n × V n) := ((p.1, p.2.2), p.2.1)
  let B (p : Fin M × V n × V n) := ((p.1, c.J S p), c.Z S p, c.relayProbe S t p)
  have hRel : Measurable (fun p : Fin M × V n × V n => (p.1, c.J S p)) :=
    measurable_fst.prodMk (c.measurable_J S)
  have hZ : Measurable (c.Z S) := c.measurable_Z S
  have hA : Measurable (c.relayProbe S t) :=
    ((measurable_const (a := Real.sqrt t)).smul hZ).add
      (measurable_snd.comp measurable_snd)
  have hT : Measurable T := (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
    (measurable_fst.comp measurable_snd)
  have hV : Measurable Compress := measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    (measurable_relayProbeHistoryStatistic.comp (measurable_snd.comp measurable_snd)))
  have hB : Measurable B := hRel.prodMk (hZ.prodMk hA)
  haveI : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hRel.aemeasurable).2 inferInstance
  have hSNR : Real.sqrt t = Real.sqrt (1 : ℝ) * u := by simp [u]
  have hComp : J.map (T ∘ Compress) = μ.map X := by
    change J.map (T ∘ Compress) = μ.map (T ∘ B)
    rw [← Measure.map_map hT hV, ← Measure.map_map hT hB,
      c.relayProbeHistory_stateStatistic_prior S (Nat.zero_lt_succ 0) hSNR π]
  have hXFst : (μ.map X).fst = μ.map obs := by
    change (μ.map X).map Prod.fst = _
    rw [Measure.map_map measurable_fst ((hRel.prodMk hA).prodMk hZ)] <;> rfl
  change μ.map X = (μ.map obs) ⊗ₘ relayProbeStatePosterior κ t
  rw [← hXFst, ← hComp]
  exact relayProbeHistoryState_disintegrate_statistic (Nat.zero_lt_succ 0) ρ κ hSNR

/-- The actual posterior when conditioning on the true codeword state and
Gaussian probe. This holds with repeated codewords in the message enumeration. -/
theorem relayProbeActualPosterior_jointLaw [NeZero M] [NeZero K] (S t : ℝ)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let μ := priorLaw n π
    let obs (p : Fin M × V n × V n) := (c.actualCodewordState S p, c.relayProbe S t p)
    μ.map (fun p => (obs p, c.Z S p)) =
      (μ.map obs) ⊗ₘ relayProbeStatePosterior (c.actualCodewordSlice S) t := by
  let Ω' := Fin (Fintype.card (Set.range c.x)) × V n × V n
  let π' := π.map c.compressedLabel
  let μ := priorLaw n π
  let μ' := priorLaw n π'
  let O (p : Ω') := ((p.1, c.compressed.J S p), c.compressed.relayProbe S t p)
  let Z := c.compressed.Z S
  let T (p : Ω') := (O p, Z p)
  let E := c.compressedCodewordEquiv.prodCongr (MeasurableEquiv.refl (Fin K))
  let F := E.prodCongr (MeasurableEquiv.refl (V n))
  let R := F.prodCongr (MeasurableEquiv.refl (V n))
  let obs (p : Fin M × V n × V n) := (c.actualCodewordState S p, c.relayProbe S t p)
  have hO : Measurable O := (measurable_fst.prodMk (c.compressed.measurable_J S)).prodMk
    (((measurable_const (a := Real.sqrt t)).smul (c.compressed.measurable_Z S)).add
      (measurable_snd.comp measurable_snd))
  have hT : Measurable T := hO.prodMk (c.compressed.measurable_Z S)
  have hObs : F ∘ O ∘ c.compressedSample = obs := by
    funext p
    change (E ((c.compressedSample p).1, c.compressed.J S (c.compressedSample p)),
      c.compressed.relayProbe S t (c.compressedSample p)) = _
    rw [c.compressed_state_label, c.compressed_relayProbe]
  have hAll : R ∘ T ∘ c.compressedSample = fun p => (obs p, c.Z S p) := by
    funext p
    change ((F ∘ O ∘ c.compressedSample) p, c.compressed.Z S (c.compressedSample p)) = _
    rw [hObs, c.compressed_Z]
  have hObsLaw : (μ'.map O).map F = μ.map obs := by
    change ((priorLaw n π').map O).map F = _
    rw [← c.compressed_priorLaw π, Measure.map_map hO c.measurable_compressedSample,
      Measure.map_map F.measurable (hO.comp c.measurable_compressedSample), hObs]
  have hAllLaw : (μ'.map T).map R = μ.map (fun p => (obs p, c.Z S p)) := by
    change ((priorLaw n π').map T).map R = _
    rw [← c.compressed_priorLaw π, Measure.map_map hT c.measurable_compressedSample,
      Measure.map_map R.measurable (hT.comp c.measurable_compressedSample), hAll]
  let P := relayProbeStatePosterior (c.compressed.relaySliceKernel S) t
  have hP : P.comap F.symm F.symm.measurable =
      relayProbeStatePosterior (c.actualCodewordSlice S) t := Kernel.ext fun _ => rfl
  haveI : IsProbabilityMeasure (μ'.map O) :=
    (Measure.isProbabilityMeasure_map_iff hO.aemeasurable).2 inferInstance
  change μ.map (fun p => (obs p, c.Z S p)) = _
  rw [← hAllLaw, c.compressed.relayProbeScalarJoint_prior_disintegrate S t π',
    ← compProd_map_measurableEquiv (μ'.map O) P F, hP, hObsLaw]

/-- The conditional mean given the ambient transmitted vector is the mean of the
actual finite-codeword-state posterior. -/
theorem relayProbeActualPosterior_mean_ae [NeZero M] [NeZero K] (S t : ℝ)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    c.relayProbeMean_prior S t π =ᵐ[priorLaw n π] fun p =>
      WithLp.ofLp (∫ z, (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n))
        ∂relayProbeStatePosterior (c.actualCodewordSlice S) t
          (c.actualCodewordState S p, c.relayProbe S t p)) := by
  let Ω := Fin M × V n × V n
  let W := Set.range c.x
  let O := (W × Fin K) × V n
  let O' := (V n × Fin K) × V n
  let μ := priorLaw n π
  let A (p : Ω) : O := (c.actualCodewordState S p, c.relayProbe S t p)
  let A' (p : Ω) : O' := ((c.x p.1, c.J S p), c.relayProbe S t p)
  let Z := c.Z S
  let R := relayProbeStatePosterior (c.actualCodewordSlice S) t
  let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
  let dec := (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → V n)
  let em : MeasurableEmbedding (Subtype.val : W → V n) :=
    MeasurableEmbedding.subtype_coe (Set.finite_range c.x).measurableSet
  let F (o : O) : O' := ((o.1.1.1, o.1.2), o.2)
  let B (o : O') : O := ((em.invFun o.1.1, o.1.2), o.2)
  have hF : Measurable F := ((em.measurable.comp (measurable_fst.comp measurable_fst)).prodMk
    (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  have hB : Measurable B := ((em.measurable_invFun.comp (measurable_fst.comp measurable_fst)).prodMk
    (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  have hForward : A' = F ∘ A := rfl
  have hBack : A = B ∘ A' := by
    funext p
    change ((c.codewordLabel p.1, c.J S p), c.relayProbe S t p) =
      ((em.invFun (c.x p.1), c.J S p), c.relayProbe S t p)
    have h := em.leftInverse_invFun (c.codewordLabel p.1)
    exact congrArg (fun y => ((y, c.J S p), c.relayProbe S t p)) h.symm
  have hSigma : MeasurableSpace.comap A' inferInstance = MeasurableSpace.comap A inferInstance := by
    apply le_antisymm
    · rw [hForward, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hF.comap_le
    · rw [hBack, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hB.comap_le
  have hZ : Measurable Z := c.measurable_Z S
  have hProbe : Measurable (c.relayProbe S t) :=
    ((measurable_const (a := Real.sqrt t)).smul hZ).add
      (measurable_snd.comp measurable_snd)
  have hA : Measurable A := (c.measurable_actualCodewordState S).prodMk hProbe
  have hJoint : μ.map (fun p => (A p, Z p)) = (μ.map A) ⊗ₘ R :=
    c.relayProbeActualPosterior_jointLaw S t π
  have hKernel := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (μ := μ) hA hZ hJoint
  have hEnc : StronglyMeasurable enc :=
    (show Continuous enc from by dsimp [enc]; fun_prop).stronglyMeasurable
  have hNorm (z : V n) : ‖enc z‖ ^ 2 = nsq z := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have hLp : MemLp (enc ∘ Z) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm (hEnc.comp_measurable hZ).aestronglyMeasurable).2
    change Integrable (fun p => ‖enc (Z p)‖ ^ 2) μ
    simp_rw [hNorm]
    exact c.relay_output_sq_integrable_prior S π
  have hMean := condExp_ae_eq_integral_condDistrib hA hZ.aemeasurable hEnc
    (hLp.integrable (by norm_num))
  filter_upwards [hMean, ae_of_ae_map hA.aemeasurable hKernel] with p hp hk
  have hp' : (μ[enc ∘ Z | MeasurableSpace.comap A inferInstance]) p =
      ∫ z, enc z ∂condDistrib Z A μ (A p) := hp
  have hk' : condDistrib Z A μ (A p) = R (A p) := hk
  change dec ((μ[enc ∘ Z | MeasurableSpace.comap A' inferInstance]) p) =
    dec (∫ z, enc z ∂R (A p))
  rw [hSigma, hp', hk']

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
