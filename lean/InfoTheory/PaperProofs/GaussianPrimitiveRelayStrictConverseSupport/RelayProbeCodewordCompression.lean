import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayCodewordCompression
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeKappa

/-! The exact probe quantities are preserved by relabelling repeated codewords. -/

open MeasureTheory ProbabilityTheory InformationTheory

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- The squared conditional-mean error is invariant under mapping the sample space
and pulling back the observed variable and the quantity being estimated. -/
theorem conditionalMeanRisk_pushforward_sample {Ω Ω' O : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace O] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → Ω'} (hf : Measurable f)
    {X : Ω' → O} (hX : Measurable X) {Z : Ω' → V n} (hZ : Measurable Z)
    (iZ : Integrable ((WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n)) ∘ Z) (μ.map f)) :
    let P := μ.map f
    let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
    let dec := (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → V n)
    let m (p : Ω') := dec (P[enc ∘ Z | MeasurableSpace.comap X inferInstance] p)
    let m' (p : Ω) := dec (μ[enc ∘ (Z ∘ f) | MeasurableSpace.comap (X ∘ f) inferInstance] p)
    (∫ p, nsq (Z p - m p) ∂P) = ∫ p, nsq (Z (f p) - m' p) ∂μ := by
  let P := μ.map f
  let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
  let dec := (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → V n)
  let m (p : Ω') := dec (P[enc ∘ Z | MeasurableSpace.comap X inferInstance] p)
  let m' (p : Ω) := dec (μ[enc ∘ (Z ∘ f) | MeasurableSpace.comap (X ∘ f) inferInstance] p)
  let Q := condDistrib Z X P
  let M (x : O) := dec (∫ z, enc z ∂Q x)
  have hEnc : StronglyMeasurable enc :=
    (show Continuous enc from by dsimp [enc]; fun_prop).stronglyMeasurable
  have hDec : Measurable dec := (show Continuous dec from by dsimp [dec]; fun_prop).measurable
  have hM : Measurable M := hDec.comp (hEnc.integral_kernel (κ := Q)).measurable
  have hp : MeasurePreserving f μ P := ⟨hf, rfl⟩
  haveI : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2
    inferInstance
  have iZ' : Integrable (fun p => enc (Z (f p))) μ := hp.integrable_comp_of_integrable iZ
  have hMean : m =ᵐ[P] M ∘ X := by
    have h := condExp_ae_eq_integral_condDistrib hX hZ.aemeasurable hEnc iZ
    exact h.mono fun _ e => congrArg dec e
  have hMean' : m' =ᵐ[μ] M ∘ X ∘ f := by
    have h := condExp_ae_eq_integral_condDistrib (hX.comp hf) (hZ.comp hf).aemeasurable hEnc iZ'
    rw [← condDistrib_pushforward_sample μ hf hX hZ] at h
    exact h.mono fun _ e => congrArg dec e
  let g (p : Ω') := nsq (Z p - M (X p))
  have hg : Measurable g := measurable_nsq.comp (hZ.sub (hM.comp hX))
  calc
    _ = ∫ p, g p ∂P :=
      integral_congr_ae (hMean.mono fun p h => congrArg (fun z => nsq (Z p - z)) h)
    _ = ∫ p, g (f p) ∂μ := integral_map hf.aemeasurable hg.aestronglyMeasurable
    _ = _ := integral_congr_ae
      (hMean'.symm.mono fun p h => congrArg (fun z => nsq (Z (f p) - z)) h)

private theorem condEnt_congr_measure {Ω O I : Type*} [MeasurableSpace Ω]
    [MeasurableSpace O] [Fintype I] [Nonempty I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
    {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ = ν) (Y : Ω → I) (X : Ω → O) :
    condEnt μ Y X = condEnt ν Y X := by
  subst ν
  rfl

namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

/-- The compressed representation has the same actual conditional-mean risk,
including when several original messages encode the same vector. -/
theorem compressed_relayProbeMeanRisk [NeZero M] (S t : ℝ)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    c.compressed.relayProbeMeanRisk_prior S t (π.map c.compressedLabel) =
      c.relayProbeMeanRisk_prior S t π := by
  let μ := priorLaw n π
  let μ' := priorLaw n (π.map c.compressedLabel)
  let obs (p : Fin (Fintype.card (Set.range c.x)) × V n × V n) :=
    ((c.compressed.x p.1, c.compressed.J S p), c.compressed.relayProbe S t p)
  let Z := c.compressed.Z S
  let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
  have hZ : Measurable Z := c.compressed.measurable_Z S
  have hProbe : Measurable (c.compressed.relayProbe S t) :=
    ((measurable_const (a := Real.sqrt t)).smul hZ).add
      (measurable_snd.comp measurable_snd)
  have hObs : Measurable obs :=
    (((measurable_of_finite c.compressed.x).comp measurable_fst).prodMk
      (c.compressed.measurable_J S)).prodMk hProbe
  have hEnc : Measurable enc := (show Continuous enc from by dsimp [enc]; fun_prop).measurable
  have hNorm (z : V n) : ‖enc z‖ ^ 2 = nsq z := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have hLp : MemLp (enc ∘ Z) 2 μ' := by
    apply (memLp_two_iff_integrable_sq_norm (hEnc.comp hZ).aestronglyMeasurable).2
    change Integrable (fun p => ‖enc (Z p)‖ ^ 2) μ'
    simp_rw [hNorm]
    exact c.compressed.relay_output_sq_integrable_prior S (π.map c.compressedLabel)
  have hMap : μ.map c.compressedSample = μ' := c.compressed_priorLaw π
  have hRisk := conditionalMeanRisk_pushforward_sample μ c.measurable_compressedSample
    hObs hZ (hMap.symm ▸ hLp.integrable (by norm_num))
  simp only [hMap] at hRisk
  have hZ' : Z ∘ c.compressedSample = c.Z S := funext (c.compressed_Z S)
  have hObs' : obs ∘ c.compressedSample =
      (fun p => ((c.x p.1, c.J S p), c.relayProbe S t p)) := by
    funext p
    change ((c.compressed.x (c.compressedLabel p.1), c.compressed.J S (c.compressedSample p)),
      c.compressed.relayProbe S t (c.compressedSample p)) = _
    rw [c.compressed_x_label, c.compressed_J, c.compressed_relayProbe]
  change (∫ p, nsq (Z p - WithLp.ofLp
      (μ'[enc ∘ Z | MeasurableSpace.comap obs inferInstance] p)) ∂μ') =
    ∫ p, nsq ((Z ∘ c.compressedSample) p - WithLp.ofLp
      (μ[enc ∘ (Z ∘ c.compressedSample) |
        MeasurableSpace.comap (obs ∘ c.compressedSample) inferInstance] p)) ∂μ at hRisk
  rw [hZ', hObs'] at hRisk
  unfold relayProbeMeanRisk_prior relayProbeMean_prior
  rw [hRisk]

set_option maxHeartbeats 450000 in
/-- Pushing the finite prior forward along the deduplicating map leaves the
conditional information unchanged in the actual Gaussian probe. -/
theorem compressed_relayProbeInformation [NeZero M] [NeZero K] (S t : ℝ)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    c.compressed.relayProbeInformation_prior S t (π.map c.compressedLabel) =
      c.relayProbeInformation_prior S t π := by
  let μ := priorLaw n π
  let U (p : Fin M × V n × V n) := (p.1, c.J S p)
  let U' (p : Fin (Fintype.card (Set.range c.x)) × V n × V n) := (p.1, c.compressed.J S p)
  let E (f : Fin M × Fin K) := (c.compressedLabel f.1, f.2)
  let L (f : Fin (Fintype.card (Set.range c.x)) × Fin K) :=
    awgnMI (c.compressed.relaySliceKernel S f) t
  have hU : Measurable U := measurable_fst.prodMk (c.measurable_J S)
  have hU' : Measurable U' := measurable_fst.prodMk (c.compressed.measurable_J S)
  have hE : Measurable E := measurable_of_finite E
  have hEq : U' ∘ c.compressedSample = E ∘ U := by
    funext p
    change (c.compressedLabel p.1, c.compressed.J S (c.compressedSample p)) =
      (c.compressedLabel p.1, c.J S p)
    rw [c.compressed_J]
  have hLaw : (priorLaw n (π.map c.compressedLabel)).map U' = (μ.map U).map E := by
    rw [← c.compressed_priorLaw π, Measure.map_map hU' c.measurable_compressedSample,
      Measure.map_map hE hU, hEq]
  have hL : Measurable L := measurable_of_finite L
  change (2 / (n : ℝ)) * (∫ f, L f ∂((priorLaw n (π.map c.compressedLabel)).map U')) =
    (2 / (n : ℝ)) * (∫ f, awgnMI (c.relaySliceKernel S f) t ∂(μ.map U))
  rw [hLaw, integral_map hE.aemeasurable hL.aestronglyMeasurable]
  apply congrArg ((2 / (n : ℝ)) * ·)
  refine integral_congr_ae (ae_of_all _ fun f => ?_)
  exact congrArg (fun ν => awgnMI ν t) (c.compressed_relaySlice S f.1 f.2)

/-- The entropy power uses the conditional entropy of the relay index given the
actual transmitted codeword, even when the original message-to-vector map repeats. -/
theorem compressed_relayProbeInitialEntropyPower [NeZero M] [NeZero K] (S : ℝ)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    c.compressed.relayProbeInitialEntropyPower S (π.map c.compressedLabel) =
      Real.exp (-2 * (condEnt (priorLaw n π) (c.J S) (c.codewordLabel ∘ Prod.fst) / (n : ℝ))) := by
  let μ := priorLaw n π
  let μ' := priorLaw n (π.map c.compressedLabel)
  let E := c.compressedCodewordEquiv
  let X (p : Fin (Fintype.card (Set.range c.x)) × V n × V n) := E p.1
  let Y := c.compressed.J S
  have hX : Measurable X := E.measurable.comp measurable_fst
  have hY : Measurable Y := c.compressed.measurable_J S
  have hEq : X ∘ c.compressedSample = c.codewordLabel ∘ Prod.fst := by
    funext p
    simp [E, X, compressedCodewordEquiv, compressedSample, compressedLabel]
  have hY' : Y ∘ c.compressedSample = c.J S := funext (c.compressed_J S)
  have hEnt : condEnt μ' Y X = condEnt μ (c.J S) (c.codewordLabel ∘ Prod.fst) := by
    have hLaw : μ' = μ.map c.compressedSample := (c.compressed_priorLaw π).symm
    have hMap := condEnt_pushforward_sample μ c.measurable_compressedSample hX hY
    rw [hEq, hY'] at hMap
    exact (condEnt_congr_measure hLaw Y X).trans hMap
  have hRelabel : condEnt μ' Y X = condEnt μ' Y Prod.fst :=
    condEnt_relabel_observation hY measurable_fst E
  unfold relayProbeInitialEntropyPower
  change Real.exp (-2 * (condEnt μ' Y Prod.fst / (n : ℝ))) = _
  rw [← hRelabel, hEnt]

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
