import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelaySyntheticConditional

/-! Conditioning again on the codeword leaves the decoder posterior mean unchanged. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- Adding a conditionally independent variable to the observed state preserves
the conditional expectation. -/
theorem condExp_eq_of_condIndepFun {Ω O X E B : Type*}
    [MeasurableSpace Ω] [MeasurableSpace O] [MeasurableSpace X] [MeasurableSpace E]
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace X] [Nonempty X]
    [StandardBorelSpace E] [Nonempty E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {obs : Ω → O} (ho : Measurable obs)
    {x : Ω → X} (hx : Measurable x) {z : Ω → E} (hz : Measurable z)
    {g : E → B} (hg : StronglyMeasurable g) (hInt : Integrable (g ∘ z) μ)
    (hIndep : x ⟂ᵢ[obs, ho; μ] z) :
    μ[g ∘ z | MeasurableSpace.comap (fun p => (obs p, x p)) inferInstance] =ᵐ[μ]
      μ[g ∘ z | MeasurableSpace.comap obs inferInstance] := by
  let C (p : Ω) := (obs p, x p)
  have hC : Measurable C := ho.prodMk hx
  have hLaw := (condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight hz hx ho).1 hIndep
  have hLawPull := ae_of_ae_map hC.aemeasurable hLaw
  have hFirst := condExp_ae_eq_integral_condDistrib hC hz.aemeasurable hg hInt
  have hSecond := condExp_ae_eq_integral_condDistrib ho hz.aemeasurable hg hInt
  have hMiddle : (fun p => ∫ z', g z' ∂condDistrib z C μ (C p)) =ᵐ[μ]
      fun p => ∫ z', g z' ∂condDistrib z obs μ (obs p) := by
    filter_upwards [hLawPull] with p hp
    have hK : condDistrib z C μ (C p) =
        (condDistrib z obs μ).prodMkRight X (C p) := hp
    change (∫ z', g z' ∂condDistrib z C μ (C p)) =
      ∫ z', g z' ∂condDistrib z obs μ (obs p)
    rw [hK, Kernel.prodMkRight_apply]
  exact hFirst.trans (hMiddle.trans hSecond.symm)

namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

/-- Averaging the synthetic decoder's posterior mean back to the original
codeword, relay index, and probe recovers the original probe posterior mean. -/
theorem relaySynthetic_posterior_tower [NeZero M] [NeZero K]
    {S : ℝ} (hS : 0 ≤ S) (t : ℝ) {w : ℝ} (hw : 0 < w)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let Ω := (Fin M × V n × V n) × V n
    let P := relaySyntheticLaw n π
    let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
    let Z (p : Ω) := enc (c.Z S p.1)
    let O := c.relaySyntheticObserved S t w
    let C (p : Ω) := ((c.x p.1.1, c.J S p.1), c.relayProbe S t p.1)
    let 𝓖 := MeasurableSpace.comap O inferInstance
    let 𝓕 := MeasurableSpace.comap C inferInstance
    P[P[Z | 𝓖] | 𝓕] =ᵐ[P] P[Z | 𝓕] := by
  let Ω := (Fin M × V n × V n) × V n
  let ambient : MeasurableSpace Ω := Prod.instMeasurableSpace
  let P := relaySyntheticLaw n π
  let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
  let Z (p : Ω) := c.Z S p.1
  let X (p : Ω) := c.x p.1.1
  let O := c.relaySyntheticObserved S t w
  let C (p : Ω) := ((X p, c.J S p.1), c.relayProbe S t p.1)
  let D (p : Ω) := (O p, X p)
  let 𝓖 := MeasurableSpace.comap O inferInstance
  let 𝓕 := MeasurableSpace.comap C inferInstance
  let 𝓗 := MeasurableSpace.comap D inferInstance
  letI : MeasurableSpace Ω := ambient
  haveI : IsProbabilityMeasure P := inferInstanceAs
    (IsProbabilityMeasure ((priorLaw n π).prod (gam n 1)))
  have hO : Measurable O := c.measurable_relaySyntheticObserved S t w
  have hX : Measurable X := (measurable_of_finite c.x).comp (measurable_fst.comp measurable_fst)
  have hZ : Measurable Z := (c.measurable_Z S).comp measurable_fst
  have hD : Measurable D := hO.prodMk hX
  let recover (p : (Fin K × V n × V n) × V n) := ((p.2, p.1.1), p.1.2.1)
  have hRecover : Measurable recover :=
    (measurable_snd.prodMk (measurable_fst.comp measurable_fst)).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_fst))
  have hCD : C = recover ∘ D := rfl
  have hFH : 𝓕 ≤ 𝓗 := by
    change MeasurableSpace.comap C inferInstance ≤ MeasurableSpace.comap D inferInstance
    rw [hCD, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hRecover.comap_le
  have hEnc : StronglyMeasurable enc :=
    (show Continuous enc from by dsimp [enc]; fun_prop).stronglyMeasurable
  have hNorm (z : V n) : ‖enc z‖ ^ 2 = nsq z := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have hSq : Integrable (fun p => nsq (Z p)) P :=
    (c.relay_output_sq_integrable_prior S π).comp_fst (gam n 1)
  have hLp : MemLp (enc ∘ Z) 2 P := by
    apply (memLp_two_iff_integrable_sq_norm (hEnc.comp_measurable hZ).aestronglyMeasurable).2
    change Integrable (fun p => ‖enc (Z p)‖ ^ 2) P
    simp_rw [hNorm]
    exact hSq
  have hIndep : X ⟂ᵢ[O, hO; P] Z := (c.relaySynthetic_condIndep_codeword hS t hw π).symm
  have hMean : P[enc ∘ Z | 𝓗] =ᵐ[P] P[enc ∘ Z | 𝓖] :=
    condExp_eq_of_condIndepFun P hO hX hZ hEnc (hLp.integrable (by norm_num)) hIndep
  change P[P[enc ∘ Z | 𝓖] | 𝓕] =ᵐ[P] P[enc ∘ Z | 𝓕]
  exact (condExp_congr_ae hMean.symm).trans (condExp_condExp_of_le hFH hD.comap_le)

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
