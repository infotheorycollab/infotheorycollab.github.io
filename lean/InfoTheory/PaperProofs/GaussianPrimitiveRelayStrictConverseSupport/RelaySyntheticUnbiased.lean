import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelaySyntheticTower
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelaySyntheticObservationMean

/-! The synthetic receiver's shift estimator is conditionally unbiased. -/

open Filter MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

/-- Lemma 6(ii). The synthetic shift estimator is a measurable function of
`(J,A,B)` and its mean conditional on `(X,J,A)` is the original shift. -/
theorem relaySynthetic_shift_unbiased [NeZero M] [NeZero K]
    {S : ℝ} (hS : 0 ≤ S) (t : ℝ) {w : ℝ} (hw : 0 < w)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let Ω := (Fin M × V n × V n) × V n
    let O := Fin K × V n × V n
    let P := relaySyntheticLaw n π
    let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
    let dec := (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → V n)
    let Z (p : Ω) := c.Z S p.1
    let X (p : Ω) := c.x p.1.1
    let obs := c.relaySyntheticObserved S t w
    let C (p : Ω) := ((X p, c.J S p.1), c.relayProbe S t p.1)
    let 𝓕 := MeasurableSpace.comap C inferInstance
    let 𝓖 := MeasurableSpace.comap obs inferInstance
    let v := c.relayProbeMeanRisk_prior S t π
    let q := v + w
    ∃ est : O → V n, Measurable est ∧
      (∀ p, est (obs p) =
        (q / w) • (dec (P[enc ∘ Z | 𝓖] p) - (v / q) • c.relaySyntheticB S w p)) ∧
      P[enc ∘ est ∘ obs | 𝓕] =ᵐ[P] fun p =>
        P[enc ∘ Z | 𝓕] p - (v * Real.sqrt S) • enc (X p) := by
  let Ω := (Fin M × V n × V n) × V n
  let ambient : MeasurableSpace Ω := Prod.instMeasurableSpace
  let O := Fin K × V n × V n
  let P := relaySyntheticLaw n π
  let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
  let dec := (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → V n)
  let Z (p : Ω) := c.Z S p.1
  let X (p : Ω) := c.x p.1.1
  let B := c.relaySyntheticB S w
  let obs := c.relaySyntheticObserved S t w
  let C (p : Ω) := ((X p, c.J S p.1), c.relayProbe S t p.1)
  let 𝓕 := MeasurableSpace.comap C inferInstance
  let 𝓖 := MeasurableSpace.comap obs inferInstance
  letI : MeasurableSpace Ω := ambient
  let v := c.relayProbeMeanRisk_prior S t π
  let q := v + w
  haveI : IsProbabilityMeasure P := inferInstanceAs
    (IsProbabilityMeasure ((priorLaw n π).prod (gam n 1)))
  have hObs : Measurable obs := c.measurable_relaySyntheticObserved S t w
  have hZ : Measurable Z := (c.measurable_Z S).comp measurable_fst
  have hSq : Integrable (fun p => nsq (Z p)) P :=
    (c.relay_output_sq_integrable_prior S π).comp_fst (gam n 1)
  obtain ⟨e, he, _, _, hMean⟩ := block_sqError_inf_minimizer hZ hSq hObs
  let est (o : O) := (q / w) • (e o - (v / q) • o.2.2)
  have hEst : Measurable est :=
    (measurable_const (a := q / w)).smul
      (he.sub ((measurable_const (a := v / q)).smul (measurable_snd.comp measurable_snd)))
  have hEstEq (p : Ω) : est (obs p) =
      (q / w) • (dec (P[enc ∘ Z | 𝓖] p) - (v / q) • B p) := by
    change (q / w) • (e (obs p) - (v / q) • B p) = _
    rw [hMean p]
  refine ⟨est, hEst, hEstEq, ?_⟩
  let V' := P[enc ∘ Z | 𝓖]
  let N := enc ∘ B
  have hEstEnc : enc ∘ est ∘ obs = (q / w) • (V' - (v / q) • N) := by
    funext p
    change enc (est (obs p)) = _
    rw [hEstEq]
    rfl
  have iV : Integrable V' P := integrable_condExp
  obtain ⟨iN, hN⟩ := c.relaySynthetic_observation_condMean S t w π
  have iN' : Integrable ((v / q) • N) P := iN.smul _
  have hV := c.relaySynthetic_posterior_tower hS t hw π
  have hv : 0 ≤ v := by
    change 0 ≤ (1 / (n : ℝ)) * _
    exact mul_nonneg (by positivity) (integral_nonneg (fun _ => nsq_nonneg _))
  change P[enc ∘ est ∘ obs | 𝓕] =ᵐ[P] _
  rw [hEstEnc]
  have hScale := condExp_smul (μ := P) (q / w) (V' - (v / q) • N) 𝓕
  have hSub := condExp_sub iV iN' 𝓕
  have hScaleN := condExp_smul (μ := P) (v / q) N 𝓕
  refine hScale.trans ?_
  filter_upwards [hSub, hScaleN, hV, hN] with p hpS hpN hpV hpB
  let W := P[enc ∘ Z | 𝓕] p
  have hS : P[V' - (v / q) • N | 𝓕] p = P[V' | 𝓕] p -
      P[(v / q) • N | 𝓕] p := hpS
  have hN' : P[(v / q) • N | 𝓕] p = (v / q) • P[N | 𝓕] p := hpN
  have hV' : P[V' | 𝓕] p = W := hpV
  have hB' : P[N | 𝓕] p = W + (w * Real.sqrt S) • enc (X p) := hpB
  change (q / w) • P[V' - (v / q) • N | 𝓕] p =
    W - (v * Real.sqrt S) • enc (X p)
  rw [hS, hN', hV', hB']
  exact congrArg enc (lemma_6_unbiased (S12 := S) hv hw (dec W) (X p))

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
