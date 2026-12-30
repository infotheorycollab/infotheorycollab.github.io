import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayEstimatorProjection
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayPriorTransport
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Equality between the operational relay probe risk and conditional-mean squared error. -/

open MeasureTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- A measurable estimator attains the minimum squared risk and represents the
conditional mean given the observation. -/
theorem block_sqError_inf_minimizer {Ω O : Type*}
    [mΩ : MeasurableSpace Ω] [mO : MeasurableSpace O] {n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → V n}
    (hZ : Measurable Z) (hSq : Integrable (fun p => nsq (Z p)) μ)
    {obs : Ω → O} (hObs : Measurable obs) :
    let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
    let m := mO.comap obs
    let Risk := {e : ℝ | ∃ est : O → V n, Measurable est ∧
      Integrable (fun p => nsq (Z p - est (obs p))) μ ∧ e = ∫ p, nsq (Z p - est (obs p)) ∂μ}
    ∃ est : O → V n, Measurable est ∧ Integrable (fun p => nsq (Z p - est (obs p))) μ ∧
      sInf Risk = (∫ p, nsq (Z p - est (obs p)) ∂μ) ∧
      ∀ p, est (obs p) = WithLp.ofLp ((μ[enc ∘ Z | m]) p) := by
  let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
  let dec := (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → V n)
  let m := mO.comap obs
  let Risk : Set ℝ := {e | ∃ est : O → V n, Measurable est ∧ Integrable (fun p => nsq (Z p - est (obs p))) μ ∧
    e = ∫ p, nsq (Z p - est (obs p)) ∂μ}
  have hEnc : Measurable enc := (show Continuous enc from by dsimp [enc]; fun_prop).measurable
  have hDec : Measurable dec := (show Continuous dec from by dsimp [dec]; fun_prop).measurable
  have hNorm (x : V n) : ‖enc x‖ ^ 2 = nsq x := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have hNormSub (x y : V n) : ‖enc x - enc y‖ ^ 2 = nsq (x - y) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have hLp : MemLp (enc ∘ Z) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm (hEnc.comp hZ).aestronglyMeasurable).2
    simpa only [Function.comp_apply, hNorm] using hSq
  obtain ⟨estE, hEstE, hEq, hEstInt, hMin⟩ :=
    @conditionalMean_minimizes_sqError Ω O (EuclideanSpace ℝ (Fin n)) mΩ mO
      inferInstance inferInstance inferInstance μ inferInstance (enc ∘ Z) hLp obs hObs
  let est := dec ∘ estE
  have hEst : Measurable est := hDec.comp hEstE.measurable
  have hEstSq (p : Ω) : nsq (Z p - est (obs p)) = ‖enc (Z p) - estE (obs p)‖ ^ 2 :=
    (hNormSub (Z p) (est (obs p))).symm
  have hInt : Integrable (fun p => nsq (Z p - est (obs p))) μ := by
    simp_rw [hEstSq]
    exact hEstInt
  have hAttain : (∫ p, nsq (Z p - est (obs p)) ∂μ) ∈ Risk := ⟨est, hEst, hInt, rfl⟩
  have hBdd : BddBelow Risk := by
    refine ⟨0, ?_⟩
    rintro _ ⟨g, _, _, rfl⟩
    exact integral_nonneg fun _ => nsq_nonneg _
  have hLower : (∫ p, nsq (Z p - est (obs p)) ∂μ) ≤ sInf Risk := by
    apply le_csInf ⟨_, hAttain⟩
    rintro _ ⟨g, hg, hIntg, rfl⟩
    let gE := enc ∘ g
    have hgE : StronglyMeasurable gE := (hEnc.comp hg).stronglyMeasurable
    have hGSq (p : Ω) : ‖enc (Z p) - gE (obs p)‖ ^ 2 = nsq (Z p - g (obs p)) := hNormSub _ _
    have hIntgE : Integrable (fun p => ‖enc (Z p) - gE (obs p)‖ ^ 2) μ := by
      simp_rw [hGSq]
      exact hIntg
    have h := hMin gE hgE hIntgE
    simpa only [Function.comp_apply, hGSq, hEstSq] using h
  have hInf := le_antisymm (csInf_le hBdd hAttain) hLower
  refine ⟨est, hEst, hInt, hInf, ?_⟩
  intro p
  exact congrArg dec (congrFun hEq p)

/-- For a finite vector, the minimum squared-error risk is attained and equals the
conditional-mean risk, using the Euclidean-space representation of the vector. -/
theorem block_sqError_inf_attained_and_eq_conditionalMean {Ω O : Type*}
    [mΩ : MeasurableSpace Ω] [mO : MeasurableSpace O] {n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → V n}
    (hZ : Measurable Z) (hSq : Integrable (fun p => nsq (Z p)) μ)
    {obs : Ω → O} (hObs : Measurable obs) :
    let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
    let m := mO.comap obs
    let Risk := {e : ℝ | ∃ est : O → V n, Measurable est ∧
      Integrable (fun p => nsq (Z p - est (obs p))) μ ∧ e = ∫ p, nsq (Z p - est (obs p)) ∂μ}
    sInf Risk ∈ Risk ∧ sInf Risk =
      ∫ p, nsq (Z p - WithLp.ofLp ((μ[enc ∘ Z | m]) p)) ∂μ := by
  obtain ⟨est, hEst, hInt, hInf, hMean⟩ := block_sqError_inf_minimizer hZ hSq hObs
  refine ⟨⟨est, hEst, hInt, hInf⟩, hInf.trans ?_⟩
  exact integral_congr_ae (ae_of_all _ fun p => congrArg (fun z => nsq (Z p - z)) (hMean p))

/-- For a finite vector, the minimum squared-error risk equals the error of its conditional
mean, with the vector represented in Euclidean space to use the conditional expectation. -/
theorem block_sqError_inf_eq_conditionalMean {Ω O : Type*}
    [mΩ : MeasurableSpace Ω] [mO : MeasurableSpace O] {n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → V n}
    (hZ : Measurable Z) (hSq : Integrable (fun p => nsq (Z p)) μ)
    {obs : Ω → O} (hObs : Measurable obs) :
    let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
    let m := mO.comap obs
    sInf {e : ℝ | ∃ est : O → V n, Measurable est ∧ Integrable (fun p => nsq (Z p - est (obs p))) μ ∧
      e = ∫ p, nsq (Z p - est (obs p)) ∂μ} =
      ∫ p, nsq (Z p - WithLp.ofLp ((μ[enc ∘ Z | m]) p)) ∂μ :=
  (block_sqError_inf_attained_and_eq_conditionalMean hZ hSq hObs).2

namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

/-- The relay probe MMSE is the conditional-mean error given the codeword, relay index,
and probe output. -/
theorem relayProbeMMSE_eq_conditionalMean [NeZero M] (S t : ℝ) :
    let μ := codeLaw n M
    let obs := fun p : Fin M × V n × V n => ((c.x p.1, c.J S p), c.relayProbe S t p)
    let m := MeasurableSpace.comap obs inferInstance
    let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
    c.relayProbeMMSE S t =
      (1 / (n : ℝ)) * ∫ p, nsq (c.Z S p - WithLp.ofLp ((μ[enc ∘ c.Z S | m]) p)) ∂μ := by
  let obs (p : Fin M × V n × V n) := ((c.x p.1, c.J S p), c.relayProbe S t p)
  have hProbe : Measurable (c.relayProbe S t) :=
    ((measurable_const (a := Real.sqrt t)).smul (c.measurable_Z S)).add
      (measurable_snd.comp measurable_snd)
  have hObs : Measurable obs :=
    (((measurable_of_finite c.x).comp measurable_fst).prodMk (c.measurable_J S)).prodMk hProbe
  have hSq : Integrable (fun p => nsq (c.Z S p)) (codeLaw n M) :=
    c.relay_output_sq_integrable_prior S (unif (Fin M))
  exact congrArg ((1 / (n : ℝ)) * ·) (block_sqError_inf_eq_conditionalMean (c.measurable_Z S) hSq hObs)

/-- The conditional-mean error for the relay probe satisfies the first bound in Lemma 5(i). -/
theorem relayProbe_conditionalMeanError_le [NeZero M] (hn : 0 < n) (S : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let μ := codeLaw n M
    let obs := fun p : Fin M × V n × V n => ((c.x p.1, c.J S p), c.relayProbe S t p)
    let m := MeasurableSpace.comap obs inferInstance
    let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
    (1 / (n : ℝ)) * (∫ p, nsq (c.Z S p - WithLp.ofLp ((μ[enc ∘ c.Z S | m]) p)) ∂μ) ≤
      1 / (1 + t) :=
  (c.relayProbeMMSE_eq_conditionalMean S t).symm.trans_le (c.relayProbeMMSE_le hn S ht)

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
