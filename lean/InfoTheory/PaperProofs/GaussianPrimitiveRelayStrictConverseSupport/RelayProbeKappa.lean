import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeDivergence
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeIMMSE
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbePositive

/-! The posterior divergence identity for the actual relay probe. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

/-- The conditional mean of the relay output given the actual codeword, relay index,
and Gaussian probe. -/
noncomputable def relayProbeMean_prior (S t : ℝ) (π : Measure (Fin M))
    (p : Fin M × V n × V n) : V n :=
  let obs (q : Fin M × V n × V n) := ((c.x q.1, c.J S q), c.relayProbe S t q)
  let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
  WithLp.ofLp (((priorLaw n π)[enc ∘ c.Z S | MeasurableSpace.comap obs inferInstance]) p)

/-- The normalized risk of the conditional mean of the relay's Gaussian probe. -/
noncomputable def relayProbeMeanRisk_prior (S t : ℝ) (π : Measure (Fin M)) : ℝ :=
  (1 / (n : ℝ)) * ∫ p, nsq (c.Z S p - c.relayProbeMean_prior S t π p) ∂(priorLaw n π)

/-- The entropy power of the relay observation conditional on the codeword and relay index. -/
noncomputable def relayProbeInitialEntropyPower [NeZero K] (S : ℝ) (π : Measure (Fin M))
    [IsProbabilityMeasure π] : ℝ :=
  Real.exp (-2 * (condEnt (priorLaw n π) (c.J S) Prod.fst / (n : ℝ)))

/-- Twice the normalized mutual information of the Gaussian probe conditional on the
relay state. -/
noncomputable def relayProbeInformation_prior (S t : ℝ) (π : Measure (Fin M)) : ℝ :=
  (2 / (n : ℝ)) * ∫ f, awgnMI (c.relaySliceKernel S f) t
    ∂((priorLaw n π).map (fun p => (p.1, c.J S p)))

private theorem relayProbe_meanEstimator_exists [NeZero M] (S t : ℝ) (π : Measure (Fin M))
    [IsProbabilityMeasure π] :
    ∃ est : (Fin M × Fin K) × V n → V n, Measurable est ∧
      Integrable (fun p => nsq (c.Z S p - est ((p.1, c.J S p), c.relayProbe S t p))) (priorLaw n π) ∧
      ∀ p, est ((p.1, c.J S p), c.relayProbe S t p) = c.relayProbeMean_prior S t π p := by
  let μ := priorLaw n π
  let obs (p : Fin M × V n × V n) := ((c.x p.1, c.J S p), c.relayProbe S t p)
  let F (u : (Fin M × Fin K) × V n) := ((c.x u.1.1, u.1.2), u.2)
  have hProbe : Measurable (c.relayProbe S t) :=
    ((measurable_const (a := Real.sqrt t)).smul (c.measurable_Z S)).add
      (measurable_snd.comp measurable_snd)
  have hObs : Measurable obs :=
    (((measurable_of_finite c.x).comp measurable_fst).prodMk (c.measurable_J S)).prodMk hProbe
  have hF : Measurable F := (((measurable_of_finite c.x).comp
    (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  obtain ⟨est, hEst, hInt, _, hEq⟩ := block_sqError_inf_minimizer
    (μ := μ) (c.measurable_Z S) (c.relay_output_sq_integrable_prior S π) hObs
  exact ⟨est ∘ F, hEst.comp hF, hInt, hEq⟩

/-- A measurable representative of the conditional-mean estimator on relay labels. -/
noncomputable def relayProbeMeanEstimator [NeZero M] (S t : ℝ) (π : Measure (Fin M))
    [IsProbabilityMeasure π] : (Fin M × Fin K) × V n → V n :=
  Classical.choose (c.relayProbe_meanEstimator_exists S t π)

private theorem relayProbeMeanEstimator_spec [NeZero M] (S t : ℝ) (π : Measure (Fin M))
    [IsProbabilityMeasure π] :
    let est := c.relayProbeMeanEstimator S t π
    Measurable est ∧
      Integrable (fun p => nsq (c.Z S p - est ((p.1, c.J S p), c.relayProbe S t p))) (priorLaw n π) ∧
      ∀ p, est ((p.1, c.J S p), c.relayProbe S t p) = c.relayProbeMean_prior S t π p :=
  Classical.choose_spec (c.relayProbe_meanEstimator_exists S t π)

private noncomputable def relayProbeDivergenceAt (S t : ℝ) (π : Measure (Fin M))
    [IsProbabilityMeasure π] (est : (Fin M × Fin K) × V n → V n) (v : ℝ) : ℝ :=
  let ρ := (priorLaw n π).map (fun p => (p.1, c.J S p))
  let κ := c.relaySliceKernel S
  (1 / (n : ℝ)) * ∫ f, ∫ a, (klDiv (awgnPosterior (κ f) t a)
    (gaussianProbeKernel (fun b => est (f, b)) v a)).toReal ∂(awgnMarg (κ f) t) ∂ρ

/-- The normalized posterior divergence to the Gaussian centered at the conditional
mean and with the normalized conditional risk as variance. -/
noncomputable def relayProbeKappa [NeZero M] (S t : ℝ) (π : Measure (Fin M))
    [IsProbabilityMeasure π] : ℝ :=
  c.relayProbeDivergenceAt S t π (c.relayProbeMeanEstimator S t π) (c.relayProbeMeanRisk_prior S t π)

/-- The actual posterior divergence is nonnegative and satisfies the entropy-power
identity used in the manuscript. -/
theorem relayProbeKappa_identity [NeZero M] [NeZero K] (hn : 0 < n)
    (hinj : Function.Injective c.x) (S t : ℝ) (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let m := c.relayProbeMeanRisk_prior S t π
    let d := c.relayProbeInitialEntropyPower S π
    let L := c.relayProbeInformation_prior S t π
    let κ := c.relayProbeKappa S t π
    0 ≤ κ ∧ κ = (1 / 2 : ℝ) * Real.log (m * Real.exp L / d) ∧
      m = d * Real.exp (-L) * Real.exp (2 * κ) := by
  let m := c.relayProbeMeanRisk_prior S t π
  let d := c.relayProbeInitialEntropyPower S π
  let L := c.relayProbeInformation_prior S t π
  let κ := c.relayProbeKappa S t π
  let est := c.relayProbeMeanEstimator S t π
  obtain ⟨hEst, hRisk, hMean⟩ := c.relayProbeMeanEstimator_spec S t π
  have hPos : 0 < m := c.relayProbe_conditionalMeanError_pos hn hinj S t π
  have hEq : (1 / (n : ℝ)) * (∫ p, nsq (c.Z S p - est ((p.1, c.J S p), c.relayProbe S t p))
      ∂(priorLaw n π)) = m := by
    unfold m relayProbeMeanRisk_prior
    congr 1
    exact integral_congr_ae (ae_of_all _ fun p => congrArg (fun z => nsq (c.Z S p - z)) (hMean p))
  have hRiskPos : 0 < ∫ p, nsq (c.Z S p - est ((p.1, c.J S p), c.relayProbe S t p))
      ∂(priorLaw n π) :=
    pos_of_mul_pos_right (hEq.symm ▸ hPos) (by positivity)
  let v := (1 / (n : ℝ)) * ∫ p, nsq (c.Z S p - est ((p.1, c.J S p), c.relayProbe S t p))
    ∂(priorLaw n π)
  have hFormula : c.relayProbeDivergenceAt S t π est v =
      (1 / 2 : ℝ) * Real.log (v * Real.exp L / d) :=
    c.relayProbe_gaussianKL_at_risk hn S t π (est := est) hEst hRisk hRiskPos
  have hv : v = m := hEq
  rw [hv] at hFormula
  have hK : κ = (1 / 2 : ℝ) * Real.log (m * Real.exp L / d) := hFormula
  have hNN : 0 ≤ κ :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => integral_nonneg fun _ => ENNReal.toReal_nonneg)
  have hd : 0 < d := Real.exp_pos _
  change 0 ≤ κ ∧ κ = _ ∧ m = _
  refine ⟨hNN, hK, ?_⟩
  change m = d * Real.exp (-L) * Real.exp (2 * κ)
  rw [hK, show (2 : ℝ) * ((1 / 2 : ℝ) * Real.log (m * Real.exp L / d)) =
      Real.log (m * Real.exp L / d) by ring,
    Real.exp_log (by positivity), Real.exp_neg]
  field_simp [hd.ne', (Real.exp_pos L).ne']

/-- The two lower-entropy bounds in Lemma 5(ii) for the actual Gaussian probe
under arbitrary finite codeword priors. -/
theorem lemma_5_part2_on_codewords [NeZero M] [NeZero K] (hIM : VectorIMMSE)
    (hn : 0 < n) (hinj : Function.Injective c.x) (S : ℝ)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let m t := c.relayProbeMeanRisk_prior S t π
    let L t := c.relayProbeInformation_prior S t π
    let κ t := c.relayProbeKappa S t π
    let d := c.relayProbeInitialEntropyPower S π
    ∀ t : ℝ, 0 < t → Real.log (1 + d * t) ≤ L t ∧
      m t ≤ d * Real.exp (2 * κ t) / (1 + d * t) := by
  obtain ⟨hAnti, hIntegral⟩ := c.relayProbe_conditionalIMMSE hIM hinj S π
  exact lemma_5_part2 (Real.exp_pos _) hAnti
    (fun t _ => (c.relayProbe_conditionalMeanError_pos hn hinj S t π).le) hIntegral
    (fun t _ => (c.relayProbeKappa_identity hn hinj S t π).1)
    (fun t _ => (c.relayProbeKappa_identity hn hinj S t π).2.2)

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
