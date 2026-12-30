import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.MeasurableCausalLaw
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CausalTimingCapacity
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Entropy and rate approximation for measurable causal timing laws. -/

noncomputable section

open scoped BigOperators ENNReal Topology
open Classical Filter MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

private lemma measurable_negMulLog : Measurable negMulLog := by
  unfold negMulLog
  simpa only [Real.negMulLog_eq_neg] using Real.continuous_negMulLog.measurable

private lemma negMulLog_le_timing_envelope {p : ℝ} (hp : 0 ≤ p) (t : ℕ) :
    negMulLog p ≤ Real.log 2 * ((t : ℝ) * p) + (1 / 2 : ℝ) ^ t := by
  by_cases hp0 : p = 0
  · simp [hp0, negMulLog_zero]
  have hv : 0 < (1 / 2 : ℝ) ^ t := by positivity
  have h := bregman_nonneg hp hv
  rw [bregman, ite_eq_right hp0, Real.log_div hp0 hv.ne', Real.log_pow, one_div, Real.log_inv] at h
  unfold negMulLog
  linarith

theorem integrable_and_ae_summable_of_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a : ℕ → α → ℝ} (h0 : ∀ t x, 0 ≤ a t x)
    (hInt : ∀ t, Integrable (a t) μ) (hs : Summable (fun t => ∫ x, a t x ∂μ)) :
    Integrable (fun x => ∑' t, a t x) μ ∧ ∀ᵐ x ∂μ, Summable (fun t => a t x) := by
  have hMeas (t : ℕ) : AEMeasurable (fun x => ENNReal.ofReal (a t x)) μ :=
    (hInt t).aemeasurable.ennreal_ofReal
  have hTotal : (∫⁻ x, ∑' t, ENNReal.ofReal (a t x) ∂μ) < ∞ := by
    rw [lintegral_tsum hMeas]
    have hExact (t : ℕ) : (∫⁻ x, ENNReal.ofReal (a t x) ∂μ) =
        ENNReal.ofReal (∫ x, a t x ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hInt t) (Eventually.of_forall (h0 t))).symm
    simp_rw [hExact]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => integral_nonneg (h0 t)) hs]
    exact ENNReal.ofReal_lt_top
  have hAE : ∀ᵐ x ∂μ, Summable (fun t => a t x) := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hMeas) hTotal.ne] with x hx
    have heq (t : ℕ) : (ENNReal.ofReal (a t x)).toReal = a t x := ENNReal.toReal_ofReal (h0 t x)
    simpa only [heq] using (ENNReal.summable_toReal hx.ne)
  refine ⟨⟨(AEMeasurable.tsum (fun t => (hInt t).aemeasurable)).aestronglyMeasurable, ?_⟩, hAE⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun x => tsum_nonneg (fun t => h0 t x)))]
  have heq : (fun x => ENNReal.ofReal (∑' t, a t x)) =ᵐ[μ]
      fun x => ∑' t, ENNReal.ofReal (a t x) := by
    filter_upwards [hAE] with x hx
    exact ENNReal.ofReal_tsum_of_nonneg (fun t => h0 t x) hx
  rwa [lintegral_congr_ae heq]

namespace MeasurableCausalLaw

variable {q : ℝ} {α : Type*} [MeasurableSpace α]

private def entropyEnvelope (L : MeasurableCausalLaw q α) (t : ℕ) (x : α) : ℝ :=
  Real.log 2 * ((t : ℝ) * (causalWaitMass q (L.wait x) t + geomPMF q t)) + (1 / 2 : ℝ) ^ t

private lemma entropyEnvelope_nonneg (L : MeasurableCausalLaw q α) (hq0 : 0 < q) (hq1 : q < 1)
    (t : ℕ) (x : α) : 0 ≤ L.entropyEnvelope t x :=
  add_nonneg (mul_nonneg (Real.log_pos (by norm_num : 1 < (2 : ℝ))).le
    (mul_nonneg (Nat.cast_nonneg t) (add_nonneg (causalWaitMass_nonneg hq0 hq1 (L.wait x) t)
      (geomPMF_nonneg hq0 hq1 t)))) (by positivity)

private lemma entropyEnvelope_integrable (L : MeasurableCausalLaw q α) (hq0 : 0 < q) (hq1 : q < 1)
    (t : ℕ) : Integrable (L.entropyEnvelope t) (L.auxiliaryLaw : Measure α) := by
  have hf := (L.integrable_causalWaitMass hq0 hq1 t).add (integrable_const (geomPMF q t))
  exact ((hf.const_mul (t : ℝ)).const_mul (Real.log 2)).add (integrable_const _)

private lemma entropyEnvelope_integrals_summable (L : MeasurableCausalLaw q α)
    (hq0 : 0 < q) (hq1 : q < 1) :
    Summable (fun t : ℕ => ∫ x, L.entropyEnvelope t x ∂(L.auxiliaryLaw : Measure α)) := by
  have heq (t : ℕ) : (∫ x, L.entropyEnvelope t x ∂(L.auxiliaryLaw : Measure α)) =
      Real.log 2 * ((t : ℝ) * L.output t + (t : ℝ) * geomPMF q t) + (1 / 2 : ℝ) ^ t := by
    let ν := (L.auxiliaryLaw : Measure α)
    let f (x : α) := causalWaitMass q (L.wait x) t
    let B (x : α) := Real.log 2 * ((t : ℝ) * (f x + geomPMF q t))
    have hf : Integrable f ν := L.integrable_causalWaitMass hq0 hq1 t
    have hc : Integrable (fun _ : α => geomPMF q t) ν := integrable_const _
    have hB : Integrable B ν := ((hf.add hc).const_mul (t : ℝ)).const_mul (Real.log 2)
    have he : Integrable (fun _ : α => (1 / 2 : ℝ) ^ t) ν := integrable_const _
    change (∫ x, B x + (1 / 2 : ℝ) ^ t ∂ν) = _
    rw [integral_add hB he]
    change (∫ x, Real.log 2 * ((t : ℝ) * (f x + geomPMF q t)) ∂ν) +
      (∫ _ : α, (1 / 2 : ℝ) ^ t ∂ν) = _
    rw [integral_const_mul, integral_const_mul]
    have heq : (∫ x, f x + geomPMF q t ∂ν) = (∫ x, f x ∂ν) + ∫ _ : α, geomPMF q t ∂ν :=
      integral_add hf hc
    rw [heq]
    simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
      f, ν, output, mul_add]
  have hs := ((L.finiteMean.add (geomPMF_summable_mean hq0 hq1)).mul_left (Real.log 2)).add
    (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1)).summable
  simpa only [heq, output] using hs

private def truncEntropy (L : MeasurableCausalLaw q α) (N : ℕ) (a : α) : ℝ :=
  ∑' t : ℕ, negMulLog (causalWaitMass q (L.truncateWait N a) t)

private lemma measurable_truncEntropy (L : MeasurableCausalLaw q α) (N : ℕ) :
    Measurable (L.truncEntropy N) := by
  unfold truncEntropy
  apply Measurable.tsum
  intro t
  apply measurable_negMulLog.comp
  have heq : (fun a => causalWaitMass q (L.truncateWait N a) t) =
      (fun u => causalWaitMass q (decodedWait N u) t) ∘ L.encodedWaitProfile N := by
    funext a
    exact congrArg (fun w => causalWaitMass q w t) (funext (L.decodedWait_encodedProfile N a)).symm
  rw [heq]
  exact (measurable_of_countable _).comp (L.measurable_encodedWaitProfile N)

private lemma truncated_entropy_column_bound (L : MeasurableCausalLaw q α)
    (hq0 : 0 < q) (hq1 : q < 1) (N t : ℕ) (x : α) :
    0 ≤ negMulLog (causalWaitMass q (L.truncateWait N x) t) ∧
      negMulLog (causalWaitMass q (L.truncateWait N x) t) ≤ L.entropyEnvelope t x := by
  have h0 := causalWaitMass_nonneg hq0 hq1 (L.truncateWait N x) t
  have h1 := causalWaitMass_le_one hq0 hq1 (L.truncateWait N x) t
  refine ⟨negMulLog_nonneg h0 h1, (negMulLog_le_timing_envelope h0 t).trans ?_⟩
  unfold entropyEnvelope
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (L.truncateWait_mass_le hq0 hq1 N x t) (Nat.cast_nonneg t))
      (Real.log_pos (by norm_num : 1 < (2 : ℝ))).le) le_rfl

private lemma truncEntropy_ae_dominated (L : MeasurableCausalLaw q α)
    (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ)
    (hAE : ∀ᵐ x ∂(L.auxiliaryLaw : Measure α), Summable fun t => L.entropyEnvelope t x) :
    ∀ᵐ x ∂(L.auxiliaryLaw : Measure α), ‖L.truncEntropy N x‖ ≤ ∑' t, L.entropyEnvelope t x := by
  filter_upwards [hAE] with x hx
  have h0 (t : ℕ) := (L.truncated_entropy_column_bound hq0 hq1 N t x).1
  have hle (t : ℕ) := (L.truncated_entropy_column_bound hq0 hq1 N t x).2
  rw [truncEntropy, Real.norm_of_nonneg (tsum_nonneg h0)]
  exact (hx.of_nonneg_of_le h0 hle).tsum_le_tsum hle hx

private theorem truncated_condEnt_tendsto (L : MeasurableCausalLaw q α)
    (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun N => ∫ a, L.truncEntropy N a ∂(L.auxiliaryLaw : Measure α)) atTop
      (𝓝 (∫ a, ∑' t : ℕ, negMulLog (causalWaitMass q (L.wait a) t) ∂(L.auxiliaryLaw : Measure α))) := by
  obtain ⟨hInt, hAE⟩ := integrable_and_ae_summable_of_nonneg
    (L.entropyEnvelope_nonneg hq0 hq1) (L.entropyEnvelope_integrable hq0 hq1)
    (L.entropyEnvelope_integrals_summable hq0 hq1)
  refine tendsto_integral_of_dominated_convergence _ (fun N => (L.measurable_truncEntropy N).aestronglyMeasurable)
    hInt (fun N => L.truncEntropy_ae_dominated hq0 hq1 N hAE) ?_
  filter_upwards [hAE] with x hx
  change Tendsto (fun N => ∑' t : ℕ, negMulLog (causalWaitMass q (L.truncateWait N x) t)) _ _
  refine tendsto_tsum_of_dominated_convergence hx (fun t => ?_) ?_
  · refine tendsto_const_nhds.congr' ((eventually_gt_atTop t).mono (fun N hN => ?_))
    exact congrArg negMulLog (L.truncateWait_output_eq N x hN).symm
  · refine Eventually.of_forall (fun N t => ?_)
    obtain ⟨h0, hle⟩ := L.truncated_entropy_column_bound hq0 hq1 N t x
    rwa [Real.norm_of_nonneg h0]

private lemma encodedProfile_condEnt_eq (L : MeasurableCausalLaw q α)
    (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) :
    (∑' u, (L.encodedProfileStrategy hq0 hq1 N).prob u *
      (∑' t, negMulLog ((L.encodedProfileStrategy hq0 hq1 N).condOut u t))) =
      ∫ a, L.truncEntropy N a ∂(L.auxiliaryLaw : Measure α) := by
  let f (u : ℕ) := ∑' t : ℕ, negMulLog (causalWaitMass q (decodedWait N u) t)
  let ν := (L.encodedProfileLaw N : Measure ℕ)
  have hMeas : Measurable f := measurable_of_countable _
  have hEq : f ∘ L.encodedWaitProfile N = L.truncEntropy N := by
    funext x
    exact congrArg (fun w => ∑' t : ℕ, negMulLog (causalWaitMass q w t))
      (funext (L.decodedWait_encodedProfile N x))
  obtain ⟨hInt, hAE⟩ := integrable_and_ae_summable_of_nonneg
    (L.entropyEnvelope_nonneg hq0 hq1) (L.entropyEnvelope_integrable hq0 hq1)
    (L.entropyEnvelope_integrals_summable hq0 hq1)
  have hTruncInt := hInt.mono' (L.measurable_truncEntropy N).aestronglyMeasurable
    (L.truncEntropy_ae_dominated hq0 hq1 N hAE)
  have hFInt : Integrable f ν :=
    (integrable_map_measure hMeas.aestronglyMeasurable (L.measurable_encodedWaitProfile N).aemeasurable).mpr
      (hEq.symm ▸ hTruncInt)
  have hCount : (∫ u, f u ∂ν) = ∑' u, L.encodedProfileWeight N u * f u := by
    simpa only [encodedProfileWeight, ν, measureReal_def, smul_eq_mul] using integral_countable hFInt
  change (∑' u, L.encodedProfileWeight N u * f u) = _
  rw [← hCount]
  change (∫ u, f u ∂Measure.map (L.encodedWaitProfile N) (L.auxiliaryLaw : Measure α)) = _
  rw [integral_map (L.measurable_encodedWaitProfile N).aemeasurable hMeas.aestronglyMeasurable]
  exact congrArg (fun g => ∫ a, g a ∂(L.auxiliaryLaw : Measure α)) hEq

/-- The mutual information of the coded profiles converges to that of the
measurable causal experiment. -/
theorem encodedProfileStrategy_mutualInfo_tendsto (L : MeasurableCausalLaw q α)
    (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun N => (L.encodedProfileStrategy hq0 hq1 N).mutualInfo) atTop (𝓝 L.mutualInfo) := by
  simp_rw [DiscreteStrategy.mutualInfo, L.encodedProfile_condEnt_eq hq0 hq1, mutualInfo]
  exact (L.encodedProfileStrategy_margEnt_tendsto hq0 hq1).sub (L.truncated_condEnt_tendsto hq0 hq1)

/-- The timing rate of a measurable causal law is the limit of rates of its
countable finite-window profiles. -/
theorem encodedProfileStrategy_rate_tendsto (L : MeasurableCausalLaw q α)
    (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun N => (L.encodedProfileStrategy hq0 hq1 N).rate) atTop (𝓝 (L.mutualInfo / L.mean)) := by
  have hmean : 0 < L.mean :=
    one_pos.trans_le ((L.outputDist hq0 hq1).mean_ge_one L.finiteMean)
  exact (L.encodedProfileStrategy_mutualInfo_tendsto hq0 hq1).div
    (L.encodedProfileStrategy_mean_tendsto hq0 hq1) hmean.ne'

/-- The countable causal capacity bounds the rate of each actual measurable
causal law. -/
theorem rate_le_causalTimingCapacity (L : MeasurableCausalLaw q α)
    (hq0 : 0 < q) (hq1 : q < 1) : L.mutualInfo / L.mean ≤ causalTimingCapacity q :=
  le_of_tendsto (L.encodedProfileStrategy_rate_tendsto hq0 hq1)
    (Eventually.of_forall (fun N => by
      rw [causalTimingCapacity_eq_capNats hq0 hq1]
      exact (L.encodedProfileStrategy hq0 hq1 N).rate_le_flowCapacity hq0 hq1))

end MeasurableCausalLaw

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``MeasurableCausalLaw.rate_le_causalTimingCapacity
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "MeasurableCausalLaw.rate_le_causalTimingCapacity depends on disallowed axioms: {extra}"
