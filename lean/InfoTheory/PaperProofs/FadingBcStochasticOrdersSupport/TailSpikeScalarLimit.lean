import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.TailSpikeGate
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.TailSpikeConditionedObservation
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.TailSpikeKLRemainder
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.TailSpikeAveraging

/-! The fixed-gain information integral for the physical Gaussian gate. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

local notation "γ" => gaussianReal 0 1

noncomputable def tailSpikeScalarOutput (a : ℝ) : Measure ℝ :=
  ((γ).prod γ).map (fun z => a*z.1+z.2)

instance (a : ℝ) : IsProbabilityMeasure (tailSpikeScalarOutput a) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop : AEMeasurable
    (fun z : ℝ × ℝ => a*z.1+z.2) ((γ).prod γ))).mpr inferInstance

noncomputable def tailSpikePosteriorArg (a Δ y : ℝ) : ℝ :=
  (Δ-a/(1+a^2)*y)/Real.sqrt ((1+a^2)⁻¹)

noncomputable def tailSpikePosteriorMass (a Δ y : ℝ) : ℝ :=
  standardGaussianTail (tailSpikePosteriorArg a Δ y)

noncomputable def tailSpikeBackground (β Δ : ℝ) : ℝ :=
  Real.exp (-(β*Δ^2/2))

/-- The information integral using the posterior law of the binary gate. -/
noncomputable def tailSpikeScalarInformationIntegral (β a Δ : ℝ) : ℝ :=
  let μ := tailSpikeScalarOutput a
  let ρ := tailSpikeBackground β Δ
  let p := standardGaussianTail Δ
  let r := tailSpikePosteriorMass a Δ
  let q := ρ+(1-ρ)*p
  (∫ y, (ρ+(1-ρ)*r y)*Real.log ((ρ+(1-ρ)*r y)/q) ∂μ) +
    (∫ y, (1-ρ)*((1-r y)*Real.log ((1-r y)/(1-p))) ∂μ)

private theorem tailSpikeBackground_tendsto {β : ℝ} (hβ : 0 < β) :
    Tendsto (tailSpikeBackground β) atTop (𝓝 0) := by
  have ht : Tendsto (fun Δ : ℝ => Δ^2) atTop atTop := tendsto_pow_atTop (by norm_num)
  refine (Real.tendsto_exp_atBot.comp (ht.const_mul_atTop_of_neg
    (show -(β/2) < 0 by linarith))).congr ?_
  intro Δ
  simp only [Function.comp_apply,tailSpikeBackground]
  congr 1
  ring

noncomputable def tailSpikeConditionedLogMean (β a Δ : ℝ) : ℝ :=
  ∫ z, tailSpikeNormalizedLog β Δ (tailSpikePosteriorThreshold (1+a^2)⁻¹ Δ z)
    ∂tailSpikeConditionedPair Δ

/-- The normalized scalar information differs from the tail-conditioned
log-likelihood contribution by at most four over the threshold squared. -/
theorem tailSpikeScalarInformationIntegral_error {β : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∀ᶠ Δ in atTop, ∀ a ≥ 0, |tailSpikeScalarInformationIntegral β a Δ/tailSpikeNormalizer Δ -
      (1-tailSpikeBackground β Δ)*tailSpikeConditionedLogMean β a Δ| ≤ 4/Δ^2 := by
  filter_upwards [eventually_ge_atTop (3:ℝ),tail_spike_coefficients_eventually hβ₀ hβ₁]
    with Δ hΔ hc
  intro a ha
  let v := (1+a^2)⁻¹
  let C := tailSpikeConditionedLogMean β a
  let B (Δ : ℝ) := (1-tailSpikeBackground β Δ)*C Δ
  let ρ := tailSpikeBackground β Δ
  let p := standardGaussianTail Δ
  let c := tailSpikeRatio β Δ
  let r := tailSpikePosteriorMass a Δ
  let L := fun y => Real.log (1-c*p+c*r y)
  let μ := tailSpikeScalarOutput a
  have hΔ₀ : 0 < Δ := by linarith
  have hD : 0 < Δ^2/2 := by positivity
  have hp : 0 < p := lt_of_lt_of_le (by positivity) (standard_gaussian_tail_lower hΔ₀.le)
  have hp' : p ≤ 1/2 := by
    have hup := standard_gaussian_tail_upper Δ
    rw [max_eq_left hΔ₀.le] at hup
    change p ≤ _ at hup
    refine hup.trans ((Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<1/2)).mp ?_)
    rw [Real.log_div one_ne_zero (by norm_num : (2:ℝ) ≠ 0),Real.log_one,zero_sub]
    have hs : 9 ≤ Δ^2 := by nlinarith only [hΔ,sq_nonneg (Δ-3)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hρ₀ : 0 < ρ := Real.exp_pos _
  have hρ₁ : ρ < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  have harg : Measurable (tailSpikePosteriorArg a Δ) := by
    unfold tailSpikePosteriorArg
    fun_prop
  have hr : Measurable r := standardGaussianTail_measurable.comp harg
  have hrr (y : ℝ) : 0 ≤ r y ∧ r y ≤ 1 := by
    refine ⟨ENNReal.toReal_nonneg,?_⟩
    simpa only [r,tailSpikePosteriorMass,standardGaussianTail,probReal_univ] using
      (measureReal_mono (μ := γ) (subset_univ (Ici (tailSpikePosteriorArg a Δ y))))
  have hmean : (∫ y, r y ∂μ) = p := tail_spike_posterior_mean a Δ
  obtain ⟨_,_,hsmall,_⟩ := hc
  have herr := tail_spike_binary_information_remainder μ r hr hrr hp.le hp' hmean hρ₀ hρ₁ hsmall
  change |tailSpikeScalarInformationIntegral β a Δ -
    (1-ρ)*(∫ y, r y*L y ∂μ)| ≤ 2*p at herr
  have hL : Measurable L :=
    Real.measurable_log.comp (measurable_const.add (measurable_const.mul hr))
  have hw := tail_spike_posterior_integral a Δ L hL
  change (∫ y, r y*L y ∂μ) = p *
    (∫ z, L (a*z.1+z.2) ∂tailSpikeConditionedPair Δ) at hw
  have he (z : ℝ × ℝ) : L (a*z.1+z.2)/(Δ^2/2) =
      tailSpikeNormalizedLog β Δ (tailSpikePosteriorThreshold v Δ z) := by
    change Real.log (1-c*p+c*standardGaussianTail (tailSpikePosteriorArg a Δ (a*z.1+z.2))) /
      (Δ^2/2) = _
    rw [tailSpikePosteriorArg,tail_spike_threshold_identity ha] <;> rfl
  have heC : C Δ = (∫ z, L (a*z.1+z.2) ∂tailSpikeConditionedPair Δ)/(Δ^2/2) := by
    dsimp only [C,tailSpikeConditionedLogMean]
    rw [← integral_div]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => (he z).symm)
  have hN : tailSpikeNormalizer Δ = p*(Δ^2/2) := by unfold tailSpikeNormalizer p; ring
  have hnorm : (1-ρ)*(∫ y, r y*L y ∂μ)/tailSpikeNormalizer Δ = B Δ := by
    change _ = (1-ρ)*C Δ
    rw [hw,hN,heC]
    field_simp [hp.ne',hD.ne'] <;> ring
  change |tailSpikeScalarInformationIntegral β a Δ/tailSpikeNormalizer Δ-B Δ| ≤ _
  rw [← hnorm,← sub_div,abs_div,abs_of_pos (tailSpikeNormalizer_pos hΔ₀)]
  refine (div_le_div_of_nonneg_right herr (tailSpikeNormalizer_pos hΔ₀).le).trans_eq ?_
  rw [hN]
  field_simp [hp.ne',hΔ₀.ne'] <;> ring

/-- The exact uniform upper bound from the manuscript, over every
nonnegative real gain. -/
theorem tailSpikeScalarInformationIntegral_upper {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∀ᶠ Δ in atTop, ∀ a ≥ 0,
      tailSpikeScalarInformationIntegral β a Δ/tailSpikeNormalizer Δ ≤ β+1 := by
  filter_upwards [eventually_ge_atTop (4:ℝ),tailSpikeScalarInformationIntegral_error hβ₀ hβ₁,
    tailSpikeNormalizedLog_eventually_upper hβ₀ hβ₁,tailSpikeNormalizedLog_eventually_bounded hβ₀ hβ₁]
    with Δ hΔ herr hupper hbound
  intro a ha
  let f (z : ℝ × ℝ) := tailSpikeNormalizedLog β Δ
    (tailSpikePosteriorThreshold (1+a^2)⁻¹ Δ z)
  let μ := tailSpikeConditionedPair Δ
  let U := β+(Real.log 2+Real.log 4)/(Δ^2/2)
  have hf : Measurable f := (tailSpikeNormalizedLog_measurable β Δ).comp
    (tailSpikePosteriorThreshold_measurable _ _)
  have hi : Integrable f μ := by
    refine (integrable_const (β+4)).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro z
    rw [Real.norm_eq_abs]
    exact hbound _
  have hu : tailSpikeConditionedLogMean β a Δ ≤ U := by
    have h := integral_mono hi (integrable_const U) (fun z => hupper _)
    simpa only [tailSpikeConditionedLogMean,integral_const,probReal_univ,one_smul] using h
  have hΔ₀ : 0 < Δ := by linarith
  let ρ := tailSpikeBackground β Δ
  have hρ₀ : 0 ≤ ρ := Real.exp_nonneg _
  have hρ₁ : ρ ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hU : 0 ≤ U := by
    unfold U
    exact add_nonneg hβ₀.le (div_nonneg
      (add_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))) (by positivity))
  have hlead : (1-ρ)*tailSpikeConditionedLogMean β a Δ ≤ U :=
    (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hρ₁)).trans
      (mul_le_of_le_one_left hU (sub_le_self _ hρ₀))
  have hsq : 16 ≤ Δ^2 := by nlinarith only [hΔ,sq_nonneg (Δ-4)]
  have hlog₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hlog₄ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  have htotal : (Real.log 2+Real.log 4)/(Δ^2/2)+4/Δ^2 ≤ 1 := by
    rw [show (Real.log 2+Real.log 4)/(Δ^2/2)+4/Δ^2 =
      (2*(Real.log 2+Real.log 4)+4)/Δ^2 by field_simp [hΔ₀.ne']]
    exact (div_le_one (pow_pos hΔ₀ _)).mpr (by linarith only [hsq,hlog₂,hlog₄])
  dsimp only [U] at hlead
  linarith only [(abs_le.mp (herr a ha)).2,hlead,htotal]

/-- The normalized fixed-gain information integral has the exact
positive-part limit in the tail-spike appendix. -/
theorem tailSpikeScalarInformationIntegral_limit {β a : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (ha : 0 ≤ a) :
    Tendsto (fun Δ => tailSpikeScalarInformationIntegral β a Δ/tailSpikeNormalizer Δ)
      atTop (𝓝 (max (β-(1+a^2)⁻¹) 0)) := by
  let v := (1+a^2)⁻¹
  let C := tailSpikeConditionedLogMean β a
  let B (Δ : ℝ) := (1-tailSpikeBackground β Δ)*C Δ
  let F (Δ : ℝ) := tailSpikeScalarInformationIntegral β a Δ/tailSpikeNormalizer Δ
  have hv₀ : 0 < v := by dsimp [v]; positivity
  have hv₁ : v ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg a))
  have hC : Tendsto C atTop (𝓝 (max (β-v) 0)) :=
    tailSpike_conditioned_log_limit hβ₀ hβ₁ hv₀ hv₁
  have hB : Tendsto B atTop (𝓝 (max (β-v) 0)) := by
    have h := ((tendsto_const_nhds (x := (1:ℝ))).sub (tailSpikeBackground_tendsto hβ₀)).mul hC
    change Tendsto B atTop (𝓝 ((1-0)*max (β-v) 0)) at h
    rwa [sub_zero,one_mul] at h
  have ht : Tendsto (fun Δ : ℝ => 4/Δ^2) atTop (𝓝 0) := by
    have hi : Tendsto (fun Δ : ℝ => Δ⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h := (hi.pow 2).const_mul 4
    simp only [zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero] at h
    exact h.congr fun Δ => by simp only [div_eq_mul_inv,inv_pow]
  have hdiff : Tendsto (fun Δ => F Δ-B Δ) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq, sub_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => abs_nonneg _)
      ((tailSpikeScalarInformationIntegral_error hβ₀ hβ₁).mono fun _ h => h a ha)
  convert hdiff.add hB using 1
  · funext Δ
    simp only [sub_add_cancel,F]
  · simp [v]

open Lean in
run_cmd do
  for result in #[``tailSpikeScalarInformationIntegral_error, ``tailSpikeScalarInformationIntegral_upper,
      ``tailSpikeScalarInformationIntegral_limit] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
