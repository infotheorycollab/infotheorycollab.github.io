import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.TailSpikeOrder
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.StandardGaussianTail
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianCircularEndpoint
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.OperationalInformation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Passage from fixed gain to fading in the Gaussian tail-spike
argument, retaining the exact paper normalization. -/

open Filter MeasureTheory Set
open ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

noncomputable def tailSpikeNormalizer (Δ : ℝ) : ℝ :=
  Δ^2*standardGaussianTail Δ/2

theorem tailSpikeNormalizer_pos {Δ : ℝ} (hΔ : 0 < Δ) :
    0 < tailSpikeNormalizer Δ := by
  have h := standard_gaussian_tail_lower hΔ.le
  have hp := lt_of_lt_of_le (by positivity) h
  unfold tailSpikeNormalizer
  positivity

/-- The pointwise limit and uniform bound from the tail-spike appendix
imply the expected positive part for any nonnegative gain law. -/
theorem tailSpike_average_limit (J : ℝ → ℝ → ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (P a : ℝ) (hm : ∀ Δ, Measurable (J Δ))
    (hb : ∀ᶠ Δ : ℝ in atTop, ∀ s ≥ 0, 0 ≤ J Δ s / tailSpikeNormalizer Δ ∧
      J Δ s / tailSpikeNormalizer Δ ≤ (1+P*a)⁻¹+1)
    (hlim : ∀ s ≥ 0, Tendsto (fun Δ => J Δ s / tailSpikeNormalizer Δ) atTop
      (𝓝 (max ((1+P*a)⁻¹-(1+P*s)⁻¹) 0))) :
    Tendsto (fun Δ => (∫ s, J Δ s ∂μ) / tailSpikeNormalizer Δ) atTop
      (𝓝 (∫ s, max ((1+P*a)⁻¹-(1+P*s)⁻¹) 0 ∂μ)) := by
  have hmeas : ∀ᶠ Δ in atTop, AEStronglyMeasurable (fun s => J Δ s/tailSpikeNormalizer Δ) μ :=
    Eventually.of_forall fun Δ => ((hm Δ).div measurable_const).aestronglyMeasurable
  have hbound : ∀ᶠ Δ in atTop, ∀ᵐ s ∂μ,
      ‖J Δ s/tailSpikeNormalizer Δ‖ ≤ (1+P*a)⁻¹+1 :=
    hb.mono fun Δ hΔ => hμ.mono fun s hs => by
      rw [Real.norm_of_nonneg (hΔ s hs).1]
      exact (hΔ s hs).2
  have h := tendsto_integral_filter_of_dominated_convergence
    (fun _ => (1+P*a)⁻¹+1) hmeas hbound (integrable_const _) (hμ.mono fun s hs => hlim s hs)
  apply h.congr'
  filter_upwards [] with Δ
  simp only [div_eq_mul_inv, integral_mul_const]

/-- Under the strict survival test, the expected weak-user information
strictly exceeds the expected strong-user information for all sufficiently
large thresholds, given the fixed-gain limit and uniform bound. -/
theorem tailSpike_average_strict (J : ℝ → ℝ → ℝ)
    (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : ∀ᵐ s ∂μ₁, 0 ≤ s) (hμ₂ : ∀ᵐ s ∂μ₂, 0 ≤ s)
    {P a : ℝ} (hP : 0 < P) (ha : 0 < a)
    (htest : 0 < ∫ t in Ioi a, (P/(1+P*t)^2)*(μ₂.real (Ioi t)-μ₁.real (Ioi t)))
    (hm : ∀ Δ, Measurable (J Δ))
    (hb : ∀ᶠ Δ : ℝ in atTop, ∀ s ≥ 0, 0 ≤ J Δ s / tailSpikeNormalizer Δ ∧
      J Δ s / tailSpikeNormalizer Δ ≤ (1+P*a)⁻¹+1)
    (hlim : ∀ s ≥ 0, Tendsto (fun Δ => J Δ s / tailSpikeNormalizer Δ) atTop
      (𝓝 (max ((1+P*a)⁻¹-(1+P*s)⁻¹) 0))) :
    ∀ᶠ Δ : ℝ in atTop, (∫ s, J Δ s ∂μ₁) < ∫ s, J Δ s ∂μ₂ := by
  have hs := (tail_spike_survival_iff μ₁ μ₂ hμ₁ hμ₂ hP ha.le).mpr htest
  have h₁ := tailSpike_average_limit J μ₁ hμ₁ P a hm hb hlim
  have h₂ := tailSpike_average_limit J μ₂ hμ₂ P a hm hb hlim
  filter_upwards [h₁.eventually_lt h₂ hs, eventually_gt_atTop (0 : ℝ)] with Δ hΔ hpos
  exact (div_lt_div_iff_of_pos_right (tailSpikeNormalizer_pos hpos)).mp hΔ

/-- An auxiliary with higher information at receiver 2 furnishes a
positive weak-user rate on the circular Gaussian single-letter sum face. -/
theorem circular_auxiliary_sumFace {U : Type*} [MeasurableSpace U]
    (ν : Measure U) [IsProbabilityMeasure ν] (κ : Kernel U ℂ) [IsMarkovKernel κ]
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ : Integrable id (μ₁.map (fun h : ℂ => ‖h‖^2))) (P : ℝ≥0)
    (hP : κ ∘ₘ ν = circularPowerInput P)
    (hcmp : fadingAuxiliaryInformation μ₂ ((κ ∘ₘ ν).map (fun x => (x,x))) ≤
      fadingAuxiliaryInformation μ₁ ((κ ∘ₘ ν).map (fun x => (x,x))))
    (hstrict : fadingAuxiliaryInformation μ₁ (ν ⊗ₘ κ) <
      fadingAuxiliaryInformation μ₂ (ν ⊗ₘ κ)) :
    ∃ R₁ R₂ : ℝ, 0 ≤ R₁ ∧ 0 < R₂ ∧
      R₂ = (fadingAuxiliaryInformation μ₂ (ν ⊗ₘ κ)).toReal ∧
      R₁+R₂ = (∫ s, Real.log (1+s*(P : ℝ)) ∂μ₁.map (fun h : ℂ => ‖h‖^2)) ∧
      ENNReal.ofReal R₂ ≤ fadingAuxiliaryInformation μ₂ (ν ⊗ₘ κ) ∧
      ENNReal.ofReal (R₁+R₂) ≤
        fadingAuxiliaryInformation μ₁ ((κ ∘ₘ ν).map (fun x => (x,x))) ∧
      ENNReal.ofReal (R₁+R₂) ≤
        fadingConditionalInformation μ₁ ν κ + fadingAuxiliaryInformation μ₂ (ν ⊗ₘ κ) := by
  let C := ∫ s, Real.log (1+s*(P : ℝ)) ∂μ₁.map (fun h : ℂ => ‖h‖^2)
  let B₂ := fadingAuxiliaryInformation μ₂ (ν ⊗ₘ κ)
  have hC : 0 ≤ C := by
    apply integral_nonneg_of_ae
    have hm : Measurable (fun h : ℂ => ‖h‖^2) := by fun_prop
    have h₀ : ∀ᵐ s ∂μ₁.map (fun h : ℂ => ‖h‖^2), 0 ≤ s :=
      (ae_map_iff hm.aemeasurable measurableSet_Ici).mpr (.of_forall fun h => sq_nonneg ‖h‖)
    filter_upwards [h₀] with s hs
    exact Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg hs P.property))
  have he : fadingAuxiliaryInformation μ₁ ((κ ∘ₘ ν).map (fun x => (x,x))) =
      ENNReal.ofReal C := by
    rw [hP, circularPowerInput_coherent P μ₁ hμ]
  have hB : B₂ ≤ ENNReal.ofReal C := by
    rw [fading_information_chain μ₂ ν κ, he] at hcmp
    exact le_self_add.trans hcmp
  have hfin : B₂ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hB
  have hb : 0 < B₂ := bot_le.trans_lt hstrict
  have hrate := ENNReal.toReal_mono ENNReal.ofReal_ne_top hB
  rw [ENNReal.toReal_ofReal hC] at hrate
  refine ⟨C-B₂.toReal, B₂.toReal, sub_nonneg.mpr hrate,
    ENNReal.toReal_pos hb.ne' hfin, rfl, sub_add_cancel _ _, ?_, ?_, ?_⟩
  · exact (ENNReal.ofReal_toReal hfin).le
  · rw [sub_add_cancel]
    exact he.symm.le
  · rw [sub_add_cancel, ← he, fading_information_chain μ₁ ν κ, add_comm]
    exact add_le_add le_rfl hstrict.le

open Lean in
run_cmd do
  for result in #[``tailSpikeNormalizer_pos, ``tailSpike_average_limit, ``tailSpike_average_strict,
      ``circular_auxiliary_sumFace] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
