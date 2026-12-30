import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.SineScalarBounds
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.TailSpikeComplexReduction

/-! The real sine gate in the physical circular coherent channel. -/

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

noncomputable def sineAuxiliary (ε u : ℝ) (K : ℝ≥0) :=
  circularAuxInput K (sineInput ε (Real.sqrt (u*K)))

theorem sineAuxiliary_probability {ε : ℝ} (he : ε ∈ Icc (0:ℝ) 1) (u : ℝ) (K : ℝ≥0) :
    IsProbabilityMeasure (sineAuxiliary ε u K) := by
  haveI := sineInput_probability he (Real.sqrt (u*K))
  unfold sineAuxiliary
  infer_instance

theorem sineAuxiliary_snd {ε : ℝ} (he : ε ∈ Icc (0:ℝ) 1) (u : ℝ) (K : ℝ≥0) :
    (sineAuxiliary ε u K).snd = circularPowerInput K := by
  haveI := sineInput_probability he (Real.sqrt (u*K))
  exact circularAuxInput_snd K _ (sineInput_snd he _)

private theorem scale_sineMoment (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {u : ℝ} (hu : 0 < u) (K : ℝ≥0) {c : ℝ} (hc : 0 ≤ c) :
    ENNReal.ofReal (c * ∫ s, sineMoment u K s ∂μ.map (fun g => ‖g‖^2)) =
      ∫⁻ g, ENNReal.ofReal (c * sineMoment u K (‖g‖^2)) ∂μ := by
  let σ := μ.map (fun g => ‖g‖^2)
  have hg : Measurable (fun g : ℂ => ‖g‖^2) := by fun_prop
  haveI : IsProbabilityMeasure σ := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr
    inferInstance
  have hs : ∀ᵐ s ∂σ, 0 ≤ s := (ae_map_iff hg.aemeasurable measurableSet_Ici).mpr
    (ae_of_all _ fun g => sq_nonneg _)
  have hi := (sineMoment_integrable σ hs hu K.2).const_mul c
  have hn : ∀ᵐ s ∂σ, 0 ≤ c * sineMoment u K s :=
    hs.mono fun s h => mul_nonneg hc (sineMoment_bounds hu K.2 h).1
  rw [← integral_const_mul]
  exact (ofReal_integral_eq_lintegral_ofReal hi hn).trans
    (lintegral_map (μ := μ) (f := fun s => ENNReal.ofReal (c * sineMoment u K s))
      (by unfold sineMoment; fun_prop) hg)

theorem sineAuxiliary_information (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {u ε : ℝ} (hu : 0 < u) (he : 0 ≤ ε) (he' : ε < 1) (K : ℝ≥0) :
    ENNReal.ofReal (ε^2/4 * ∫ s, sineMoment u K s ∂μ.map (fun g => ‖g‖^2)) ≤
      fadingAuxiliaryInformation μ (sineAuxiliary ε u K) ∧
    fadingAuxiliaryInformation μ (sineAuxiliary ε u K) ≤
      ENNReal.ofReal (ε^2/(4*(1-ε^2)) * ∫ s, sineMoment u K s ∂μ.map (fun g => ‖g‖^2)) := by
  have hd : 0 < 1-ε^2 := by nlinarith
  have he₀ : ε ∈ Icc (0:ℝ) 1 := ⟨he,he'.le⟩
  haveI := sineAuxiliary_probability he₀ u K
  haveI := sineInput_probability he₀ (Real.sqrt (u*K))
  have h (g : ℂ) := sineReceiver_information_bounds he he'
    (Real.sq_sqrt (show 0 ≤ u*K by positivity))
    (show (‖g‖*Real.sqrt K)^2 = ‖g‖^2*(K:ℝ) by rw [mul_pow,Real.sq_sqrt (show 0 ≤ (K:ℝ) from K.2)])
  rw [scale_sineMoment μ hu K (show 0 ≤ ε^2/4 by positivity),
    scale_sineMoment μ hu K (show 0 ≤ ε^2/(4*(1-ε^2)) by positivity),
    fadingAuxiliaryInformation_eq_lintegral]
  constructor
  · apply lintegral_mono
    intro g
    dsimp only [sineAuxiliary]
    rw [circularAuxInput_fixedGain K (sineInput ε (Real.sqrt (u*K))) g]
    exact (h g).1
  · apply lintegral_mono
    intro g
    dsimp only [sineAuxiliary]
    rw [circularAuxInput_fixedGain K (sineInput ε (Real.sqrt (u*K))) g]
    exact (h g).2

open Lean in
run_cmd do
  for decl in [``sineAuxiliary,``sineAuxiliary_probability,``sineAuxiliary_snd,
      ``sineAuxiliary_information] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
