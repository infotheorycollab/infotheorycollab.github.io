import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.FiniteInputContinuity
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.PosteriorRefinement

/-! The barycenter coordinates are the physical input probabilities and
the two conditional mutual informations in nats. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {U : Type*} [MeasurableSpace U]

theorem fadingFiniteLaw_singleton (M : Finset ℂ) {p : M → ℝ} (hp : p ∈ stdSimplex ℝ M) (j : M) :
    (fadingFiniteLaw M p).real {(j:ℂ)} = p j := by
  classical
  rw [measureReal_def,fadingFiniteLaw_apply,Finset.sum_eq_single j]
  · simp [ENNReal.toReal_ofReal (hp.1 j)]
  · intro i _ hne
    have hn : (i:ℂ) ≠ (j:ℂ) := fun he => hne (Subtype.ext he)
    simp [Measure.dirac_apply,hn]
  · simp

theorem fadingFiniteLaw_input_average (ν : Measure U) [IsProbabilityMeasure ν]
    (κ : Kernel U ℂ) [IsMarkovKernel κ] (x : ℂ) :
    (κ ∘ₘ ν).real {x} = ∫ u, (κ u).real {x} ∂ν := by
  have hm := (κ.measurable_coe (measurableSet_singleton x)).ennreal_toReal
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => measureReal_nonneg)
    hm.aestronglyMeasurable,measureReal_def,
    Measure.bind_apply (measurableSet_singleton x) κ.aemeasurable]
  simp only [ofReal_measureReal (measure_ne_top _ _)]

theorem fadingFiniteLaw_information_average (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (hi : Integrable id (μ.map (fun g => ‖g‖^2)))
    (ν : Measure U) [IsProbabilityMeasure ν] (κ : Kernel U ℂ) [IsMarkovKernel κ]
    (M : Finset ℂ) {L : ℝ} (hL : ∀ i : M, ‖(i:ℂ)‖ ≤ L)
    {p : U → M → ℝ}
    (hp : ∀ᵐ u ∂ν, p u ∈ stdSimplex ℝ M ∧ fadingFiniteLaw M (p u) = κ u) :
    (fadingConditionalInformation μ ν κ).toReal =
      ∫ u, finiteInputNats μ M (p u) ∂ν := by
  let F := fun u => fadingAuxiliaryInformation μ ((κ u).map (fun x => (x,x)))
  have he : (fun u => finiteInputNats μ M (p u)) =ᵐ[ν] (fun u => (F u).toReal) := by
    filter_upwards [hp] with u hu
    rw [finiteInputNats,hu.2]
  rw [integral_congr_ae he,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
      (measurable_fading_symbol_information μ κ).ennreal_toReal.aestronglyMeasurable]
  apply congrArg ENNReal.toReal
  apply lintegral_congr_ae
  filter_upwards [hp] with u hu
  have hv := (fadingFiniteLaw_power M hu.1 hL).1
  rw [hu.2] at hv
  exact (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (fading_information_log_mean hImmse μ (κ u) hi hv le_rfl))).symm

open Lean in
run_cmd do
  for decl in [``fadingFiniteLaw_singleton,``fadingFiniteLaw_input_average,
      ``fadingFiniteLaw_information_average] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
