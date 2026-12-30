import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.MeshAverage

/-! Lemma 3(2) with the exact perturbation cost for either receiver,
applied to the truncated input or to any other finite-power input. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {U : Type*} [MeasurableSpace U]

theorem fading_conditional_mesh (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (ν : Measure U) [IsProbabilityMeasure ν]
    (κ : Kernel U ℂ) [IsMarkovKernel κ]
    (hi : Integrable id (μ.map (fun g => ‖g‖^2)))
    (hv : Integrable (fun x => ‖x‖^2) (κ ∘ₘ ν))
    {A η : ℝ} (ha : (∫ s, s ∂μ.map (fun g => ‖g‖^2)) ≤ A)
    (ha₀ : 0 ≤ A) (hη : 0 < η) (hη' : η < 1) :
    |(fadingConditionalInformation μ ν κ).toReal -
      (fadingConditionalInformation μ ν (κ.map (fadingMeshRound η))).toReal| ≤
      -Real.log (1-η) + Real.log (1+A*η) := by
  let B := ENNReal.ofReal (-Real.log (1-η) + Real.log (1+A*η))
  let I := fun u => fadingAuxiliaryInformation μ ((κ u).map (fun x => (x,x)))
  let J := fun u => fadingAuxiliaryInformation μ (((κ.map (fadingMeshRound η)) u).map (fun x => (x,x)))
  have hs : ∀ᵐ u ∂ν, I u ≤ J u + B ∧ J u ≤ I u + B := by
    filter_upwards [((Measure.integrable_comp_iff hv.1).mp hv).1] with u hu
    unfold J
    rw [Kernel.map_apply _ (fadingMeshRound_measurable η)]
    exact mesh_coherent_both hImmse μ (κ u) hi hu ha hη hη'
  have h₁ := lintegral_mono_ae (f := I) (g := fun u => J u + B) (hs.mono fun _ h => h.1)
  have h₂ := lintegral_mono_ae (f := J) (g := fun u => I u + B) (hs.mono fun _ h => h.2)
  rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one] at h₁ h₂
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (fading_conditional_log_bound hImmse μ ν κ hi hv ha ha₀ le_rfl)
  have hfin' := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin,ENNReal.ofReal_ne_top⟩) h₂
  exact fading_information_difference_nats hfin hfin'
    (add_nonneg (neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr hη'.le) (sub_le_self 1 hη.le)))
      (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))) ⟨h₁,h₂⟩

theorem fading_marginal_mesh (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hi : Integrable id (μ.map (fun g => ‖g‖^2)))
    (hv : Integrable (fun x => ‖x‖^2) ν)
    {A η : ℝ} (ha : (∫ s, s ∂μ.map (fun g => ‖g‖^2)) ≤ A)
    (ha₀ : 0 ≤ A) (hη : 0 < η) (hη' : η < 1) :
    |(fadingAuxiliaryInformation μ (ν.map (fun x => (x,x)))).toReal -
      (fadingAuxiliaryInformation μ ((ν.map (fadingMeshRound η)).map (fun x => (x,x)))).toReal| ≤
      -Real.log (1-η) + Real.log (1+A*η) := by
  have h := fading_conditional_mesh hImmse μ (Measure.dirac ()) (Kernel.const Unit ν)
    hi (by simpa using hv) ha ha₀ hη hη'
  simpa only [fadingConditionalInformation,lintegral_dirac,
    Kernel.map_apply _ (fadingMeshRound_measurable η),Kernel.const_apply] using h

open Lean in
run_cmd do
  for decl in [``fading_conditional_mesh,``fading_marginal_mesh] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
