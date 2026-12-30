import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.HybridShift
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianCircularEndpoint

/-! Exact information of the Gaussian cloud and the sinusoidal inner layer.
The cloud and sign are independent before the two conditional inputs add. -/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory NNReal ENNReal

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

theorem circularPowerInput_add (V K : ℝ≥0) :
    ((circularPowerInput V).prod (circularPowerInput K)).map (fun z => z.1+z.2) =
      circularPowerInput (V+K) := by
  unfold circularPowerInput
  rw [add_div, ← gaussian_plane_sum, Measure.conv,
    Measure.map_prod_map _ _ planeParts.symm.measurable planeParts.symm.measurable,
    Measure.map_map (by fun_prop) (planeParts.symm.measurable.prodMap planeParts.symm.measurable),
    Measure.map_map planeParts.symm.measurable (by fun_prop)]
  congr 1

noncomputable def hybridAuxiliaryLaw (V : ℝ≥0) (J : Measure (Bool × ℂ)) :=
  (circularPowerInput V).prod J.fst

theorem hybridAuxiliaryLaw_input (V K : ℝ≥0) (J : Measure (Bool × ℂ))
    [IsProbabilityMeasure J] (hJ : J.snd = circularPowerInput K) :
    hybridKernel J.condKernel ∘ₘ hybridAuxiliaryLaw V J = circularPowerInput (V+K) := by
  rw [hybridAuxiliaryLaw,hybridKernel_input,← Measure.snd_compProd,J.disintegrate J.condKernel,
    hJ,circularPowerInput_add]

private theorem finite_chain {x y : ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c)
    (h : ENNReal.ofReal c = x+y) : x.toReal + y.toReal = c ∧ x ≠ ∞ := by
  have hxy : x+y ≠ ∞ := h ▸ ENNReal.ofReal_ne_top
  obtain ⟨hx,hy⟩ := ENNReal.add_ne_top.mp hxy
  exact ⟨by rw [← ENNReal.toReal_add hx hy,← h, ENNReal.toReal_ofReal hc],hx⟩

theorem hybridAuxiliaryLaw_split (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hi : Integrable id (μ.map (fun g => ‖g‖^2))) (V K : ℝ≥0)
    (J : Measure (Bool × ℂ)) [IsProbabilityMeasure J] (hJ : J.snd = circularPowerInput K) :
    let A := fadingAuxiliaryInformation μ (hybridAuxiliaryLaw V J ⊗ₘ hybridKernel J.condKernel)
    A.toReal =
      (∫ s, Real.log (1+s*((V+K:ℝ≥0):ℝ)) ∂μ.map (fun g => ‖g‖^2)) -
      (∫ s, Real.log (1+s*(K:ℝ)) ∂μ.map (fun g => ‖g‖^2)) +
      (fadingAuxiliaryInformation μ J).toReal ∧ A ≠ ∞ := by
  have hn (P : ℝ≥0) : 0 ≤ ∫ s, Real.log (1+s*(P:ℝ)) ∂μ.map (fun g => ‖g‖^2) := by
    have hs : ∀ᵐ s ∂μ.map (fun g => ‖g‖^2), 0 ≤ s :=
      (ae_map_iff (by fun_prop) measurableSet_Ici).mpr (.of_forall fun _ => sq_nonneg _)
    exact integral_nonneg_of_ae (hs.mono fun s h =>
      Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg h P.2)))
  have hx : J.condKernel ∘ₘ J.fst = circularPowerInput K := by
    rw [← Measure.snd_compProd,J.disintegrate J.condKernel,hJ]
  have h := fading_information_chain μ J.fst J.condKernel
  rw [J.disintegrate J.condKernel,hx,circularPowerInput_coherent K μ hi] at h
  have hh := (finite_chain (hn K) h).1
  haveI : IsProbabilityMeasure (hybridAuxiliaryLaw V J) := by unfold hybridAuxiliaryLaw; infer_instance
  have h' := fading_information_chain μ (hybridAuxiliaryLaw V J) (hybridKernel J.condKernel)
  rw [hybridAuxiliaryLaw_input V K J hJ,circularPowerInput_coherent _ μ hi] at h'
  obtain ⟨he,hne⟩ := finite_chain (hn (V+K)) h'
  unfold hybridAuxiliaryLaw at he
  rw [hybridKernel_conditional] at he
  refine ⟨?_,hne⟩
  dsimp only [hybridAuxiliaryLaw]
  linarith only [he,hh]

open Lean in
run_cmd do
  for decl in [``circularPowerInput_add, ``hybridAuxiliaryLaw, ``hybridAuxiliaryLaw_input,
      ``hybridAuxiliaryLaw_split] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
