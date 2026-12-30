import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianPhysicalPolygon
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.ReverseLaplace

/-! Under Theorem 6 the second gain is positive and the two gain laws differ. -/

open MeasureTheory ProbabilityTheory Set

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

local notation "σ" => Measure.map (fun g : ℂ => ‖g‖^2)

theorem fading_unbounded_gaussian_face (μ₁ μ₂ : Measure ℂ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hi : Integrable id (σ μ₁))
    (horder : ∀ t > 0, (∫ s, min s t ∂(σ μ₂)) ≤ ∫ s, min s t ∂(σ μ₁))
    (hs₂ : ∀ᵐ s ∂(σ μ₂), 0 < s)
    (hfail : ¬ ∀ u > 0, (∫ s, reverseProbe u s ∂(σ μ₂)) ≤ ∫ s, reverseProbe u s ∂(σ μ₁))
    {P : ℝ} (hP : 0 < P) :
    closure (physicalGaussianMixtures μ₁ μ₂ P) ∩
      {r : ℝ × ℝ | r.1+r.2 = gainLogCapacity (σ μ₁) P} =
        {(gainLogCapacity (σ μ₁) P,0)} := by
  haveI (μ : Measure ℂ) [IsProbabilityMeasure μ] : IsProbabilityMeasure (σ μ) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hn (μ : Measure ℂ) : ∀ᵐ s ∂(σ μ), 0 ≤ s :=
    (ae_map_iff (by fun_prop) measurableSet_Ici).mpr (.of_forall fun _ => sq_nonneg _)
  obtain ⟨hi₂,hle⟩ := integrable_and_mean_of_truncation_order _ _ (hn μ₁) (hn μ₂) hi horder
  have hpos : 0 < ∫ s, s ∂(σ μ₂) := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae (hn μ₂)) ?_
    intro hz
    have he := (integral_eq_zero_iff_of_nonneg_ae (f := id) (hn μ₂) hi₂).mp hz.symm
    obtain ⟨s,h,k⟩ := (hs₂.and he).exists
    exact h.ne' k
  have hne : σ μ₁ ≠ σ μ₂ := by
    intro he
    apply hfail
    intro u hu
    rw [he]
  exact gaussian_physical_closed_face μ₁ μ₂ hi (hpos.trans_le hle) horder hne hP

open Lean in
run_cmd do
  let decl := ``fading_unbounded_gaussian_face
  let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
