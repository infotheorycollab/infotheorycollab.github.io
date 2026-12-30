import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianGainContinuity

open MeasureTheory Set
open scoped Topology NNReal
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- Expected Gaussian log capacity is continuous on nonnegative power. -/
theorem gaussian_gain_capacity_continuousOn (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (hpos : ∀ᵐ s ∂μ, 0 ≤ s) :
    ContinuousOn (fun p : ℝ => ∫ s, Real.log (1+s*p) ∂μ) (Set.Ici 0) := by
  have hm : 0 ≤ ∫ s, s ∂μ := integral_nonneg_of_ae hpos
  apply LipschitzOnWith.continuousOn (K := ⟨∫ s, s ∂μ, hm⟩)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.dist_eq, Real.dist_eq]
  exact gaussian_gain_capacity_lipschitz μ hμ hpos hx hy

/-- Continuity of the expected two-eigenvalue Gaussian cloud log ratio on
the nonnegative parameter space, before any determinant-law identification. -/
theorem gaussian_cloud_eigenvalue_continuous (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (hpos : ∀ᵐ s ∂μ, 0 ≤ s) :
    Continuous (fun x : Fin 4 → ℝ≥0 =>
      ((∫ s, Real.log (1+s*(x 0 : ℝ)) ∂μ) +
       (∫ s, Real.log (1+s*(x 1 : ℝ)) ∂μ) -
       (∫ s, Real.log (1+s*(x 2 : ℝ)) ∂μ) -
       (∫ s, Real.log (1+s*(x 3 : ℝ)) ∂μ))/2) := by
  have hc := gaussian_gain_capacity_continuousOn μ hμ hpos
  have hc' (i : Fin 4) : Continuous (fun x : Fin 4 → ℝ≥0 =>
      ∫ s, Real.log (1+s*(x i : ℝ)) ∂μ) := by
    apply ContinuousOn.comp_continuous hc
    · exact continuous_subtype_val.comp (continuous_apply i)
    · intro x
      exact (x i).property
  exact (((hc' 0).add (hc' 1)).sub (hc' 2) |>.sub (hc' 3)).div_const 2

open Lean in
run_cmd do
  for decl in #[``gaussian_gain_capacity_continuousOn, ``gaussian_cloud_eigenvalue_continuous] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.FadingBcStochasticOrders
