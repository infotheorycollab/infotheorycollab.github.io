import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianCurvatureIdentity

open MeasureTheory Set
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- Exact scalar Gaussian cloud curvature representation, including ν=0. -/
theorem gaussian_cloud_scalar_curvature {L ν s : ℝ} (hν : 0 ≤ ν) (hνL : ν ≤ L) (hs : 0 ≤ s) :
    (∫ t in Ioi (0 : ℝ), min s t * ((L^2/(1+L*t)^2 - ν^2/(1+ν*t)^2)/2)) =
      (Real.log (1+L*s) - Real.log (1+ν*s))/2 := by
  have hL : 0 ≤ L := hν.trans hνL
  obtain ⟨hIL,hLeq⟩ := gaussian_log_min_curvature hL hs
  obtain ⟨hIν,hνeq⟩ := gaussian_log_min_curvature hν hs
  have he (t : ℝ) : min s t * ((L^2/(1+L*t)^2 - ν^2/(1+ν*t)^2)/2) =
      (min s t * (L^2/(1+L*t)^2) - min s t * (ν^2/(1+ν*t)^2))/2 := by ring
  simp_rw [he, integral_div, integral_sub hIL hIν, hLeq, hνeq]

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``gaussian_cloud_scalar_curvature).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "gaussian_cloud_scalar_curvature depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.FadingBcStochasticOrders
