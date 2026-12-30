import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianEntropyFloor
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockSmoothingEnergy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ScaledGaussianEntropy

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

/-- A linear upper bound for the entropy of a centered nondegenerate
isotropic Gaussian; valid also in dimension zero. -/
theorem vectorGaussian_entropy_ceiling {d : ℕ} (v : ℝ≥0) (hv : v ≠ 0) :
    canonicalDensityEntropy volume (vectorGaussian (0 : Fin d → ℝ) v) ≤
      (d : ℝ) * (Real.log (2*Real.pi) / 2 + (v : ℝ)/2) := by
  let g := vectorGaussianPDF (0 : Fin d → ℝ) v
  have hg : Measurable g := by unfold g vectorGaussianPDF; fun_prop
  have hg0 (x) : 0 ≤ g x := by unfold g vectorGaussianPDF; exact Finset.prod_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _)
  have hm := varianceGaussian_coordinate_sq_integrable (n := d) v
  have he : (∫ x, ∑ i, (x i)^2 ∂vectorGaussian (0 : Fin d → ℝ) v) = (d : ℝ)*(v : ℝ) := by
    rw [integral_finsetSum _ (fun i _ => hm i)]
    simp [vectorGaussian_coordinate_sq_integral]
  have hh := canonical_scaled_gaussian_entropy (vectorGaussian (0 : Fin d → ℝ) v) g hg hg0
    (gaussianDensityCeiling d v) (gaussianDensityCeiling_pos d v hv)
    (fun x => vectorGaussianPDF_variance_le v 0 x) (vectorGaussian_eq_withDensity _ hv)
    1 ((d : ℝ)*(v : ℝ)) (by norm_num) (by positivity) hm (by rw [he]; simp)
  simp only [Real.log_one, mul_zero, zero_add] at hh
  nlinarith [hh]

/-- The same entropy bound for independent time blocks. -/
theorem blockGaussian_entropy_ceiling {n r : ℕ} (v : ℝ≥0) (hv : v ≠ 0) :
    canonicalDensityEntropy (Measure.pi (fun _ : Fin n => (volume : Measure (Fin r → ℝ))))
      (Measure.pi (fun _ : Fin n => vectorGaussian (0 : Fin r → ℝ) v)) ≤
      (n : ℝ) * ((r : ℝ) * (Real.log (2*Real.pi) / 2 + (v : ℝ)/2)) := by
  have hh := vectorGaussian_entropy_ceiling (d := n*r) v hv
  have he := canonicalDensityEntropy_map_equiv (volume : Measure (Fin (n*r) → ℝ))
    (vectorGaussian (0 : Fin (n*r) → ℝ) v) (blockUnflatten n r)
  rw [blockUnflatten_volume,blockUnflatten_gaussian] at he
  rw [he]
  convert hh using 1 <;> push_cast <;> ring

open Lean in
run_cmd do
  for decl in #[``vectorGaussian_entropy_ceiling, ``blockGaussian_entropy_ceiling] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
