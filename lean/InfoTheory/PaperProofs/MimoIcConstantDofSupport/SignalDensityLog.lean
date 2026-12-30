import InfoTheory.PaperProofs.MimoIcConstantDofSupport.IndependentShiftCanonical
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
/-- Finite Gaussian-reference KL and second moments make the logarithm of
any Lebesgue density integrable under the signal law. -/
theorem signal_log_density_integrable {d : ℕ} (σ : Measure (Fin d → ℝ)) [IsProbabilityMeasure σ]
    (g : (Fin d → ℝ) → ℝ) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hσ : σ = volume.withDensity (fun x => ENNReal.ofReal (g x)))
    (hm : ∀ i, Integrable (fun x => (x i)^2) σ)
    (hk : klDiv σ (vectorGaussian (0 : Fin d → ℝ) 1) ≠ ⊤) :
    Integrable (fun x => Real.log (g x)) σ := by
  let q := vectorGaussianPDF (0 : Fin d → ℝ) 1
  have hq : Measurable q := by unfold q vectorGaussianPDF; fun_prop
  have hq0 (x) : 0 < q x := by
    unfold q vectorGaussianPDF
    exact Finset.prod_pos fun i _ => gaussianPDFReal_pos _ _ _ (by norm_num)
  have hQ : vectorGaussian (0 : Fin d → ℝ) 1 = volume.withDensity (fun x => ENNReal.ofReal (q x)) :=
    vectorGaussian_eq_withDensity _ (by norm_num)
  have hcost : Integrable (fun x => -Real.log (q x)) σ := standard_vector_gaussian_cost_integrable σ hm
  have hi := (reference_density_entropy volume g q hg hq hg0 hq0 σ _ hσ hQ hk hcost).1
  rw [hσ, integrable_withDensity_iff_integrable_smul'
    (show Measurable (fun x => ENNReal.ofReal (g x)) from ENNReal.measurable_ofReal.comp hg)
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  simpa [ENNReal.toReal_ofReal (hg0 _), smul_eq_mul] using hi
open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``signal_log_density_integrable).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "signal_log_density_integrable depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
