import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianComplementFloor
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianShiftKL

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

/-- Gaussian complement entropy bound with conditional KL derived from the
shifted complement's second moments. -/
theorem canonical_gaussian_complement_floor_of_moments {Γ X : Type*} [MeasurableSpace Γ] [MeasurableSpace X]
    {n r : ℕ} (μ : Measure Γ) [IsProbabilityMeasure μ]
    (f : Γ → X) (hf : Measurable f) (b : Γ → Fin (n*r) → ℝ) (hb : Measurable b)
    (η : Measure X) [SigmaFinite η] (Q : Measure X) [IsProbabilityMeasure Q]
    (q : X → ℝ) (hq : Measurable q) (hq0 : ∀ x, 0 < q x)
    (hQ : Q = η.withDensity (fun x => ENNReal.ofReal (q x)))
    (v : ℝ≥0) (hv : v ≠ 0)
    (hT : ∀ i, Integrable (fun z => (z.2 i)^2)
      (conditionalTranslate (μ.prod (vectorGaussian (0 : Fin (n*r) → ℝ) v)) b))
    (hix : Integrable (fun z : X × (Fin (n*r) → ℝ) => -Real.log (q z.1))
      ((conditionalTranslate (μ.prod (vectorGaussian (0 : Fin (n*r) → ℝ) v)) b).map (Prod.map f id)))
    (hiy : Integrable (fun z : X × (Fin (n*r) → ℝ) => -Real.log (vectorGaussianPDF (0 : Fin (n*r) → ℝ) 1 z.2))
      ((conditionalTranslate (μ.prod (vectorGaussian (0 : Fin (n*r) → ℝ) v)) b).map (Prod.map f id)))
    (hpair : klDiv ((conditionalTranslate (μ.prod (vectorGaussian (0 : Fin (n*r) → ℝ) v)) b).map (Prod.map f id))
      (Q.prod (vectorGaussian (0 : Fin (n*r) → ℝ) 1)) ≠ ⊤) :
    let P := (conditionalTranslate (μ.prod (vectorGaussian (0 : Fin (n*r) → ℝ) v)) b).map (Prod.map f id)
    canonicalDensityEntropy η P.fst +
      (n : ℝ) * ((r : ℝ) * (-Real.log ((Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹))) ≤
      canonicalDensityEntropy (η.prod volume) P := by
  exact canonical_gaussian_complement_floor μ f hf b hb η Q q hq hq0 hQ v hv hT
    (conditionalTranslate_gaussian_kl_ne_top μ v hv b hb hT) hix hiy hpair

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``canonical_gaussian_complement_floor_of_moments).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "canonical_gaussian_complement_floor_of_moments depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
