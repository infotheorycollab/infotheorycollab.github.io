import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianProjectionUniform
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ProjectedShiftMonotonicity
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReverseShiftFiniteCanonical
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal
/-- Projected signal entropy is bounded by full smoothed entropy plus a uniform per-time constant. -/
theorem gaussian_projected_signal_uniform {Γ : Type*} [MeasurableSpace Γ] [StandardBorelSpace Γ]
    {n d r : ℕ} (μ : Measure Γ) [IsProbabilityMeasure μ]
    (v : ℝ≥0) (hv : v ≠ 0)
    (b : Γ → Fin (n*d) → ℝ) (hb : Measurable b)
    (L : (Fin (n*d) → ℝ) →ₗ[ℝ] (Fin (n*r) → ℝ))
    (hpush : (vectorGaussian (0 : Fin (n*d) → ℝ) v).map L = vectorGaussian (0 : Fin (n*r) → ℝ) v)
    (hT : ∀ i, Integrable (fun z => (z.2 i)^2)
      (conditionalTranslate (μ.prod (vectorGaussian (0 : Fin (n*d) → ℝ) v)) b))
    (hTp : ∀ i, Integrable (fun z => (z.2 i)^2)
      (conditionalTranslate (μ.prod (vectorGaussian (0 : Fin (n*r) → ℝ) v)) (fun γ => L (b γ))))
    (hm : ∀ i, Integrable (fun x => (x i)^2) (μ.map (fun γ => L (b γ))))
    (hk : klDiv (μ.map (fun γ => L (b γ))) (vectorGaussian (0 : Fin (n*r) → ℝ) 1) ≠ ⊤)
    (hrm : ∀ i, Integrable (fun z => (z.2 i)^2)
      (conditionalTranslate ((vectorGaussian (0 : Fin (n*r) → ℝ) v).prod (μ.map (fun γ => L (b γ)))) id)) :
    canonicalDensityEntropy volume (μ.map (fun γ => L (b γ))) ≤
      canonicalDensityEntropy volume (conditionalTranslate (μ.prod (vectorGaussian (0 : Fin (n*d) → ℝ) v)) b).snd +
      (n : ℝ) * ((r : ℝ)*(Real.log (2*Real.pi)/2 + (v : ℝ)/2) -
        (d : ℝ)*(-Real.log ((Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹))) := by
  have hL : Measurable L := L.continuous_of_finiteDimensional.measurable
  haveI : IsProbabilityMeasure (μ.map (fun γ => L (b γ))) :=
    (Measure.isProbabilityMeasure_map_iff (hL.comp hb).aemeasurable).mpr inferInstance
  have hrev := conditionalTranslate_finite_kl_ne_top (vectorGaussian (0 : Fin (n*r) → ℝ) v)
    (μ.map (fun γ => L (b γ))) id measurable_id hm hk hrm
  have hmon := independent_shift_signal_entropy_le μ (vectorGaussian (0 : Fin (n*r) → ℝ) v)
    (fun γ => L (b γ)) (hL.comp hb) hm hk hrm hrev
  exact hmon.trans (gaussian_projected_shift_uniform μ v hv b hb L hpush hT hTp)
open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``gaussian_projected_signal_uniform).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "gaussian_projected_signal_uniform depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
