import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalShiftBound
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianReferenceBounds

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal NNReal

/-- A translated nondegenerate Gaussian has finite conditional KL whenever
its output coordinate second moments are finite. -/
theorem conditionalTranslate_gaussian_kl_ne_top {Γ : Type*} [MeasurableSpace Γ] {d : ℕ}
    (μ : Measure Γ) [IsProbabilityMeasure μ] (v : ℝ≥0) (hv : v ≠ 0)
    (b : Γ → Fin d → ℝ) (hb : Measurable b)
    (hm : ∀ i, Integrable (fun z => (z.2 i)^2)
      (conditionalTranslate (μ.prod (vectorGaussian (0 : Fin d → ℝ) v)) b)) :
    conditionalReferenceKL (conditionalTranslate (μ.prod (vectorGaussian (0 : Fin d → ℝ) v)) b)
      (vectorGaussian (0 : Fin d → ℝ) 1) ≠ ⊤ := by
  let G := vectorGaussian (0 : Fin d → ℝ) v
  let B := gaussianDensityCeiling d v
  let P := μ.prod G
  let T := conditionalTranslate P b
  have hmap : Measurable (fun z : Γ × (Fin d → ℝ) => (z.1,z.2 + b z.1)) := by fun_prop
  haveI : IsProbabilityMeasure T := (Measure.isProbabilityMeasure_map_iff hmap.aemeasurable).mpr inferInstance
  have hpdf : Measurable (fun x => ENNReal.ofReal (vectorGaussianPDF (0 : Fin d → ℝ) v x)) := by
    apply ENNReal.measurable_ofReal.comp
    unfold vectorGaussianPDF
    fun_prop
  have hdom : P ≤ (P.fst.prod volume).withDensity (fun _ => ENNReal.ofReal B) := by
    dsimp only [P,G]
    rw [Measure.fst_prod, vectorGaussian_eq_withDensity _ hv, prod_withDensity_right hpdf]
    apply withDensity_mono
    filter_upwards [] with z
    exact ENNReal.ofReal_le_ofReal (vectorGaussianPDF_variance_le v 0 z.2)
  exact conditionalReferenceKL_standard_ne_top_of_joint_bound T B (gaussianDensityCeiling_pos d v hv)
    (conditionalTranslate_joint_bound P b hb B hdom) hm

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``conditionalTranslate_gaussian_kl_ne_top).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "conditionalTranslate_gaussian_kl_ne_top depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
