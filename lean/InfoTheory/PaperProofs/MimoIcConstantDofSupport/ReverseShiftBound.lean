import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianShiftKL
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
/-- A random shift of a bounded-density signal has finite conditional Gaussian
reference KL whenever the shifted signal has finite second moments. -/
theorem conditionalTranslate_bounded_signal_kl_ne_top {Γ : Type*} [MeasurableSpace Γ] {d : ℕ}
    (μ : Measure Γ) [IsProbabilityMeasure μ]
    (σ : Measure (Fin d → ℝ)) [IsProbabilityMeasure σ]
    (b : Γ → Fin d → ℝ) (hb : Measurable b)
    (B : ℝ) (hB : 0 < B)
    (hdom : σ ≤ volume.withDensity (fun _ => ENNReal.ofReal B))
    (hm : ∀ i, Integrable (fun z => (z.2 i)^2) (conditionalTranslate (μ.prod σ) b)) :
    conditionalReferenceKL (conditionalTranslate (μ.prod σ) b)
      (vectorGaussian (0 : Fin d → ℝ) 1) ≠ ⊤ := by
  let P := μ.prod σ
  let T := conditionalTranslate P b
  have hmap : Measurable (fun z : Γ × (Fin d → ℝ) => (z.1,z.2 + b z.1)) := by fun_prop
  haveI : IsProbabilityMeasure T := (Measure.isProbabilityMeasure_map_iff hmap.aemeasurable).mpr inferInstance
  have hp : P ≤ (P.fst.prod volume).withDensity (fun _ => ENNReal.ofReal B) := by
    dsimp only [P]
    rw [Measure.fst_prod, ← prod_withDensity_right measurable_const]
    exact Measure.prod_mono le_rfl hdom
  exact conditionalReferenceKL_standard_ne_top_of_joint_bound T B hB
    (conditionalTranslate_joint_bound P b hb B hp) hm
open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``conditionalTranslate_bounded_signal_kl_ne_top).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "conditionalTranslate_bounded_signal_kl_ne_top depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
