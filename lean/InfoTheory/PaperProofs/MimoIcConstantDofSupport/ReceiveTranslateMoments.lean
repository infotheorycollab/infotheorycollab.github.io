import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiveFlatMoments
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianLinearMoment
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalTranslation
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped Classical ENNReal NNReal
set_option maxHeartbeats 1600000

theorem conditionalTranslate_gaussian_moments {d r : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (v : ℝ≥0) (L : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    (hm : ∀ i, Integrable (fun x => (x i)^2) μ) :
    ∀ i, Integrable (fun z => (z.2 i)^2)
      (conditionalTranslate (μ.prod (vectorGaussian (0 : Fin r → ℝ) v)) L) := by
  intro i
  let G := vectorGaussian (0 : Fin r → ℝ) v
  have hL : Measurable L := L.toContinuousLinearMap.measurable
  unfold conditionalTranslate
  apply (integrable_map_measure (g := fun p : (Fin d → ℝ) × (Fin r → ℝ) => (p.2 i)^2)
    (by fun_prop) (show AEMeasurable (fun z : (Fin d → ℝ) × (Fin r → ℝ) => (z.1,z.2+L z.1)) _ from
      (measurable_fst.prodMk (measurable_snd.add (hL.comp measurable_fst))).aemeasurable)).2
  change Integrable (fun z : (Fin d → ℝ) × (Fin r → ℝ) => (z.2 i + L z.1 i)^2) (μ.prod G)
  have ha := ((linearMap_coordinate_sq_integrable μ L hm i).comp_fst G).const_mul 2
  have hb := ((varianceGaussian_coordinate_sq_integrable v i).comp_snd μ).const_mul 2
  have hc := ha.add hb
  apply hc.mono' (by fun_prop)
  filter_upwards [] with z
  change |(z.2 i + L z.1 i)^2| ≤ 2*(L z.1 i)^2 + 2*(z.2 i)^2
  rw [abs_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (z.2 i - L z.1 i)]

open Lean in
run_cmd do
  for decl in #[``conditionalTranslate_gaussian_moments] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
