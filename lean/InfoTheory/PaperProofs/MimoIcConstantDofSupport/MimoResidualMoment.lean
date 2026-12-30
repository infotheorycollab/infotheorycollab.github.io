import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoReservedSmoothing
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianLinearMoment

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Matrix
open scoped ENNReal NNReal BigOperators

theorem mimoResidualOutputLaw_moments {N n : ℕ}
    (B : Matrix (Fin (mimoQuadratureCount N)) (Fin (mimoQuadratureCount N)) ℝ)
    (t : Fin n) (i : Fin (mimoQuadratureCount N)) :
    Integrable (fun x => (x t i)^2) (mimoResidualOutputLaw (n := n) B) := by
  let L : (Fin (mimoQuadratureCount N) → ℝ) →ₗ[ℝ] (Fin (mimoQuadratureCount N) → ℝ) :=
    (Real.sqrt 2)⁻¹ • Matrix.toLin' B
  have hm : Measurable (fun z : Fin n → Fin (mimoQuadratureCount N) → ℝ => fun t i =>
      (Real.sqrt 2)⁻¹ * ∑ y, z t y * B i y) := by fun_prop
  unfold mimoResidualOutputLaw
  apply (integrable_map_measure (show AEStronglyMeasurable
    (fun x : Fin n → Fin (mimoQuadratureCount N) → ℝ => (x t i)^2) _ from
      (show Measurable (fun x : Fin n → Fin (mimoQuadratureCount N) → ℝ => (x t i)^2) by fun_prop).aestronglyMeasurable) hm.aemeasurable).2
  have hi := vectorGaussian_linear_coordinate_sq_integrable (n := mimoQuadratureCount N) 1 L i
  have hv : (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin (mimoQuadratureCount N) => gaussianReal 0 1))).map (fun z => z t) =
      vectorGaussian (0 : Fin (mimoQuadratureCount N) → ℝ) 1 := by
    rw [Measure.pi_map_eval]
    simp [vectorGaussian]
  rw [← hv] at hi
  have hmL : Measurable (fun x : Fin (mimoQuadratureCount N) → ℝ => (L x i)^2) := by fun_prop
  have he : Integrable (fun z : Fin n → Fin (mimoQuadratureCount N) → ℝ => (L (z t) i)^2)
      (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin (mimoQuadratureCount N) => gaussianReal 0 1))) :=
    (integrable_map_measure hmL.aestronglyMeasurable (measurable_pi_apply t).aemeasurable).1 hi
  convert he using 1
  funext z
  simp only [Function.comp_apply, L, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.toLin'_apply, Matrix.mulVec, dotProduct, mul_comm]

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``mimoResidualOutputLaw_moments).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "mimoResidualOutputLaw_moments depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
