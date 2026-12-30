import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoResidualSmoothing

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Matrix
open scoped ENNReal NNReal BigOperators MatrixOrder Matrix.Norms.L2Operator

/-- Removing the independent residual Gaussian cannot decrease the interference
entropy. All moment and KL conditions follow from the actual finite code. -/
theorem mimoResidual_entropy_lower_finite {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) (δ : ℝ) (hδ : 0 ≤ δ)
    (hpsd : (0 : Matrix (Fin (mimoQuadratureCount N)) (Fin (mimoQuadratureCount N)) ℝ) ≤
      ((1/2 : ℝ) • 1) - (δ • physicalNoiseMatrix (mimoCrossPackedMap H j)) *
        (δ • physicalNoiseMatrix (mimoCrossPackedMap H j))ᵀ) :
    canonicalDensityEntropy (Measure.pi (fun _ : Fin n => (volume : Measure (Fin (mimoQuadratureCount N) → ℝ))))
      (mimoReservedCrossLaw code H j δ) ≤
    canonicalDensityEntropy (Measure.pi (fun _ : Fin n => (volume : Measure (Fin (mimoQuadratureCount N) → ℝ))))
      (mimoNoisyInterferenceLaw code H j) := by
  obtain ⟨B,hB⟩ := mimoNoisyInterferenceLaw_residual code H j δ hδ hpsd
  have hm : ∀ t i, Integrable (fun z => (z.2 t i)^2) (mimoSmoothedCrossJoint code H j δ) := by
    intro t i
    unfold mimoSmoothedCrossJoint
    apply (integrable_map_measure (show AEStronglyMeasurable
      (fun z : Unit × (Fin n → Fin (mimoQuadratureCount N) → ℝ) => (z.2 t i)^2) _ from
        (show Measurable (fun z : Unit × (Fin n → Fin (mimoQuadratureCount N) → ℝ) => (z.2 t i)^2) by fun_prop).aestronglyMeasurable)
      (by fun_prop : Measurable (fun x : Fin n → Fin (mimoQuadratureCount N) → ℝ => ((),x))).aemeasurable).2
    exact mimoSmoothedCrossLaw_moments code H j δ hδ t i
  have hr : ∀ t i, Integrable (fun z => (z.2 t i)^2) (mimoResidualCleanJoint code H j δ B) :=
    fun t i => mimoResidualCleanJoint_moments code H j δ hδ B t i
  have hv : (1/4 : ℝ≥0) ≠ 0 := by norm_num
  have hbase := smoothedBlock_flat_marginal_bounds (mimoSmoothedCrossJoint code H j δ) (1/4) hv hm
  rw [← mimoReservedCrossLaw_eq_smoothed code H j δ] at hbase
  have hT := smoothedBlock_flat_moments (mimoResidualCleanJoint code H j δ B) (1/4) hr
  have hKT := smoothedBlock_flat_conditionalKL (mimoResidualCleanJoint code H j δ B) (1/4) hv hr
  rw [← mimoResidualShift_eq_smoothed code H j δ B] at hT hKT
  exact mimoResidual_entropy_lower code H j δ B hB hbase.1 hT hbase.2 hKT

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``mimoResidual_entropy_lower_finite).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "mimoResidual_entropy_lower_finite depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
