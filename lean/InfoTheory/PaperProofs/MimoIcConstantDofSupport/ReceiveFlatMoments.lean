import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoResidualEntropyFinite
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped Classical ENNReal NNReal
set_option maxHeartbeats 1600000

theorem mimoSmoothedCross_flat_moments {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) (δ : ℝ) (hδ : 0 ≤ δ) :
    ∀ i, Integrable (fun x => (x i)^2)
      ((mimoSmoothedCrossLaw code H j δ).map (blockUnflatten n (mimoQuadratureCount N)).symm) := by
  intro i
  apply (integrable_map_measure (show AEStronglyMeasurable
    (fun z : Fin (n*mimoQuadratureCount N) → ℝ => (z i)^2) _ from
      (show Measurable (fun z : Fin (n*mimoQuadratureCount N) → ℝ => (z i)^2) by fun_prop).aestronglyMeasurable)
    (blockUnflatten n (mimoQuadratureCount N)).symm.measurable.aemeasurable).2
  simpa only [Function.comp_def, blockFlatten_apply] using
    mimoSmoothedCrossLaw_moments code H j δ hδ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

theorem mimoReservedCross_flat_bounds {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) (δ : ℝ) (hδ : 0 ≤ δ) :
    (∀ i, Integrable (fun x => (x i)^2)
      ((mimoReservedCrossLaw code H j δ).map (blockUnflatten n (mimoQuadratureCount N)).symm)) ∧
    klDiv ((mimoReservedCrossLaw code H j δ).map (blockUnflatten n (mimoQuadratureCount N)).symm)
      (vectorGaussian (0 : Fin (n*mimoQuadratureCount N) → ℝ) 1) ≠ ⊤ := by
  have hm : ∀ t i, Integrable (fun z => (z.2 t i)^2) (mimoSmoothedCrossJoint code H j δ) := by
    intro t i
    unfold mimoSmoothedCrossJoint
    apply (integrable_map_measure (show AEStronglyMeasurable
      (fun z : Unit × (Fin n → Fin (mimoQuadratureCount N) → ℝ) => (z.2 t i)^2) _ from
        (show Measurable (fun z : Unit × (Fin n → Fin (mimoQuadratureCount N) → ℝ) => (z.2 t i)^2) by fun_prop).aestronglyMeasurable)
      (by fun_prop : Measurable (fun x : Fin n → Fin (mimoQuadratureCount N) → ℝ => ((),x))).aemeasurable).2
    exact mimoSmoothedCrossLaw_moments code H j δ hδ t i
  have hv : (1/4 : ℝ≥0) ≠ 0 := by norm_num
  have h := smoothedBlock_flat_marginal_bounds (mimoSmoothedCrossJoint code H j δ) (1/4) hv hm
  rw [← mimoReservedCrossLaw_eq_smoothed code H j δ] at h
  exact h

open Lean in
run_cmd do
  for decl in #[``mimoSmoothedCross_flat_moments, ``mimoReservedCross_flat_bounds] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
