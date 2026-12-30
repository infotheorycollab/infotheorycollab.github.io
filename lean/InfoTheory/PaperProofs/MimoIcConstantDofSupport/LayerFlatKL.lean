import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LayerTimeFlattenGaussian
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TriangularVariableWeights

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

/-- Stepwise conditional KL finiteness and coordinate moments imply the
flattened output law has finite Gaussian-reference KL and second moments. -/
theorem dependent_layer_flat_marginal_bounds {Γ : Type*} [MeasurableSpace Γ]
    (width : ℕ → ℕ) (time L : ℕ)
    (P : Measure (Γ × (∀ a : Fin L, Fin time → Fin (width a.val) → ℝ))) [IsProbabilityMeasure P]
    (hsteps : ∀ a : Fin L, conditionalReferenceKL
      (dependentLayerPastJoint (E := fun a => Fin time → Fin (width a) → ℝ) P a)
      (layerGaussianReference width time a.val) ≠ ⊤)
    (hmom : ∀ a : Fin L, ∀ t : Fin time, ∀ i : Fin (width a.val),
      Integrable (fun z => (z.2 t i)^2)
        (dependentLayerPastJoint (E := fun a => Fin time → Fin (width a) → ℝ) P a)) :
    let e := layerTimeFlattenEquiv width time L
    let V := P.snd.map e.symm
    (∀ i, Integrable (fun x => (x i)^2) V) ∧
      klDiv V (vectorGaussian (0 : Fin (Fintype.card (layerTimeIndex width time L)) → ℝ) 1) ≠ ⊤ := by
  let E : ℕ → Type := fun a => Fin time → Fin (width a) → ℝ
  let Q := Measure.pi (fun a : Fin L => layerGaussianReference width time a.val)
  let e := layerTimeFlattenEquiv width time L
  have hcond := dependent_layer_kl_finite_of_steps E L P (layerGaussianReference width time) hsteps
  have hd := klDiv_map_le P (P.fst.prod Q) measurable_snd
  rw [Measure.map_snd_prod,measure_univ,one_smul] at hd
  have hQ : Q.map e.symm = vectorGaussian (0 : Fin (Fintype.card (layerTimeIndex width time L)) → ℝ) 1 := by
    rw [show Q = (vectorGaussian (0 : Fin (Fintype.card (layerTimeIndex width time L)) → ℝ) 1).map e from
      (layerTimeFlattenEquiv_gaussian width time L 1).symm,
      Measure.map_map e.symm.measurable e.measurable]
    simp
  have hflat := klDiv_map_le P.snd Q e.symm.measurable
  rw [hQ] at hflat
  constructor
  · intro i
    apply (integrable_map_measure (show AEStronglyMeasurable (fun x : Fin (Fintype.card (layerTimeIndex width time L)) → ℝ => (x i)^2) _ from
      (show Measurable (fun x : Fin (Fintype.card (layerTimeIndex width time L)) → ℝ => (x i)^2) by fun_prop).aestronglyMeasurable)
      e.symm.measurable.aemeasurable).2
    let p := (Fintype.equivFin (layerTimeIndex width time L)).symm i
    have hp : Integrable (fun x : (∀ a : Fin L, Fin time → Fin (width a.val) → ℝ) => (x p.1 p.2.1 p.2.2)^2) P.snd := by
      apply (integrable_map_measure (show AEStronglyMeasurable (fun x : (∀ a : Fin L, Fin time → Fin (width a.val) → ℝ) => (x p.1 p.2.1 p.2.2)^2) _ from
        (show Measurable (fun x : (∀ a : Fin L, Fin time → Fin (width a.val) → ℝ) => (x p.1 p.2.1 p.2.2)^2) by fun_prop).aestronglyMeasurable)
        measurable_snd.aemeasurable).2
      have hh := hmom p.1 p.2.1 p.2.2
      unfold dependentLayerPastJoint at hh
      rw [integrable_map_measure (by fun_prop) (by fun_prop)] at hh
      exact hh
    simpa [Function.comp_def,e,layerTimeFlattenEquiv,p] using hp
  · exact ne_top_of_le_ne_top hcond (hflat.trans hd)

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``dependent_layer_flat_marginal_bounds).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "dependent_layer_flat_marginal_bounds depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
