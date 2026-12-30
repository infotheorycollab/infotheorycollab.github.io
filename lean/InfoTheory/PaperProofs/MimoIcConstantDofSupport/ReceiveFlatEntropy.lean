import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiveFlatPhysicalLaw
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EquivNoiseEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockPowerEntropy
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped Classical ENNReal NNReal
set_option maxHeartbeats 1600000

theorem receiveBlock_entropy_flat (n r : ℕ) (P : Measure (Fin n → Fin r → ℝ)) [IsProbabilityMeasure P] :
    canonicalDensityEntropy (Measure.pi (fun _ : Fin n => (volume : Measure (Fin r → ℝ)))) P =
      canonicalDensityEntropy (volume : Measure (Fin (n*r) → ℝ)) (P.map (blockUnflatten n r).symm) := by
  let e := blockUnflatten n r
  haveI : IsProbabilityMeasure (P.map e.symm) := (Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).mpr inferInstance
  have h := canonicalDensityEntropy_map_equiv (volume : Measure (Fin (n*r) → ℝ)) (P.map e.symm) e
  rw [blockUnflatten_volume, Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id] at h
  exact h

theorem receiveLayer_entropy_flat (w : ℕ → ℕ) (n L : ℕ)
    (P : Measure ((a : Fin L) → Fin n → Fin (w a.val) → ℝ)) [IsProbabilityMeasure P] :
    canonicalDensityEntropy (Measure.pi (fun a : Fin L => Measure.pi (fun _ : Fin n =>
      (volume : Measure (Fin (w a.val) → ℝ))))) P =
    canonicalDensityEntropy (volume : Measure (Fin (Fintype.card (layerTimeIndex w n L)) → ℝ))
      (P.map (layerTimeFlattenEquiv w n L).symm) := by
  let e := layerTimeFlattenEquiv w n L
  haveI : IsProbabilityMeasure (P.map e.symm) := (Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).mpr inferInstance
  have h := canonicalDensityEntropy_map_equiv (volume : Measure (Fin (Fintype.card (layerTimeIndex w n L)) → ℝ)) (P.map e.symm) e
  rw [layerTimeFlattenEquiv_volume, Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id] at h
  exact h

open Lean in
run_cmd do
  for decl in #[``receiveBlock_entropy_flat, ``receiveLayer_entropy_flat] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
