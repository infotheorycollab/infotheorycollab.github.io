import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiveUniformProjection
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiveFlatEntropy
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped Classical ENNReal NNReal BigOperators
set_option maxHeartbeats 1600000

theorem receiveOutputCast_entropy (w : ℕ → ℕ) (n L : ℕ)
    (P : Measure (Fin (Fintype.card (layerTimeIndex w n L)) → ℝ)) [IsProbabilityMeasure P] :
    canonicalDensityEntropy (volume : Measure (Fin (n * ∑ t : Fin L, w t.val) → ℝ)) (P.map (receiveOutputCast w n L)) =
    canonicalDensityEntropy (volume : Measure (Fin (Fintype.card (layerTimeIndex w n L)) → ℝ)) P := by
  let A := Fin (Fintype.card (layerTimeIndex w n L))
  let B := Fin (n * ∑ t : Fin L, w t.val)
  let e := MeasurableEquiv.piCongrLeft (fun _ : B => ℝ) (finCongr (card_layerTimeIndex w n L))
  have he : ⇑e = receiveOutputCast w n L := by
    funext x i
    rfl
  have hv : (volume : Measure (A → ℝ)).map e = (volume : Measure (B → ℝ)) := by
    rw [volume_pi, volume_pi]
    exact Measure.pi_map_piCongrLeft (finCongr (card_layerTimeIndex w n L)) (fun _ : B => (volume : Measure ℝ))
  have h := canonicalDensityEntropy_map_equiv (volume : Measure (A → ℝ)) P e
  rw [hv, he] at h
  exact h

open Lean in
run_cmd do
  for decl in #[``receiveOutputCast_entropy] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
