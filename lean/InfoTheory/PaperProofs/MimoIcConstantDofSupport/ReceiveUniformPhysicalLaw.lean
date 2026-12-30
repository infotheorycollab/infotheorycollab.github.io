import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiveUniformProjection
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped Classical ENNReal NNReal BigOperators
set_option maxHeartbeats 1600000

theorem receiveOutputCast_volume (w : ℕ → ℕ) (n L : ℕ) :
    (volume : Measure (Fin (Fintype.card (layerTimeIndex w n L)) → ℝ)).map (receiveOutputCast w n L) =
      (volume : Measure (Fin (n * ∑ t : Fin L, w t.val) → ℝ)) := by
  rw [volume_pi, volume_pi]
  have h := Measure.pi_map_piCongrLeft (finCongr (card_layerTimeIndex w n L))
    (fun _ : Fin (n * ∑ t : Fin L, w t.val) => (volume : Measure ℝ))
  convert h using 1
  congr 1

theorem receiveUniformLinear_physical_law {K M N L n : ℕ} {p q : ℕ → DimensionPair M N}
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (flagOutputWidth p q t.val) → Fin N → ℂ)
    (j : Fin K) (B : Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L)) → Fin N → ℂ)
    (e : (layerFrameIndex (flagOutputWidth p q) L ⊕ Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L))) ≃ Fin N)
    (code : ConstantMimoCode K M N n) (H : ConstantMimoChannel K M N) (δ : ℝ) :
    ((mimoSmoothedCrossLaw code H j δ).map (blockUnflatten n (mimoQuadratureCount N)).symm).map
      (receiveUniformLinearMap Φ j B e) =
    ((physicalCrossOutputLaw (flagInputWidth p q) (flagOutputWidth p q)
      (fun j i => mimoChannelLinear H j i) Φ j (δ^2) (mimoCodeUserLaw code)).snd.map
        (layerTimeFlattenEquiv (fun t => flagOutputWidth p q t*2) n L).symm).map
          (receiveOutputCast (fun t => flagOutputWidth p q t*2) n L) := by
  let f := receiveFlatLinearMap (n := n) Φ j B e
  let c := receiveOutputCast (fun t => flagOutputWidth p q t*2) n L
  let u := blockUnflatten n (mimoQuadratureCount N)
  have hf : Measurable (⇑f) := f.toContinuousLinearMap.measurable
  have hc : Measurable (⇑c) := c.toLinearMap.toContinuousLinearMap.measurable
  change ((mimoSmoothedCrossLaw code H j δ).map u.symm).map (c ∘ f) = _
  rw [← Measure.map_map hc hf, Measure.map_map hf u.symm.measurable]
  have he : (⇑f ∘ u.symm) = receiveFlatProjection Φ j B e := by
    funext x
    change receiveFlatProjection Φ j B e (u (u.symm x)) = _
    rw [u.apply_symm_apply]
  rw [he, receiveFlatProjection_law]

open Lean in
run_cmd do
  for decl in #[``receiveOutputCast_volume, ``receiveUniformLinear_physical_law] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
