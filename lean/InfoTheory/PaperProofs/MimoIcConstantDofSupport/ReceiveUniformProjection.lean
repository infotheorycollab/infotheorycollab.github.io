import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiveLayerCard
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiveFlatQuarterGaussian
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiveTranslateMoments
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped Classical ENNReal NNReal BigOperators
set_option maxHeartbeats 1600000

def receiveOutputCast (w : ℕ → ℕ) (n L : ℕ) :
    (Fin (Fintype.card (layerTimeIndex w n L)) → ℝ) ≃ₗ[ℝ]
      (Fin (n * ∑ t : Fin L, w t.val) → ℝ) :=
  LinearEquiv.piCongrLeft ℝ (fun _ : Fin (n * ∑ t : Fin L, w t.val) => ℝ)
    (finCongr (card_layerTimeIndex w n L))

theorem receiveOutputCast_gaussian (w : ℕ → ℕ) (n L : ℕ) (v : ℝ≥0) :
    (vectorGaussian (0 : Fin (Fintype.card (layerTimeIndex w n L)) → ℝ) v).map (receiveOutputCast w n L) =
      vectorGaussian (0 : Fin (n * ∑ t : Fin L, w t.val) → ℝ) v := by
  change (Measure.pi (fun _ : Fin (Fintype.card (layerTimeIndex w n L)) => gaussianReal 0 v)).map _ = _
  change _ = Measure.pi (fun _ : Fin (n * ∑ t : Fin L, w t.val) => gaussianReal 0 v)
  have h := Measure.pi_map_piCongrLeft (finCongr (card_layerTimeIndex w n L))
    (fun _ : Fin (n * ∑ t : Fin L, w t.val) => gaussianReal 0 v)
  convert h using 1
  congr 1

def receiveUniformLinearMap {K M N L n : ℕ} {p q : ℕ → DimensionPair M N}
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (flagOutputWidth p q t.val) → Fin N → ℂ)
    (j : Fin K) (B : Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L)) → Fin N → ℂ)
    (e : (layerFrameIndex (flagOutputWidth p q) L ⊕ Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L))) ≃ Fin N) :
    (Fin (n * mimoQuadratureCount N) → ℝ) →ₗ[ℝ]
      (Fin (n * ∑ t : Fin L, flagOutputWidth p q t.val * 2) → ℝ) :=
  (receiveOutputCast (fun t => flagOutputWidth p q t*2) n L).toLinearMap.comp (receiveFlatLinearMap Φ j B e)

theorem receiveUniformLinear_gaussian_quarter {K M N L n : ℕ} {p q : ℕ → DimensionPair M N}
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (flagOutputWidth p q t.val) → Fin N → ℂ)
    (j : Fin K) (B : Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L)) → Fin N → ℂ)
    (e : (layerFrameIndex (flagOutputWidth p q) L ⊕ Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L))) ≃ Fin N)
    (hF : ∀ a b, ∑ z, star (receiveFullFrame Φ j B a z) * receiveFullFrame Φ j B b z = if a = b then (1 : ℂ) else 0) :
    (vectorGaussian (0 : Fin (n*mimoQuadratureCount N) → ℝ) (1/4)).map (receiveUniformLinearMap Φ j B e) =
      vectorGaussian (0 : Fin (n * ∑ t : Fin L, flagOutputWidth p q t.val * 2) → ℝ) (1/4) := by
  let c := receiveOutputCast (fun t => flagOutputWidth p q t*2) n L
  let f := receiveFlatLinearMap (n := n) Φ j B e
  change (vectorGaussian (0 : Fin (n*mimoQuadratureCount N) → ℝ) (1/4)).map (c ∘ f) = _
  have hc : Measurable (⇑c) := c.toLinearMap.toContinuousLinearMap.measurable
  have hf : Measurable (⇑f) := f.toContinuousLinearMap.measurable
  rw [← Measure.map_map hc hf,
    receiveFlatLinear_gaussian_quarter Φ j B e hF, receiveOutputCast_gaussian]

open Lean in
run_cmd do
  for decl in #[``receiveOutputCast_gaussian, ``receiveUniformLinear_gaussian_quarter] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
