import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiveFlatProjection
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockFlatten
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter Module
open scoped Classical ENNReal NNReal ProbabilityTheory BigOperators
set_option maxHeartbeats 1600000

def receiveFlatLinear {K M N L n : ℕ} {p q : ℕ → DimensionPair M N}
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (flagOutputWidth p q t.val) → Fin N → ℂ)
    (j : Fin K) (B : Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L)) → Fin N → ℂ)
    (e : (layerFrameIndex (flagOutputWidth p q) L ⊕ Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L))) ≃ Fin N)
    (x : Fin (n * mimoQuadratureCount N) → ℝ) :=
  receiveFlatProjection Φ j B e (blockUnflatten n (mimoQuadratureCount N) x)

theorem receiveFlatLinear_add {K M N L n : ℕ} {p q : ℕ → DimensionPair M N}
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (flagOutputWidth p q t.val) → Fin N → ℂ)
    (j : Fin K) (B : Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L)) → Fin N → ℂ)
    (e : (layerFrameIndex (flagOutputWidth p q) L ⊕ Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L))) ≃ Fin N)
    (x y : Fin (n * mimoQuadratureCount N) → ℝ) :
    receiveFlatLinear Φ j B e (x+y) = receiveFlatLinear Φ j B e x + receiveFlatLinear Φ j B e y := by
  simp only [receiveFlatLinear, blockUnflatten_add, receiveFlatProjection_add]

theorem receiveFlatProjection_law {K M N L n : ℕ} {p q : ℕ → DimensionPair M N}
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (flagOutputWidth p q t.val) → Fin N → ℂ)
    (j : Fin K) (B : Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L)) → Fin N → ℂ)
    (e : (layerFrameIndex (flagOutputWidth p q) L ⊕ Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L))) ≃ Fin N)
    (code : ConstantMimoCode K M N n) (H : ConstantMimoChannel K M N) (δ : ℝ) :
    (mimoSmoothedCrossLaw code H j δ).map (receiveFlatProjection Φ j B e) =
      (physicalCrossOutputLaw (flagInputWidth p q) (flagOutputWidth p q)
        (fun j i => mimoChannelLinear H j i) Φ j (δ^2) (mimoCodeUserLaw code)).snd.map
          (layerTimeFlattenEquiv (fun t => flagOutputWidth p q t * 2) n L).symm := by
  let E := layerTimeFlattenEquiv (fun t => flagOutputWidth p q t * 2) n L
  have hp := mimoSmoothedCrossLaw_project (flagInputWidth p q) (flagOutputWidth p q) code H Φ j δ
  have hm : Measurable (fun (x : Fin n → Fin (mimoQuadratureCount N) → ℝ) => ((), fun t s => realFrame (Φ j t) (mimoOutputComplex (x s)))) := by
    unfold realFrame mimoOutputComplex
    fun_prop
  have hfun : (fun (x : Fin n → Fin (mimoQuadratureCount N) → ℝ) => E.symm ((fun t s => realFrame (Φ j t) (mimoOutputComplex (x s))))) = receiveFlatProjection Φ j B e := by
    funext x
    have h := receiveFlatProjection_physical Φ j B e x
    apply E.injective
    simpa [E] using h.symm
  rw [← hp]
  unfold Measure.snd
  rw [Measure.map_map E.symm.measurable measurable_snd, Measure.map_map (E.symm.measurable.comp measurable_snd) hm]
  change _ = (mimoSmoothedCrossLaw code H j δ).map (fun x => E.symm (fun t s => realFrame (Φ j t) (mimoOutputComplex (x s))))
  rw [hfun]

open Lean in
run_cmd do
  for decl in #[``receiveFlatLinear_add, ``receiveFlatProjection_law] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
