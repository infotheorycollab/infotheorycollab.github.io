import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiveProjectionTimePhysical
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LayerTimeFlattenGaussian
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoCrossProjection
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter Module
open scoped Classical ENNReal NNReal ProbabilityTheory BigOperators
set_option maxHeartbeats 1600000

def receiveFlatProjection {K M N L n : ℕ} {p q : ℕ → DimensionPair M N}
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (flagOutputWidth p q t.val) → Fin N → ℂ)
    (j : Fin K) (B : Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L)) → Fin N → ℂ)
    (e : (layerFrameIndex (flagOutputWidth p q) L ⊕ Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L))) ≃ Fin N)
    (x : Fin n → Fin (mimoQuadratureCount N) → ℝ) :
    Fin (Fintype.card (layerTimeIndex (fun t => flagOutputWidth p q t * 2) n L)) → ℝ :=
  (layerTimeFlattenEquiv (fun t => flagOutputWidth p q t * 2) n L).symm
    (fun a s => (receiveProjectionTime Φ j B e (fun t z => x t ((Fintype.equivFin _) z))).1 s a)

theorem receiveFlatProjection_add {K M N L n : ℕ} {p q : ℕ → DimensionPair M N}
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (flagOutputWidth p q t.val) → Fin N → ℂ)
    (j : Fin K) (B : Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L)) → Fin N → ℂ)
    (e : (layerFrameIndex (flagOutputWidth p q) L ⊕ Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L))) ≃ Fin N)
    (x y : Fin n → Fin (mimoQuadratureCount N) → ℝ) :
    receiveFlatProjection Φ j B e (x+y) = receiveFlatProjection Φ j B e x + receiveFlatProjection Φ j B e y := by
  unfold receiveFlatProjection
  rw [← layerTimeFlattenEquiv_add]
  congr 1
  funext a s
  have h := receiveProjectionTime_add Φ j B e (fun t z => x t ((Fintype.equivFin _) z)) (fun t z => y t ((Fintype.equivFin _) z))
  exact congrFun (congrFun (congrArg Prod.fst h) s) a

theorem receiveFlatProjection_physical {K M N L n : ℕ} {p q : ℕ → DimensionPair M N}
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (flagOutputWidth p q t.val) → Fin N → ℂ)
    (j : Fin K) (B : Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L)) → Fin N → ℂ)
    (e : (layerFrameIndex (flagOutputWidth p q) L ⊕ Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L))) ≃ Fin N)
    (x : Fin n → Fin (mimoQuadratureCount N) → ℝ) :
    layerTimeFlattenEquiv (fun t => flagOutputWidth p q t * 2) n L (receiveFlatProjection Φ j B e x) =
      fun t s => realFrame (Φ j t) (mimoOutputComplex (x s)) := by
  funext t s a
  simp only [receiveFlatProjection, MeasurableEquiv.apply_symm_apply]
  exact receiveProjectionTime_fst Φ j B e _ s t a

open Lean in
run_cmd do
  for decl in #[``receiveFlatProjection_add, ``receiveFlatProjection_physical] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
