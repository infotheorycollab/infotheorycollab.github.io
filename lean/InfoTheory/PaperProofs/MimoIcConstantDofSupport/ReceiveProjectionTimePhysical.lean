import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiveProjectionTime
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiveProjectionPhysical
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter Module
open scoped Classical ENNReal NNReal ProbabilityTheory BigOperators
set_option maxHeartbeats 800000

theorem receiveProjectionTime_fst {K M N L n : ℕ} {p q : ℕ → DimensionPair M N}
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (flagOutputWidth p q t.val) → Fin N → ℂ)
    (j : Fin K) (B : Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L)) → Fin N → ℂ)
    (e : (layerFrameIndex (flagOutputWidth p q) L ⊕ Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L))) ≃ Fin N)
    (x : Fin n → Fin N × Bool → ℝ) (s : Fin n) (t : Fin L) (a : Fin (flagOutputWidth p q t.val*2)) :
    (receiveProjectionTime Φ j B e x).1 s t a =
      realFrame (Φ j t) (fun z => (x s (z,false) : ℂ) + (x s (z,true) : ℂ)*Complex.I) a :=
  receiveProjectionSplit_fst Φ j B e (x s) t a

theorem receiveProjectionTime_add {K M N L n : ℕ} {p q : ℕ → DimensionPair M N}
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (flagOutputWidth p q t.val) → Fin N → ℂ)
    (j : Fin K) (B : Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L)) → Fin N → ℂ)
    (e : (layerFrameIndex (flagOutputWidth p q) L ⊕ Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L))) ≃ Fin N)
    (x y : Fin n → Fin N × Bool → ℝ) :
    receiveProjectionTime Φ j B e (x+y) = receiveProjectionTime Φ j B e x + receiveProjectionTime Φ j B e y := by
  apply Prod.ext
  · funext s t a
    simp [receiveProjectionTime, receiveProjectionSplit, layerComplementSplit, layerVolumeReindex, realFrameCoordinates, mul_add, Finset.sum_add_distrib]
  · funext s a
    simp [receiveProjectionTime, receiveProjectionSplit, layerComplementSplit, realFrameCoordinates, mul_add, Finset.sum_add_distrib]

open Lean in
run_cmd do
  for decl in #[``receiveProjectionTime_fst, ``receiveProjectionTime_add] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
