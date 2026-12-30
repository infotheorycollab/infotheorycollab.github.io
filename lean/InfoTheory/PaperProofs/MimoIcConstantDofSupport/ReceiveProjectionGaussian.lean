import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LayerComplementGaussian
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiveProjectionEquivalence
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter Module
open scoped Classical ENNReal NNReal ProbabilityTheory BigOperators
set_option maxHeartbeats 800000

/-- A standard Gaussian receiver vector becomes independent standard
Gaussian retained-layer and complement coordinates under the full frame. -/
theorem receiveProjectionSplit_gaussian {K M N L : ℕ} {p q : ℕ → DimensionPair M N}
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (flagOutputWidth p q t.val) → Fin N → ℂ)
    (j : Fin K) (B : Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L)) → Fin N → ℂ)
    (e : (layerFrameIndex (flagOutputWidth p q) L ⊕ Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L))) ≃ Fin N)
    (hF : ∀ a b, ∑ z, star (receiveFullFrame Φ j B a z) * receiveFullFrame Φ j B b z = if a = b then (1 : ℂ) else 0) :
    (Measure.pi (fun _ : Fin N × Bool => gaussianReal 0 1)).map (receiveProjectionSplit Φ j B e) =
      (Measure.pi (fun t : Fin L => vectorGaussian (0 : Fin (flagOutputWidth p q t.val*2) → ℝ) 1)).prod
        (vectorGaussian (0 : Fin ((N-Fintype.card (layerFrameIndex (flagOutputWidth p q) L))*2) → ℝ) 1) := by
  let A := layerFrameIndex (flagOutputWidth p q) L
  let c := N - Fintype.card A
  let J := (A × Fin 2) ⊕ (Fin c × Fin 2)
  let E : J ≃ Fin (N*2) := (Equiv.sumProdDistrib A (Fin c) (Fin 2)).symm.trans
    ((Equiv.prodCongr e (Equiv.refl _)).trans finProdFinEquiv)
  let r : (Fin (N*2) → ℝ) → (J → ℝ) := fun x a => x (E a)
  let F : Fin N → Fin N → ℂ := fun i => receiveFullFrame Φ j B (e.symm i)
  have hFo : ∀ i k, ∑ z, star (F i z) * F k z = if i = k then (1 : ℂ) else 0 := by
    intro i k
    simpa only [F, e.symm.injective.eq_iff] using hF (e.symm i) (e.symm k)
  have hR : (Measure.pi (fun _ : Fin N × Bool => gaussianReal 0 1)).map (realFrameCoordinates F) =
      Measure.pi (fun _ : Fin (N*2) => gaussianReal 0 1) := by
    have h := standardGaussian_map_orthonormal_rows (ι := Fin (N*2)) (κ := Fin N × Bool)
      (fun i u => realFrame F (Pi.single u.1 (if u.2 then Complex.I else 1)) i)
      (realFrame_orthonormal F hFo)
    convert h using 1
    congr 1
    funext x i
    simp only [realFrameCoordinates, mul_comm]
  have hr : (Measure.pi (fun _ : Fin (N*2) => gaussianReal 0 1)).map r =
      Measure.pi (fun _ : J => gaussianReal 0 1) := by
    have h := Measure.pi_map_piCongrLeft E.symm (fun _ : J => gaussianReal 0 1)
    convert h using 1
    congr 1
    funext x a
    simp [r, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hm : Measurable (realFrameCoordinates F) := by
    unfold realFrameCoordinates
    fun_prop
  have hrm : Measurable r := by unfold r; fun_prop
  have hsm : Measurable (layerComplementSplit (flagOutputWidth p q) L c) := by
    unfold layerComplementSplit layerVolumeReindex; fun_prop
  rw [← layerComplementSplit_gaussian (flagOutputWidth p q) L c, ← hr, ← hR,
    Measure.map_map hsm hrm, Measure.map_map (hsm.comp hrm) hm]
  rfl
open Lean in
run_cmd do
  for decl in #[``receiveProjectionSplit_gaussian] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
