import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiveProjectionPhysical
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.RealFrameEquivalence
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter Module
open scoped Classical ENNReal NNReal ProbabilityTheory BigOperators
set_option maxHeartbeats 800000

/-- Unequal-layer quadrature splitting has a measurable inverse. -/
theorem layerComplementSplit_measurableEquiv (u : ℕ → ℕ) (L c : ℕ) :
    ∃ e : (((layerFrameIndex u L × Fin 2) ⊕ (Fin c × Fin 2)) → ℝ) ≃ᵐ
      ((∀ i : Fin L, Fin (u i.val*2) → ℝ) × (Fin (c*2) → ℝ)),
      ⇑e = layerComplementSplit u L c := by
  let I := Σ i : Fin L, Fin (u i.val * 2)
  let e1 := MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) (layerFlatIndexEquiv u L).symm
  let e2 := MeasurableEquiv.piCurry (fun (i : Fin L) (_ : Fin (u i.val*2)) => ℝ)
  let e3 := MeasurableEquiv.piCongrLeft (fun _ : Fin (c*2) => ℝ) (finProdFinEquiv (m := c) (n := 2))
  let e0 := MeasurableEquiv.sumPiEquivProdPi (fun _ : (layerFrameIndex u L × Fin 2) ⊕ (Fin c × Fin 2) => ℝ)
  let e := e0.trans (MeasurableEquiv.prodCongr (e1.trans e2) e3)
  refine ⟨e,?_⟩
  funext x
  apply Prod.ext
  · funext i a
    simp [e,e0,e1,e2,e3,layerComplementSplit,layerVolumeReindex,
      MeasurableEquiv.prodCongr, Equiv.prodCongr, MeasurableEquiv.sumPiEquivProdPi,
      Equiv.sumPiEquivProdPi, MeasurableEquiv.piCurry, Equiv.piCurry,
      MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft', Sigma.curry]
  · funext a
    simp [e,e0,e1,e2,e3,layerComplementSplit,layerVolumeReindex,
      MeasurableEquiv.prodCongr, Equiv.prodCongr, MeasurableEquiv.sumPiEquivProdPi,
      Equiv.sumPiEquivProdPi, MeasurableEquiv.piCurry, Equiv.piCurry,
      MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]

/-- The full receive projection and complement form a measurable equivalence. -/
theorem receiveProjectionSplit_measurableEquiv {K M N L : ℕ} {p q : ℕ → DimensionPair M N}
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (flagOutputWidth p q t.val) → Fin N → ℂ)
    (j : Fin K) (B : Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L)) → Fin N → ℂ)
    (e : (layerFrameIndex (flagOutputWidth p q) L ⊕ Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L))) ≃ Fin N)
    (hF : ∀ a b, ∑ z, star (receiveFullFrame Φ j B a z) * receiveFullFrame Φ j B b z = if a = b then (1 : ℂ) else 0) :
    ∃ T : (Fin N × Bool → ℝ) ≃ᵐ
      ((∀ t : Fin L, Fin (flagOutputWidth p q t.val*2) → ℝ) ×
        (Fin ((N-Fintype.card (layerFrameIndex (flagOutputWidth p q) L))*2) → ℝ)),
      ⇑T = receiveProjectionSplit Φ j B e := by
  let A := layerFrameIndex (flagOutputWidth p q) L
  let c := N - Fintype.card A
  let J := (A × Fin 2) ⊕ (Fin c × Fin 2)
  let E : J ≃ Fin (N*2) := (Equiv.sumProdDistrib A (Fin c) (Fin 2)).symm.trans
    ((Equiv.prodCongr e (Equiv.refl _)).trans finProdFinEquiv)
  let F : Fin N → Fin N → ℂ := fun i => receiveFullFrame Φ j B (e.symm i)
  have hFo : ∀ i k, ∑ z, star (F i z) * F k z = if i = k then (1 : ℂ) else 0 := by
    intro i k
    simpa only [F, e.symm.injective.eq_iff] using hF (e.symm i) (e.symm k)
  obtain ⟨r,hr⟩ := realFrameCoordinates_measurableEquiv F hFo
  obtain ⟨s,hs⟩ := layerComplementSplit_measurableEquiv (flagOutputWidth p q) L c
  let perm := MeasurableEquiv.piCongrLeft (fun _ : J => ℝ) E.symm
  refine ⟨r.trans (perm.trans s),?_⟩
  funext x
  simp only [MeasurableEquiv.trans_apply, hr, hs]
  congr 1
  funext a
  simp [perm, E, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, receiveProjectionSplit, F, Prod.map]
  rfl
open Lean in
run_cmd do
  for decl in #[``layerComplementSplit_measurableEquiv, ``receiveProjectionSplit_measurableEquiv] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
