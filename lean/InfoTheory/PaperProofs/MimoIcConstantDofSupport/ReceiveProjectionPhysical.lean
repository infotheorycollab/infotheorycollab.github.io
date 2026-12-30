import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiveProjectionVolume
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ProjectedNoise
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter Module
open scoped Classical ENNReal NNReal ProbabilityTheory BigOperators
set_option maxHeartbeats 800000

/-- The retained component of the full receiver coordinate split is exactly
the physical projection onto each receive-layer frame. -/
theorem receiveProjectionSplit_fst {K M N L : ℕ} {p q : ℕ → DimensionPair M N}
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (flagOutputWidth p q t.val) → Fin N → ℂ)
    (j : Fin K) (B : Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L)) → Fin N → ℂ)
    (e : (layerFrameIndex (flagOutputWidth p q) L ⊕ Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L))) ≃ Fin N)
    (x : Fin N × Bool → ℝ) (t : Fin L) (a : Fin (flagOutputWidth p q t.val*2)) :
    (receiveProjectionSplit Φ j B e x).1 t a =
      realFrame (Φ j t) (fun z => (x (z,false) : ℂ) + (x (z,true) : ℂ)*Complex.I) a := by
  let F : Fin N → Fin N → ℂ := fun i => receiveFullFrame Φ j B (e.symm i)
  let z := fun b => (x (b,false) : ℂ) + (x (b,true) : ℂ)*Complex.I
  have hreal : ∀ i, realFrameCoordinates F x i = realFrame F z i := by
    intro i
    rw [projected_realification_apply]
    simp only [realFrameCoordinates, complexCoordinateUnit, F, z, mul_comm]
  change realFrameCoordinates F x (finProdFinEquiv
    (e (Sum.inl ⟨t,(finProdFinEquiv.symm a).1⟩), (finProdFinEquiv.symm a).2)) = _
  rw [hreal]
  change projectionRealVector (fun k => ∑ b, star (F k b) * z b)
    (finProdFinEquiv (e (Sum.inl ⟨t,(finProdFinEquiv.symm a).1⟩), (finProdFinEquiv.symm a).2)) =
    projectionRealVector (fun k => ∑ b, star (Φ j t k b) * z b) a
  simp only [projectionRealVector, Equiv.symm_apply_apply, F, receiveFullFrame, Sum.elim_inl]


open Lean in
run_cmd do
  for decl in #[``receiveProjectionSplit_fst] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
