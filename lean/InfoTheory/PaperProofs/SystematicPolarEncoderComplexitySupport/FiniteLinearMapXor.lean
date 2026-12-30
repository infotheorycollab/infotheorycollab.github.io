import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MatrixXorSynthesisBound
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Binary XOR synthesis for linear maps with arbitrary finite wire labels. -/

open Matrix

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private noncomputable def finiteLinearMapMatrix {I O : Type*} [Fintype I] [Fintype O]
    (f : (I → ZMod 2) →ₗ[ZMod 2] (O → ZMod 2)) :
    Matrix (Fin (Fintype.card O)) (Fin (Fintype.card I)) (ZMod 2) :=
  LinearMap.toMatrix' ((LinearMap.funLeft (ZMod 2) (ZMod 2) (Fintype.equivFin O).symm).comp
    (f.comp (LinearMap.funLeft (ZMod 2) (ZMod 2) (Fintype.equivFin I))))

private theorem finiteLinearMapMatrix_apply {I O : Type*} [Fintype I] [Fintype O]
    (f : (I → ZMod 2) →ₗ[ZMod 2] (O → ZMod 2)) (x : Fin (Fintype.card I) → ZMod 2) :
    finiteLinearMapMatrix f *ᵥ x = f (x ∘ Fintype.equivFin I) ∘ (Fintype.equivFin O).symm := by
  unfold finiteLinearMapMatrix
  rw [LinearMap.toMatrix'_mulVec]
  rfl

/-- Every binary linear map with finitely many wires admits a fan-in-two XOR circuit. -/
theorem finiteLinearMap_xorCircuit_exists {I O : Type*} [Fintype I] [Fintype O]
    (f : (I → ZMod 2) →ₗ[ZMod 2] (O → ZMod 2)) :
    ∃ n, ∃ c : LinearXorCircuit I O n, ∀ x, c.evaluate x = f x := by
  let q := Fintype.card I
  let A := finiteLinearMapMatrix f
  obtain ⟨c,hc⟩ := matrix_circuit_of_padded_blocks (b := 1) (k := q) A (by simp [q])
  refine ⟨_, c.reindex (Fintype.equivFin I) (Fintype.equivFin O), fun x => ?_⟩
  funext j
  rw [LinearXorCircuit.evaluate_reindex, hc, finiteLinearMapMatrix_apply]
  simp [Function.comp_def]

/-- The fiber-size bound is unaffected by the choice of names for its wires. -/
theorem finiteLinearMap_xorGateComplexity_le_fiber {I O : Type*} [Fintype I] [Fintype O]
    (f : (I → ZMod 2) →ₗ[ZMod 2] (O → ZMod 2)) {s : ℕ}
    (hs : 12 ≤ s) (hsize : Fintype.card O + Fintype.card I = 2 ^ s) :
    (xorGateComplexity f : ℝ) ≤ ((2 : ℝ) ^ s) ^ 2 / s := by
  have heq := xorGateComplexity_reindex f (Fintype.equivFin I).symm (Fintype.equivFin O).symm
  rw [← heq]
  have hfun : (fun x => finiteLinearMapMatrix f *ᵥ x) =
      fun x j => f (x ∘ (Fintype.equivFin I).symm.symm) ((Fintype.equivFin O).symm j) := by
    funext x
    rw [finiteLinearMapMatrix_apply]
    rfl
  rw [← hfun]
  exact matrix_xorGateComplexity_le_fiber hs hsize (finiteLinearMapMatrix f)

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
