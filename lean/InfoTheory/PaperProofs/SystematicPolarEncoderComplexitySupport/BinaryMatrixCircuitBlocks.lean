import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.BinaryMatrixCircuitComposition
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.FiberXorSubadditivity
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarFiberSelection

/-! Parallel exact binary circuits in prefix and suffix coordinates. -/

open Matrix
open scoped BigOperators Kronecker

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Free reindexing of the input and output coordinates of a binary matrix. -/
theorem binaryMatrix_xorGateComplexity_reindex {I I' O O' : Type*}
    [Fintype I] [Fintype I'] (M : Matrix O I (ZMod 2)) (eI : I' ≃ I) (eO : O' ≃ O) :
    xorGateComplexity (fun x => M.submatrix eO eI *ᵥ x) =
      xorGateComplexity (fun x => M *ᵥ x) := by
  have h : (fun x => M.submatrix eO eI *ᵥ x) = fun x j => (M *ᵥ (x ∘ eI.symm)) (eO j) := by
    funext x j
    change (∑ i : I', M (eO j) (eI i) * x i) = ∑ i : I, M (eO j) i * x (eI.symm i)
    simpa only [Equiv.symm_apply_apply] using eI.sum_comp (fun i => M (eO j) i * x (eI.symm i))
  rw [h, xorGateComplexity_reindex]

/-- Minimum XOR circuits for a family of independent maps can be run in parallel. -/
theorem binaryMatrix_xorGateComplexity_prefixDiagonal {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] (H : A → Matrix B B (ZMod 2)) :
    xorGateComplexity (fun x => prefixDiagonal H *ᵥ x) ≤
      ∑ a, xorGateComplexity (fun x => H a *ᵥ x) := by
  have hParallel := xorGateComplexity_fiber_le
    (fun a => fun x => H a *ᵥ x) (fun a => ⟨_, binaryMatrix_xorCircuit (H a)⟩)
  let e := Equiv.sigmaEquivProd A B
  have hEval : (fun x j => (prefixDiagonal H *ᵥ (x ∘ e.symm)) (e j)) =
      fun (x : (Σ _ : A, B) → ZMod 2) j => (H j.1 *ᵥ (fun b => x ⟨j.1, b⟩)) j.2 := by
    funext x j
    exact prefixDiagonal_eval H (x ∘ e.symm) (e j)
  rw [← xorGateComplexity_reindex (fun x => prefixDiagonal H *ᵥ x) e e, hEval]
  exact hParallel

/-- A tensor with an identity needs one copy of the same circuit per suffix. -/
theorem binaryMatrix_xorGateComplexity_tensorIdentity {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq B] (M : Matrix A A (ZMod 2)) :
    xorGateComplexity (fun x => (M ⊗ₖ (1 : Matrix B B (ZMod 2))) *ᵥ x) ≤
      Fintype.card B * xorGateComplexity (fun x => M *ᵥ x) := by
  let e := Equiv.prodComm B A
  have hSwap : (M ⊗ₖ (1 : Matrix B B (ZMod 2))).submatrix e e = prefixDiagonal (fun _ : B => M) := by
    ext i j
    change M i.2 j.2 * (1 : Matrix B B (ZMod 2)) i.1 j.1 = _
    simp [prefixDiagonal_entry, Matrix.one_apply, mul_ite]
  rw [← binaryMatrix_xorGateComplexity_reindex _ e e, hSwap]
  simpa [nsmul_eq_mul] using binaryMatrix_xorGateComplexity_prefixDiagonal (fun _ : B => M)

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
