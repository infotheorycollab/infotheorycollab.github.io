import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.FieldLinearFibers
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelPrefixSplit
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarFiberSelection

/-! The exact gate model for the two kernel passes at a mixed prefix. -/

open Matrix
open scoped BigOperators Kronecker

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

theorem HasFieldLinearCircuit.matrix_reindex {F I I' O O' : Type*} [Semiring F]
    [Fintype I] [Fintype I'] {A : Matrix O I F} {n : ℕ}
    (h : HasFieldLinearCircuit (fun x => A *ᵥ x) n) (eI : I' ≃ I) (eO : O' ≃ O) :
    HasFieldLinearCircuit (fun x => A.submatrix eO eI *ᵥ x) n := by
  convert h.reindex eI eO using 1
  funext x j
  change (∑ i : I', A (eO j) (eI i) * x i) = ∑ i : I, A (eO j) i * x (eI.symm i)
  calc
    _ = ∑ i : I', A (eO j) (eI i) * x (eI.symm (eI i)) := by simp only [Equiv.symm_apply_apply]
    _ = _ := eI.sum_comp (fun i => A (eO j) i * x (eI.symm i))

theorem kernelFieldCircuit_tensor_identity {F A B : Type*} [CommSemiring F]
    [Fintype A] [Fintype B] [DecidableEq B] (M : Matrix A A F) {n : ℕ}
    (h : HasFieldLinearCircuit (fun x => M *ᵥ x) n) :
    HasFieldLinearCircuit (fun x => (M ⊗ₖ (1 : Matrix B B F)) *ᵥ x) (Fintype.card B * n) := by
  have hParallel := HasFieldLinearCircuit.parallel (fun _ : B => fun x => M *ᵥ x) (fun _ => n) (fun _ => h)
  have he : (fun x : A × B → F => (M ⊗ₖ (1 : Matrix B B F)) *ᵥ x) =
      fun x (i : A × B) => (M *ᵥ (fun a => x (a, i.2))) i.1 := by
    funext x i
    exact mulVec_kronecker_one M (fun b a => x (a, b)) i.1 i.2
  rw [he]
  simpa [nsmul_eq_mul] using hParallel

theorem kernelFieldCircuit_prefix_diagonal {F A B : Type*} [CommSemiring F]
    [Fintype A] [Fintype B] [DecidableEq A] (H : A → Matrix B B F) (cost : A → ℕ)
    (h : ∀ a, HasFieldLinearCircuit (fun x => H a *ᵥ x) (cost a)) :
    HasFieldLinearCircuit (fun x => kernelPrefixDiagonal H *ᵥ x) (∑ a, cost a) := by
  classical
  have hPar := HasFieldLinearCircuit.parallel (fun a => fun x => H a *ᵥ x) cost h
  have hSwap := hPar.reindex (Equiv.prodComm A B) (Equiv.prodComm A B)
  have he : (fun x : A × B → F => kernelPrefixDiagonal H *ᵥ x) =
      fun x (i : A × B) => (H i.1 *ᵥ (fun b => x (i.1, b))) i.2 := by
    funext x i
    rcases i with ⟨a, b⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kernelPrefixDiagonal,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
      Matrix.blockDiagonal_apply, ite_mul, zero_mul]
    change (∑ a' : A, ∑ b' : B, if a = a' then H a b b' * x (a', b') else 0) = _
    have hInner (a' : A) : (∑ b' : B, if a = a' then H a b b' * x (a', b') else 0) =
        if a = a' then ∑ b' : B, H a b b' * x (a, b') else 0 := by
      by_cases ha : a = a'
      · subst a'
        simp
      · simp [ha]
    simp_rw [hInner]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [he]
  exact hSwap

/-- One mixed level uses both kernel circuits once per suffix wire and runs
    the child projections in parallel. -/
theorem kernelFieldCircuit_pruning_level {F A B : Type*} [CommSemiring F]
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (U V : Matrix A A F) {left right : ℕ}
    (hU : HasFieldLinearCircuit (fun x => U *ᵥ x) left)
    (hV : HasFieldLinearCircuit (fun x => V *ᵥ x) right)
    (H : A → Matrix B B F) (cost : A → ℕ)
    (h : ∀ a, HasFieldLinearCircuit (fun x => H a *ᵥ x) (cost a)) :
    HasFieldLinearCircuit (fun x =>
      ((U ⊗ₖ (1 : Matrix B B F)) * kernelPrefixDiagonal H * (V ⊗ₖ (1 : Matrix B B F))) *ᵥ x)
      ((left + right) * Fintype.card B + ∑ a, cost a) := by
  let X := U ⊗ₖ (1 : Matrix B B F)
  let Y := V ⊗ₖ (1 : Matrix B B F)
  let D := kernelPrefixDiagonal H
  have hX := kernelFieldCircuit_tensor_identity (B := B) U hU
  have hY := kernelFieldCircuit_tensor_identity (B := B) V hV
  have hD := kernelFieldCircuit_prefix_diagonal H cost h
  have hCost : (Fintype.card B * right + (∑ a, cost a) + Fintype.card B * left) =
      (left + right) * Fintype.card B + ∑ a, cost a := by ring
  rw [← hCost]
  have hEval : (fun x => (X * D * Y) *ᵥ x) =
      (fun x => X *ᵥ x) ∘ ((fun x => D *ᵥ x) ∘ (fun x => Y *ᵥ x)) := by
    funext x
    simp only [Function.comp_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  change HasFieldLinearCircuit (fun x => (X * D * Y) *ᵥ x) _
  rw [hEval]
  exact (hY.comp hD).comp hX

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
