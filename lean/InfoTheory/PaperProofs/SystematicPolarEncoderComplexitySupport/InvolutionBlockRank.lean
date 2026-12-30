import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The block rank calculation for the self-dual Reed--Muller parity involution. -/

open Matrix

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem matrix_add_self {I J F : Type*} [Field F] [CharP F 2] (M : Matrix I J F) :
    M + M = 0 := by
  ext i j
  exact CharTwo.add_self_eq_zero _

private theorem rank_right_identity_block {I J F : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Field F] :
    (fromBlocks (0 : Matrix I I F) 0 0 (1 : Matrix J J F)).rank = Fintype.card J := by
  classical
  let d : I ⊕ J → F := Sum.elim (fun _ => 0) (fun _ => 1)
  have hd : fromBlocks (0 : Matrix I I F) 0 0 (1 : Matrix J J F) = diagonal d := by
    ext i j
    cases i <;> cases j <;> simp [d, Matrix.diagonal_apply, Matrix.one_apply]
  rw [hd, Matrix.rank_diagonal]
  let e : {i // d i ≠ 0} ≃ J :=
    { toFun := fun i => match h : i.val with
        | .inl j => False.elim (i.property (by simp [d, h]))
        | .inr j => j
      invFun := fun j => ⟨.inr j, by simp [d]⟩
      left_inv := fun ⟨i, hi⟩ => by
        cases i with
        | inl j => exact False.elim (hi rfl)
        | inr j => rfl
      right_inv := fun _ => rfl }
  exact Fintype.card_congr e

/-- An involution with the self-dual parity block shape has the stated rank
when its upper-left block is idempotent. -/
theorem rank_add_one_of_involution_blocks {I J F : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Field F] [CharP F 2] (A : Matrix I I F) (B : Matrix I J F)
    (hA : A * A = A)
    (hQ : (fromBlocks A B Bᵀ 0 : Matrix (I ⊕ J) (I ⊕ J) F)^2 = 1) :
    ((fromBlocks A B Bᵀ 0 : Matrix (I ⊕ J) (I ⊕ J) F) + 1).rank = Fintype.card J := by
  classical
  let Q := fromBlocks A B Bᵀ 0
  let U : Matrix (I ⊕ J) (I ⊕ J) F := fromBlocks 1 B 0 1
  let V : Matrix (I ⊕ J) (I ⊕ J) F := fromBlocks 1 0 Bᵀ 1
  have htopone : Matrix.toBlocks₁₁ (1 : Matrix (I ⊕ J) (I ⊕ J) F) = (1 : Matrix I I F) := by
    rw [← Matrix.fromBlocks_one, Matrix.toBlocks_fromBlocks₁₁]
  have htop : A * A + B * Bᵀ = 1 := by
    simpa only [pow_two, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁, htopone] using
      congrArg Matrix.toBlocks₁₁ hQ
  have hcancel : A + 1 + B * Bᵀ = 0 := by
    rw [hA] at htop
    rw [add_right_comm, htop, matrix_add_self]
  have hU : U * U = 1 := by
    unfold U
    rw [Matrix.fromBlocks_multiply]
    simp [matrix_add_self, Matrix.fromBlocks_one]
  have hV : V * V = 1 := by
    unfold V
    rw [Matrix.fromBlocks_multiply]
    simp [matrix_add_self, Matrix.fromBlocks_one]
  have hrow : U * (Q + 1) = fromBlocks 0 0 Bᵀ 1 := by
    unfold U Q
    rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_add, Matrix.fromBlocks_multiply]
    simp [matrix_add_self, hcancel]
  have hcol : (fromBlocks (0 : Matrix I I F) 0 Bᵀ (1 : Matrix J J F)) * V = fromBlocks 0 0 0 1 := by
    unfold V
    rw [Matrix.fromBlocks_multiply]
    simp [matrix_add_self]
  have hu : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).1 (IsUnit.of_mul_eq_one U hU)
  have hv : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).1 (IsUnit.of_mul_eq_one V hV)
  change (Q + 1).rank = _
  calc
    _ = (U * (Q + 1)).rank := (Matrix.rank_mul_eq_right_of_isUnit_det U (Q + 1) hu).symm
    _ = (U * (Q + 1) * V).rank := (Matrix.rank_mul_eq_left_of_isUnit_det V (U * (Q + 1)) hv).symm
    _ = Fintype.card J := by rw [hrow, hcol, rank_right_identity_block]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
