import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Logic.Equiv.Fin.Basic

/-! Existence of row-pivoted triangular elimination over any field. -/

open Matrix

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private def splitFirst (n : ℕ) : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))

private theorem splitFirst_zero (n : ℕ) (i : Fin 1) : splitFirst n (.inl i) = 0 := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  apply Fin.ext
  rfl

private theorem splitFirst_succ (n : ℕ) (i : Fin n) : splitFirst n (.inr i) = i.succ := by
  apply Fin.ext
  change 1 + i.val = i.val + 1
  omega

private theorem firstBlock_lower {F : Type*} [Field F] {n : ℕ}
    (C : Matrix (Fin n) (Fin 1) F) (L : Matrix (Fin n) (Fin n) F)
    (hL : ∀ i j, i < j → L i j = 0) (hDiag : ∀ i, L i i = 1) :
    let A := (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) F) 0 C L).submatrix
      (splitFirst n).symm (splitFirst n).symm
    (∀ i j, i < j → A i j = 0) ∧ ∀ i, A i i = 1 := by
  classical
  dsimp only
  have hzero : (splitFirst n).symm 0 = .inl 0 := by rw [← splitFirst_zero n 0, Equiv.symm_apply_apply]
  have hsucc (i : Fin n) : (splitFirst n).symm i.succ = .inr i := by
    rw [← splitFirst_succ n i, Equiv.symm_apply_apply]
  constructor
  · intro i j h
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (lt_irrefl _ h).elim
    · rw [Matrix.submatrix_apply, hzero, hsucc, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    · exact (Fin.not_lt_zero _ h).elim
    · rw [Matrix.submatrix_apply, hsucc, hsucc, Matrix.fromBlocks_apply₂₂]
      exact hL _ _ (Fin.succ_lt_succ_iff.mp h)
  · intro i
    cases i using Fin.cases
    · rw [Matrix.submatrix_apply, hzero, Matrix.fromBlocks_apply₁₁, Matrix.one_apply_eq]
    · rw [Matrix.submatrix_apply, hsucc, Matrix.fromBlocks_apply₂₂, hDiag]

private theorem firstBlock_upper {F : Type*} [Field F] {n : ℕ}
    (A : Matrix (Fin 1) (Fin 1) F) (B : Matrix (Fin 1) (Fin n) F)
    (U : Matrix (Fin n) (Fin n) F) (hU : ∀ i j, j < i → U i j = 0) :
    ∀ i j, j < i → ((Matrix.fromBlocks A B 0 U).submatrix (splitFirst n).symm
      (splitFirst n).symm) i j = 0 := by
  classical
  have hzero : (splitFirst n).symm 0 = .inl 0 := by rw [← splitFirst_zero n 0, Equiv.symm_apply_apply]
  have hsucc (i : Fin n) : (splitFirst n).symm i.succ = .inr i := by
    rw [← splitFirst_succ n i, Equiv.symm_apply_apply]
  intro i j h
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact (lt_irrefl _ h).elim
  · exact (Fin.not_lt_zero _ h).elim
  · rw [Matrix.submatrix_apply, hsucc, hzero, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
  · rw [Matrix.submatrix_apply, hsucc, hsucc, Matrix.fromBlocks_apply₂₂]
    exact hU _ _ (Fin.succ_lt_succ_iff.mp h)

/-- A row permutation brings every invertible square matrix to a product of
    a unit lower-triangular matrix and an invertible upper-triangular matrix. -/
theorem kernel_rowPivoted_LU {F : Type*} [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (hA : IsUnit A.det) :
    ∃ σ : Equiv.Perm (Fin n), ∃ L U : Matrix (Fin n) (Fin n) F,
      A.submatrix σ id = L * U ∧
      (∀ i j, i < j → L i j = 0) ∧ (∀ i, L i i = 1) ∧
      (∀ i j, j < i → U i j = 0) ∧ IsUnit U.det := by
  classical
  induction n with
  | zero =>
    refine ⟨Equiv.refl _, 1, 1, Subsingleton.elim _ _, ?_, ?_, ?_, by simp⟩
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
  | succ n ih =>
    have hPivot : ∃ i, A i 0 ≠ 0 := by
      by_contra! hz
      exact hA.ne_zero (Matrix.det_eq_zero_of_column_eq_zero 0 hz)
    obtain ⟨i, hi⟩ := hPivot
    let σ₀ := Equiv.swap 0 i
    let M := A.submatrix σ₀ id
    let e := splitFirst n
    let a : Matrix (Fin 1) (Fin 1) F := fun _ _ => M 0 0
    let b : Matrix (Fin 1) (Fin n) F := fun _ j => M 0 j.succ
    let c : Matrix (Fin n) (Fin 1) F := fun j _ => M j.succ 0
    let d : Matrix (Fin n) (Fin n) F := fun i j => M i.succ j.succ
    have hM : IsUnit M.det := by
      rw [show M = A.submatrix σ₀ id from rfl, Matrix.det_permute]
      exact ((Equiv.Perm.sign σ₀).isUnit.map (Int.castRingHom F)).mul hA
    have ha : IsUnit a.det := by
      rw [Matrix.det_fin_one]
      apply isUnit_iff_ne_zero.mpr
      simpa [a, M, σ₀] using hi
    have hblock : M.submatrix e e = Matrix.fromBlocks a b c d := by
      ext ⟨i⟩ ⟨j⟩ <;> simp only [Matrix.submatrix_apply, e, splitFirst_zero, splitFirst_succ] <;> rfl
    let V := c * a⁻¹
    let S := d - V * b
    have hVa : V * a = c := by
      simp only [V, Matrix.mul_assoc, Matrix.nonsing_inv_mul a ha, Matrix.mul_one]
    have hElim : Matrix.fromBlocks a b c d =
        Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) F) 0 V 1 * Matrix.fromBlocks a b 0 S := by
      rw [Matrix.fromBlocks_multiply]
      simp [hVa, S]
    have hS : IsUnit S.det := by
      have hDet : IsUnit (Matrix.fromBlocks a b c d).det := by
        rw [← hblock, Matrix.det_submatrix_equiv_self]
        exact hM
      rw [hElim, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
        Matrix.det_one, Matrix.det_one, one_mul, one_mul] at hDet
      exact isUnit_of_mul_isUnit_right hDet
    obtain ⟨τ, L, U, hτ, hL, hDiag, hU, hUdet⟩ := ih S hS
    let g := Equiv.sumCongr (Equiv.refl (Fin 1)) τ
    let σ := ((e.symm.trans g).trans e).trans σ₀
    let c' := c.submatrix τ id
    let d' := d.submatrix τ id
    let V' := V.submatrix τ id
    let LL := Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) F) 0 V' L
    let UU := Matrix.fromBlocks a b 0 U
    have hRowMul : (V * b).submatrix τ id = V.submatrix τ id * b := by
      simpa only [Matrix.submatrix_id_id] using
        Matrix.submatrix_mul V b τ id id Function.bijective_id
    have hVa' : V' * a = c' := by
      change V.submatrix τ id * a = c.submatrix τ id
      have hmul : (V * a).submatrix τ id = V.submatrix τ id * a := by
        simpa only [Matrix.submatrix_id_id] using
          Matrix.submatrix_mul V a τ id id Function.bijective_id
      rw [← hmul, hVa]
    have hS' : d' - V' * b = L * U := by
      rw [← hτ]
      change d.submatrix τ id - V.submatrix τ id * b = (d - V * b).submatrix τ id
      calc
        _ = d.submatrix τ id - (V * b).submatrix τ id :=
          congrArg (fun W => d.submatrix τ id - W) hRowMul.symm
        _ = _ := rfl
    have hReindexed : (A.submatrix σ id).submatrix e e = Matrix.fromBlocks a b c' d' := by
      calc
        _ = (M.submatrix e e).submatrix g id := by
          ext i j
          simp [Matrix.submatrix_apply, σ, M]
        _ = _ := by
          rw [hblock]
          ext ⟨i⟩ ⟨j⟩ <;> rfl
    have hProduct : Matrix.fromBlocks a b c' d' = LL * UU := by
      change Matrix.fromBlocks a b c' d' = Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) F) 0 V' L *
        Matrix.fromBlocks a b 0 U
      rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.mul_zero, hVa']
      rw [← hS']
      congr 1
      abel
    refine ⟨σ, LL.submatrix e.symm e.symm, UU.submatrix e.symm e.symm, ?_,
      (firstBlock_lower V' L hL hDiag).1, (firstBlock_lower V' L hL hDiag).2,
      firstBlock_upper a b U hU, ?_⟩
    · rw [Matrix.submatrix_mul_equiv, ← hProduct, ← hReindexed]
      ext i j
      simp [Matrix.submatrix_apply]
    · change IsUnit ((Matrix.fromBlocks a b 0 U).submatrix e.symm e.symm).det
      rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁]
      exact ha.mul hUdet

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
