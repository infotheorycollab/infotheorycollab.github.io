import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelPivotedElimination
import Mathlib.Data.Fin.Rev
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! Reverse the pivoted LU factors in the manuscript's column convention. -/

open Matrix

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Row pivoting on the reversed matrix gives a permutation factor followed
    by a unit upper-triangular factor and an invertible lower factor. -/
theorem kernel_bruhat_PUL {F : Type*} [Field F] {l : ℕ}
    (K : Matrix (Fin l) (Fin l) F) (hK : IsUnit K.det) :
    ∃ θ : Equiv.Perm (Fin l), ∃ U L : Matrix (Fin l) (Fin l) F,
      K = (Equiv.Perm.permMatrix F θ.symm) * U * L ∧
      (∀ i j, j < i → U i j = 0) ∧ (∀ i, U i i = 1) ∧ IsUnit U.det ∧
      (∀ i j, i < j → L i j = 0) ∧ IsUnit L.det := by
  classical
  let j : Equiv.Perm (Fin l) := Fin.revPerm
  let M := K.submatrix j j
  have hM : IsUnit M.det := by simpa only [M, Matrix.det_submatrix_equiv_self] using hK
  obtain ⟨σ, C, D, hFac, hC, hDiag, hD, hDdet⟩ := kernel_rowPivoted_LU M hM
  let θ := (j.trans σ).trans j
  let U := C.submatrix j j
  let L := D.submatrix j j
  have hRows : K.submatrix θ id = U * L := by
    change K.submatrix θ id = C.submatrix j j * D.submatrix j j
    rw [Matrix.submatrix_mul_equiv, ← hFac]
    ext r c
    simp [Matrix.submatrix_apply, M, θ, j, Fin.revPerm]
  have hFactor : K = (Equiv.Perm.permMatrix F θ.symm) * U * L := by
    rw [Matrix.mul_assoc]
    change K = θ.symm.toPEquiv.toMatrix * (U * L)
    rw [PEquiv.toMatrix_toPEquiv_mul, ← hRows]
    ext r c
    simp [Matrix.submatrix_apply]
  have hCunit : IsUnit C.det := by
    rw [Matrix.det_of_isLowerTriangular C (fun i j h => hC i j h)]
    simp [hDiag]
  refine ⟨θ,U,L,hFactor,?_,fun i => hDiag (j i),?_,?_,?_⟩
  · intro r c hrc
    exact hC (j r) (j c) (Fin.rev_lt_rev.mpr hrc)
  · simpa only [U, Matrix.det_submatrix_equiv_self] using hCunit
  · intro r c hrc
    exact hD (j r) (j c) (Fin.rev_lt_rev.mpr hrc)
  · simpa only [L, Matrix.det_submatrix_equiv_self] using hDdet

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
