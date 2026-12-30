import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.ChangeBasis
import Mathlib.Analysis.Matrix.PosDef

/-! The matrix part of the Padé converse under the Gaussian log-determinant
rate cap. -/

namespace InfoTheory.PaperProofs.BinaryIsiCapacityBounds

open scoped Matrix

/-- The normalized Padé trace bound for a positive semidefinite signal matrix
and a nonzero symmetric test. The information-rate upper bound is assumed. -/
theorem pade_of_logdet {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M W : Matrix ι ι ℝ) (hM : M.PosSemidef) (hW : W.IsSymm) (hne : W ≠ 0) {J : ℝ}
    (hj : J ≤ Real.log (1 + M).det / (2 * (Fintype.card ι : ℝ))) :
    ((W * M).trace / (Fintype.card ι : ℝ)) ^ 2 /
      (4 * ((W ^ 2 * (1 + (2 / 3 : ℝ) • M)).trace / (Fintype.card ι : ℝ))) ≤
      M.trace / (2 * (Fintype.card ι : ℝ)) - J := by
  let e := hM.isHermitian.eigenvalues
  let Q : Matrix ι ι ℝ := hM.isHermitian.eigenvectorUnitary
  have hQtQ : Qᵀ * Q = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff'.mp hM.isHermitian.eigenvectorUnitary.2)
  have hQQt : Q * Qᵀ = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff.mp hM.isHermitian.eigenvectorUnitary.2)
  have hdiag : M = Q * Matrix.diagonal e * Qᵀ := by
    simpa [Q, e, Unitary.conjStarAlgAut_apply, Function.comp_def,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hM.isHermitian.spectral_theorem
  have he : ∀ i, 0 ≤ e i := hM.eigenvalues_nonneg
  have hadd : 1 + M = Q * Matrix.diagonal (fun i => 1 + e i) * Qᵀ := by
    rw [hdiag, ← Matrix.diagonal_add, Matrix.mul_add, Matrix.add_mul, Matrix.diagonal_one,
      Matrix.mul_one, hQQt]
  have hdet : (1 + M).det = ∏ i, (1 + e i) := by
    rw [hadd, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    rw [mul_right_comm, ← Matrix.det_mul, hQQt, Matrix.det_one, one_mul]
  have hlog : Real.log (1 + M).det = ∑ i, Real.log (1 + e i) := by
    rw [hdet, Real.log_prod (fun i _ => (add_pos_of_pos_of_nonneg zero_lt_one (he i)).ne')]
  rw [hlog] at hj
  exact pade_orthogonal e Q M W hQtQ hQQt hdiag he hW hne hj

open Lean Elab Command in
run_cmd do
  let extra := (← Lean.collectAxioms ``pade_of_logdet).filter
    (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "pade_of_logdet depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.BinaryIsiCapacityBounds
