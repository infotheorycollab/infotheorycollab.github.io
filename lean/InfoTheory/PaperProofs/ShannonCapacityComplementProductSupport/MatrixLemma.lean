import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.MMatrix
import Lean.Util.CollectAxioms

/-!
# Inverse formulation of the row-rescaled M-matrix lemma
-/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.ShannonCapacityComplementProduct

private lemma solve_eq_inverse {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (hA : IsUnit A.det)
    {x y : Fin m → ℝ} (h : A.mulVec x = y) : x = A⁻¹.mulVec y := by
  have h' := congrArg (fun v : Fin m → ℝ => A⁻¹.mulVec v) h
  change A⁻¹.mulVec (A.mulVec x) = A⁻¹.mulVec y at h'
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec] at h'
  exact h'

private lemma lower_inverse_nonneg_pos_diagonal {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (hLower : ∀ j i : Fin m, j.1 < i.1 → A j i = 0)
    (hDiag : ∀ j : Fin m, 0 < A j j)
    (hOff : ∀ j i : Fin m, i.1 < j.1 → A j i ≤ 0) :
    IsUnit A.det ∧ (∀ j i, 0 ≤ A⁻¹ j i) ∧ (∀ j, 0 < A⁻¹ j j) := by
  classical
  have hRight := mul_fwdInv A hLower (fun j => (hDiag j).ne')
  have hDet : IsUnit A.det := isUnit_iff_ne_zero.mpr (by
    intro hZero
    have h := congrArg Matrix.det hRight
    rw [Matrix.det_mul, hZero, zero_mul, Matrix.det_one] at h
    exact zero_ne_one h)
  have hInv : A⁻¹ = fwdInv A := by
    calc
      A⁻¹ = A⁻¹ * 1 := by rw [mul_one]
      _ = A⁻¹ * (A * fwdInv A) := by rw [hRight]
      _ = _ := Matrix.nonsing_inv_mul_cancel_left A _ hDet
  refine ⟨hDet, ?_, ?_⟩
  · rw [hInv]
    exact fwdInv_nonneg A hDiag hOff
  · intro j
    rw [hInv]
    change 0 < fwdSolve A (Pi.single j 1) j
    rw [fwdSolve_eq]
    apply div_pos _ (hDiag j)
    have hSum : ∑ i : Fin m,
        (if i.1 < j.1 then A j i * fwdSolve A (Pi.single j 1) i else 0) ≤ 0 := by
      apply Finset.sum_nonpos
      intro i _
      split_ifs with hij
      · exact mul_nonpos_of_nonpos_of_nonneg (hOff j i hij) (fwdInv_nonneg A hDiag hOff i j)
      · exact le_rfl
    rw [Pi.single_eq_same]
    linarith only [hSum]

/-- Lemma 3 with the nonnegative triangular inverse, positive diagonal and the
printed inverse formulas for the two comparison vectors. -/
theorem m_matrix_perturbation_complete {m : ℕ} (L U : Matrix (Fin m) (Fin m) ℝ)
    (hL_lower : ∀ j i : Fin m, j.1 < i.1 → L j i = 0)
    (hL_diag : ∀ j : Fin m, L j j < 0)
    (hL_off : ∀ j i : Fin m, i.1 < j.1 → 0 ≤ L j i)
    (hU_upper : ∀ j i : Fin m, i.1 ≤ j.1 → U j i = 0) :
    let x₀ : Fin m → ℝ := (-L)⁻¹.mulVec (fun _ => 1)
    let η : ℝ := ∑ j : Fin m,
      (∑ i : Fin m, if j.1 < i.1 then |U j i| * x₀ i else 0) / (|L j j| * x₀ j)
    IsUnit (-L).det ∧
      (∀ j i, 0 ≤ (-L)⁻¹ j i) ∧ (∀ j, 0 < (-L)⁻¹ j j) ∧
      (∀ j, 0 < x₀ j) ∧
      (η < 1 / 2 → IsUnit (L + U).det ∧
        ∀ j : Fin m,
          let x := (L + U)⁻¹.mulVec (fun _ => -1)
          (1 - 2 * η) / (1 - η) * x₀ j ≤ x j ∧ x j ≤ 1 / (1 - η) * x₀ j) := by
  intro x₀ η
  obtain ⟨hNeg, hNN, hDiag⟩ := lower_inverse_nonneg_pos_diagonal (-L)
    (fun j i h => by simp [hL_lower j i h]) (fun j => by simpa using neg_pos.mpr (hL_diag j))
    (fun j i h => by simpa using neg_nonpos.mpr (hL_off j i h))
  obtain ⟨hXPos, hXSolve, hPert⟩ := m_matrix_perturbation L U hL_lower hL_diag hL_off hU_upper
  have hX₀ : fwdSolve (-L) (fun _ => 1) = x₀ := solve_eq_inverse (-L) hNeg hXSolve
  rw [hX₀] at hXPos hPert
  refine ⟨hNeg, hNN, hDiag, hXPos, fun hη => ?_⟩
  obtain ⟨hDet, x, hSolve, hBounds⟩ := hPert hη
  rw [solve_eq_inverse (L + U) hDet hSolve] at hBounds
  exact ⟨hDet, hBounds⟩

/-- The inverse formulation also holds for the transposed perturbation. -/
theorem m_matrix_perturbation_transpose_complete {m : ℕ} (L U : Matrix (Fin m) (Fin m) ℝ)
    (hL_lower : ∀ j i : Fin m, j.1 < i.1 → L j i = 0)
    (hL_diag : ∀ j : Fin m, L j j < 0)
    (hL_off : ∀ j i : Fin m, i.1 < j.1 → 0 ≤ L j i)
    (hU_upper : ∀ j i : Fin m, i.1 ≤ j.1 → U j i = 0) :
    let a₀ : Fin m → ℝ := (-Lᵀ)⁻¹.mulVec (fun _ => 1)
    let η : ℝ := ∑ i : Fin m,
      (∑ j : Fin m, if j.1 < i.1 then |U j i| * a₀ j else 0) / (|L i i| * a₀ i)
    IsUnit (-Lᵀ).det ∧
      (∀ j i, 0 ≤ (-Lᵀ)⁻¹ j i) ∧ (∀ j, 0 < (-Lᵀ)⁻¹ j j) ∧
      (∀ j, 0 < a₀ j) ∧
      (η < 1 / 2 → IsUnit (L + U)ᵀ.det ∧
        ∀ j : Fin m,
          let a := (L + U)ᵀ⁻¹.mulVec (fun _ => -1)
          (1 - 2 * η) / (1 - η) * a₀ j ≤ a j ∧ a j ≤ 1 / (1 - η) * a₀ j) := by
  intro a₀ η
  obtain ⟨hNeg, hNN, hDiag⟩ := lower_inverse_nonneg_pos_diagonal (-L)
    (fun j i h => by simp [hL_lower j i h]) (fun j => by simpa using neg_pos.mpr (hL_diag j))
    (fun j i h => by simpa using neg_nonpos.mpr (hL_off j i h))
  have hNegT : IsUnit (-Lᵀ).det := by
    rw [← Matrix.transpose_neg, Matrix.det_transpose]
    exact hNeg
  have hInverse : (-Lᵀ)⁻¹ = ((-L)⁻¹)ᵀ := by
    rw [← Matrix.transpose_neg, Matrix.transpose_nonsing_inv]
  obtain ⟨hPos, hSolve, hPert⟩ :=
    m_matrix_perturbation_transpose L U hL_lower hL_diag hL_off hU_upper
  have hA₀ := solve_eq_inverse (-Lᵀ) hNegT hSolve
  change _ = a₀ at hA₀
  rw [hA₀] at hPos hPert
  refine ⟨hNegT, ?_, ?_, hPos, fun hη => ?_⟩
  · rw [hInverse]
    exact fun j i => hNN i j
  · rw [hInverse]
    exact hDiag
  · obtain ⟨hDet, a, hSolveA, hBounds⟩ := hPert hη
    rw [solve_eq_inverse (L + U)ᵀ hDet hSolveA] at hBounds
    exact ⟨hDet, hBounds⟩

end InfoTheory.PaperProofs.ShannonCapacityComplementProduct

open Lean InfoTheory.PaperProofs.ShannonCapacityComplementProduct in
run_cmd do
  for decl in [``m_matrix_perturbation_complete, ``m_matrix_perturbation_transpose_complete] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
