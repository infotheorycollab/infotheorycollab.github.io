import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.Diagonal

/-! The normalized Padé trace bound in the original coordinates. -/

namespace InfoTheory.PaperProofs.BinaryIsiCapacityBounds

open scoped Matrix

/-- The normalized Padé trace bound after an orthogonal change of basis. The
rate cap is given by the nonnegative eigenvalues of the signal matrix. -/
theorem pade_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (e : ι → ℝ) (Q M W : Matrix ι ι ℝ)
    (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1)
    (hM : M = Q * Matrix.diagonal e * Qᵀ) (he : ∀ i, 0 ≤ e i)
    (hW : W.IsSymm) (hne : W ≠ 0) {J : ℝ}
    (hj : J ≤ (∑ i, Real.log (1 + e i)) / (2 * (Fintype.card ι : ℝ))) :
    ((W * M).trace / (Fintype.card ι : ℝ)) ^ 2 /
      (4 * ((W ^ 2 * (1 + (2 / 3 : ℝ) • M)).trace / (Fintype.card ι : ℝ))) ≤
      M.trace / (2 * (Fintype.card ι : ℝ)) - J := by
  let C (A : Matrix ι ι ℝ) := Qᵀ * A * Q
  have hC_mul (A B : Matrix ι ι ℝ) : C (A * B) = C A * C B := by
    change Qᵀ * (A * B) * Q = Qᵀ * A * Q * (Qᵀ * B * Q)
    calc
      _ = Qᵀ * A * (Q * Qᵀ) * B * Q := by
        simp only [hQQt, mul_one, mul_assoc]
      _ = _ := by simp only [mul_assoc]
  have hC_trace (A : Matrix ι ι ℝ) : (C A).trace = A.trace := by
    change (Qᵀ * A * Q).trace = A.trace
    rw [Matrix.trace_mul_cycle, hQQt, one_mul]
  have hC_one : C 1 = 1 := by simp only [C, mul_one, hQtQ]
  have hCM : C M = Matrix.diagonal e := by
    change Qᵀ * M * Q = _
    rw [hM]
    calc
      _ = (Qᵀ * Q) * Matrix.diagonal e * (Qᵀ * Q) := by simp only [mul_assoc]
      _ = _ := by simp only [hQtQ, one_mul, mul_one]
  have hC_weight : C (1 + (2 / 3 : ℝ) • M) =
      1 + (2 / 3 : ℝ) • Matrix.diagonal e := by
    change Qᵀ * (1 + (2 / 3 : ℝ) • M) * Q = _
    rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
    change C 1 + (2 / 3 : ℝ) • C M = _
    rw [hC_one, hCM]
  have hC_symm : (C W).IsSymm := by
    simp only [C, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose,
      hW.eq, mul_assoc]
  have hC_ne : C W ≠ 0 := by
    intro hz
    have hback : Q * C W * Qᵀ = W := by
      change Q * (Qᵀ * W * Q) * Qᵀ = W
      calc
        _ = (Q * Qᵀ) * W * (Q * Qᵀ) := by simp only [mul_assoc]
        _ = _ := by simp only [hQQt, one_mul, mul_one]
    rw [hz, mul_zero, zero_mul] at hback
    exact hne hback.symm
  have hlinear : (W * M).trace = (C W * Matrix.diagonal e).trace := by
    rw [← hCM, ← hC_mul, hC_trace]
  have hC_sq : C (W ^ 2) = C W ^ 2 := by
    simp only [pow_two, hC_mul]
  have henergy : (W ^ 2 * (1 + (2 / 3 : ℝ) • M)).trace =
      ((C W) ^ 2 * (1 + (2 / 3 : ℝ) • Matrix.diagonal e)).trace := by
    rw [← hC_weight, ← hC_sq, ← hC_mul, hC_trace]
  have htrace : M.trace = (Matrix.diagonal e).trace := by
    rw [← hCM, hC_trace]
  rw [hlinear, henergy, htrace]
  exact pade_diagonal e (C W) he hC_symm hC_ne hj

open Lean Elab Command in
run_cmd do
  let n := ``pade_orthogonal
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.BinaryIsiCapacityBounds
