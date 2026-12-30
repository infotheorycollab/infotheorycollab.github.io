import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-! Finite Schur test and the Frobenius comparison for Euclidean matrix norms. -/

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem row_energy_le {I : Type*} [Fintype I] (a x : I → ℂ) :
    ‖∑ j, a j * x j‖ ^ 2 ≤ (∑ j, ‖a j‖) * ∑ j, ‖a j‖ * ‖x j‖ ^ 2 := by
  classical
  have hTri : ‖∑ j, a j * x j‖ ≤ ∑ j, ‖a j‖ * ‖x j‖ := by
    simpa only [norm_mul] using (norm_sum_le Finset.univ (fun j => a j * x j))
  refine (pow_le_pow_left₀ (norm_nonneg _) hTri _).trans ?_
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun _ _ => norm_nonneg _
  · intro j _
    positivity
  · intro j _
    apply Eq.le
    ring

/-- A bound on every row sum and column sum controls the Euclidean operator norm. -/
theorem complexMatrix_schur_norm_le {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) {R C : ℝ} (hR₀ : 0 ≤ R) (hC₀ : 0 ≤ C)
    (hRows : ∀ i, (∑ j, ‖A i j‖) ≤ R)
    (hCols : ∀ j, (∑ i, ‖A i j‖) ≤ C) :
    ‖A‖ ≤ Real.sqrt (R * C) := by
  classical
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine (Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) A).opNorm_le_bound (Real.sqrt_nonneg _) fun x => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM, mul_pow, Real.sq_sqrt (mul_nonneg hR₀ hC₀),
    EuclideanSpace.norm_sq_eq]
  let v := WithLp.ofLp x
  calc
    _ ≤ ∑ i, R * ∑ j, ‖A i j‖ * ‖v j‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      refine (row_energy_le (A i) v).trans ?_
      exact mul_le_mul_of_nonneg_right (hRows i) (Finset.sum_nonneg fun _ _ => by positivity)
    _ = R * ∑ j, (∑ i, ‖A i j‖) * ‖v j‖ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ R * (∑ j, C * ‖v j‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hR₀
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hCols j) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, mul_assoc]

/-- The explicit Frobenius norm squared is the sum of the column energies.
Each column has energy at most the squared Euclidean operator norm. -/
theorem complexMatrix_frobenius_energy_le {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) :
    (∑ i, ∑ j, ‖A i j‖ ^ 2) ≤ Fintype.card I * ‖A‖ ^ 2 := by
  classical
  have hCol (j : I) : (∑ i, ‖A i j‖ ^ 2) ≤ ‖A‖ ^ 2 := by
    let e : EuclideanSpace ℂ I := WithLp.toLp _ (Pi.single j (1 : ℂ))
    have hE : ‖e‖ = 1 := by simp [e]
    have h := Matrix.l2_opNorm_mulVec A e
    rw [hE, mul_one] at h
    change ‖(WithLp.toLp 2 (A *ᵥ Pi.single j 1) : EuclideanSpace ℂ I)‖ ≤ ‖A‖ at h
    have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
    simpa only [EuclideanSpace.norm_sq_eq, e, WithLp.ofLp_toLp, Matrix.mulVec_single_one,
      Matrix.col_apply] using hs
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum fun j _ => hCol j).trans_eq (by simp [nsmul_eq_mul])

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
