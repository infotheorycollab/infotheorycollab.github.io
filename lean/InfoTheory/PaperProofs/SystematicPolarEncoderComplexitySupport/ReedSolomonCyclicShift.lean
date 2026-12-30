import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.ReedSolomonCyclicFourier

/-! The cyclic shift and actual evaluation action of the Fourier parity map. -/

open Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem cyclicEvaluation_det_isUnit {F : Type*} [Field F] {k : ℕ} {ω : F}
    (hω : IsPrimitiveRoot ω k) (hK : (k : F) ≠ 0) :
    IsUnit (cyclicEvaluationMatrix k ω).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp
    (IsUnit.of_mul_eq_one _ (cyclicEvaluation_mul_interpolation hω hK))

/-- Applying the systematic map to even evaluations adjusts the coefficient
phase before taking the same Fourier transform. -/
theorem reedSolomon_cyclic_mul_even {F : Type*} [Field F] {k : ℕ} {ξ : F}
    (hk : 0 < k) (hξ : IsPrimitiveRoot ξ (2 * k)) (hK : (k : F) ≠ 0) :
    reedSolomonCyclicMap k ξ * cyclicEvaluationMatrix k (ξ ^ 2) =
      cyclicEvaluationMatrix k (ξ ^ 2) * Matrix.diagonal (fun j : Fin k => ξ ^ j.val) := by
  unfold reedSolomonCyclicMap
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _
    (cyclicEvaluation_det_isUnit (reedSolomon_primitive_square hk hξ) hK), Matrix.mul_one]

/-- The actual parity word evaluates the same polynomial on the odd grid. -/
theorem reedSolomon_cyclic_odd_evaluations {F : Type*} [Field F] {k : ℕ} {ξ : F}
    (hk : 0 < k) (hξ : IsPrimitiveRoot ξ (2 * k)) (hK : (k : F) ≠ 0)
    (x : Fin k → F) (a : Fin k) :
    (reedSolomonCyclicMap k ξ *ᵥ (cyclicEvaluationMatrix k (ξ ^ 2) *ᵥ x)) a =
      ∑ j : Fin k, (ξ * (ξ ^ 2) ^ a.val) ^ j.val * x j := by
  rw [Matrix.mulVec_mulVec, reedSolomon_cyclic_mul_even hk hξ hK]
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.mul_diagonal, cyclicEvaluationMatrix, mul_pow]
  ring

/-- The left cyclic shift of one evaluation coordinate. -/
def reedSolomonCyclicShift {F : Type*} [Field F] {k : ℕ} (hk : 0 < k) :
    Matrix (Fin k) (Fin k) F :=
  fun a b => if b = ⟨(a.val + 1) % k, Nat.mod_lt _ hk⟩ then 1 else 0

theorem reedSolomonCyclicShift_mulVec {F : Type*} [Field F] {k : ℕ} (hk : 0 < k)
    (v : Fin k → F) (a : Fin k) :
    (reedSolomonCyclicShift hk *ᵥ v) a = v ⟨(a.val + 1) % k, Nat.mod_lt _ hk⟩ := by
  simp [Matrix.mulVec, dotProduct, reedSolomonCyclicShift, ite_mul]

/-- Two odd-grid phase shifts give the printed cyclic reindexing. -/
theorem reedSolomon_cyclic_square_shift {F : Type*} [Field F] {k : ℕ} {ξ : F}
    (hk : 0 < k) (hξ : IsPrimitiveRoot ξ (2 * k)) (hK : (k : F) ≠ 0) :
    reedSolomonCyclicMap k ξ * reedSolomonCyclicMap k ξ = reedSolomonCyclicShift hk := by
  classical
  let ω := ξ ^ 2
  let A := cyclicEvaluationMatrix k ω
  let D := Matrix.diagonal (fun j : Fin k => ξ ^ j.val)
  let T := reedSolomonCyclicMap k ξ
  let S : Matrix (Fin k) (Fin k) F := reedSolomonCyclicShift hk
  have hω := reedSolomon_primitive_square hk hξ
  have hdet := cyclicEvaluation_det_isUnit hω hK
  have hTA : T * A = A * D := reedSolomon_cyclic_mul_even hk hξ hK
  have hPeriod : ω ^ k = 1 := hω.pow_eq_one
  have hMod (a : Fin k) : ω ^ ((a.val + 1) % k) = ω ^ (a.val + 1) := by
    conv_rhs =>
      rw [← Nat.mod_add_div (a.val + 1) k]
    simp only [pow_add, pow_mul, hPeriod, one_pow, mul_one]
  have hShift : S * A = (A * D) * D := by
    ext a j
    change (S * A) a j = ((A * Matrix.diagonal (fun u : Fin k => ξ ^ u.val)) *
      Matrix.diagonal (fun u : Fin k => ξ ^ u.val)) a j
    rw [Matrix.mul_diagonal, Matrix.mul_diagonal]
    simp only [S, A, Matrix.mul_apply, reedSolomonCyclicShift, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, cyclicEvaluationMatrix]
    rw [hMod, pow_succ, mul_pow]
    have hSquare : (ω : F) ^ j.val = (ξ ^ j.val) ^ 2 := by
      dsimp [ω]
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    rw [hSquare]
    ring
  have hEq : (T * T) * A = S * A := by
    calc
      _ = T * (T * A) := Matrix.mul_assoc _ _ _
      _ = T * (A * D) := congrArg (T * ·) hTA
      _ = (T * A) * D := (Matrix.mul_assoc _ _ _).symm
      _ = _ := by rw [hTA, hShift]
  have hDetA : IsUnit A.det := hdet
  calc
    T * T = ((T * T) * A) * A⁻¹ := (Matrix.mul_nonsing_inv_cancel_right A _ hDetA).symm
    _ = (S * A) * A⁻¹ := congrArg (· * A⁻¹) hEq
    _ = S := Matrix.mul_nonsing_inv_cancel_right A _ hDetA

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
