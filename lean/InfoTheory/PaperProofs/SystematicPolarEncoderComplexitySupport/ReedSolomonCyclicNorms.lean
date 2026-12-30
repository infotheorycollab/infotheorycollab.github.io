import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.ReedSolomonCyclicFourier
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! The complex systematic Reed–Solomon map preserves Euclidean energy. -/

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem complex_star_mul_self_of_unit_norm {z : ℂ} (h : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, ← Complex.sq_norm, h, one_pow, Complex.ofReal_one]

private theorem complex_star_eq_inv_of_unit_norm {z : ℂ} (h : ‖z‖ = 1) : star z = z⁻¹ :=
  eq_inv_of_mul_eq_one_left (complex_star_mul_self_of_unit_norm h)

/-- The conjugate transpose is the exact inverse for the complex parity map. -/
theorem reedSolomon_cyclic_conjTranspose_mul_self {k : ℕ} {ξ : ℂ}
    (hk : 0 < k) (hξ : IsPrimitiveRoot ξ (2 * k)) :
    (reedSolomonCyclicMap k ξ)ᴴ * reedSolomonCyclicMap k ξ = 1 := by
  classical
  let ω := ξ ^ 2
  let A := cyclicEvaluationMatrix k ω
  let G := cyclicInterpolationMatrix k ω
  let D := Matrix.diagonal (fun j : Fin k => ξ ^ j.val)
  let T := reedSolomonCyclicMap k ξ
  let s : ℂ := (k : ℂ)⁻¹
  have hω := reedSolomon_primitive_square hk hξ
  have hωNorm := hω.norm'_eq_one hk.ne'
  have hξNorm := hξ.norm'_eq_one (Nat.mul_pos (by decide : 0 < 2) hk).ne'
  have hK : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hAG : A * G = 1 := cyclicEvaluation_mul_interpolation hω hK
  have hInv : A⁻¹ = G := Matrix.inv_eq_right_inv hAG
  have hDet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp (IsUnit.of_mul_eq_one _ hAG)
  have hGA : G * A = 1 := by rw [← hInv, Matrix.nonsing_inv_mul _ hDet]
  have hT : T = A * D * G := by unfold T reedSolomonCyclicMap; rw [show
    (cyclicEvaluationMatrix k (ξ ^ 2))⁻¹ = G from hInv]
  have hG : G = s • Aᴴ := by
    ext j b
    have hb : ‖ω ^ b.val‖ = 1 := by rw [norm_pow, hωNorm, one_pow]
    simp only [G, A, s, cyclicInterpolationMatrix, cyclicEvaluationMatrix, Matrix.smul_apply,
      smul_eq_mul, Matrix.conjTranspose_apply, star_pow, complex_star_eq_inv_of_unit_norm hb,
      div_eq_mul_inv, mul_comm]
  have hS : star s = s := by simp [s]
  have hGStar : Gᴴ = s • A := by rw [hG, Matrix.conjTranspose_smul, hS, Matrix.conjTranspose_conjTranspose]
  have hD : Dᴴ * D = 1 := by
    unfold D
    have hDiag : (Matrix.diagonal fun j : Fin k => ξ ^ j.val)ᴴ =
        Matrix.diagonal (fun j : Fin k => star (ξ ^ j.val)) := by
      ext i j
      by_cases hij : i = j
      · subst j; simp
      · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]
    rw [hDiag, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst j
      simp only [ite_true]
      exact complex_star_mul_self_of_unit_norm (by rw [norm_pow, hξNorm, one_pow])
    · simp [h]
  have hTStar : Tᴴ = A * Dᴴ * G := by
    rw [hT, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hGStar, hG]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  change Tᴴ * T = 1
  rw [hTStar, hT]
  calc
    _ = A * (Dᴴ * ((G * A) * (D * G))) := by simp only [Matrix.mul_assoc]
    _ = (A * (Dᴴ * D)) * G := by simp only [hGA, Matrix.one_mul, Matrix.mul_assoc]
    _ = _ := by rw [hD, Matrix.mul_one, hAG]

open scoped Matrix.Norms.L2Operator in
theorem reedSolomon_cyclic_l2_norm {k : ℕ} {ξ : ℂ} (hk : 0 < k)
    (hξ : IsPrimitiveRoot ξ (2 * k)) : ‖reedSolomonCyclicMap k ξ‖ = 1 := by
  let _ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (reedSolomonCyclicMap k ξ)
  rw [reedSolomon_cyclic_conjTranspose_mul_self hk hξ, norm_one] at h
  have he : ‖reedSolomonCyclicMap k ξ‖ ^ 2 = (1 : ℝ) ^ 2 := by rw [pow_two, ← h]; norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp he

theorem reedSolomon_cyclic_frobenius_energy {k : ℕ} {ξ : ℂ} (hk : 0 < k)
    (hξ : IsPrimitiveRoot ξ (2 * k)) :
    (∑ i, ∑ j, ‖reedSolomonCyclicMap k ξ i j‖ ^ 2) = (k : ℝ) := by
  let T := reedSolomonCyclicMap k ξ
  have hCol (j : Fin k) : (∑ i, ‖T i j‖ ^ 2) = 1 := by
    have h := congrFun (congrFun (reedSolomon_cyclic_conjTranspose_mul_self hk hξ) j) j
    change (Tᴴ * T) j j = (1 : Matrix (Fin k) (Fin k) ℂ) j j at h
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    have hRe := congrArg Complex.reCLM h
    rw [map_sum] at hRe
    simp_rw [Complex.reCLM_apply, Matrix.conjTranspose_apply, mul_comm (star _), Complex.star_def,
      Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm, Complex.one_re] at hRe
    exact hRe
  change (∑ i, ∑ j, ‖T i j‖ ^ 2) = _
  rw [Finset.sum_comm]
  simp only [hCol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

open scoped Matrix.Norms.Frobenius in
theorem reedSolomon_cyclic_frobenius_norm {k : ℕ} {ξ : ℂ} (hk : 0 < k)
    (hξ : IsPrimitiveRoot ξ (2 * k)) : ‖reedSolomonCyclicMap k ξ‖ = Real.sqrt k := by
  rw [Matrix.frobenius_norm_def]
  simp only [Real.rpow_two, reedSolomon_cyclic_frobenius_energy hk hξ, Real.sqrt_eq_rpow]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
