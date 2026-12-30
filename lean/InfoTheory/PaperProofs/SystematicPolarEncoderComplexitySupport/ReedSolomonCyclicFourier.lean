import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.FieldSimp

/-! Finite Fourier interpolation at the even and odd evaluation points. -/

open Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Evaluation of the coefficient vector at powers of the primitive root. -/
def cyclicEvaluationMatrix {F : Type*} [Field F] (k : ℕ) (ω : F) :
    Matrix (Fin k) (Fin k) F := fun a j => (ω ^ a.val) ^ j.val

/-- Inverse Fourier entries, with the printed normalization. -/
def cyclicInterpolationMatrix {F : Type*} [Field F] (k : ℕ) (ω : F) :
    Matrix (Fin k) (Fin k) F := fun j b => ((ω ^ b.val)⁻¹) ^ j.val / (k : F)

theorem cyclicEvaluationMatrix_entry {F : Type*} [Field F] {k : ℕ} (ω : F) (a j : Fin k) :
    cyclicEvaluationMatrix k ω a j = ω ^ (a.val * j.val) := by
  simp only [cyclicEvaluationMatrix, pow_mul]

/-- Every power of the primitive root is another root of unity of this period. -/
theorem cyclic_root_power_period {F : Type*} [Field F] {k : ℕ} {ω : F}
    (hω : IsPrimitiveRoot ω k) (a : ℕ) : (ω ^ a) ^ k = 1 := by
  rw [← pow_mul, Nat.mul_comm a k, pow_mul, hω.pow_eq_one, one_pow]

/-- Distinct evaluation points have orthogonal normalized Fourier rows. -/
theorem cyclicEvaluation_orthogonality {F : Type*} [Field F] {k : ℕ} {ω : F}
    (hω : IsPrimitiveRoot ω k) (a b : Fin k) :
    (∑ j : Fin k, ((ω ^ a.val) / (ω ^ b.val)) ^ j.val) = if a = b then (k : F) else 0 := by
  classical
  have hz := hω.ne_zero (Nat.ne_zero_of_lt a.isLt)
  have hb : ω ^ b.val ≠ 0 := pow_ne_zero _ hz
  by_cases hab : a = b
  · subst b
    simp [div_self hb]
  · have hq : ω ^ a.val / ω ^ b.val ≠ 1 := by
      intro he
      exact hab (Fin.ext (hω.pow_inj a.isLt b.isLt ((div_eq_one_iff_eq hb).mp he)))
    have hpow : (ω ^ a.val / ω ^ b.val) ^ k = 1 := by
      rw [div_pow, cyclic_root_power_period hω, cyclic_root_power_period hω, div_one]
    rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hq, hpow, sub_self, zero_div]
    simp [hab]

theorem cyclicEvaluation_mul_interpolation {F : Type*} [Field F] {k : ℕ} {ω : F}
    (hω : IsPrimitiveRoot ω k) (hk : (k : F) ≠ 0) :
    cyclicEvaluationMatrix k ω * cyclicInterpolationMatrix k ω = 1 := by
  classical
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hEntry (j : Fin k) : cyclicEvaluationMatrix k ω a j * cyclicInterpolationMatrix k ω j b =
      ((ω ^ a.val) / (ω ^ b.val)) ^ j.val / (k : F) := by
    simp only [cyclicEvaluationMatrix, cyclicInterpolationMatrix, div_eq_mul_inv, mul_pow]
    ring
  simp_rw [hEntry]
  rw [← Finset.sum_div, cyclicEvaluation_orthogonality hω]
  by_cases hab : a = b <;> simp [hab, hk]

theorem cyclicEvaluationMatrix_inv {F : Type*} [Field F] {k : ℕ} {ω : F}
    (hω : IsPrimitiveRoot ω k) (hk : (k : F) ≠ 0) :
    (cyclicEvaluationMatrix k ω)⁻¹ = cyclicInterpolationMatrix k ω :=
  Matrix.inv_eq_right_inv (cyclicEvaluation_mul_interpolation hω hk)

/-- The systematic even-to-odd evaluation map as the printed diagonal conjugate. -/
noncomputable def reedSolomonCyclicMap {F : Type*} [Field F] (k : ℕ) (ξ : F) :
    Matrix (Fin k) (Fin k) F :=
  cyclicEvaluationMatrix k (ξ ^ 2) * Matrix.diagonal (fun j : Fin k => ξ ^ j.val) *
    (cyclicEvaluationMatrix k (ξ ^ 2))⁻¹

theorem reedSolomon_primitive_square {F : Type*} [Field F] {k : ℕ} {ξ : F}
    (hk : 0 < k) (hξ : IsPrimitiveRoot ξ (2 * k)) :
    IsPrimitiveRoot (ξ ^ 2) k :=
  IsPrimitiveRoot.pow (Nat.mul_pos (by decide : 0 < 2) hk) hξ rfl

theorem reedSolomon_root_half {F : Type*} [Field F] {k : ℕ} {ξ : F}
    (hk : 0 < k) (hξ : IsPrimitiveRoot ξ (2 * k)) : ξ ^ k = -1 := by
  have hroot : IsPrimitiveRoot (ξ ^ k) 2 :=
    IsPrimitiveRoot.pow (Nat.mul_pos (by decide : 0 < 2) hk) hξ (Nat.mul_comm _ _)
  exact hroot.eq_neg_one_of_two_right

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
