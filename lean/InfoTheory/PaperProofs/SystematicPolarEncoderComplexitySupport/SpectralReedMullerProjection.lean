import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.SpectralIdentity
import Mathlib.Data.ZMod.Basic

/-! Extension of the binary Reed--Muller systematic projections and their threshold spectrum. -/

open Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

theorem wordWeight_mono {m : ℕ} {v w : Word m} (h : v ≤ w) :
    wordWeight v ≤ wordWeight w := by
  unfold wordWeight
  apply Finset.sum_le_sum
  intro i _
  have hi := h i
  have hf : ¬ (true ≤ false) := by decide
  cases hv : v i <;> cases hw : w i <;> simp_all

private noncomputable def rmWeightDiagonal (F : Type*) [Zero F] [One F] (m k : ℕ) :
    Matrix (Word m) (Word m) F :=
  diagonal fun v => if wordWeight v ≤ k then 1 else 0

/-- Extend the actual canonical binary projection coefficientwise to a
characteristic-two field. -/
noncomputable def reedMullerProjectionOver (F : Type*) [Field F] [CharP F 2] (m k : ℕ) :
    Matrix (Word m) (Word m) F :=
  (canonicalProjection (zeta m) (fun v => wordWeight v ≤ k)).map (ZMod.castHom (dvd_refl 2) F)

theorem reedMullerProjectionOver_eq {F : Type*} [Field F] [CharP F 2] (m k : ℕ) :
    reedMullerProjectionOver F m k = zetaOver m * rmWeightDiagonal F m k * zetaOver m := by
  classical
  let f : ZMod 2 →+* F := ZMod.castHom (dvd_refl 2) F
  have hZ : (zeta m).map f = zetaOver m := by
    ext x y
    by_cases h : y ≤ x <;> simp [Matrix.map_apply, zeta_entry, zetaOver, h]
  have hD : (indicatorDiagonal (fun v : Word m => wordWeight v ≤ k)).map f = rmWeightDiagonal F m k := by
    ext x y
    by_cases hxy : x = y
    · subst y
      by_cases h : wordWeight x ≤ k <;> simp [Matrix.map_apply, indicatorDiagonal, rmWeightDiagonal, h]
    · simp [Matrix.map_apply, indicatorDiagonal, rmWeightDiagonal, hxy]
  change (canonicalProjection (zeta m) (fun v => wordWeight v ≤ k)).map f = _
  rw [lower_canonicalProjection _ (fun x y hxy hx => (wordWeight_mono hxy).trans hx)]
  simp only [Matrix.map_mul, hZ, hD]

/-- A linear combination of the actual projections has the displayed
step-function diagonal in the common zeta conjugation. -/
theorem reedMullerProjectionOver_sum {F : Type*} [Field F] [CharP F 2]
    (m : ℕ) (K : Finset ℕ) (c : ℕ → F) :
    (∑ k ∈ K, c k • reedMullerProjectionOver F m k) = zetaOver m *
      diagonal (fun v => ∑ k ∈ K, if wordWeight v ≤ k then c k else 0) * zetaOver m := by
  classical
  have hDiag : (∑ k ∈ K, c k • rmWeightDiagonal F m k) =
      diagonal (fun v => ∑ k ∈ K, if wordWeight v ≤ k then c k else 0) := by
    ext x y
    by_cases h : x = y
    · subst y
      simp [Matrix.sum_apply, Matrix.smul_apply, rmWeightDiagonal, smul_eq_mul, apply_ite]
    · simp [Matrix.sum_apply, Matrix.smul_apply, rmWeightDiagonal, Matrix.diagonal_apply_ne, h]
  rw [← hDiag, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [reedMullerProjectionOver_eq, Matrix.mul_smul, Matrix.smul_mul]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
