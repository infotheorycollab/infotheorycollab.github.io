module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

/-!
# Inverse trace of a block covariance matrix

The block-diagonal covariance minimizes the inverse trace when the diagonal blocks are
fixed. The inequality is strict if there is a nonzero off-diagonal covariance.
-/

public section

noncomputable section

namespace InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoff

open Matrix
open scoped ComplexOrder MatrixOrder Norms.L2Operator

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

private theorem traceRe_nonneg {A : Matrix m m ℂ} (hA : A.PosSemidef) :
    0 ≤ A.trace.re :=
  (Complex.nonneg_iff.mp hA.trace_nonneg).1

private theorem traceRe_pos {A : Matrix m m ℂ} (hA : A.PosSemidef) (hne : A ≠ 0) :
    0 < A.trace.re := by
  rcases lt_or_eq_of_le (traceRe_nonneg hA) with h | h
  · exact h
  · exfalso
    apply hne
    apply hA.trace_eq_zero_iff.mp
    exact Complex.ext (by simpa using h.symm) (by simpa using (Complex.nonneg_iff.mp hA.trace_nonneg).2.symm)

private theorem inverse_antitone_posDef {A B : Matrix n n ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hle : A ≤ B) : B⁻¹ ≤ A⁻¹ := by
  lift A to (Matrix n n ℂ)ˣ using hA.isUnit
  lift B to (Matrix n n ℂ)ˣ using hB.isUnit
  simpa using (CStarAlgebra.inv_le_inv_iff hB.posSemidef.nonneg hA.posSemidef.nonneg).mpr hle

private theorem trace_fromBlocks (A : Matrix m m ℂ) (B : Matrix m n ℂ)
    (C : Matrix n m ℂ) (D : Matrix n n ℂ) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

/-- Removing the off-diagonal covariance cannot increase the inverse-trace sensing loss,
and a nonzero off-diagonal covariance gives a strict decrease. -/
theorem inverse_trace_block_decoupling
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hM : (Matrix.fromBlocks A B Bᴴ D).PosDef) :
    A⁻¹.trace.re + D⁻¹.trace.re ≤ (Matrix.fromBlocks A B Bᴴ D)⁻¹.trace.re ∧
    (B ≠ 0 → A⁻¹.trace.re + D⁻¹.trace.re < (Matrix.fromBlocks A B Bᴴ D)⁻¹.trace.re) := by
  have hA : A.PosDef := by
    have h := hM.submatrix Sum.inl_injective
    have heq : (Matrix.fromBlocks A B Bᴴ D).submatrix Sum.inl Sum.inl = A := by
      ext i j
      rw [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁]
    rwa [heq] at h
  have hD : D.PosDef := by
    have h := hM.submatrix Sum.inr_injective
    have heq : (Matrix.fromBlocks A B Bᴴ D).submatrix Sum.inr Sum.inr = D := by
      ext i j
      rw [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂]
    rwa [heq] at h
  letI := hA.isUnit.invertible
  let S := D - Bᴴ * A⁻¹ * B
  have hS' : S.PosSemidef := (Matrix.PosDef.fromBlocks₁₁ B D hA).mp hM.posSemidef
  have hSUnit : IsUnit S := by
    simpa only [S, invOf_eq_nonsing_inv] using isUnit_fromBlocks_iff_of_invertible₁₁.mp hM.isUnit
  have hS : S.PosDef := hS'.posDef_iff_isUnit.mpr hSUnit
  letI : Invertible (D - Bᴴ * ⅟A * B) :=
    (show IsUnit (D - Bᴴ * ⅟A * B) by simpa only [invOf_eq_nonsing_inv] using hSUnit).invertible
  letI := hM.isUnit.invertible
  let C := A⁻¹ * B
  let W := C * S⁻¹ * Cᴴ
  have hW : W.PosSemidef := hS.inv.posSemidef.mul_mul_conjTranspose_same C
  have hDsubS : (D - S).PosSemidef := by
    simpa only [S, sub_sub_cancel] using hA.inv.posSemidef.conjTranspose_mul_mul_same B
  have hSle : D⁻¹ ≤ S⁻¹ := inverse_antitone_posDef hS hD (Matrix.le_iff.mpr hDsubS)
  have hTraceInv : D⁻¹.trace.re ≤ S⁻¹.trace.re := by
    have h := traceRe_nonneg (Matrix.le_iff.mp hSle)
    rwa [Matrix.trace_sub, Complex.sub_re, sub_nonneg] at h
  have hMatrix :
      (Matrix.fromBlocks A B Bᴴ D)⁻¹ =
        Matrix.fromBlocks (A⁻¹ + W) (-(C * S⁻¹)) (-(S⁻¹ * Cᴴ)) S⁻¹ := by
    rw [← invOf_eq_nonsing_inv, invOf_fromBlocks₁₁_eq]
    simp only [invOf_eq_nonsing_inv, W, C, S, Matrix.conjTranspose_mul,
      hA.inv.isHermitian.eq, Matrix.mul_assoc]
  have hTrace :
      (Matrix.fromBlocks A B Bᴴ D)⁻¹.trace.re = A⁻¹.trace.re + W.trace.re + S⁻¹.trace.re := by
    rw [hMatrix, trace_fromBlocks, Matrix.trace_add, Complex.add_re, Complex.add_re]
  constructor
  · linarith [traceRe_nonneg hW]
  · intro hB
    have hWne : W ≠ 0 := by
      intro hZero
      have hLoewner : ∀ z : m → ℂ, star z ⬝ᵥ (W *ᵥ z) = 0 := by simp [hZero]
      have hVec (z : m → ℂ) : Cᴴ *ᵥ z = 0 := by
        by_contra hne
        have hq := hS.inv.dotProduct_mulVec_pos hne
        have heq := hLoewner z
        have hf : star (Cᴴ *ᵥ z) = star z ᵥ* C := by
          rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
        rw [show W = C * S⁻¹ * Cᴴ from rfl, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← hf] at heq
        exact hq.ne' heq
      have hC : C = 0 := by
        have hStar : Cᴴ = 0 := by
          ext i j
          simpa [Matrix.mulVec_single] using congrFun (hVec (Pi.single j 1)) i
        exact Matrix.conjTranspose_injective (hStar.trans Matrix.conjTranspose_zero.symm)
      apply hB
      calc
        B = A * C := (Matrix.mul_nonsing_inv_cancel_left A B (Matrix.isUnit_det_of_invertible A)).symm
        _ = 0 := by simp [hC]
    linarith [traceRe_pos hW hWne]

/-- The inverse trace equals that of the two diagonal blocks exactly when the cross
covariance vanishes. -/
theorem inverse_trace_block_decoupling_eq_iff
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hM : (Matrix.fromBlocks A B Bᴴ D).PosDef) :
    A⁻¹.trace.re + D⁻¹.trace.re = (Matrix.fromBlocks A B Bᴴ D)⁻¹.trace.re ↔ B = 0 := by
  constructor
  · intro hEq
    by_contra hB
    exact ((inverse_trace_block_decoupling A B D hM).2 hB).ne hEq
  · rintro rfl
    have hU : IsUnit (Matrix.fromBlocks A (0 : Matrix m n ℂ) 0 D) := by simpa using hM.isUnit
    have hAD : IsUnit A ∧ IsUnit D := Matrix.isUnit_fromBlocks_zero₂₁.mp hU
    rw [Matrix.conjTranspose_zero, Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff A 0 D
      (iff_of_true hAD.1 hAD.2), trace_fromBlocks, Complex.add_re]

end InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoff
