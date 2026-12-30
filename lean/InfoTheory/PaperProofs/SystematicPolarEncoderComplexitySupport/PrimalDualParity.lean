import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.Mul

/-! Systematic parity under duality and the role of the two distance constraints. -/

open Matrix

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- A pair of coordinate blocks is orthogonal to the graph of the primal
systematic parity map exactly when it belongs to the graph of the transpose,
with the complementary block taken as information coordinates. -/
theorem systematicDual_parity_transpose {I J : Type*} [Fintype I] [Fintype J]
    (P : Matrix J I (ZMod 2)) (u : I → ZMod 2) (v : J → ZMod 2) :
    (∀ x : I → ZMod 2, u ⬝ᵥ x + v ⬝ᵥ (P *ᵥ x) = 0) ↔ u = Pᵀ *ᵥ v := by
  classical
  constructor
  · intro h
    funext i
    have hi := h (Pi.single i 1)
    rw [← dotProduct_transpose_mulVec, dotProduct_single_one, dotProduct_comm
      (Pi.single i 1), dotProduct_single_one] at hi
    exact CharTwo.add_eq_zero.mp hi
  · rintro rfl x
    rw [← dotProduct_transpose_mulVec, dotProduct_comm x]
    exact CharTwo.add_eq_zero.mpr rfl

/-- The systematic code's distance is at least two exactly when its parity
columns are nonzero. The left side expresses absence of a codeword of weight
one in either coordinate block. -/
theorem systematicCode_no_single_iff_no_zero_columns {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (P : Matrix J I (ZMod 2)) :
    ((∀ i : I, (0 : J → ZMod 2) ≠ P *ᵥ Pi.single i 1) ∧
      (∀ j : J, Pi.single j (1 : ZMod 2) ≠ P *ᵥ (0 : I → ZMod 2))) ↔
    ∀ i : I, ∃ j : J, P j i ≠ 0 := by
  classical
  constructor
  · rintro ⟨h, _⟩ i
    by_contra! hi
    apply h i
    funext j
    simpa only [Pi.zero_apply, Matrix.mulVec, dotProduct_single_one] using (hi j).symm
  · intro h
    refine ⟨?_, ?_⟩
    · intro i hi
      obtain ⟨j, hj⟩ := h i
      apply hj
      simpa only [Pi.zero_apply, Matrix.mulVec, dotProduct_single_one] using (congrFun hi j).symm
    · intro j hj
      have hc := congrFun hj j
      simpa using hc

/-- The corresponding distance condition for the dual is exactly the
nonvanishing of all primal parity rows. -/
theorem systematicDual_no_single_iff_no_zero_rows {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (P : Matrix J I (ZMod 2)) :
    ((∀ j : J, ¬∀ x : I → ZMod 2, (0 : I → ZMod 2) ⬝ᵥ x +
        (Pi.single j (1 : ZMod 2)) ⬝ᵥ (P *ᵥ x) = 0) ∧
      (∀ i : I, ¬∀ x : I → ZMod 2, (Pi.single i (1 : ZMod 2)) ⬝ᵥ x +
        (0 : J → ZMod 2) ⬝ᵥ (P *ᵥ x) = 0)) ↔
    ∀ j : J, ∃ i : I, P j i ≠ 0 := by
  simp only [systematicDual_parity_transpose]
  exact systematicCode_no_single_iff_no_zero_columns Pᵀ

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
