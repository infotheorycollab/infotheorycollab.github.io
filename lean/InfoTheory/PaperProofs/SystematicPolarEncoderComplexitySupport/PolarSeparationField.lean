import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.BinaryWordPower
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.SpectralFieldFour

/-! The actual field-four mask and dense conjugate of Corollary 1(b). -/

open Matrix
open scoped Kronecker

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Fact (Irreducible spectralQuadratic) := ⟨spectralQuadratic_irreducible⟩

noncomputable abbrev polarFieldLift : ZMod 2 →+* SpectralFieldFour := AdjoinRoot.of spectralQuadratic

noncomputable def polarSeparationMask : Matrix Bool Bool SpectralFieldFour :=
  fun a b => if b = !a then (if a then spectralRoot else 1) else 0

noncomputable def polarSeparationDense : Matrix Bool Bool SpectralFieldFour :=
  headKernel.map polarFieldLift * polarSeparationMask * headKernel.map polarFieldLift

private theorem polarField_two_zero : (2 : SpectralFieldFour) = 0 := by
  let _ : CharP SpectralFieldFour 2 := charP_of_injective_ringHom polarFieldLift.injective 2
  exact CharP.cast_eq_zero _ _

private theorem polarField_root_nonzero : spectralRoot ≠ 0 := by
  intro h
  have hRelation := spectralRoot_quadratic
  rw [h] at hRelation
  simp at hRelation

theorem polarSeparationDense_entry (a b : Bool) :
    polarSeparationDense a b = if a = false ∧ b = true then spectralRoot ^ 2 else spectralRoot := by
  have hSquare : 1 + spectralRoot = spectralRoot ^ 2 := by
    linear_combination -spectralRoot_quadratic + (spectralRoot + 1) * polarField_two_zero
  cases a <;> cases b <;>
    simp [polarSeparationDense, Matrix.mul_apply, Matrix.map_apply,
      headKernel, polarSeparationMask, hSquare, add_comm]

theorem polarSeparationDense_det : polarSeparationDense.det = spectralRoot := by
  rw [← Matrix.det_reindex_self finTwoEquiv.symm, Matrix.det_fin_two]
  change polarSeparationDense false false * polarSeparationDense true true -
    polarSeparationDense false true * polarSeparationDense true false = _
  simp only [polarSeparationDense_entry, Bool.false_eq_true, Bool.true_eq_false, false_and,
    and_false, eq_self, and_self, ite_true, ite_false]
  have hSquare : 1 + spectralRoot = spectralRoot ^ 2 := by
    linear_combination -spectralRoot_quadratic + (spectralRoot + 1) * polarField_two_zero
  rw [← hSquare]
  linear_combination -spectralRoot * polarField_two_zero

/-- All four entries are nonzero and the determinant is the nonzero field root. -/
theorem polarSeparationDense_properties :
    (∀ a b, polarSeparationDense a b ≠ 0) ∧ IsUnit polarSeparationDense := by
  refine ⟨fun a b => ?_, ?_⟩
  · rw [polarSeparationDense_entry]
    split_ifs
    · exact pow_ne_zero _ polarField_root_nonzero
    · exact polarField_root_nonzero
  · rw [Matrix.isUnit_iff_isUnit_det, polarSeparationDense_det]
    exact isUnit_iff_ne_zero.mpr polarField_root_nonzero

/-- Two passes through the extracted transform around the monomial mask
    compute the batch of the dense Kronecker power. -/
theorem polarSeparation_batch_conjugation {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J J SpectralFieldFour) (hA : A * A = 1) (t : ℕ) :
    let T := A ⊗ₖ (upper t).map polarFieldLift
    let M := (1 : Matrix J J SpectralFieldFour) ⊗ₖ binaryWordPower polarSeparationMask t
    T * M * T = (1 : Matrix J J SpectralFieldFour) ⊗ₖ binaryWordPower polarSeparationDense t := by
  dsimp only
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, hA]
  rw [← binaryWordPower_headKernel, ← binaryWordPower_mul, ← binaryWordPower_mul]
  rfl

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
