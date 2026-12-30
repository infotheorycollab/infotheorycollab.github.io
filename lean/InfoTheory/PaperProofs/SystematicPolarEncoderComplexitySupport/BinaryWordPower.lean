import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PrunedCircuit
import Mathlib.Algebra.BigOperators.Group.Finset.Pi

/-! Row and column words for Kronecker powers of a two-by-two kernel. -/

open Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- The Kronecker power written in the same coordinates as the polar transforms. -/
def binaryWordPower {F : Type*} [CommMonoid F] (B : Matrix Bool Bool F) (t : ℕ) :
    Matrix (Word t) (Word t) F := fun x y => ∏ j, B (x j) (y j)

theorem binaryWordPower_mul {F : Type*} [CommSemiring F] (A B : Matrix Bool Bool F) (t : ℕ) :
    binaryWordPower (A * B) t = binaryWordPower A t * binaryWordPower B t := by
  classical
  ext x y
  simp only [binaryWordPower, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  have h := Finset.sum_prod_piFinset (Finset.univ : Finset Bool)
    (fun j : Fin t => fun c => A (x j) c * B c (y j))
  rw [Fintype.piFinset_univ] at h
  exact h.symm

theorem binaryWordPower_headKernel {F : Type*} [CommSemiring F] (φ : ZMod 2 →+* F) (t : ℕ) :
    binaryWordPower (headKernel.map φ) t = (upper t).map φ := by
  classical
  ext x y
  simp only [binaryWordPower, Matrix.map_apply, headKernel, upper_entry, apply_ite φ, map_zero, map_one]
  exact Fintype.prod_boole

/-- The mask that swaps the two inputs is a single scaled wire per output
    at every tensor depth. -/
theorem binaryWordPower_flip_mask {F : Type*} [CommSemiring F] (a : Bool → F) (t : ℕ) :
    let M : Matrix Bool Bool F := fun x y => if y = !x then a x else 0
    ∀ x : Word t, ∀ y : Word t,
      binaryWordPower M t x y = if y = (fun j => !(x j)) then ∏ j, a (x j) else 0 := by
  classical
  dsimp only
  intro x y
  by_cases h : y = (fun j => !(x j))
  · subst y
    simp [binaryWordPower]
  · rw [ite_eq_right h]
    change (∏ j : Fin t, if y j = !(x j) then a (x j) else 0) = 0
    have hDiff : ∃ j, y j ≠ !(x j) := by
      by_contra! hSame
      exact h (funext hSame)
    obtain ⟨j, hj⟩ := hDiff
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
