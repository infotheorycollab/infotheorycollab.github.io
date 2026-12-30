import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Fin

/-! Exact tensor powers, reindexing, and triangular blocks for an arbitrary kernel alphabet. -/

open Matrix
open scoped BigOperators Kronecker

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

abbrev KernelWord (l m : ℕ) := Fin m → Fin l

/-- Tensor powers in the coordinate convention of the multi-kernel encoder. -/
def kernelTensor {F : Type*} [CommSemiring F] {l : ℕ} (m : ℕ)
    (A : Matrix (Fin l) (Fin l) F) : Matrix (KernelWord l m) (KernelWord l m) F :=
  fun x y => ∏ i : Fin m, A (x i) (y i)

theorem kernelTensor_mul {F : Type*} [CommSemiring F] {l : ℕ} (m : ℕ)
    (A B : Matrix (Fin l) (Fin l) F) :
    kernelTensor m (A * B) = kernelTensor m A * kernelTensor m B := by
  classical
  ext x y
  simp only [kernelTensor, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  have h := Finset.sum_prod_piFinset (Finset.univ : Finset (Fin l))
    (fun i : Fin m => fun j => A (x i) j * B j (y i))
  rw [Fintype.piFinset_univ] at h
  exact h.symm

theorem kernelTensor_one {F : Type*} [CommSemiring F] {l : ℕ} (m : ℕ) :
    kernelTensor m (1 : Matrix (Fin l) (Fin l) F) = 1 := by
  classical
  ext x y
  rw [kernelTensor, Matrix.one_apply]
  simp only [Matrix.one_apply, Fintype.prod_boole, funext_iff]
  by_cases h : ∀ i : Fin m, x i = y i <;> simp [h]

theorem kernelTensor_nonsing_inv {F : Type*} [Field F] {l : ℕ} (m : ℕ)
    (A : Matrix (Fin l) (Fin l) F) (hA : IsUnit A.det) :
    (kernelTensor m A)⁻¹ = kernelTensor m A⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [← kernelTensor_mul, Matrix.mul_nonsing_inv A hA, kernelTensor_one]

/-- A permutation kernel becomes coordinate-by-coordinate wire relabeling. -/
theorem kernelTensor_permutation {F : Type*} [CommSemiring F] {l : ℕ} (m : ℕ)
    (σ : Fin l ≃ Fin l) :
    kernelTensor m (fun i j => if i = σ j then (1 : F) else 0) =
      fun x y => if x = σ ∘ y then 1 else 0 := by
  classical
  ext x y
  simp only [kernelTensor, Fintype.prod_boole, funext_iff, Function.comp_apply]
  by_cases h : ∀ i : Fin m, x i = σ (y i) <;> simp [h]

/-- Splitting a word into a prefix and a suffix gives the exact
Kronecker product of their kernel tensor powers. -/
theorem kernelTensor_append {F : Type*} [CommSemiring F] {l : ℕ} (s t : ℕ)
    (A : Matrix (Fin l) (Fin l) F) :
    (kernelTensor (s + t) A).submatrix
      (fun w : KernelWord l s × KernelWord l t => Fin.append w.1 w.2)
      (fun w : KernelWord l s × KernelWord l t => Fin.append w.1 w.2) =
      kernelTensor s A ⊗ₖ kernelTensor t A := by
  ext x y
  simp only [Matrix.submatrix_apply, kernelTensor, Matrix.kroneckerMap_apply, Fin.prod_univ_add,
    Fin.append_left, Fin.append_right]

/-- An upper-triangular kernel preserves the zero selected-row block
under tensor powers and upward-closed selection. -/
theorem kernelTensor_upper_selected_zero {F : Type*} [CommSemiring F] {l m : ℕ}
    (A : Matrix (Fin l) (Fin l) F) (hA : ∀ i j, j < i → A i j = 0)
    (p : KernelWord l m → Prop)
    (hp : ∀ x y : KernelWord l m, x ≤ y → p x → p y) :
    (kernelTensor m A).toBlock p (fun w => ¬p w) = 0 := by
  classical
  ext x y
  have h : ¬x.val ≤ y.val := fun hl => y.property (hp _ _ hl x.property)
  obtain ⟨i, hi⟩ := Classical.not_forall.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hA _ _ (lt_of_not_ge hi))

/-- A lower-triangular kernel preserves the complementary zero block. -/
theorem kernelTensor_lower_selected_zero {F : Type*} [CommSemiring F] {l m : ℕ}
    (A : Matrix (Fin l) (Fin l) F) (hA : ∀ i j, i < j → A i j = 0)
    (p : KernelWord l m → Prop)
    (hp : ∀ x y : KernelWord l m, x ≤ y → p x → p y) :
    (kernelTensor m A).toBlock (fun w => ¬p w) p = 0 := by
  classical
  ext x y
  have h : ¬y.val ≤ x.val := fun hl => x.property (hp _ _ hl y.property)
  obtain ⟨i, hi⟩ := Classical.not_forall.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hA _ _ (lt_of_not_ge hi))

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
