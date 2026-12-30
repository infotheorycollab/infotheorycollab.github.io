import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MultiplyAddCircuit
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Finset.Prod

/-! Multiply-add accounting for a unit upper-triangular kernel. -/

open Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Accumulate the strictly upper-triangular entries into the unchanged
    diagonal inputs. This uses one gate for each strict upper position. -/
theorem unitUpper_multiplyAddCircuit {K : Type*} [Semiring K] {l : ℕ}
    (U : Matrix (Fin l) (Fin l) K) (hUpper : ∀ i j, j < i → U i j = 0)
    (hDiag : ∀ i, U i i = 1) :
    HasMultiplyAddCircuit (fun x => U *ᵥ x) (l.choose 2) := by
  classical
  let S := multiplyAddInputs K (Fin l)
  let Q : Finset (Fin l) := Finset.univ
  let support (i : Fin l) := Q.filter (fun j => i < j)
  let w (i : Fin l) (x : Fin l → K) := x i
  let pairs := (Q ×ˢ Q).filter fun ij => ij.1 < ij.2
  have hWire (j : Fin l) : w j ∈ S := Set.mem_insert_of_mem _ ⟨j,rfl⟩
  have hFiber (i : Fin l) : (pairs.filter fun ij => ij.1 = i).card = (support i).card := by
    have he : (pairs.filter fun ij => ij.1 = i) = ({i} : Finset (Fin l)) ×ˢ support i := by
      ext ⟨a,b⟩
      by_cases ha : a = i
      · simp [pairs, support, Q, ha]
      · simp [pairs, support, Q, ha, Ne.symm ha]
    rw [he, Finset.card_product, Finset.card_singleton, one_mul]
  have hCount : (∑ i ∈ Q, (support i).card) = l.choose 2 := by
    simp only [← hFiber]
    rw [Finset.sum_card_fiberwise_eq_card_filter pairs Q Prod.fst]
    have hAll : pairs.filter (fun ij => ij.1 ∈ Q) = pairs := Finset.filter_true_of_mem (by simp [Q])
    rw [hAll]
    change ((Q ×ˢ Q).filter fun ij => ij.1 < ij.2).card = l.choose 2
    rw [Finset.card_product_filter_lt]
    simp [Q]
  obtain ⟨T,hT,hEval⟩ := MultiplyAddSteps.weightedLayer (S := S) Q support w U w
    (fun i _ => hWire i) (fun _ _ j _ => hWire j)
  rw [hCount] at hT
  refine ⟨T,hT,?_⟩
  intro i
  have he : (fun x => (∑ j ∈ support i, U i j * w j x) + w i x) = (fun x => (U *ᵥ x) i) := by
    funext x
    have hs : support i ⊆ Q.erase i := by
      intro j hj
      have h := (Finset.mem_filter.mp hj).2
      exact Finset.mem_erase.mpr ⟨h.ne', (Finset.mem_filter.mp hj).1⟩
    have hOff : (∑ j ∈ support i, U i j * w j x) = ∑ j ∈ Q.erase i, U i j * x j := by
      apply Finset.sum_subset hs
      intro j hj hn
      have hi : j ≠ i := (Finset.mem_erase.mp hj).1
      have hji : j < i := lt_of_le_of_ne (le_of_not_gt fun h =>
        hn (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hj).2,h⟩)) hi
      rw [hUpper i j hji, zero_mul]
    change (∑ j ∈ support i, U i j * w j x) + x i = ∑ j : Fin l, U i j * x j
    rw [hOff, ← one_mul (x i), ← hDiag i, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [← he]
  exact hEval i (Finset.mem_univ _)

/-- Inverting a unit upper-triangular kernel preserves its shape and unit
    diagonal, so the two passes have the same uniform cost bound. -/
theorem unitUpper_inverse_multiplyAddCircuit {K : Type*} [Field K] {l : ℕ}
    (U : Matrix (Fin l) (Fin l) K) (hUpper : ∀ i j, j < i → U i j = 0)
    (hDiag : ∀ i, U i i = 1) : HasMultiplyAddCircuit (fun x => U⁻¹ *ᵥ x) (l.choose 2) := by
  classical
  have hTri : U.IsUpperTriangular := fun i j h => hUpper i j h
  have hUnit : IsUnit U.det := by simp [Matrix.det_of_isUpperTriangular hTri, hDiag]
  let _ := Matrix.invertibleOfIsUnitDet U hUnit
  have hInvTri : (U⁻¹).IsUpperTriangular := Matrix.blockTriangular_inv_of_blockTriangular hTri
  apply unitUpper_multiplyAddCircuit U⁻¹ (fun _ _ h => hInvTri h)
  intro i
  have hEntry : (U * U⁻¹) i i = U i i * U⁻¹ i i := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_single i
    · intro j _ hji
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · rw [hUpper i j hlt, zero_mul]
      · rw [hInvTri (i := j) (j := i) hgt, mul_zero]
    · simp
  rw [Matrix.mul_nonsing_inv U hUnit, Matrix.one_apply_eq, hDiag, one_mul] at hEntry
  exact hEntry.symm

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
