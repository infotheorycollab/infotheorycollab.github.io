import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelFieldCircuitLevel
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelPrunedHead
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelTriangularCircuit

/-! Recursive circuit realization with the exact sum of the two kernel costs. -/

open Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- The number of times each of the two kernel circuits is run after pruning. -/
noncomputable def kernelPrunedOccurrences (l : ℕ) : (m : ℕ) → (KernelWord l m → Prop) → ℕ
  | 0, _ => 0
  | m + 1, p => by
    classical
    exact if (∀ w, p w) ∨ (∀ w, ¬p w) then 0
      else l ^ m + ∑ b : Fin l, kernelPrunedOccurrences l m (kernelHeadSlice p b)

private theorem fieldCircuit_identity {F I : Type*} [Semiring F] [Fintype I] [DecidableEq I] :
    HasFieldLinearCircuit (fun x => (1 : Matrix I I F) *ᵥ x) 0 := by
  simpa only [Matrix.one_mulVec, one_mul, id_eq] using fieldLinearCircuit_wiring (fun _ : I => (1 : F)) id

private theorem fieldCircuit_zero {F I : Type*} [Semiring F] [Fintype I] :
    HasFieldLinearCircuit (fun x => (0 : Matrix I I F) *ᵥ x) 0 := by
  refine ⟨multiplyAddInputs F I, .none, fun i => scaledFieldWires_include ?_⟩
  simp only [Matrix.zero_mulVec, Pi.zero_apply]
  exact Set.mem_insert _ _

/-- A mixed node uses the given kernel circuits at every suffix coordinate.
    Pure nodes reduce to free identity or zero wires. -/
theorem kernelMasked_has_prunedCircuit {F : Type*} [Field F] {l m : ℕ}
    (A : Matrix (Fin l) (Fin l) F) (hA : IsUnit A.det)
    (p : KernelWord l m → Prop) [DecidablePred p] {left right : ℕ}
    (hLeft : HasFieldLinearCircuit (fun x => A *ᵥ x) left)
    (hRight : HasFieldLinearCircuit (fun x => A⁻¹ *ᵥ x) right) :
    HasFieldLinearCircuit (fun x => kernelMasked A p *ᵥ x)
      ((left + right) * kernelPrunedOccurrences l m p) := by
  classical
  induction m with
  | zero =>
    let w₀ : KernelWord l 0 := fun j => Fin.elim0 j
    by_cases h : p w₀
    · have hAll (w : KernelWord l 0) : p w := by rwa [Subsingleton.elim w w₀]
      have he : kernelMasked A p = 1 := (kernelTensor_pure_block A hA p).1 hAll
      rw [he, kernelPrunedOccurrences, mul_zero]
      exact fieldCircuit_identity
    · have hNone (w : KernelWord l 0) : ¬p w := by rwa [Subsingleton.elim w w₀]
      have he : kernelMasked A p = 0 := (kernelTensor_pure_block A hA p).2 hNone
      rw [he, kernelPrunedOccurrences, mul_zero]
      exact fieldCircuit_zero
  | succ m ih =>
    by_cases h : (∀ w, p w) ∨ (∀ w, ¬p w)
    · rw [kernelPrunedOccurrences, ite_eq_left h, mul_zero]
      rcases h with hAll | hNone
      · rw [show kernelMasked A p = 1 from (kernelTensor_pure_block A hA p).1 hAll]
        exact fieldCircuit_identity
      · rw [show kernelMasked A p = 0 from (kernelTensor_pure_block A hA p).2 hNone]
        exact fieldCircuit_zero
    · let e := kernelHeadWords l m
      have hSlice (b : Fin l) := ih (kernelHeadSlice p b)
      let cost (b : Fin l) := (left + right) * kernelPrunedOccurrences l m (kernelHeadSlice p b)
      have hLayer := kernelFieldCircuit_pruning_level A A⁻¹ hLeft hRight
        (fun b => kernelMasked A (kernelHeadSlice p b)) cost hSlice
      rw [← kernelMasked_head A hA p] at hLayer
      have hReindex := hLayer.matrix_reindex e.symm e.symm
      have hEval : ((kernelMasked A p).submatrix e e).submatrix e.symm e.symm = kernelMasked A p := by
        ext i j
        simp [Matrix.submatrix_apply]
      rw [hEval] at hReindex
      have hCost : (left + right) * Fintype.card (KernelWord l m) + ∑ b, cost b =
          (left + right) * kernelPrunedOccurrences l (m + 1) p := by
        rw [kernelPrunedOccurrences, ite_eq_right h, Nat.mul_add, Finset.mul_sum]
        simp [cost]
      rwa [hCost] at hReindex

/-- The minimum circuit counts of the two actual kernel passes give the
    coefficient in the printed recursive gate bound. -/
theorem kernelMasked_prunedGateComplexity {F : Type*} [Field F] {l m : ℕ}
    (A : Matrix (Fin l) (Fin l) F) (hA : IsUnit A.det)
    (p : KernelWord l m → Prop) [DecidablePred p] :
    fieldLinearGateComplexity (fun x => kernelMasked A p *ᵥ x) ≤
      (fieldLinearGateComplexity (fun x => A *ᵥ x) + fieldLinearGateComplexity (fun x => A⁻¹ *ᵥ x)) *
        kernelPrunedOccurrences l m p :=
  fieldLinearGateComplexity_le (kernelMasked_has_prunedCircuit A hA p
    (fieldLinearGateComplexity_matrix_realized A) (fieldLinearGateComplexity_matrix_realized A⁻¹))

/-- For the unit upper-triangular Bruhat factor, both actual minimum counts
    are bounded by the respective strictly upper triangular gate budgets. -/
theorem unitUpper_inverse_sum_fieldGateComplexity {F : Type*} [Field F] {l : ℕ}
    (A : Matrix (Fin l) (Fin l) F) (hUpper : ∀ i j, j < i → A i j = 0) (hDiag : ∀ i, A i i = 1) :
    fieldLinearGateComplexity (fun x => A *ᵥ x) + fieldLinearGateComplexity (fun x => A⁻¹ *ᵥ x) ≤ l * (l - 1) := by
  have hA := fieldLinearGateComplexity_le
    (HasFieldLinearCircuit.of_multiplyAdd (unitUpper_multiplyAddCircuit A hUpper hDiag))
  have hInv := fieldLinearGateComplexity_le
    (HasFieldLinearCircuit.of_multiplyAdd (unitUpper_inverse_multiplyAddCircuit A hUpper hDiag))
  rw [Nat.choose_two_right] at hA hInv
  omega

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
