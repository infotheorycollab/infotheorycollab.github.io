import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.FieldLinearCircuit
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MultiplyAddComposition
import Mathlib.Order.Lattice.Nat

/-! Minimum counts and independent fiber execution for the field-linear model. -/

open Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Minimum size among the actual finite circuits, counting each linear addition. -/
noncomputable def fieldLinearGateComplexity {F I O : Type*} [Semiring F]
    (f : (I → F) → O → F) : ℕ := sInf {n | HasFieldLinearCircuit f n}

theorem fieldLinearGateComplexity_le {F I O : Type*} [Semiring F]
    {f : (I → F) → O → F} {n : ℕ} (h : HasFieldLinearCircuit f n) : fieldLinearGateComplexity f ≤ n :=
  Nat.sInf_le h

theorem fieldLinearGateComplexity_matrix_realized {F I O : Type*} [Semiring F] [Fintype I] [Fintype O]
    (A : Matrix O I F) : HasFieldLinearCircuit (fun x => A *ᵥ x)
      (fieldLinearGateComplexity (fun x => A *ᵥ x)) :=
  Nat.sInf_mem (s := {n | HasFieldLinearCircuit (fun x => A *ᵥ x) n})
    ⟨_, HasFieldLinearCircuit.of_multiplyAdd (matrix_hasMultiplyAddCircuit_direct A)⟩

/-- Independent fibers run their actual circuits on disjoint selected inputs. -/
theorem HasFieldLinearCircuit.parallel {F I O J : Type*} [Semiring F] [Fintype J]
    (f : J → (I → F) → O → F) (cost : J → ℕ) (h : ∀ j, HasFieldLinearCircuit (f j) (cost j)) :
    HasFieldLinearCircuit (fun x (o : O × J) => f o.2 (fun i => x (i, o.2)) o.1) (∑ j, cost j) := by
  classical
  let S := multiplyAddInputs F (I × J)
  let g (j : J) (x : I × J → F) (i : I) := x (i, j)
  have hRun (Q : Finset J) : ∃ V, FieldLinearSteps S (∑ j ∈ Q, cost j) V ∧
      ∀ j ∈ Q, ∀ o, (fun x => f j (g j x) o) ∈ scaledFieldWires V := by
    induction Q using Finset.induction_on with
    | empty => exact ⟨S, by simpa using (FieldLinearSteps.none (S := S)), by simp⟩
    | @insert j Q hj ih =>
      obtain ⟨V, hV, hOld⟩ := ih
      obtain ⟨T, hT, hResult⟩ := h j
      have hFree : ∀ u ∈ multiplyAddInputs F I, u ∘ g j ∈ scaledFieldWires V := by
        rintro u (rfl | ⟨i, rfl⟩)
        · exact scaledFieldWires_include (hV.available (Set.mem_insert _ _))
        · exact scaledFieldWires_include (hV.available (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩))
      obtain ⟨U, hU, hRead⟩ := hT.substitute (g j) V hFree
      refine ⟨U, ?_, ?_⟩
      · rw [Finset.sum_insert hj, add_comm]
        exact hV.append hU
      · intro k hk o
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact scaledFieldWires_substitute hRead _ (hResult o)
        · exact scaledFieldWires_mono hU.available (hOld k hk o)
  obtain ⟨V, hV, hRead⟩ := hRun Finset.univ
  exact ⟨V, hV, fun o => hRead o.2 (Finset.mem_univ _) o.1⟩

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
