import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MultiplyAddCircuit
import Mathlib.Data.Matrix.Mul

/-! Wire substitution and dense fallback for multiply-add circuits. -/

open Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

namespace MultiplyAddSteps

/-- A circuit can run with previously computed inputs substituted into its
    free wiring, using exactly its original number of gates. -/
theorem substitute {K I J : Type*} [Semiring K] {S T : Set ((I → K) → K)}
    {n : ℕ} (h : MultiplyAddSteps S n T) (g : (J → K) → I → K)
    (U : Set ((J → K) → K)) (hStart : ∀ s ∈ S, s ∘ g ∈ U) :
    ∃ V, MultiplyAddSteps U n V ∧ ∀ s ∈ T, s ∘ g ∈ V := by
  induction h with
  | none => exact ⟨U, .none, hStart⟩
  | @gate n T u v _ a hu hv ih =>
    obtain ⟨V,hV,hOut⟩ := ih
    let w (x : J → K) := a * u (g x) + v (g x)
    refine ⟨insert w V, hV.gate a (hOut u hu) (hOut v hv), ?_⟩
    intro s hs
    rcases hs with rfl | hs
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hOut s hs)


/-- Execute a sequence of layers whose inputs are either initially available
    or retained from earlier layers. The budgets add. -/
theorem boundedLayers {K I : Type*} [Semiring K] (S : Set ((I → K) → K))
    (layer : ℕ → Set ((I → K) → K)) (budget : ℕ → ℕ) (m : ℕ)
    (hLayer : ∀ j < m, ∀ U, S ⊆ U → (∀ i < j, layer i ⊆ U) →
      ∃ n ≤ budget j, ∃ V, MultiplyAddSteps U n V ∧ layer j ⊆ V) :
    ∃ n ≤ (∑ j ∈ Finset.range m, budget j), ∃ V, MultiplyAddSteps S n V ∧
      ∀ j < m, layer j ⊆ V := by
  induction m with
  | zero => exact ⟨0, by simp, S, .none, by simp⟩
  | succ m ih =>
    obtain ⟨n, hn, U, hU, hOld⟩ := ih
      (fun j hj => hLayer j (Nat.lt_succ_of_lt hj))
    obtain ⟨k, hk, V, hV, hNew⟩ := hLayer m (Nat.lt_succ_self _) U hU.available hOld
    refine ⟨n + k, ?_, V, hU.append hV, ?_⟩
    · rw [Finset.sum_range_succ]
      exact Nat.add_le_add hn hk
    · intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
      · exact (hOld j h).trans hV.available
      · exact hNew

end MultiplyAddSteps

/-- Composition of evaluated linear maps incurs the sum of their actual
    multiply-add counts. -/
theorem hasMultiplyAddCircuit_comp {K I J O : Type*} [Semiring K] {n m : ℕ}
    (f : (I → K) → J → K) (g : (J → K) → O → K)
    (hf : HasMultiplyAddCircuit f n) (hg : HasMultiplyAddCircuit g m) :
    HasMultiplyAddCircuit (g ∘ f) (n + m) := by
  obtain ⟨Sf,hSf,hOutF⟩ := hf
  obtain ⟨Sg,hSg,hOutG⟩ := hg
  have hFree : ∀ s ∈ multiplyAddInputs K J, s ∘ f ∈ Sf := by
    rintro s (rfl | ⟨i,rfl⟩)
    · exact hSf.available (Set.mem_insert _ _)
    · exact hOutF i
  obtain ⟨S,hS,hOut⟩ := hSg.substitute f Sf hFree
  exact ⟨S, hSf.append hS, fun o => hOut _ (hOutG o)⟩

/-- A finite matrix can be used directly when there are too few dyadic boxes
    to justify a multilevel multipole pass. -/
theorem matrix_hasMultiplyAddCircuit_direct {K I O : Type*} [Semiring K] [Fintype I] [Fintype O]
    (A : Matrix O I K) : HasMultiplyAddCircuit (fun x => A *ᵥ x) (Fintype.card O * Fintype.card I) := by
  classical
  let S := multiplyAddInputs K I
  have hZero : (fun _ : I → K => (0 : K)) ∈ S := Set.mem_insert _ _
  have hInput (i : I) : (fun x : I → K => x i) ∈ S :=
    Set.mem_insert_of_mem _ ⟨i,rfl⟩
  obtain ⟨T,hT,hOut⟩ := MultiplyAddSteps.weightedLayer (S := S) (Finset.univ : Finset O)
    (fun _ => (Finset.univ : Finset I)) (fun i x => x i) A (fun _ _ => 0)
    (fun _ _ => hZero) (fun _ _ i _ => hInput i)
  exact ⟨T, by simpa [nsmul_eq_mul] using hT, fun o => by
    simpa [Matrix.mulVec, dotProduct] using hOut o (Finset.mem_univ o)⟩

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
