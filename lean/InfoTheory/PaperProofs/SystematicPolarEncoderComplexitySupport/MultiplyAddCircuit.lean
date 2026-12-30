import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Algebra.Ring.Defs

/-! Ordered multiply-add circuits for nonbinary kernels and complex Cauchy evaluation. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- A counted sequence of gates, each forming a scalar multiple of an
    available signal plus another available signal. -/
inductive MultiplyAddSteps {K I : Type*} [Semiring K] (S : Set ((I → K) → K)) :
    ℕ → Set ((I → K) → K) → Prop
  | none : MultiplyAddSteps S 0 S
  | gate {n T u v} (h : MultiplyAddSteps S n T) (a : K) (hu : u ∈ T) (hv : v ∈ T) :
      MultiplyAddSteps S (n + 1) (insert (fun x => a * u x + v x) T)

namespace MultiplyAddSteps

variable {K I : Type*} [Semiring K] {S T U : Set ((I → K) → K)}

/-- Previously available signals are retained. -/
theorem available {n : ℕ} (h : MultiplyAddSteps S n T) : S ⊆ T := by
  induction h with
  | none => exact Set.Subset.rfl
  | gate _ _ _ _ ih => exact ih.trans (Set.subset_insert _ _)

/-- Netlist concatenation adds the gate counts. -/
theorem append {n k : ℕ} (h : MultiplyAddSteps S n T) (g : MultiplyAddSteps T k U) :
    MultiplyAddSteps S (n + k) U := by
  induction g with
  | none => simpa using h
  | gate _ a hu hv ih => exact .gate ih a hu hv

/-- Accumulating a sparse weighted sum needs one gate per summand. -/
theorem weightedSum {J : Type*} (Q : Finset J) (f : J → (I → K) → K) (a : J → K)
    (z : (I → K) → K) (hz : z ∈ S) (hf : ∀ i ∈ Q, f i ∈ S) :
    ∃ T, MultiplyAddSteps S Q.card T ∧ (fun x => (∑ i ∈ Q, a i * f i x) + z x) ∈ T := by
  classical
  induction Q using Finset.induction_on with
  | empty => exact ⟨S, .none, by simp [hz]⟩
  | @insert i Q hi ih =>
    obtain ⟨T,hT,hSum⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    let u (x : I → K) := (∑ j ∈ Q, a j * f j x) + z x
    refine ⟨insert (fun x => a i * f i x + u x) T, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hi]
      exact hT.gate (a i) (hT.available (hf i (Finset.mem_insert_self _ _))) hSum
    · have he : (fun x => (∑ j ∈ insert i Q, a j * f j x) + z x) =
          (fun x => a i * f i x + u x) := by
        funext x
        rw [Finset.sum_insert hi, add_assoc]
      rw [he]
      exact Set.mem_insert _ _

/-- Evaluate a whole layer of sparse weighted combinations from the already
    available input signals. A row may start at a previously computed value. -/
theorem weightedLayer {J R : Type*} (Q : Finset R) (support : R → Finset J)
    (f : J → (I → K) → K) (a : R → J → K) (z : R → (I → K) → K)
    (hz : ∀ r ∈ Q, z r ∈ S) (hf : ∀ r ∈ Q, ∀ j ∈ support r, f j ∈ S) :
    ∃ T, MultiplyAddSteps S (∑ r ∈ Q, (support r).card) T ∧
      ∀ r ∈ Q, (fun x => (∑ j ∈ support r, a r j * f j x) + z r x) ∈ T := by
  classical
  induction Q using Finset.induction_on with
  | empty => exact ⟨S, by simpa using (MultiplyAddSteps.none (S := S)), by simp⟩
  | @insert r Q hr ih =>
    have hsub (j : R) (hj : j ∈ Q) : j ∈ insert r Q := Finset.mem_insert_of_mem hj
    obtain ⟨T,hT,hQ⟩ := ih (fun j hj => hz j (hsub j hj)) (fun j hj => hf j (hsub j hj))
    have hR : r ∈ insert r Q := Finset.mem_insert_self _ _
    obtain ⟨U,hU,hOut⟩ := weightedSum (S := T) (support r) f (a r) (z r) (hT.available (hz r hR))
      (fun j hj => hT.available (hf r hR j hj))
    refine ⟨U, ?_, ?_⟩
    · rw [Finset.sum_insert hr, add_comm]
      exact hT.append hU
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hOut
      · exact hU.available (hQ j hj)

end MultiplyAddSteps

/-- The available signals in the initial wiring layer. -/
def multiplyAddInputs (K I : Type*) [Semiring K] : Set ((I → K) → K) :=
  insert (fun _ => 0) (Set.range fun i x => x i)

/-- The map is realized with the declared number of multiply-add gates. -/
def HasMultiplyAddCircuit {K I O : Type*} [Semiring K] (f : (I → K) → O → K) (n : ℕ) : Prop :=
  ∃ T, MultiplyAddSteps (multiplyAddInputs K I) n T ∧ ∀ o, (fun x => f x o) ∈ T

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
