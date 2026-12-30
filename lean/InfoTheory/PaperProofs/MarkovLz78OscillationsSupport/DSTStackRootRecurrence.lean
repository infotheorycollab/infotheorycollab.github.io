import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTPrependObservables

/-! The concrete score recurrence at the first letter of a stack. -/

noncomputable section

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- A full child stack starts with its own letter. It is selected from
the parent tail by the second letter of each original string. -/
def dstFullWordsInChild {s : ℕ} (j : Fin s) (stack : List (ℕ → Fin s)) : List (ℕ → Fin s) :=
  stack.filterMap (fun x => if x 1 = j then some (fun n => x (n + 1)) else none)

theorem dstFullWordsInChild_eq_map {s : ℕ} (j : Fin s) (stack : List (ℕ → Fin s)) :
    dstFullWordsInChild j stack = (dstWordsInChild j stack).map (prependStackLetter j) := by
  induction stack with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x 1 = j
    · have hCons : (fun n : ℕ => x (n + 1)) = prependStackLetter j (fun n => x (n + 2)) := by
        funext n
        cases n with
        | zero => exact h
        | succ n =>
          change x (n + 1 + 1) = x (n + 2)
          rfl
      simp only [dstFullWordsInChild, dstWordsInChild, List.filterMap_cons, h, ite_true, List.map_cons]
      rw [hCons]
      exact congrArg (List.cons (prependStackLetter j (fun n => x (n + 2)))) ih
    · simpa [dstFullWordsInChild, dstWordsInChild, h] using ih

private theorem dstInsert_empty_as_rooted {s : ℕ} (x : ℕ → Fin s) :
    dstInsert ∅ x = rootedDST (x 0) (fun _ => ∅) := by
  have hEmpty : dstForest (fun _ : Fin s => ∅) = ∅ := by
    ext w
    simp [dstForest, Finset.mem_biUnion]
  rw [dstInsert, dstInsertDepth_empty, rootedDST, hEmpty, Finset.map_empty]
  simp [stringPrefix]

/-- The first insertion contributes depth one with the next letter
as its mark. Every remaining contribution belongs to a child and is
evaluated there with one additional unit of parent depth. -/
theorem dst_nonempty_score_recurrence {s : ℕ} (x : ℕ → Fin s) (stack : List (ℕ → Fin s))
    (hStart : ∀ y ∈ stack, y 0 = x 0) (score : ℕ → Fin s → ℝ) :
    ((dstStackObservations ∅ (x :: stack)).map (fun p => score p.1 p.2)).sum =
      score 1 (x 1) + ∑ j,
        ((dstStackObservations ∅ (dstFullWordsInChild j stack)).map
          (fun p => score (1 + p.1) p.2)).sum := by
  simp only [dstStackObservations, dstInsertDepth_empty, dstInsert_empty_as_rooted,
    List.map_cons, List.sum_cons]
  rw [rooted_stack_observables_split _ _ _ hStart]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hChild := dstStackObservations_prepend j ∅ (dstWordsInChild j stack)
  rw [childDictionary_empty] at hChild
  rw [dstFullWordsInChild_eq_map, hChild]
  simp only [List.map_map, Function.comp_def, ← Nat.add_assoc] <;> rfl

end InfoTheory.PaperProofs.MarkovLz78Oscillations
