import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStackConcentration

/-! Scores of the completed dictionary equal scores of its actual inserted
nodes. The finite independent stack concentration applies to these sums. -/

noncomputable section

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private theorem dstInsert_prefix_not_mem {s : ℕ} (D : Finset (List (Fin s)))
    (x : ℕ → Fin s) : stringPrefix x (dstInsertDepth D x) ∉ D := by
  unfold dstInsertDepth
  exact (Nat.find_spec (p := fun k : ℕ => 1 ≤ k ∧ stringPrefix x k ∉ D) _).2

/-- The newly inserted node is determined by its input word and observed
insertion depth. Each insertion contributes exactly once. -/
def dstInsertedNodes {s : ℕ} (D : Finset (List (Fin s))) :
    List (ℕ → Fin s) → List (List (Fin s))
  | [] => []
  | x :: xs => stringPrefix x (dstInsertDepth D x) :: dstInsertedNodes (dstInsert D x) xs

theorem dstStackFold_sum_score {s : ℕ} (D : Finset (List (Fin s)))
    (stack : List (ℕ → Fin s)) (score : List (Fin s) → ℝ) :
    (∑ w ∈ dstStackFold D stack, score w) =
      (∑ w ∈ D, score w) + ((dstInsertedNodes D stack).map score).sum := by
  induction stack generalizing D with
  | nil => simp [dstStackFold, dstInsertedNodes]
  | cons x xs ih =>
    change (∑ w ∈ dstStackFold (dstInsert D x) xs, score w) = _
    simp only [ih, dstInsertedNodes, List.map_cons, List.sum_cons]
    rw [dstInsert, Finset.sum_insert (dstInsert_prefix_not_mem D x)]
    ring

/-- Observed depths are exactly the lengths of the stored nodes in
insertion order. -/
theorem dstInsertedNodes_lengths {s : ℕ} (D : Finset (List (Fin s)))
    (stack : List (ℕ → Fin s)) :
    (dstInsertedNodes D stack).map List.length = (dstStackObservations D stack).map Prod.fst := by
  induction stack generalizing D with
  | nil => rfl
  | cons x xs ih => simp [dstInsertedNodes, dstStackObservations, stringPrefix, ih]

/-- The actual capped insertion depth sum is a dictionary node sum. -/
theorem dstStack_cappedDepth_eq_nodeStat {s m : ℕ} (i : Fin s) (R : ℕ) (w : DSTMarkovTape s m) :
    (((observeMarkovTape i w).map (fun p => min R p.1)).sum : ℝ) =
      markovStackNodeStat i (fun node => (min R node.length : ℝ)) w := by
  let stack := markovTapeStrings i w
  have hObs : observeMarkovTape i w = dstStackObservations ∅ stack := rfl
  rw [hObs, markovStackNodeStat, dstStackFold_sum_score]
  simp only [Finset.sum_empty, zero_add]
  have hMap := congrArg (List.map (fun n : ℕ => min R n)) (dstInsertedNodes_lengths ∅ stack)
  simp only [List.map_map, Function.comp_def] at hMap
  rw [← hMap]
  push_cast
  simp [List.map_map, Function.comp_def, Nat.cast_min, stack]

end InfoTheory.PaperProofs.MarkovLz78Oscillations
