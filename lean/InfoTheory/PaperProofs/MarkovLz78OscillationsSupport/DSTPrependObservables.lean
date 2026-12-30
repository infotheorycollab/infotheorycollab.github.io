import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStackSplitObservables

/-! Observables in a child are the ordinary stack observables after
prepending its initial letter, with one additional depth per node. -/

noncomputable section

open Finset

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

def prependStackLetter {s : ℕ} (i : Fin s) (x : ℕ → Fin s) : ℕ → Fin s
  | 0 => i
  | k + 1 => x k

def childDictionary {s : ℕ} (i : Fin s) (D : Finset (List (Fin s))) :
    Finset (List (Fin s)) :=
  dstForest (fun j => if j = i then D else ∅)

private theorem childDictionary_insert {s : ℕ} (i : Fin s) (D : Finset (List (Fin s)))
    (x : ℕ → Fin s) :
    dstInsert (childDictionary i D) (prependStackLetter i x) =
      childDictionary i (dstSubtreeInsert D x) := by
  unfold childDictionary
  rw [dstInsert_forest]
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp [prependStackLetter, Function.update]
  · simp [prependStackLetter, Function.update, h]

private theorem childDictionary_depth {s : ℕ} (i : Fin s) (D : Finset (List (Fin s)))
    (x : ℕ → Fin s) :
    dstInsertDepth (childDictionary i D) (prependStackLetter i x) =
      1 + dstSubtreeDepth D x := by
  unfold childDictionary
  rw [forest_depth_eq_subtreeDepth]
  simp [prependStackLetter]

/-- A stack using a fixed initial letter has the child stack's marks,
with all depths shifted by one. -/
theorem dstStackObservations_prepend {s : ℕ} (i : Fin s) (D : Finset (List (Fin s)))
    (stack : List (ℕ → Fin s)) :
    dstStackObservations (childDictionary i D) (stack.map (prependStackLetter i)) =
      (dstSubtreeObservations D stack).map (fun p => (1 + p.1, p.2)) := by
  induction stack generalizing D with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, dstStackObservations, dstSubtreeObservations,
      childDictionary_insert, childDictionary_depth, ih]
    congr 2
    rw [Nat.add_comm 1, prependStackLetter]

/-- The initial letter map used by the child-observation identity. -/
theorem prependStackLetter_head {s : ℕ} (i : Fin s) (x : ℕ → Fin s) :
    prependStackLetter i x 0 = i := rfl

/-- An empty child dictionary yields an ordinary empty starting tree. -/
theorem childDictionary_empty {s : ℕ} (i : Fin s) :
    childDictionary i ∅ = ∅ := by
  ext w
  simp [childDictionary, dstForest]

end InfoTheory.PaperProofs.MarkovLz78Oscillations
