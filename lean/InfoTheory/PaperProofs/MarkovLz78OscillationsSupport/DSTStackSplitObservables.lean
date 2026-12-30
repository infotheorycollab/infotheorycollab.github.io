import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStackObservables

/-! Exact splitting of depth and mark observables among the second-letter
branches of a nonempty Markov stack. -/

noncomputable section

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- Depth within a child, with zero denoting the first entry into that child. -/
def dstSubtreeDepth {s : ℕ} (D : Finset (List (Fin s))) (x : ℕ → Fin s) : ℕ :=
  if [] ∈ D then dstInsertDepth D x else 0

theorem forest_depth_eq_subtreeDepth {s : ℕ} (x : ℕ → Fin s)
    (children : Fin s → Finset (List (Fin s))) :
    dstInsertDepth (dstForest children) x =
      1 + dstSubtreeDepth (children (x 0)) (fun n => x (n + 1)) := by
  by_cases h : [] ∈ children (x 0)
  · rw [dstSubtreeDepth, ite_eq_left h, dstInsertDepth_forest x children h]
  · rw [dstSubtreeDepth, ite_eq_right h, add_zero]
    have hMissing : stringPrefix x 1 ∉ dstForest children := by
      simpa [stringPrefix, cons_mem_dstForest] using h
    apply le_antisymm
    · unfold dstInsertDepth
      exact Nat.find_min' _ ⟨le_rfl, hMissing⟩
    · unfold dstInsertDepth
      exact (Nat.find_spec (p := fun k : ℕ => 1 ≤ k ∧ stringPrefix x k ∉ dstForest children) _).1

/-- Within a nonempty common-start stack, the full insertion has the
child's depth plus its first two letters. -/
theorem rooted_depth_eq_subtreeDepth {s : ℕ} (x : ℕ → Fin s)
    (children : Fin s → Finset (List (Fin s))) :
    dstInsertDepth (rootedDST (x 0) children) x =
      2 + dstSubtreeDepth (children (x 1)) (fun n => x (n + 2)) := by
  rw [dstInsertDepth_rooted, forest_depth_eq_subtreeDepth, Nat.zero_add]
  have hShift : (fun n : ℕ => x (n + 1 + 1)) = fun n => x (n + 2) := by
    funext n
    congr 1
  rw [hShift]
  omega

/-- Within-child observables use depth zero for the stored child root. -/
def dstSubtreeObservations {s : ℕ} (D : Finset (List (Fin s))) :
    List (ℕ → Fin s) → List (ℕ × Fin s)
  | [] => []
  | x :: xs =>
    let k := dstSubtreeDepth D x
    (k, x k) :: dstSubtreeObservations (dstSubtreeInsert D x) xs

/-- Words in one child, in their original order, after deleting the
shared initial letter and the selected child letter. -/
def dstWordsInChild {s : ℕ} (j : Fin s) (stack : List (ℕ → Fin s)) : List (ℕ → Fin s) :=
  stack.filterMap (fun x => if x 1 = j then some (fun n => x (n + 2)) else none)

private theorem dstWordsInChild_cons_of_eq {s : ℕ} (x : ℕ → Fin s) (xs : List (ℕ → Fin s)) :
    dstWordsInChild (x 1) (x :: xs) = (fun n => x (n + 2)) :: dstWordsInChild (x 1) xs := by
  simp [dstWordsInChild]

private theorem dstWordsInChild_cons_of_ne {s : ℕ} (x : ℕ → Fin s) (j : Fin s)
    (h : x 1 ≠ j) (xs : List (ℕ → Fin s)) :
    dstWordsInChild j (x :: xs) = dstWordsInChild j xs := by
  simp [dstWordsInChild, h]

/-- The sum of any score of observed depth and mark is exactly the
sum over child scores after shifting each child depth by two. -/
theorem rooted_stack_observables_split {s : ℕ} (i : Fin s)
    (children : Fin s → Finset (List (Fin s))) (stack : List (ℕ → Fin s))
    (hStart : ∀ x ∈ stack, x 0 = i) (score : ℕ → Fin s → ℝ) :
    ((dstStackObservations (rootedDST i children) stack).map
      (fun p => score p.1 p.2)).sum =
      ∑ j, ((dstSubtreeObservations (children j) (dstWordsInChild j stack)).map
        (fun p => score (2 + p.1) p.2)).sum := by
  induction stack generalizing children with
  | nil => simp [dstStackObservations, dstSubtreeObservations, dstWordsInChild]
  | cons x xs ih =>
    have hx : x 0 = i := hStart x (List.mem_cons_self)
    have hTail : ∀ y ∈ xs, y 0 = i := fun y hy => hStart y (List.mem_cons_of_mem _ hy)
    let T := Function.update children (x 1)
      (dstSubtreeInsert (children (x 1)) (fun n => x (n + 2)))
    have hUpd : dstInsert (rootedDST i children) x = rootedDST i T := by
      rw [← hx]
      exact dstInsert_rooted x children
    let k := dstSubtreeDepth (children (x 1)) (fun n => x (n + 2))
    have hDepth : dstInsertDepth (rootedDST i children) x = 2 + k := by
      rw [← hx]
      exact rooted_depth_eq_subtreeDepth x children
    simp only [dstStackObservations, hUpd, hDepth, List.map_cons, List.sum_cons, ih T hTail]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (x 1)), ← Finset.add_sum_erase _ _ (Finset.mem_univ (x 1))]
    have hOther : (∑ j ∈ Finset.univ.erase (x 1),
        ((dstSubtreeObservations (T j) (dstWordsInChild j xs)).map
          (fun p => score (2 + p.1) p.2)).sum) =
        ∑ j ∈ Finset.univ.erase (x 1), ((dstSubtreeObservations (children j)
          (dstWordsInChild j (x :: xs))).map (fun p => score (2 + p.1) p.2)).sum := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hNe := Finset.ne_of_mem_erase hj
      rw [dstWordsInChild_cons_of_ne x j hNe.symm]
      simp [T, hNe]
    rw [hOther, dstWordsInChild_cons_of_eq]
    simp only [dstSubtreeObservations, List.map_cons, List.sum_cons, T, Function.update_self]
    have hk : dstSubtreeDepth (children (x 1)) (fun n => x (n + 2)) = k := rfl
    have hIndex : x (k + 2) = x (2 + k) := congrArg x (Nat.add_comm _ _)
    rw [hk, hIndex]
    ring

end InfoTheory.PaperProofs.MarkovLz78Oscillations
