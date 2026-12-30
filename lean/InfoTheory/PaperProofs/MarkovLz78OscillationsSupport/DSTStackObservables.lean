import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStack

/-! Actual finite-stack insertion depths and marks, with a finite window
sufficient to observe them. -/

noncomputable section

open Finset

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private theorem prefix_length {s : ℕ} (x : ℕ → Fin s) (k : ℕ) :
    (stringPrefix x k).length = k := by simp [stringPrefix]

/-- No search goes farther than one letter beyond the longest stored word. -/
theorem dstInsertDepth_le_dictionary_sup {s : ℕ} (D : Finset (List (Fin s))) (x : ℕ → Fin s) :
    dstInsertDepth D x ≤ D.sup List.length + 1 := by
  unfold dstInsertDepth
  refine Nat.find_min' _ ⟨by omega, ?_⟩
  intro h
  have h' : (stringPrefix x (D.sup List.length + 1)).length ≤ D.sup List.length :=
    Finset.le_sup (f := List.length) h
  rw [prefix_length] at h'
  omega

/-- Insertion grows the maximum depth of the dictionary by at most one. -/
theorem dstInsert_sup_le_succ {s : ℕ} (D : Finset (List (Fin s))) (x : ℕ → Fin s) :
    (dstInsert D x).sup List.length ≤ D.sup List.length + 1 := by
  unfold dstInsert
  rw [Finset.sup_insert, prefix_length, sup_le_iff]
  exact ⟨dstInsertDepth_le_dictionary_sup D x, Nat.le_succ _⟩

/-- Observe the depth and mark of each insertion in order. The mark is
the next unused letter of that insertion's string. -/
def dstStackObservations {s : ℕ} (D : Finset (List (Fin s))) :
    List (ℕ → Fin s) → List (ℕ × Fin s)
  | [] => []
  | x :: xs =>
    let k := dstInsertDepth D x
    (k, x k) :: dstStackObservations (dstInsert D x) xs

@[simp] theorem dstStackObservations_length {s : ℕ} (D : Finset (List (Fin s)))
    (stack : List (ℕ → Fin s)) :
    (dstStackObservations D stack).length = stack.length := by
  induction stack generalizing D with
  | nil => rfl
  | cons x xs ih => simp [dstStackObservations, ih]

private theorem stringPrefix_congr_bounded {s : ℕ} {x y : ℕ → Fin s} {n N : ℕ}
    (hn : n ≤ N) (hEq : ∀ k < N, x k = y k) :
    stringPrefix x n = stringPrefix y n := by
  unfold stringPrefix
  congr 1
  funext k
  exact hEq k (k.isLt.trans_le hn)

/-- If two strings agree within the finite observation window, their
next insertion has the same depth, word and mark. -/
theorem dstInsertion_observed_within {s : ℕ} (D : Finset (List (Fin s)))
    (x y : ℕ → Fin s) {N : ℕ} (hN : D.sup List.length + 1 < N)
    (hEq : ∀ k < N, x k = y k) :
    dstInsertDepth D x = dstInsertDepth D y ∧ dstInsert D x = dstInsert D y ∧
      x (dstInsertDepth D x) = y (dstInsertDepth D y) := by
  have hX := dstInsertDepth_le_dictionary_sup D x
  have hY := dstInsertDepth_le_dictionary_sup D y
  have hDepth : dstInsertDepth D x = dstInsertDepth D y := by
    apply le_antisymm
    · have hy : 1 ≤ dstInsertDepth D y ∧ stringPrefix y (dstInsertDepth D y) ∉ D := by
        unfold dstInsertDepth
        exact Nat.find_spec (p := fun k : ℕ => 1 ≤ k ∧ stringPrefix y k ∉ D) _
      have hPref := stringPrefix_congr_bounded (hY.trans hN.le) hEq
      have hMissing : stringPrefix x (dstInsertDepth D y) ∉ D := hPref.symm ▸ hy.2
      unfold dstInsertDepth
      exact Nat.find_min' _ ⟨hy.1, hMissing⟩
    · have hx : 1 ≤ dstInsertDepth D x ∧ stringPrefix x (dstInsertDepth D x) ∉ D := by
        unfold dstInsertDepth
        exact Nat.find_spec (p := fun k : ℕ => 1 ≤ k ∧ stringPrefix x k ∉ D) _
      have hPref := stringPrefix_congr_bounded (hX.trans hN.le) hEq
      have hMissing : stringPrefix y (dstInsertDepth D x) ∉ D := hPref ▸ hx.2
      unfold dstInsertDepth
      exact Nat.find_min' _ ⟨hx.1, hMissing⟩
  refine ⟨hDepth, ?_, ?_⟩
  · rw [dstInsert, dstInsert, hDepth, stringPrefix_congr_bounded (hY.trans hN.le) hEq]
  · rw [hDepth, hEq _ (hY.trans_lt hN)]

/-- For a stack of `m` strings, an `m+1`-letter observation window suffices
for every insertion depth and mark when starting from an empty dictionary. -/
theorem dstStackObservations_eq_of_window {s : ℕ} (D : Finset (List (Fin s)))
    (stack stack' : List (ℕ → Fin s)) {N : ℕ}
    (hN : D.sup List.length + stack.length < N)
    (hEq : List.Forall₂ (fun x y => ∀ k < N, x k = y k) stack stack') :
    dstStackObservations D stack = dstStackObservations D stack' := by
  induction hEq generalizing D with
  | nil => rfl
  | @cons x y xs ys hHead _ ih =>
    have hBound : D.sup List.length + 1 < N := by
      simp only [List.length_cons] at hN
      omega
    obtain ⟨hDepth, hDict, hMark⟩ := dstInsertion_observed_within D x y hBound hHead
    have hPair : (dstInsertDepth D x, x (dstInsertDepth D x)) =
        (dstInsertDepth D y, y (dstInsertDepth D y)) := Prod.ext hDepth hMark
    simp only [dstStackObservations, hPair, ← hDict]
    congr 1
    refine ih _ ?_
    have hSup := dstInsert_sup_le_succ D x
    simp only [List.length_cons] at hN
    omega

end InfoTheory.PaperProofs.MarkovLz78Oscillations
