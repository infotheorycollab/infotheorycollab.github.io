import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStackObservables

/-! The insertion depth is a stopping time in the letters of the word.
The mark is the first transition after its observed stopping prefix. -/

noncomputable section

open Finset

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private theorem stringPrefix_eq_of_agree {s : ℕ} (x y : ℕ → Fin s) {k n : ℕ}
    (hLen : k ≤ n) (hAgree : ∀ l < n, x l = y l) : stringPrefix x k = stringPrefix y k :=
  congrArg List.ofFn (funext fun r => hAgree r.val (r.isLt.trans_le hLen))

/-- Agreement through a prefix which is the first missing prefix of one
word forces it to be the first missing prefix of the other word. -/
theorem dstInsertDepth_eq_of_stop_prefix {s : ℕ} (D : Finset (List (Fin s)))
    (x y : ℕ → Fin s) (hAgree : ∀ r < dstInsertDepth D x, x r = y r) :
    dstInsertDepth D y = dstInsertDepth D x := by
  let n := dstInsertDepth D x
  have hx : 1 ≤ n ∧ stringPrefix x n ∉ D := by
    unfold n dstInsertDepth
    exact Nat.find_spec (p := fun k : ℕ => 1 ≤ k ∧ stringPrefix x k ∉ D) _
  have hy : 1 ≤ dstInsertDepth D y ∧ stringPrefix y (dstInsertDepth D y) ∉ D := by
    unfold dstInsertDepth
    exact Nat.find_spec (p := fun k : ℕ => 1 ≤ k ∧ stringPrefix y k ∉ D) _
  have hUpper : dstInsertDepth D y ≤ n := by
    unfold dstInsertDepth
    refine Nat.find_min' _ ⟨hx.1, ?_⟩
    rw [← stringPrefix_eq_of_agree x y le_rfl hAgree]
    exact hx.2
  apply le_antisymm hUpper
  have hSame := stringPrefix_eq_of_agree x y hUpper hAgree
  have hMissing : stringPrefix x (dstInsertDepth D y) ∉ D := by
    rw [hSame]
    exact hy.2
  unfold n dstInsertDepth
  exact Nat.find_min' _ ⟨hy.1, hMissing⟩

/-- Conditional mark observations require one additional letter beyond
that needed to determine the new node. -/
theorem dstInsertion_eq_of_stop_and_mark {s : ℕ} (D : Finset (List (Fin s)))
    (x y : ℕ → Fin s) (hAgree : ∀ r ≤ dstInsertDepth D x, x r = y r) :
    dstInsert D x = dstInsert D y ∧
      x (dstInsertDepth D x) = y (dstInsertDepth D y) := by
  have hPrefix := fun r hr => hAgree r (Nat.le_of_lt hr)
  have hDepth := dstInsertDepth_eq_of_stop_prefix D x y hPrefix
  rw [hDepth]
  refine ⟨?_, hAgree _ le_rfl⟩
  unfold dstInsert
  rw [hDepth, stringPrefix_eq_of_agree x y le_rfl hPrefix]

end InfoTheory.PaperProofs.MarkovLz78Oscillations
