import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTMarkovWords
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStackSensitivity

/-! The deterministic matching event behind the capped-depth tail of a
Markov digital search tree. -/

noncomputable section

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private theorem dstStackFold_mem_prefix {s : ℕ} (D : Finset (List (Fin s))) (stack : List (ℕ → Fin s))
    (w : List (Fin s)) (hw : w ∈ dstStackFold D stack) :
    w ∈ D ∨ ∃ x ∈ stack, w = stringPrefix x w.length := by
  induction stack generalizing D with
  | nil => exact Or.inl hw
  | cons x xs ih =>
    change w ∈ dstStackFold (dstInsert D x) xs at hw
    rcases ih (dstInsert D x) hw with hx | ⟨y, hy, hWord⟩
    · rcases Finset.mem_insert.mp hx with hEq | hD
      · right
        refine ⟨x, List.mem_cons_self, ?_⟩
        have hLen : w.length = dstInsertDepth D x := by
          simpa only [stringPrefix, List.length_ofFn] using congrArg List.length hEq
        exact hEq.trans (congrArg (stringPrefix x) hLen.symm)
      · exact Or.inl hD
    · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hWord⟩

/-- A depth above the cutoff requires an actual earlier string that
matches the new string throughout that cutoff. -/
theorem dstInsertion_long_matches_earlier {s : ℕ} (stack : List (ℕ → Fin s))
    (x : ℕ → Fin s) {r : ℕ} (hr : 1 ≤ r)
    (hLong : r < dstInsertDepth (dstStackFold ∅ stack) x) :
    ∃ y ∈ stack, stringPrefix x r = stringPrefix y r := by
  let D := dstStackFold ∅ stack
  have hMem : stringPrefix x r ∈ D := by
    by_contra hMissing
    have hLe : dstInsertDepth D x ≤ r := by
      unfold dstInsertDepth
      exact Nat.find_min' _ ⟨hr, hMissing⟩
    exact not_lt_of_ge hLe hLong
  rcases dstStackFold_mem_prefix ∅ stack _ hMem with hNone | ⟨y, hy, hPrefix⟩
  · exact False.elim (Finset.notMem_empty _ hNone)
  · have hLen : (stringPrefix x r).length = r := List.length_ofFn
    exact ⟨y, hy, hPrefix.trans (congrArg (stringPrefix y) hLen)⟩

/-- Every prescribed suffix has conditional probability at most the
maximum entry of the transition matrix to the number of transitions. -/
theorem markovSuffixPMF_real_le_pMax_pow {s n : ℕ} (M : PosMarkov s) (i : Fin s)
    (w : Fin n → Fin s) :
    (markovSuffixPMF M n i w).toReal ≤ M.pMax ^ n := by
  induction n generalizing i with
  | zero =>
    have hUnique : w = Fin.elim0 := by funext k; exact k.elim0
    simp [hUnique, markovSuffixPMF]
  | succ n ih =>
    rw [← Fin.cons_self_tail w, markovSuffixPMF_cons, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (M.pos _ _).le, pow_succ']
    exact mul_le_mul (M.le_pMax _ _) (ih _ _) ENNReal.toReal_nonneg
      ((M.pos i (w 0)).le.trans (M.le_pMax _ _))

/-- Two independent suffixes agree with probability at most the largest
single suffix probability. Their starting letters can be different. -/
theorem markovSuffix_pairMatch_le {s n : ℕ} (M : PosMarkov s) (i j : Fin s) :
    (∑ w : Fin n → Fin s, (markovSuffixPMF M n i w).toReal *
      (markovSuffixPMF M n j w).toReal) ≤ M.pMax ^ n := by
  have hP : (∑ w, markovSuffixPMF M n i w) = 1 := by
    simpa only [tsum_fintype] using (markovSuffixPMF M n i).tsum_coe
  have hMass : (∑ w, (markovSuffixPMF M n i w).toReal) = 1 := by
    rw [← ENNReal.toReal_sum (fun w _ => (markovSuffixPMF M n i).apply_ne_top w), hP,
      ENNReal.toReal_one]
  calc
    _ ≤ ∑ w : Fin n → Fin s, (markovSuffixPMF M n i w).toReal * M.pMax ^ n :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
        (markovSuffixPMF_real_le_pMax_pow M j w) ENNReal.toReal_nonneg
    _ = _ := by rw [← Finset.sum_mul, hMass, one_mul]

end InfoTheory.PaperProofs.MarkovLz78Oscillations
