import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStackObservables
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTMarkovWords

/-! Concrete finite-count expectations in the Markov digital search tree. -/

noncomputable section

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- A stack of `m` words with the sufficient `m+1`-letter windows. -/
abbrev DSTMarkovTape (s m : ℕ) := Fin m → Fin (m + 1) → Fin s

/-- The product law for independent words with a common starting state. -/
def markovStackWeight {s m : ℕ} (M : PosMarkov s) (i : Fin s) (w : DSTMarkovTape s m) : ℝ :=
  ∏ k : Fin m, (markovWordPMF M m i (w k)).toReal

theorem markovStackWeight_nonneg {s m : ℕ} (M : PosMarkov s) (i : Fin s)
    (w : DSTMarkovTape s m) : 0 ≤ markovStackWeight M i w :=
  Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem markovStackWeight_sum_one {s m : ℕ} (M : PosMarkov s) (i : Fin s) :
    ∑ w : DSTMarkovTape s m, markovStackWeight M i w = 1 := by
  let p := markovWordPMF M m i
  have hMass : (∑ x, p x) = 1 := by simpa only [tsum_fintype] using p.tsum_coe
  have hMassReal : (∑ x, (p x).toReal) = 1 := by
    rw [← ENNReal.toReal_sum (fun x _ => p.apply_ne_top x), hMass, ENNReal.toReal_one]
  unfold markovStackWeight
  have h := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset (Fin (m + 1) → Fin s)))
    (fun _ x => (p x).toReal)
  rw [Fintype.piFinset_univ] at h
  simp only [hMassReal, Finset.prod_const_one] at h
  exact h.symm

/-- Extend the finite tapes to functions on naturals for the parser.
The deterministic finite-window theorem makes the extension irrelevant. -/
def observeMarkovTape {s m : ℕ} (i : Fin s) (w : DSTMarkovTape s m) :
    List (ℕ × Fin s) :=
  dstStackObservations ∅ (List.ofFn (fun k : Fin m => fun r : ℕ =>
    if hr : r < m + 1 then w k ⟨r, hr⟩ else i))

/-- Expected total depth after the specified number of insertions. -/
def markovStackMeanDepth {s : ℕ} (M : PosMarkov s) (i : Fin s) (m : ℕ) : ℝ :=
  ∑ w : DSTMarkovTape s m, markovStackWeight M i w *
    (((observeMarkovTape i w).map Prod.fst).sum : ℝ)

/-- Expected number of occurrences of one mark after the specified
number of insertions. -/
def markovStackMeanMark {s : ℕ} (M : PosMarkov s) (i j : Fin s) (m : ℕ) : ℝ :=
  ∑ w : DSTMarkovTape s m, markovStackWeight M i w *
    ((((observeMarkovTape i w).map Prod.snd).count j : ℕ) : ℝ)

@[simp] theorem markovStackMeanDepth_zero {s : ℕ} (M : PosMarkov s) (i : Fin s) :
    markovStackMeanDepth M i 0 = 0 := by
  simp [markovStackMeanDepth, observeMarkovTape, dstStackObservations]

@[simp] theorem markovStackMeanMark_zero {s : ℕ} (M : PosMarkov s) (i j : Fin s) :
    markovStackMeanMark M i j 0 = 0 := by
  simp [markovStackMeanMark, observeMarkovTape, dstStackObservations]

private theorem dstObservations_sum_depth_le {s : ℕ} (D : Finset (List (Fin s)))
    (stack : List (ℕ → Fin s)) :
    ((dstStackObservations D stack).map Prod.fst).sum ≤
      stack.length * (D.sup List.length + stack.length) := by
  induction stack generalizing D with
  | nil => simp [dstStackObservations]
  | cons x xs ih =>
    simp only [dstStackObservations, List.map_cons, List.sum_cons, List.length_cons]
    have hSup := dstInsert_sup_le_succ D x
    have hDepth := dstInsertDepth_le_dictionary_sup D x
    have hA : dstInsertDepth D x ≤ D.sup List.length + (xs.length + 1) := by omega
    have hB : (dstInsert D x).sup List.length + xs.length ≤
        D.sup List.length + (xs.length + 1) := by omega
    calc
      _ ≤ (D.sup List.length + (xs.length + 1)) +
          xs.length * (D.sup List.length + (xs.length + 1)) :=
        Nat.add_le_add hA ((ih (dstInsert D x)).trans (Nat.mul_le_mul_left _ hB))
      _ = _ := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- The actual finite depth expectation has the quadratic growth needed
for entire Poissonization. -/
theorem markovStackMeanDepth_le_square {s : ℕ} (M : PosMarkov s) (i : Fin s) (m : ℕ) :
    markovStackMeanDepth M i m ≤ (m : ℝ) ^ 2 := by
  unfold markovStackMeanDepth
  calc
    _ ≤ ∑ w : DSTMarkovTape s m, markovStackWeight M i w * (m : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_
        (markovStackWeight_nonneg M i w)
      have h := dstObservations_sum_depth_le (∅ : Finset (List (Fin s)))
        (List.ofFn (fun k : Fin m => fun r : ℕ => if hr : r < m + 1 then w k ⟨r, hr⟩ else i))
      simp only [Finset.sup_empty, bot_eq_zero, List.length_ofFn, zero_add] at h
      rw [pow_two, ← Nat.cast_mul]
      unfold observeMarkovTape
      exact_mod_cast h
    _ = _ := by rw [← Finset.sum_mul, markovStackWeight_sum_one, one_mul]

end InfoTheory.PaperProofs.MarkovLz78Oscillations
