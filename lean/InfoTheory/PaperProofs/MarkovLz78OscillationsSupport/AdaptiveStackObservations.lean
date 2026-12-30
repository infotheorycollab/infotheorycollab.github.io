import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveStackParser
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveStackBalance
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTPrependObservables
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStackIncrements

/-! The actual adaptive parser consumes a prefix of each independent
stack. Its elapsed time and successor counts equal the corresponding
stack observations at the selected counts. -/

noncomputable section

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- A finite prefix of the independent word stack for the given state. -/
def adaptiveStackWords {s : ℕ} (feed : StackFeed s) (j : Fin s) (n : ℕ) :
    List (ℕ → Fin s) := List.ofFn fun k : Fin n => feed j k.val

private theorem adaptiveStackWords_succ {s : ℕ} (feed : StackFeed s) (j : Fin s) (n : ℕ) :
    adaptiveStackWords feed j (n + 1) = adaptiveStackWords feed j n ++ [feed j n] := by
  unfold adaptiveStackWords
  rw [List.ofFn_succ_last] <;> rfl

/-- The child dictionary formed by a finite stack prefix. -/
def adaptiveStackLocalChild {s : ℕ} (feed : StackFeed s) (j : Fin s) (n : ℕ) :
    Finset (List (Fin s)) :=
  (adaptiveStackWords feed j n).foldl (fun D w => dstSubtreeInsert D (fun r => w (r + 1))) ∅

private theorem adaptiveStackLocalChild_succ {s : ℕ} (feed : StackFeed s) (j : Fin s) (n : ℕ) :
    adaptiveStackLocalChild feed j (n + 1) =
      dstSubtreeInsert (adaptiveStackLocalChild feed j n) (fun r => feed j n (r + 1)) := by
  simp only [adaptiveStackLocalChild, adaptiveStackWords_succ, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

/-- The adaptive dictionary at each state is precisely the child
dictionary formed by the first `count j` words in that state. -/
theorem adaptiveStackRun_children_eq_fold {s : ℕ} (feed : StackFeed s)
    (initial j : Fin s) (m : ℕ) :
    (adaptiveStackRun feed initial m).children j =
      adaptiveStackLocalChild feed j ((adaptiveStackRun feed initial m).count j) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    let st := adaptiveStackRun feed initial m
    change (Function.update st.children st.start
      (dstSubtreeInsert (st.children st.start) (fun t => feed st.start (st.count st.start) (t + 1)))) j =
      adaptiveStackLocalChild feed j ((Function.update st.count st.start (st.count st.start + 1)) j)
    by_cases hj : j = st.start
    · simp only [hj, Function.update_self, adaptiveStackLocalChild_succ]
      rw [← hj, ih]
    · simpa only [Function.update_of_ne hj] using ih

private theorem adaptiveStackLocalDictionary_eq {s : ℕ} (feed : StackFeed s)
    (hHead : ∀ i k, feed i k 0 = i) (j : Fin s) (n : ℕ) :
    dstStackFold ∅ (adaptiveStackWords feed j n) =
      childDictionary j (adaptiveStackLocalChild feed j n) := by
  induction n with
  | zero => exact (childDictionary_empty j).symm
  | succ n ih =>
    have hAppend : dstStackFold ∅ (adaptiveStackWords feed j (n + 1)) =
        dstInsert (dstStackFold ∅ (adaptiveStackWords feed j n)) (feed j n) := by
      simp only [adaptiveStackWords_succ, dstStackFold, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hAppend, ih, adaptiveStackLocalChild_succ, childDictionary, dstInsert_forest, hHead]
    congr 1
    funext i
    by_cases h : i = j
    · simp [Function.update, h]
    · simp [Function.update, h]

/-- The depth chosen by the actual adaptive parser agrees with the
depth of the next node in the selected full stack. -/
theorem adaptiveSelectedDepth_eq_stack {s : ℕ} (feed : StackFeed s)
    (hHead : ∀ i k, feed i k 0 = i) (initial : Fin s) (m : ℕ) :
    let st := adaptiveStackRun feed initial m
    adaptiveSelectedDepth feed st =
      dstInsertDepth (dstStackFold ∅ (adaptiveStackWords feed st.start (st.count st.start)))
        (adaptiveSelectedWord feed st) := by
  let st := adaptiveStackRun feed initial m
  change dstInsertDepth (dstForest st.children) (feed st.start (st.count st.start)) =
    dstInsertDepth (dstStackFold ∅ (adaptiveStackWords feed st.start (st.count st.start)))
      (feed st.start (st.count st.start))
  rw [adaptiveStackLocalDictionary_eq feed hHead, childDictionary, forest_depth_eq_subtreeDepth,
    forest_depth_eq_subtreeDepth, hHead, if_pos rfl]
  rw [adaptiveStackRun_children_eq_fold]

/-- Any additive depth and mark score in the chronological adaptive
parser equals the sum of the scores of its selected stack prefixes. -/
theorem adaptiveStackRun_score_eq {s : ℕ} (feed : StackFeed s)
    (hHead : ∀ i k, feed i k 0 = i) (initial : Fin s) (m : ℕ) (score : ℕ → Fin s → ℝ) :
    (∑ i, stackScore score (adaptiveStackWords feed i ((adaptiveStackRun feed initial m).count i))) =
      ∑ k ∈ Finset.range m, score (adaptiveSelectedDepth feed (adaptiveStackRun feed initial k))
        (adaptiveStackRun feed initial (k + 1)).start := by
  induction m with
  | zero => simp [adaptiveStackRun, adaptiveStackWords, stackScore, dstStackObservations]
  | succ m ih =>
    let st := adaptiveStackRun feed initial m
    let d := adaptiveSelectedDepth feed st
    let l := (adaptiveStackRun feed initial (m + 1)).start
    have hLocal (i : Fin s) :
        stackScore score (adaptiveStackWords feed i ((adaptiveStackRun feed initial (m + 1)).count i)) =
          stackScore score (adaptiveStackWords feed i (st.count i)) + (if i = st.start then score d l else 0) := by
      change stackScore score
          (adaptiveStackWords feed i ((Function.update st.count st.start (st.count st.start + 1)) i)) = _
      by_cases hi : i = st.start
      · subst i
        simp only [Function.update_self, ite_true, adaptiveStackWords_succ, stackScore_append_one]
        have hDepth := adaptiveSelectedDepth_eq_stack feed hHead initial m
        have hMark := adaptiveStackRun_mark_is_next feed initial m
        change d = dstInsertDepth (dstStackFold ∅ (adaptiveStackWords feed st.start (st.count st.start)))
          (feed st.start (st.count st.start)) at hDepth
        change feed st.start (st.count st.start) d = l at hMark
        rw [← hDepth, hMark]
      · simp [Function.update_of_ne hi, hi]
    rw [Finset.sum_range_succ, ← ih]
    simp_rw [hLocal, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] <;> rfl

/-- The total depth of the selected stack prefixes is the actual
elapsed time of the adaptive parser. -/
theorem adaptiveStackRun_elapsed_eq_stack_depth {s : ℕ} (feed : StackFeed s)
    (hHead : ∀ i k, feed i k 0 = i) (initial : Fin s) (m : ℕ) :
    ((adaptiveStackRun feed initial m).time : ℝ) =
      ∑ i, stackScore (fun d _ => (d : ℝ))
        (adaptiveStackWords feed i ((adaptiveStackRun feed initial m).count i)) := by
  rw [adaptiveStackRun_score_eq feed hHead initial]
  induction m with
  | zero => simp [adaptiveStackRun]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    change (((adaptiveStackRun feed initial m).time +
      adaptiveSelectedDepth feed (adaptiveStackRun feed initial m) : ℕ) : ℝ) = _
    rw [Nat.cast_add, ih]

/-- The discrepancy between actual start counts and actual stack mark
counts is the initial and final boundary contribution, at most two. -/
theorem adaptiveStackRun_boundary_mark_bound {s : ℕ} (feed : StackFeed s)
    (hHead : ∀ i k, feed i k 0 = i) (initial : Fin s) (m : ℕ) :
    (∑ j, |((adaptiveStackRun feed initial m).count j : ℝ) -
      ∑ i, stackScore (fun _ l => if l = j then 1 else 0)
        (adaptiveStackWords feed i ((adaptiveStackRun feed initial m).count i))|) ≤ 2 := by
  simp_rw [adaptiveStackRun_score_eq feed hHead initial m, adaptiveStackRun_count, Nat.cast_sum]
  simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using
    adaptive_start_mark_l1_bound (fun k => (adaptiveStackRun feed initial k).start) m

end InfoTheory.PaperProofs.MarkovLz78Oscillations
