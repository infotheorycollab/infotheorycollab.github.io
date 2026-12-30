import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStack

/-! The actual adaptive stack parser. Its next stack is selected by the
mark of the string just inserted, and its dictionary is the combined
forest of the per-letter dictionaries. -/

noncomputable section

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

structure AdaptiveStackState (s : ℕ) where
  start : Fin s
  count : Fin s → ℕ
  children : Fin s → Finset (List (Fin s))
  time : ℕ

/-- Each coordinate receives a separate list of strings. -/
abbrev StackFeed (s : ℕ) := Fin s → ℕ → ℕ → Fin s

def adaptiveSelectedWord {s : ℕ} (feed : StackFeed s) (st : AdaptiveStackState s) :
    ℕ → Fin s :=
  feed st.start (st.count st.start)

def adaptiveSelectedDepth {s : ℕ} (feed : StackFeed s) (st : AdaptiveStackState s) : ℕ :=
  dstInsertDepth (dstForest st.children) (adaptiveSelectedWord feed st)

/-- One actual phrase insertion, followed by selection of the next
initial letter from the unused tail. -/
def adaptiveStackStep {s : ℕ} (feed : StackFeed s) (st : AdaptiveStackState s) :
    AdaptiveStackState s :=
  let x := adaptiveSelectedWord feed st
  let k := adaptiveSelectedDepth feed st
  { start := x k
    count := Function.update st.count st.start (st.count st.start + 1)
    children := Function.update st.children st.start
      (dstSubtreeInsert (st.children st.start) (fun n => x (n + 1)))
    time := st.time + k }

/-- The forest update of the stack parser is exactly the ordinary
shortest-new-prefix insertion on the global dictionary. -/
theorem adaptiveStackStep_dictionary {s : ℕ} (feed : StackFeed s) (st : AdaptiveStackState s)
    (hFeed : ∀ i k, feed i k 0 = i) :
    dstForest (adaptiveStackStep feed st).children =
      dstInsert (dstForest st.children) (adaptiveSelectedWord feed st) := by
  rw [dstInsert_forest]
  have hHead : adaptiveSelectedWord feed st 0 = st.start := hFeed _ _
  simp only [adaptiveStackStep, hHead]

/-- State after the specified number of completed phrases. -/
def adaptiveStackRun {s : ℕ} (feed : StackFeed s) (initial : Fin s) : ℕ → AdaptiveStackState s
  | 0 => ⟨initial, fun _ => 0, fun _ => ∅, 0⟩
  | m + 1 => adaptiveStackStep feed (adaptiveStackRun feed initial m)

/-- The adaptive counters record exactly the number of starts at each letter. -/
theorem adaptiveStackRun_count {s : ℕ} (feed : StackFeed s) (initial i : Fin s) (m : ℕ) :
    (adaptiveStackRun feed initial m).count i =
      ∑ k ∈ Finset.range m, if (adaptiveStackRun feed initial k).start = i then (1 : ℕ) else 0 := by
  induction m with
  | zero => simp [adaptiveStackRun]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [adaptiveStackRun, adaptiveStackStep]
    by_cases hi : i = (adaptiveStackRun feed initial m).start
    · simp [hi]
    · have hNe := Ne.symm hi
      simp [hi, hNe]

/-- The counts sum to the number of completed phrases. -/
theorem adaptiveStackRun_count_sum {s : ℕ} (feed : StackFeed s) (initial : Fin s) (m : ℕ) :
    ∑ i, (adaptiveStackRun feed initial m).count i = m := by
  simp_rw [adaptiveStackRun_count]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one]
  rfl

private theorem adaptiveSelectedDepth_pos {s : ℕ} (feed : StackFeed s) (st : AdaptiveStackState s) :
    1 ≤ adaptiveSelectedDepth feed st := by
  unfold adaptiveSelectedDepth dstInsertDepth
  exact (Nat.find_spec (p := fun k : ℕ => 1 ≤ k ∧
    stringPrefix (adaptiveSelectedWord feed st) k ∉ dstForest st.children) _).1

/-- Every completed phrase consumes at least one symbol. -/
theorem adaptiveStackRun_time_ge {s : ℕ} (feed : StackFeed s) (initial : Fin s) (m : ℕ) :
    m ≤ (adaptiveStackRun feed initial m).time := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    change m + 1 ≤ (adaptiveStackRun feed initial m).time +
      adaptiveSelectedDepth feed (adaptiveStackRun feed initial m)
    exact Nat.add_le_add ih (adaptiveSelectedDepth_pos feed _)

/-- Elapsed times are monotone in the completed phrase count. -/
theorem adaptiveStackRun_time_mono {s : ℕ} (feed : StackFeed s) (initial : Fin s) :
    Monotone (fun m => (adaptiveStackRun feed initial m).time) := by
  apply monotone_nat_of_le_succ
  intro m
  exact Nat.le_add_right _ _

/-- The observed mark at each step is consumed as the next starting letter. -/
theorem adaptiveStackRun_mark_is_next {s : ℕ} (feed : StackFeed s) (initial : Fin s) (m : ℕ) :
    adaptiveSelectedWord feed (adaptiveStackRun feed initial m)
      (adaptiveSelectedDepth feed (adaptiveStackRun feed initial m)) =
        (adaptiveStackRun feed initial (m + 1)).start := rfl

end InfoTheory.PaperProofs.MarkovLz78Oscillations
