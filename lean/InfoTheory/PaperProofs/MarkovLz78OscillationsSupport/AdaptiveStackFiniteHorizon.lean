import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveTapeLaw
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveParserPrefix
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStackObservables

/-! Finite observation windows give measurable elapsed times for the
actual adaptive parser, with deterministic integer bounds. -/

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private theorem adaptiveStackRun_dictionary_sup_le {s : ℕ} (feed : StackFeed s)
    (hHead : ∀ i k, feed i k 0 = i) (initial : Fin s) (m : ℕ) :
    (dstForest (adaptiveStackRun feed initial m).children).sup List.length ≤ m := by
  induction m with
  | zero => simp [adaptiveStackRun, dstForest]
  | succ m ih =>
    rw [adaptiveStackRun, adaptiveStackStep_dictionary feed _ hHead]
    exact (dstInsert_sup_le_succ _ _).trans (Nat.add_le_add_right ih 1)

/-- The `m`th phrase needs at most `m+1` letters, plus its lookahead. -/
theorem adaptiveStackRun_depth_le {s : ℕ} (feed : StackFeed s)
    (hHead : ∀ i k, feed i k 0 = i) (initial : Fin s) (m : ℕ) :
    adaptiveSelectedDepth feed (adaptiveStackRun feed initial m) ≤ m + 1 :=
  (dstInsertDepth_le_dictionary_sup _ _).trans
    (Nat.add_le_add_right (adaptiveStackRun_dictionary_sup_le feed hHead initial m) 1)

/-- Every elapsed time in the actual parser is bounded by the square
of the completed phrase count. -/
theorem adaptiveStackRun_time_le_square {s : ℕ} (feed : StackFeed s)
    (hHead : ∀ i k, feed i k 0 = i) (initial : Fin s) (m : ℕ) :
    (adaptiveStackRun feed initial m).time ≤ m ^ 2 := by
  induction m with
  | zero => simp [adaptiveStackRun]
  | succ m ih =>
    change (adaptiveStackRun feed initial m).time +
      adaptiveSelectedDepth feed (adaptiveStackRun feed initial m) ≤ (m + 1) ^ 2
    calc
      _ ≤ m ^ 2 + (m + 1) := Nat.add_le_add ih (adaptiveStackRun_depth_le feed hHead initial m)
      _ ≤ _ := by nlinarith

private theorem adaptiveStackRun_count_le {s : ℕ} (feed : StackFeed s) (i j : Fin s) (m : ℕ) :
    (adaptiveStackRun feed i m).count j ≤ m := by
  calc
    _ ≤ ∑ l, (adaptiveStackRun feed i m).count l :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    _ = m := adaptiveStackRun_count_sum feed i m

/-- The actual adaptive parser on an initially stationary state and
independent Markov tapes. -/
def markovTapeElapsed {s : ℕ} (m : ℕ) (w : Fin s × MarkovTape s) : ℕ :=
  (adaptiveStackRun (markovTapeFeed w.2) w.1 m).time

/-- Elapsed time is a function of finitely many tape coordinates. -/
theorem measurable_markovTapeElapsed {s : ℕ} (m : ℕ) : Measurable (markovTapeElapsed (s := s) m) := by
  let W := Fin s → Fin m → Fin (m + 1) → Fin s
  let obs (v : MarkovTape s) : W := fun i k l => v (i, k.val) l.val
  let feed (x : W) (i : Fin s) (k l : ℕ) : Fin s :=
    if l = 0 then i
    else if hk : k < m then if hl : l < m + 1 then x i ⟨k, hk⟩ ⟨l, hl⟩ else i else i
  let F (w : Fin s × W) : ℕ := (adaptiveStackRun (feed w.2) w.1 m).time
  have hObs : Measurable obs := Measurable.of_eval fun i => Measurable.of_eval fun k =>
    Measurable.of_eval fun l => (measurable_pi_apply l.val).comp (measurable_pi_apply (i, k.val))
  have hF : Measurable F := Measurable.of_discrete
  have hEq (w : Fin s × MarkovTape s) : markovTapeElapsed m w = F (w.1, obs w.2) := by
    have hEqRun := adaptiveStackRun_eq_of_consumed_prefixes
      (markovTapeFeed w.2) (feed (obs w.2)) (markovTapeFeed_head w.2)
      (fun i k => by simp [feed]) w.1 m
    refine congrArg AdaptiveStackState.time (hEqRun (fun t ht => ?_))
    intro st k hk
    have hIndex : st.count st.start < m :=
      (adaptiveStackRun_count_le (markovTapeFeed w.2) w.1 st.start t).trans_lt ht
    have hK : k < m + 1 := by
      have hd := adaptiveStackRun_depth_le (markovTapeFeed w.2) (markovTapeFeed_head w.2) w.1 t
      change adaptiveSelectedDepth (markovTapeFeed w.2) st ≤ t + 1 at hd
      omega
    change markovTapeFeed w.2 st.start (st.count st.start) k = feed (obs w.2) st.start (st.count st.start) k
    cases k with
    | zero => simp [feed]
    | succ k =>
      have hK' : k < m := Nat.lt_of_succ_lt_succ hK
      simp [markovTapeFeed, feed, hIndex, hK', obs]
  rw [funext hEq]
  exact hF.comp (measurable_fst.prodMk (hObs.comp measurable_snd))

end InfoTheory.PaperProofs.MarkovLz78Oscillations
