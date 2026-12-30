import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveParserText

/-! The symbol-by-symbol version of the adaptive stack parser identifies
exactly which fresh transition produces the next emitted letter. -/

noncomputable section

open Finset

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- The phrase parser state plus the position of the current symbol
within its current stack word, counted from zero. -/
structure AdaptiveStreamState (s : ℕ) where
  phraseState : AdaptiveStackState s
  offset : ℕ

def adaptiveStreamLetter {s : ℕ} (feed : StackFeed s) (st : AdaptiveStreamState s) : Fin s :=
  adaptiveSelectedWord feed st.phraseState st.offset

def adaptiveStreamTransition {s : ℕ} (feed : StackFeed s) (st : AdaptiveStreamState s) : Fin s :=
  adaptiveSelectedWord feed st.phraseState (st.offset + 1)

/-- If the running word ends with the first new prefix, finish the phrase
and start at offset zero in the next stack. Otherwise advance in place. -/
def adaptiveStreamStep {s : ℕ} (feed : StackFeed s) (st : AdaptiveStreamState s) :
    AdaptiveStreamState s :=
  if stringPrefix (adaptiveSelectedWord feed st.phraseState) (st.offset + 1) ∈
      dstForest st.phraseState.children then ⟨st.phraseState, st.offset + 1⟩
  else ⟨adaptiveStackStep feed st.phraseState, 0⟩

def adaptiveStreamRun {s : ℕ} (feed : StackFeed s) (i : Fin s) : ℕ → AdaptiveStreamState s
  | 0 => ⟨adaptiveStackRun feed i 0, 0⟩
  | n + 1 => adaptiveStreamStep feed (adaptiveStreamRun feed i n)

private theorem streamStep_before_cut {s : ℕ} (feed : StackFeed s) (st : AdaptiveStackState s)
    {r : ℕ} (h : r + 1 < adaptiveSelectedDepth feed st) :
    adaptiveStreamStep feed ⟨st, r⟩ = ⟨st, r + 1⟩ := by
  unfold adaptiveStreamStep
  rw [ite_eq_left]
  by_contra hMissing
  unfold adaptiveSelectedDepth dstInsertDepth at h
  exact Nat.find_min _ h ⟨by omega, hMissing⟩

private theorem streamStep_at_cut {s : ℕ} (feed : StackFeed s) (st : AdaptiveStackState s)
    {r : ℕ} (h : r + 1 = adaptiveSelectedDepth feed st) :
    adaptiveStreamStep feed ⟨st, r⟩ = ⟨adaptiveStackStep feed st, 0⟩ := by
  unfold adaptiveStreamStep
  rw [h]
  apply ite_eq_right
  unfold adaptiveSelectedDepth dstInsertDepth
  exact (Nat.find_spec (p := fun k : ℕ => 1 ≤ k ∧
    stringPrefix (adaptiveSelectedWord feed st) k ∉ dstForest st.children) _).2

private theorem streamRun_before_cut {s : ℕ} (feed : StackFeed s) (i : Fin s)
    (st : AdaptiveStackState s) (u r : ℕ)
    (hBase : adaptiveStreamRun feed i u = ⟨st, 0⟩)
    (h : r < adaptiveSelectedDepth feed st) :
    adaptiveStreamRun feed i (u + r) = ⟨st, r⟩ := by
  induction r with
  | zero => simpa only [Nat.add_zero] using hBase
  | succ r ih =>
    rw [← Nat.add_assoc, adaptiveStreamRun, ih (Nat.lt_of_succ_lt h), streamStep_before_cut feed _ h]

/-- A phrase boundary in the symbol stream is exactly a completed step
of the phrase parser, and time within a phrase is its stack offset. -/
theorem adaptiveStreamRun_within_phrase {s : ℕ} (feed : StackFeed s) (i : Fin s) (m r : ℕ)
    (h : r < adaptiveSelectedDepth feed (adaptiveStackRun feed i m)) :
    adaptiveStreamRun feed i ((adaptiveStackRun feed i m).time + r) =
      ⟨adaptiveStackRun feed i m, r⟩ := by
  apply streamRun_before_cut feed i _ _ r _ h
  clear h
  induction m with
  | zero => rfl
  | succ m ih =>
    let st := adaptiveStackRun feed i m
    let d := adaptiveSelectedDepth feed st
    have hD : 1 ≤ d := by
      unfold d adaptiveSelectedDepth dstInsertDepth
      exact (Nat.find_spec (p := fun k : ℕ => 1 ≤ k ∧
        stringPrefix (adaptiveSelectedWord feed st) k ∉ dstForest st.children) _).1
    have hPred : d - 1 + 1 = d := by omega
    have hRun := streamRun_before_cut feed i st st.time (d - 1) ih (by omega)
    change adaptiveStreamRun feed i (st.time + d) = ⟨adaptiveStackStep feed st, 0⟩
    rw [← hPred, ← Nat.add_assoc, adaptiveStreamRun, hRun, streamStep_at_cut feed _ hPred]

/-- The next symbol always comes from the next transition in the current
stack word, even when the stream position changes to a fresh stack. -/
theorem adaptiveStreamStep_letter {s : ℕ} (feed : StackFeed s) (hFeed : ∀ i k, feed i k 0 = i)
    (st : AdaptiveStreamState s) (hOffset : st.offset < adaptiveSelectedDepth feed st.phraseState) :
    adaptiveStreamLetter feed (adaptiveStreamStep feed st) = adaptiveStreamTransition feed st := by
  obtain ⟨p, r⟩ := st
  change r < adaptiveSelectedDepth feed p at hOffset
  by_cases hBefore : r + 1 < adaptiveSelectedDepth feed p
  · rw [streamStep_before_cut feed p hBefore]
    rfl
  · have hCut : r + 1 = adaptiveSelectedDepth feed p := by omega
    rw [streamStep_at_cut feed p hCut]
    unfold adaptiveStreamLetter adaptiveSelectedWord
    simp only [hFeed]
    exact congrArg (adaptiveSelectedWord feed p) hCut.symm

end InfoTheory.PaperProofs.MarkovLz78Oscillations
