import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveParserStream
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveParserPrefix

/-! A symbol step only consults the currently exposed coordinates of
its selected word. This supplies the deterministic part of the source coupling. -/

noncomputable section

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private theorem adaptiveDepth_positive {s : ℕ} (feed : StackFeed s) (p : AdaptiveStackState s) :
    0 < adaptiveSelectedDepth feed p := by
  unfold adaptiveSelectedDepth dstInsertDepth
  exact (Nat.find_spec (p := fun k => 1 ≤ k ∧
    stringPrefix (adaptiveSelectedWord feed p) k ∉ dstForest p.children) _).1

/-- Every stream position is still within its current phrase. -/
theorem adaptiveStreamRun_offset_lt {s : ℕ} (feed : StackFeed s) (i : Fin s) (m : ℕ) :
    (adaptiveStreamRun feed i m).offset < adaptiveSelectedDepth feed (adaptiveStreamRun feed i m).phraseState := by
  induction m with
  | zero => exact adaptiveDepth_positive feed _
  | succ m ih =>
    rw [adaptiveStreamRun, adaptiveStreamStep]
    let st := adaptiveStreamRun feed i m
    by_cases hOld : stringPrefix (adaptiveSelectedWord feed st.phraseState) (st.offset + 1) ∈
        dstForest st.phraseState.children
    · rw [ite_eq_left hOld]
      change st.offset + 1 < adaptiveSelectedDepth feed st.phraseState
      have hMiss : stringPrefix (adaptiveSelectedWord feed st.phraseState)
          (adaptiveSelectedDepth feed st.phraseState) ∉ dstForest st.phraseState.children := by
        unfold adaptiveSelectedDepth dstInsertDepth
        exact (Nat.find_spec (p := fun k => 1 ≤ k ∧
          stringPrefix (adaptiveSelectedWord feed st.phraseState) k ∉ dstForest st.phraseState.children) _).2
      have hOff : st.offset < adaptiveSelectedDepth feed st.phraseState := ih
      by_contra hNot
      have hEq : st.offset + 1 = adaptiveSelectedDepth feed st.phraseState := by omega
      exact hMiss (hEq ▸ hOld)
    · rw [ite_eq_right hOld]
      exact adaptiveDepth_positive feed _

/-- The currently read prefix and one fresh transition determine the
symbol step, whether it completes a phrase or advances its offset. -/
theorem adaptiveStreamStep_eq_of_seen {s : ℕ} (feed feed' : StackFeed s)
    (hFeed : ∀ i k, feed i k 0 = i) (hFeed' : ∀ i k, feed' i k 0 = i)
    (st : AdaptiveStreamState s)
    (hSeen : ∀ k ≤ st.offset + 1,
      adaptiveSelectedWord feed st.phraseState k = adaptiveSelectedWord feed' st.phraseState k) :
    adaptiveStreamStep feed st = adaptiveStreamStep feed' st := by
  let p := st.phraseState
  let r := st.offset
  let x := adaptiveSelectedWord feed p
  let y := adaptiveSelectedWord feed' p
  let D := dstForest p.children
  have hPrefix : stringPrefix x (r + 1) = stringPrefix y (r + 1) := by
    unfold stringPrefix
    exact congrArg List.ofFn (funext fun k => hSeen k.val k.isLt.le)
  change (if stringPrefix x (r + 1) ∈ D then AdaptiveStreamState.mk p (r + 1) else
    AdaptiveStreamState.mk (adaptiveStackStep feed p) 0) =
      if stringPrefix y (r + 1) ∈ D then AdaptiveStreamState.mk p (r + 1) else
        AdaptiveStreamState.mk (adaptiveStackStep feed' p) 0
  rw [← hPrefix]
  by_cases hOld : stringPrefix x (r + 1) ∈ D
  · simp [hOld]
  · have hDepth : adaptiveSelectedDepth feed p ≤ r + 1 := by
      unfold adaptiveSelectedDepth dstInsertDepth
      exact Nat.find_min' _ ⟨by omega, hOld⟩
    have hStep := adaptiveStackStep_eq_of_stop_prefix feed feed' hFeed hFeed' p
      fun k hk => hSeen k (hk.trans hDepth)
    simp [hOld, hStep]

/-- Every physical time occurs in exactly one phrase interval. -/
theorem adaptiveStackRun_existsUnique_time_interval {s : ℕ} (feed : StackFeed s) (i : Fin s) (t : ℕ) :
    ∃! m, (adaptiveStackRun feed i m).time ≤ t ∧ t < (adaptiveStackRun feed i (m + 1)).time := by
  let time (m : ℕ) := (adaptiveStackRun feed i m).time
  have hSome : ∃ n, t < time n := ⟨t + 1, (Nat.lt_succ_self t).trans_le
    (adaptiveStackRun_time_ge feed i (t + 1))⟩
  let n := Nat.find hSome
  have hn : t < time n := Nat.find_spec hSome
  have hnPos : 0 < n := by
    by_contra h
    have hZero : n = 0 := by omega
    rw [hZero] at hn
    change t < 0 at hn
    omega
  let m := n - 1
  have hmNext : m + 1 = n := by dsimp [m]; omega
  have hm : time m ≤ t := le_of_not_gt
    (Nat.find_min hSome (show m < n by dsimp [m]; omega))
  have hmUpper : t < time (m + 1) := by rwa [hmNext]
  refine ⟨m, ⟨hm, hmUpper⟩, ?_⟩
  intro k hk
  change time k ≤ t ∧ t < time (k + 1) at hk
  rcases lt_trichotomy k m with hLeft | hEq | hRight
  · have hCmp : time (k + 1) ≤ time m := adaptiveStackRun_time_mono feed i (Nat.succ_le_of_lt hLeft)
    omega
  · exact hEq
  · have hCmp : time (m + 1) ≤ time k := adaptiveStackRun_time_mono feed i (Nat.succ_le_of_lt hRight)
    omega

/-- The symbol stream's state and offset are determined by its unique
phrase interval in physical time. -/
theorem adaptiveStreamRun_of_time_interval {s : ℕ} (feed : StackFeed s) (i : Fin s)
    (t m : ℕ) (hStart : (adaptiveStackRun feed i m).time ≤ t)
    (hEnd : t < (adaptiveStackRun feed i (m + 1)).time) :
    adaptiveStreamRun feed i t = ⟨adaptiveStackRun feed i m, t - (adaptiveStackRun feed i m).time⟩ := by
  let st := adaptiveStackRun feed i m
  change st.time ≤ t at hStart
  change t < st.time + adaptiveSelectedDepth feed st at hEnd
  have hOffset : t - st.time < adaptiveSelectedDepth feed st := by omega
  have hEval := adaptiveStreamRun_within_phrase feed i m (t - st.time) hOffset
  change adaptiveStreamRun feed i (st.time + (t - st.time)) = ⟨st, t - st.time⟩ at hEval
  simpa only [Nat.add_sub_of_le hStart] using hEval

/-- The next transition reads one symbol at a specified tape address
and within-word offset. -/
def adaptiveStreamCoordinate {s : ℕ} (feed : StackFeed s) (i : Fin s) (t : ℕ) :
    (Fin s × ℕ) × ℕ :=
  let st := adaptiveStreamRun feed i t
  ((st.phraseState.start, st.phraseState.count st.phraseState.start), st.offset + 1)

/-- Different physical transitions read different coordinates. Within
one tape the offset increases. Different phrases use distinct tapes. -/
theorem adaptiveStreamCoordinate_injective {s : ℕ} (feed : StackFeed s) (i : Fin s) :
    Function.Injective (adaptiveStreamCoordinate feed i) := by
  intro t u h
  obtain ⟨m, hm, _⟩ := adaptiveStackRun_existsUnique_time_interval feed i t
  obtain ⟨n, hn, _⟩ := adaptiveStackRun_existsUnique_time_interval feed i u
  simp only [adaptiveStreamCoordinate, adaptiveStreamRun_of_time_interval feed i t m hm.1 hm.2,
    adaptiveStreamRun_of_time_interval feed i u n hn.1 hn.2] at h
  have hAddress : adaptiveStackAddress feed i m = adaptiveStackAddress feed i n := congrArg Prod.fst h
  have hPhrase := adaptiveStackAddress_injective feed i hAddress
  subst n
  have hOff : t - (adaptiveStackRun feed i m).time + 1 =
      u - (adaptiveStackRun feed i m).time + 1 := congrArg Prod.snd h
  omega

end InfoTheory.PaperProofs.MarkovLz78Oscillations
