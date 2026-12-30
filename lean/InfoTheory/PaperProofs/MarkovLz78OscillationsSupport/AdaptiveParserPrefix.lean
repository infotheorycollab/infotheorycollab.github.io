import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveStackParser
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTDepthStopping

/-! A completed adaptive step depends only on the letters through its
first new prefix and next mark. -/

noncomputable section

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private theorem dstForest_injective {s : ℕ} :
    Function.Injective (dstForest (s := s)) := by
  intro D E h
  funext i
  ext w
  rw [← cons_mem_dstForest D i w, ← cons_mem_dstForest E i w, h]

/-- Revealing the new phrase and one lookahead determines the complete
adaptive step, including which tape will next be selected. -/
theorem adaptiveStackStep_eq_of_stop_prefix {s : ℕ} (feed feed' : StackFeed s)
    (hFeed : ∀ i k, feed i k 0 = i) (hFeed' : ∀ i k, feed' i k 0 = i)
    (st : AdaptiveStackState s) (hAgree : ∀ k ≤ adaptiveSelectedDepth feed st,
      adaptiveSelectedWord feed st k = adaptiveSelectedWord feed' st k) :
    adaptiveStackStep feed st = adaptiveStackStep feed' st := by
  let x := adaptiveSelectedWord feed st
  let y := adaptiveSelectedWord feed' st
  let D := dstForest st.children
  have hDepth : adaptiveSelectedDepth feed' st = adaptiveSelectedDepth feed st :=
    dstInsertDepth_eq_of_stop_prefix D x y fun k hk => hAgree k hk.le
  have hInsert := dstInsertion_eq_of_stop_and_mark D x y hAgree
  have hMark : x (adaptiveSelectedDepth feed st) = y (adaptiveSelectedDepth feed' st) := hInsert.2
  have hChild : (adaptiveStackStep feed st).children = (adaptiveStackStep feed' st).children := by
    apply dstForest_injective
    rw [adaptiveStackStep_dictionary feed st hFeed, adaptiveStackStep_dictionary feed' st hFeed']
    exact hInsert.1
  change Function.update st.children st.start
      (dstSubtreeInsert (st.children st.start) (fun n => x (n + 1))) =
    Function.update st.children st.start
      (dstSubtreeInsert (st.children st.start) (fun n => y (n + 1))) at hChild
  unfold adaptiveStackStep
  change AdaptiveStackState.mk (x (adaptiveSelectedDepth feed st)) _ _ _ =
    AdaptiveStackState.mk (y (adaptiveSelectedDepth feed' st)) _ _ _
  rw [hMark, hChild, hDepth]

/-- Plans agree after any number of completed phrases when each step
uses the planned consumed prefix and the same observed mark. -/
theorem adaptiveStackRun_eq_of_consumed_prefixes {s : ℕ} (feed feed' : StackFeed s)
    (hFeed : ∀ i k, feed i k 0 = i) (hFeed' : ∀ i k, feed' i k 0 = i)
    (i : Fin s) (m : ℕ) (hAgree : ∀ t < m,
      let st := adaptiveStackRun feed i t
      ∀ k ≤ adaptiveSelectedDepth feed st,
        adaptiveSelectedWord feed st k = adaptiveSelectedWord feed' st k) :
    adaptiveStackRun feed i m = adaptiveStackRun feed' i m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [adaptiveStackRun]
    rw [← ih (fun t ht => hAgree t (Nat.lt_succ_of_lt ht))]
    exact adaptiveStackStep_eq_of_stop_prefix feed feed' hFeed hFeed' _ (hAgree m (Nat.lt_succ_self m))

/-- The address of the actual tape selected for a completed phrase. -/
def adaptiveStackAddress {s : ℕ} (feed : StackFeed s) (i : Fin s) (m : ℕ) : Fin s × ℕ :=
  let st := adaptiveStackRun feed i m
  (st.start, st.count st.start)

private theorem adaptiveStackRun_count_mono {s : ℕ} (feed : StackFeed s) (i j : Fin s) :
    Monotone (fun m => (adaptiveStackRun feed i m).count j) := by
  apply monotone_nat_of_le_succ
  intro m
  simp only [adaptiveStackRun_count, Finset.sum_range_succ]
  exact Nat.le_add_right _ _

private theorem adaptiveStackAddress_ne_of_lt {s : ℕ} (feed : StackFeed s) (i : Fin s)
    {m n : ℕ} (h : m < n) : adaptiveStackAddress feed i m ≠ adaptiveStackAddress feed i n := by
  intro he
  let j := (adaptiveStackRun feed i m).start
  have hStart : j = (adaptiveStackRun feed i n).start := congrArg Prod.fst he
  have hEq : (adaptiveStackRun feed i m).count j = (adaptiveStackRun feed i n).count j := by
    have hCount := congrArg Prod.snd he
    change (adaptiveStackRun feed i m).count j =
      (adaptiveStackRun feed i n).count (adaptiveStackRun feed i n).start at hCount
    rwa [hStart.symm] at hCount
  have hInc : (adaptiveStackRun feed i (m + 1)).count j =
      (adaptiveStackRun feed i m).count j + 1 := by
    simp only [adaptiveStackRun, adaptiveStackStep, j, Function.update_self]
  have hMono : (adaptiveStackRun feed i (m + 1)).count j ≤ (adaptiveStackRun feed i n).count j :=
    adaptiveStackRun_count_mono feed i j (Nat.succ_le_of_lt h)
  omega

/-- Distinct phrases consult distinct tapes, including when their starting
states coincide. Every switch therefore uses a previously unselected tape. -/
theorem adaptiveStackAddress_injective {s : ℕ} (feed : StackFeed s) (i : Fin s) :
    Function.Injective (adaptiveStackAddress feed i) := by
  intro m n h
  rcases lt_trichotomy m n with hLt | hEq | hGt
  · exact (adaptiveStackAddress_ne_of_lt feed i hLt h).elim
  · exact hEq
  · exact (adaptiveStackAddress_ne_of_lt feed i hGt h.symm).elim

end InfoTheory.PaperProofs.MarkovLz78Oscillations
