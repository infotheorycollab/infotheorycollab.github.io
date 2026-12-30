import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptivePrefixCoupling

/-! A physical output prefix specifies a contiguous prefix at each tape
address that it has visited. -/

noncomputable section

open Finset

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- The observed physical transitions that read the given tape. -/
def adaptiveTapeReadTimes {s : ℕ} (feed : StackFeed s) (i : Fin s) (t : ℕ) (a : Fin s × ℕ) : Finset ℕ :=
  (Finset.range t).filter fun k => (adaptiveStreamCoordinate feed i k).1 = a

/-- The last exposed offset of this tape, or zero before it is selected. -/
def adaptiveTapeExposedLength {s : ℕ} (feed : StackFeed s) (i : Fin s) (t : ℕ) (a : Fin s × ℕ) : ℕ :=
  (adaptiveTapeReadTimes feed i t a).sup fun k => (adaptiveStreamCoordinate feed i k).2

private theorem adaptiveStreamCoordinate_of_interval {s : ℕ} (feed : StackFeed s) (i : Fin s)
    (t m : ℕ) (hStart : (adaptiveStackRun feed i m).time ≤ t)
    (hEnd : t < (adaptiveStackRun feed i (m + 1)).time) :
    adaptiveStreamCoordinate feed i t =
      (adaptiveStackAddress feed i m, t - (adaptiveStackRun feed i m).time + 1) := by
  unfold adaptiveStreamCoordinate adaptiveStackAddress
  rw [adaptiveStreamRun_of_time_interval feed i t m hStart hEnd]

/-- Tape addresses consulted by the first `t` physical transitions. -/
def adaptiveSeenAddresses {s : ℕ} (feed : StackFeed s) (i : Fin s) (t : ℕ) : Finset (Fin s × ℕ) :=
  (Finset.range t).image fun k => (adaptiveStreamCoordinate feed i k).1

/-- No noninitial symbol of a tape has been exposed before its first visit. -/
theorem adaptiveTapeExposedLength_eq_zero_of_unseen {s : ℕ} (feed : StackFeed s) (i : Fin s)
    (t : ℕ) (a : Fin s × ℕ) (ha : a ∉ adaptiveSeenAddresses feed i t) :
    adaptiveTapeExposedLength feed i t a = 0 := by
  have hEmpty : adaptiveTapeReadTimes feed i t a = ∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨k, hk⟩
    obtain ⟨hRange, hAddr⟩ := Finset.mem_filter.mp hk
    exact ha (Finset.mem_image.mpr ⟨k, hRange, hAddr⟩)
  simp [adaptiveTapeExposedLength, hEmpty]

/-- Every positive offset up to the largest exposed offset has been
observed at a physical time in the relevant prefix. -/
theorem adaptiveTapeExposedLength_realized {s : ℕ} (feed : StackFeed s) (i : Fin s)
    (t : ℕ) (a : Fin s × ℕ) (r : ℕ) (hPos : 0 < r)
    (hLe : r ≤ adaptiveTapeExposedLength feed i t a) :
    ∃ k < t, adaptiveStreamCoordinate feed i k = (a, r) := by
  have hNe : (adaptiveTapeReadTimes feed i t a).Nonempty := by
    by_contra h
    have hEmpty : adaptiveTapeReadTimes feed i t a = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    unfold adaptiveTapeExposedLength at hLe
    rw [hEmpty, Finset.sup_empty] at hLe
    exact (Nat.not_lt_zero _ (hPos.trans_le hLe)).elim
  obtain ⟨k, hk, hMax⟩ := Finset.exists_mem_eq_sup (adaptiveTapeReadTimes feed i t a) hNe
    (fun k => (adaptiveStreamCoordinate feed i k).2)
  obtain ⟨hkRange, hkAddress⟩ := Finset.mem_filter.mp hk
  have hkLt : k < t := Finset.mem_range.mp hkRange
  obtain ⟨m, hm, _⟩ := adaptiveStackRun_existsUnique_time_interval feed i k
  let p := adaptiveStackRun feed i m
  let l := p.time + (r - 1)
  have hAt := adaptiveStreamCoordinate_of_interval feed i k m hm.1 hm.2
  have hAddress : adaptiveStackAddress feed i m = a := (congrArg Prod.fst hAt).symm.trans hkAddress
  have hLength : adaptiveTapeExposedLength feed i t a = k - p.time + 1 :=
    hMax.trans (congrArg Prod.snd hAt)
  have hStart : p.time ≤ k := hm.1
  have hlLe : l ≤ k := by dsimp only [l]; omega
  have hlStart : p.time ≤ l := Nat.le_add_right _ _
  have hlEnd : l < (adaptiveStackRun feed i (m + 1)).time := hlLe.trans_lt hm.2
  refine ⟨l, hlLe.trans_lt hkLt, ?_⟩
  rw [adaptiveStreamCoordinate_of_interval feed i l m hlStart hlEnd, hAddress]
  change (a, l - p.time + 1) = (a, r)
  exact congrArg (Prod.mk a) (by dsimp only [l]; omega)

/-- The addressed transitions in a physical prefix agree exactly when
the exposed prefix of every tape agrees. -/
theorem adaptiveObservationsAgree_iff_tapePrefixes {s : ℕ} (feed feed' : StackFeed s)
    (hFeed : ∀ j k, feed j k 0 = j) (hFeed' : ∀ j k, feed' j k 0 = j)
    (i : Fin s) (t : ℕ) : adaptiveObservationsAgree feed feed' i t ↔
      ∀ a r, r ≤ adaptiveTapeExposedLength feed i t a → feed a.1 a.2 r = feed' a.1 a.2 r := by
  constructor
  · intro h a r hr
    by_cases hZero : r = 0
    · simp [hZero, hFeed, hFeed']
    · obtain ⟨k, hk, hCoord⟩ := adaptiveTapeExposedLength_realized feed i t a r (by omega) hr
      have hObs := h k hk
      change feed (adaptiveStreamCoordinate feed i k).1.1 (adaptiveStreamCoordinate feed i k).1.2
          (adaptiveStreamCoordinate feed i k).2 =
        feed' (adaptiveStreamCoordinate feed i k).1.1 (adaptiveStreamCoordinate feed i k).1.2
          (adaptiveStreamCoordinate feed i k).2 at hObs
      simpa only [hCoord] using hObs
  · intro h k hk
    let a := (adaptiveStreamCoordinate feed i k).1
    let r := (adaptiveStreamCoordinate feed i k).2
    have hMem : k ∈ adaptiveTapeReadTimes feed i t a :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, rfl⟩
    have hr : r ≤ adaptiveTapeExposedLength feed i t a :=
      Finset.le_sup (f := fun k => (adaptiveStreamCoordinate feed i k).2) hMem
    exact h a r hr

/-- Immediately before reading the next transition, the current tape's
exposed length is exactly its current stream offset. -/
theorem adaptiveTapeExposedLength_current {s : ℕ} (feed : StackFeed s) (i : Fin s) (t : ℕ) :
    adaptiveTapeExposedLength feed i t (adaptiveStreamCoordinate feed i t).1 =
      (adaptiveStreamRun feed i t).offset := by
  obtain ⟨m, hm, _⟩ := adaptiveStackRun_existsUnique_time_interval feed i t
  let p := adaptiveStackRun feed i m
  let a := adaptiveStackAddress feed i m
  have ht := adaptiveStreamCoordinate_of_interval feed i t m hm.1 hm.2
  rw [ht, adaptiveStreamRun_of_time_interval feed i t m hm.1 hm.2]
  change adaptiveTapeExposedLength feed i t a = t - p.time
  apply le_antisymm
  · apply Finset.sup_le
    intro k hk
    obtain ⟨hRange, ha⟩ := Finset.mem_filter.mp hk
    have hkLt := Finset.mem_range.mp hRange
    obtain ⟨l, hl, _⟩ := adaptiveStackRun_existsUnique_time_interval feed i k
    have hAt := adaptiveStreamCoordinate_of_interval feed i k l hl.1 hl.2
    have hAddr : adaptiveStackAddress feed i l = adaptiveStackAddress feed i m :=
      (congrArg Prod.fst hAt).symm.trans ha
    obtain rfl : l = m := adaptiveStackAddress_injective feed i hAddr
    have hkStart : p.time ≤ k := hl.1
    rw [hAt]
    change k - p.time + 1 ≤ t - p.time
    omega
  · by_cases hOffset : t = p.time
    · simp [hOffset]
    · let k := t - 1
      have hBase : p.time ≤ t := hm.1
      have hkStart : p.time ≤ k := by dsimp [k]; omega
      have hkLt : k < t := by dsimp [k]; omega
      have hkEnd : k < (adaptiveStackRun feed i (m + 1)).time := hkLt.trans hm.2
      have hAt := adaptiveStreamCoordinate_of_interval feed i k m hkStart hkEnd
      have hMem : k ∈ adaptiveTapeReadTimes feed i t a :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkLt, congrArg Prod.fst hAt⟩
      have hLe : (adaptiveStreamCoordinate feed i k).2 ≤ adaptiveTapeExposedLength feed i t a :=
        Finset.le_sup (f := fun k => (adaptiveStreamCoordinate feed i k).2) hMem
      rw [hAt] at hLe
      change k - p.time + 1 ≤ adaptiveTapeExposedLength feed i t a at hLe
      dsimp only [k] at hLe
      omega

/-- One new transition lengthens the current tape's observed prefix
by one symbol and leaves the other prefixes at their previous lengths. -/
theorem adaptiveTapeExposedLength_succ {s : ℕ} (feed : StackFeed s) (i : Fin s)
    (t : ℕ) (a : Fin s × ℕ) :
    adaptiveTapeExposedLength feed i (t + 1) a = adaptiveTapeExposedLength feed i t a +
      if (adaptiveStreamCoordinate feed i t).1 = a then 1 else 0 := by
  by_cases h : (adaptiveStreamCoordinate feed i t).1 = a
  · subst a
    rw [ite_eq_left rfl]
    have hTimes : adaptiveTapeReadTimes feed i (t + 1) (adaptiveStreamCoordinate feed i t).1 =
        insert t (adaptiveTapeReadTimes feed i t (adaptiveStreamCoordinate feed i t).1) := by
      ext k
      by_cases hk : k = t <;> simp [adaptiveTapeReadTimes, Finset.range_add_one, hk]
    unfold adaptiveTapeExposedLength
    rw [hTimes, Finset.sup_insert]
    change max (adaptiveStreamRun feed i t).offset.succ
      (adaptiveTapeExposedLength feed i t (adaptiveStreamCoordinate feed i t).1) =
        adaptiveTapeExposedLength feed i t (adaptiveStreamCoordinate feed i t).1 + 1
    rw [adaptiveTapeExposedLength_current, max_eq_left (Nat.le_succ _)]
  · have hTimes : adaptiveTapeReadTimes feed i (t + 1) a = adaptiveTapeReadTimes feed i t a := by
      ext k
      by_cases hk : k = t <;> simp [adaptiveTapeReadTimes, Finset.range_add_one, hk, h]
    simp only [adaptiveTapeExposedLength, hTimes, ite_eq_right h, add_zero]

@[simp] theorem adaptiveSeenAddresses_succ {s : ℕ} (feed : StackFeed s) (i : Fin s) (t : ℕ) :
    adaptiveSeenAddresses feed i (t + 1) =
      insert (adaptiveStreamCoordinate feed i t).1 (adaptiveSeenAddresses feed i t) := by
  simp [adaptiveSeenAddresses, Finset.range_add_one]

end InfoTheory.PaperProofs.MarkovLz78Oscillations
