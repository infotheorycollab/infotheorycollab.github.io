import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveStreamAgreement

/-! Exact deterministic description of an adaptive output cylinder by
its revealed word coordinates. -/

noncomputable section

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- Compare the two tapes at the transitions selected by the first tape
through physical time `t`. -/
def adaptiveObservationsAgree {s : ℕ} (feed feed' : StackFeed s) (i : Fin s) (t : ℕ) : Prop :=
  ∀ k < t, let st := adaptiveStreamRun feed i k
    adaptiveStreamTransition feed st = adaptiveStreamTransition feed' st

private theorem adaptive_current_prefix_agrees {s : ℕ} (feed feed' : StackFeed s)
    (hFeed : ∀ j k, feed j k 0 = j) (hFeed' : ∀ j k, feed' j k 0 = j)
    (i : Fin s) (t : ℕ) (hAgree : adaptiveObservationsAgree feed feed' i t) :
    let st := adaptiveStreamRun feed i t
    ∀ r ≤ st.offset, adaptiveSelectedWord feed st.phraseState r =
      adaptiveSelectedWord feed' st.phraseState r := by
  obtain ⟨m, hm, _⟩ := adaptiveStackRun_existsUnique_time_interval feed i t
  change ∀ r ≤ (adaptiveStreamRun feed i t).offset,
    adaptiveSelectedWord feed (adaptiveStreamRun feed i t).phraseState r =
      adaptiveSelectedWord feed' (adaptiveStreamRun feed i t).phraseState r
  rw [adaptiveStreamRun_of_time_interval feed i t m hm.1 hm.2]
  let p := adaptiveStackRun feed i m
  intro r hr
  change r ≤ t - p.time at hr
  change adaptiveSelectedWord feed p r = adaptiveSelectedWord feed' p r
  cases r with
  | zero => simp [adaptiveSelectedWord, hFeed, hFeed']
  | succ r =>
    have hStart : p.time ≤ t := hm.1
    have hEnd : t < p.time + adaptiveSelectedDepth feed p := hm.2
    have hLt : p.time + r < t := by omega
    have hDepth : r < adaptiveSelectedDepth feed p := by omega
    have hLocal := adaptiveStreamRun_within_phrase feed i m r hDepth
    have hObs := hAgree (p.time + r) hLt
    change adaptiveStreamTransition feed (adaptiveStreamRun feed i (p.time + r)) =
      adaptiveStreamTransition feed' (adaptiveStreamRun feed i (p.time + r)) at hObs
    rw [hLocal] at hObs
    exact hObs

/-- Agreement on the coordinates revealed so far gives exactly the
same adaptive parser state at the current time. -/
theorem adaptiveStreamRun_eq_of_observed_coordinates {s : ℕ} (feed feed' : StackFeed s)
    (hFeed : ∀ j k, feed j k 0 = j) (hFeed' : ∀ j k, feed' j k 0 = j)
    (i : Fin s) (t : ℕ) (hAgree : adaptiveObservationsAgree feed feed' i t) :
    adaptiveStreamRun feed i t = adaptiveStreamRun feed' i t := by
  induction t with
  | zero => rfl
  | succ m ih =>
    have hPast : adaptiveObservationsAgree feed feed' i m := fun k hk => hAgree k (Nat.lt_succ_of_lt hk)
    have hSame := ih hPast
    simp only [adaptiveStreamRun]
    rw [← hSame]
    apply adaptiveStreamStep_eq_of_seen feed feed' hFeed hFeed'
    let st := adaptiveStreamRun feed i m
    intro r hr
    change r ≤ st.offset + 1 at hr
    by_cases hOld : r ≤ st.offset
    · exact adaptive_current_prefix_agrees feed feed' hFeed hFeed' i m hPast r hOld
    · have hNew : r = st.offset + 1 := by omega
      subst r
      exact hAgree m (Nat.lt_succ_self m)

/-- Matching output letters through `t` is equivalent to matching each
fresh coordinate chosen before `t`. The coordinates on the right are
fixed by the reference tape. -/
theorem adaptive_output_cylinder_iff {s : ℕ} (feed feed' : StackFeed s)
    (hFeed : ∀ j k, feed j k 0 = j) (hFeed' : ∀ j k, feed' j k 0 = j)
    (i : Fin s) (t : ℕ) :
    (∀ k ≤ t, adaptiveStreamLetter feed (adaptiveStreamRun feed i k) =
      adaptiveStreamLetter feed' (adaptiveStreamRun feed' i k)) ↔ adaptiveObservationsAgree feed feed' i t := by
  constructor
  · induction t with
    | zero => intro _ k hk; exact (Nat.not_lt_zero _ hk).elim
    | succ m ih =>
      intro hPrefix k hk
      have hPast : adaptiveObservationsAgree feed feed' i m :=
        ih fun l hl => hPrefix l (Nat.le_succ_of_le hl)
      by_cases hOld : k < m
      · exact hPast k hOld
      · have hkEq : k = m := by omega
        subst k
        have hSt := adaptiveStreamRun_eq_of_observed_coordinates feed feed' hFeed hFeed' i m hPast
        have hOut := hPrefix (m + 1) le_rfl
        simp only [adaptiveStreamRun] at hOut
        rw [adaptiveStreamStep_letter feed hFeed _ (adaptiveStreamRun_offset_lt feed i m),
          adaptiveStreamStep_letter feed' hFeed' _ (adaptiveStreamRun_offset_lt feed' i m), ← hSt] at hOut
        exact hOut
  · intro hAgree k hk
    cases k with
    | zero => simp [adaptiveStreamRun, adaptiveStreamLetter, adaptiveStackRun,
        adaptiveSelectedWord, hFeed, hFeed']
    | succ k =>
      have hPast : adaptiveObservationsAgree feed feed' i k := fun l hl => hAgree l (hl.trans_le (Nat.le_of_succ_le hk))
      have hSt := adaptiveStreamRun_eq_of_observed_coordinates feed feed' hFeed hFeed' i k hPast
      simp only [adaptiveStreamRun]
      rw [adaptiveStreamStep_letter feed hFeed _ (adaptiveStreamRun_offset_lt feed i k),
        adaptiveStreamStep_letter feed' hFeed' _ (adaptiveStreamRun_offset_lt feed' i k), ← hSt]
      exact hAgree k (Nat.lt_of_succ_le hk)

end InfoTheory.PaperProofs.MarkovLz78Oscillations
