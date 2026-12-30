import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptivePrefixCoupling

/-! Every finite source path with the prescribed initial letter can be
realized by a reference tape. -/

noncomputable section

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private def changeTapeCoordinate {s : ℕ} (feed : StackFeed s) (a : (Fin s × ℕ) × ℕ)
    (j : Fin s) : StackFeed s := fun k n r =>
  if ((k, n), r) = a then j else feed k n r

private theorem tapeCoordinate_pos {s : ℕ} (feed : StackFeed s) (i : Fin s) (t : ℕ) :
    0 < (adaptiveStreamCoordinate feed i t).2 := by
  change 0 < (adaptiveStreamRun feed i t).offset + 1
  exact Nat.succ_pos _

/-- A fresh transition can be assigned an arbitrary next letter without
changing a single earlier emitted symbol. -/
theorem adaptiveTape_extend_one {s : ℕ} (feed : StackFeed s) (hFeed : ∀ j k, feed j k 0 = j)
    (i : Fin s) (t : ℕ) (j : Fin s) : ∃ feed' : StackFeed s,
      (∀ l k, feed' l k 0 = l) ∧
      (∀ k ≤ t, adaptiveStreamLetter feed (adaptiveStreamRun feed i k) =
        adaptiveStreamLetter feed' (adaptiveStreamRun feed' i k)) ∧
      adaptiveStreamLetter feed' (adaptiveStreamRun feed' i (t + 1)) = j := by
  let a := adaptiveStreamCoordinate feed i t
  let feed' := changeTapeCoordinate feed a j
  have hHead (l : Fin s) (k : ℕ) : feed' l k 0 = l := by
    have hNe : ((l, k), (0 : ℕ)) ≠ a := by
      intro he
      have hOff : 0 = a.2 := congrArg Prod.snd he
      have hPos : 0 < a.2 := tapeCoordinate_pos feed i t
      omega
    simp [feed', changeTapeCoordinate, hNe, hFeed]
  have hPast : adaptiveObservationsAgree feed feed' i t := by
    intro k hk
    let b := adaptiveStreamCoordinate feed i k
    have hNe : b ≠ a := fun he => (Nat.ne_of_lt hk) (adaptiveStreamCoordinate_injective feed i he)
    change feed b.1.1 b.1.2 b.2 = feed' b.1.1 b.1.2 b.2
    change feed b.1.1 b.1.2 b.2 = if ((b.1.1, b.1.2), b.2) = a then j else feed b.1.1 b.1.2 b.2
    simpa only [Prod.mk.eta, hNe, ite_false]
  have hRun := adaptiveStreamRun_eq_of_observed_coordinates feed feed' hFeed hHead i t hPast
  refine ⟨feed', hHead, (adaptive_output_cylinder_iff feed feed' hFeed hHead i t).mpr hPast, ?_⟩
  rw [adaptiveStreamRun, adaptiveStreamStep_letter feed' hHead _ (adaptiveStreamRun_offset_lt feed' i t),
    ← hRun]
  change feed' a.1.1 a.1.2 a.2 = j
  simp [feed', changeTapeCoordinate]

/-- A finite target word starting in the parser's initial letter has a
reference tape that generates it. -/
theorem exists_adaptiveTape_realizing_prefix {s : ℕ} (i : Fin s) (x : ℕ → Fin s)
    (hStart : x 0 = i) (t : ℕ) : ∃ feed : StackFeed s,
    (∀ j k, feed j k 0 = j) ∧ ∀ k ≤ t, adaptiveStreamLetter feed (adaptiveStreamRun feed i k) = x k := by
  induction t with
  | zero =>
    let feed : StackFeed s := fun j _ _ => j
    refine ⟨feed, fun _ _ => rfl, ?_⟩
    intro k hk
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    exact hStart.symm
  | succ t ih =>
    obtain ⟨feed, hFeed, hPath⟩ := ih
    obtain ⟨feed', hHead, hPast, hNext⟩ := adaptiveTape_extend_one feed hFeed i t (x (t + 1))
    refine ⟨feed', hHead, fun k hk => ?_⟩
    by_cases hOld : k ≤ t
    · exact (hPast k hOld).symm.trans (hPath k hOld)
    · have hkEq : k = t + 1 := by omega
      subst k
      exact hNext

end InfoTheory.PaperProofs.MarkovLz78Oscillations
