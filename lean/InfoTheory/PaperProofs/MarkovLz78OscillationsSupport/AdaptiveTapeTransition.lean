import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveTapeLaw
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveTapePrefixes

/-! Exact cylinder probabilities and the next-letter transition law
for the output of the independent-word adaptive tape. -/

noncomputable section

open Filter Finset MeasureTheory
open scoped BigOperators
open Finset MeasureTheory
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- The probability of following a fixed reference output through a
specified physical time is the product of the required tape prefixes. -/
theorem adaptiveTape_output_prefix_probability {s : ℕ} (M : PosMarkov s) (ref : StackFeed s)
    (hRef : ∀ j k, ref j k 0 = j) (i : Fin s) (t : ℕ) :
    independentMarkovTapeLaw M {v |
      ∀ k ≤ t, adaptiveStreamLetter ref (adaptiveStreamRun ref i k) =
        adaptiveStreamLetter (markovTapeFeed v) (adaptiveStreamRun (markovTapeFeed v) i k)} =
      ∏ a ∈ adaptiveSeenAddresses ref i t, markovWordPMF M (adaptiveTapeExposedLength ref i t a) a.1
        (fun k => ref a.1 a.2 k.val) := by
  let μ := independentMarkovTapeLaw M
  let S := adaptiveSeenAddresses ref i t
  let n := adaptiveTapeExposedLength ref i t
  let w (a : MarkovTapeAddress s) (k : Fin (n a + 1)) := ref a.1 a.2 k.val
  let C : Set (MarkovTape s) := Set.pi (↑S : Set (MarkovTapeAddress s)) fun a =>
    {v : ℕ → Fin s | ∀ k : Fin (n a + 1), v k.val = w a k}
  have hEq : {v : MarkovTape s |
      ∀ k ≤ t, adaptiveStreamLetter ref (adaptiveStreamRun ref i k) =
        adaptiveStreamLetter (markovTapeFeed v) (adaptiveStreamRun (markovTapeFeed v) i k)} =ᵐ[μ] C := by
    filter_upwards [independentMarkovTape_head_ae M] with v hv
    have hRepair (a : MarkovTapeAddress s) (r : ℕ) : markovTapeFeed v a.1 a.2 r = v a r := by
      cases r with
      | zero => exact (hv a).symm
      | succ r => rfl
    change (∀ k ≤ t, adaptiveStreamLetter ref (adaptiveStreamRun ref i k) =
      adaptiveStreamLetter (markovTapeFeed v) (adaptiveStreamRun (markovTapeFeed v) i k)) ↔ v ∈ C
    rw [adaptive_output_cylinder_iff ref (markovTapeFeed v) hRef (markovTapeFeed_head v) i t,
      adaptiveObservationsAgree_iff_tapePrefixes ref (markovTapeFeed v) hRef (markovTapeFeed_head v) i t]
    change (∀ a r, r ≤ n a → ref a.1 a.2 r = markovTapeFeed v a.1 a.2 r) ↔
      ∀ a ∈ (↑S : Set (MarkovTapeAddress s)), ∀ k : Fin (n a + 1), v a k.val = w a k
    constructor
    · intro h a _ k
      exact (hRepair a k.val).symm.trans (h a k.val (Nat.lt_succ_iff.mp k.isLt)).symm
    · intro h a r hr
      by_cases ha : a ∈ S
      · exact (h a ha ⟨r, Nat.lt_succ_of_le hr⟩).symm.trans (hRepair a r).symm
      · have hZero : n a = 0 := adaptiveTapeExposedLength_eq_zero_of_unseen ref i t a ha
        obtain rfl : r = 0 := by omega
        rw [hRef, markovTapeFeed_head]
  change μ _ = _
  rw [measure_congr hEq]
  exact independentMarkovTape_prefix_cylinder M S n w

private def adaptiveTapePrefixMass {s : ℕ} (M : PosMarkov s) (ref : StackFeed s)
    (i : Fin s) (t : ℕ) (a : MarkovTapeAddress s) : ℝ≥0∞ :=
  markovWordPMF M (adaptiveTapeExposedLength ref i t a) a.1 (fun k => ref a.1 a.2 k.val)

/-- The canonical one-letter transition probability at the current
adaptive stream position. -/
def adaptiveStreamTransitionProbability {s : ℕ} (M : PosMarkov s) (ref : StackFeed s)
    (i : Fin s) (t : ℕ) : ℝ≥0∞ :=
  let p := adaptiveStreamRun ref i t
  ENNReal.ofReal (M.P (adaptiveStreamLetter ref p) (adaptiveStreamTransition ref p))

private theorem adaptiveTapePrefixMass_step_current {s : ℕ} (M : PosMarkov s) (ref : StackFeed s)
    (i : Fin s) (t : ℕ) :
    let a := (adaptiveStreamCoordinate ref i t).1
    adaptiveTapePrefixMass M ref i (t + 1) a =
      adaptiveTapePrefixMass M ref i t a * adaptiveStreamTransitionProbability M ref i t := by
  let a := (adaptiveStreamCoordinate ref i t).1
  let n := adaptiveTapeExposedLength ref i t a
  have hLen : adaptiveTapeExposedLength ref i (t + 1) a = n + 1 := by
    rw [adaptiveTapeExposedLength_succ]
    rw [ite_eq_left rfl]
  have hCurrent : n = (adaptiveStreamRun ref i t).offset := adaptiveTapeExposedLength_current ref i t
  let v (k : Fin (n + 1)) := ref a.1 a.2 k.val
  have hSnoc : (fun k : Fin (n + 2) => ref a.1 a.2 k.val) =
      Fin.snoc v (ref a.1 a.2 (n + 1)) := by
    funext k
    refine Fin.lastCases ?_ (fun l => ?_) k
    · rw [Fin.snoc_last]
      rfl
    · rw [Fin.snoc_castSucc]
      rfl
  change adaptiveTapePrefixMass M ref i (t + 1) a =
    adaptiveTapePrefixMass M ref i t a * adaptiveStreamTransitionProbability M ref i t
  unfold adaptiveTapePrefixMass
  rw [hLen, hSnoc, markovWordPMF_snoc]
  change markovWordPMF M n a.1 v * ENNReal.ofReal (M.P (ref a.1 a.2 n) (ref a.1 a.2 (n + 1))) = _
  conv_lhs => arg 2; rw [hCurrent]
  rfl

private theorem adaptiveTapePrefixMass_step_other {s : ℕ} (M : PosMarkov s) (ref : StackFeed s)
    (i : Fin s) (t : ℕ) (a : MarkovTapeAddress s) (ha : (adaptiveStreamCoordinate ref i t).1 ≠ a) :
    adaptiveTapePrefixMass M ref i (t + 1) a = adaptiveTapePrefixMass M ref i t a := by
  have hLen := adaptiveTapeExposedLength_succ ref i t a
  rw [ite_eq_right ha, add_zero] at hLen
  unfold adaptiveTapePrefixMass
  rw [hLen]

private theorem adaptiveTapePrefixMass_unseen {s : ℕ} (M : PosMarkov s) (ref : StackFeed s)
    (hRef : ∀ j k, ref j k 0 = j) (i : Fin s) (t : ℕ) (a : MarkovTapeAddress s)
    (ha : a ∉ adaptiveSeenAddresses ref i t) : adaptiveTapePrefixMass M ref i t a = 1 := by
  unfold adaptiveTapePrefixMass
  rw [adaptiveTapeExposedLength_eq_zero_of_unseen ref i t a ha]
  have hSingle : (fun k : Fin 1 => ref a.1 a.2 k.val) = Fin.cons a.1 Fin.elim0 := by
    funext k
    obtain rfl : k = 0 := Subsingleton.elim _ _
    simpa only [Fin.cons_zero, Fin.val_zero] using hRef a.1 a.2
  rw [hSingle, markovWordPMF_cons, markovSuffixPMF]
  simp

private theorem adaptiveTapePrefixProduct_succ {s : ℕ} (M : PosMarkov s) (ref : StackFeed s)
    (hRef : ∀ j k, ref j k 0 = j) (i : Fin s) (t : ℕ) :
    (∏ b ∈ adaptiveSeenAddresses ref i (t + 1), adaptiveTapePrefixMass M ref i (t + 1) b) =
      (∏ b ∈ adaptiveSeenAddresses ref i t, adaptiveTapePrefixMass M ref i t b) *
        adaptiveStreamTransitionProbability M ref i t := by
  classical
  let a := (adaptiveStreamCoordinate ref i t).1
  let S := adaptiveSeenAddresses ref i t
  let f := adaptiveTapePrefixMass M ref i t
  let g := adaptiveTapePrefixMass M ref i (t + 1)
  let q := adaptiveStreamTransitionProbability M ref i t
  have hNew : g a = f a * q := adaptiveTapePrefixMass_step_current M ref i t
  have hOther (b : MarkovTapeAddress s) (hb : a ≠ b) : g b = f b :=
    adaptiveTapePrefixMass_step_other M ref i t b hb
  rw [adaptiveSeenAddresses_succ]
  change (∏ b ∈ insert a S, g b) = (∏ b ∈ S, f b) * q
  by_cases hSeen : a ∈ S
  · rw [Finset.insert_eq_of_mem hSeen, ← Finset.prod_erase_mul S g hSeen,
      ← Finset.prod_erase_mul S f hSeen, hNew]
    have hTail : (∏ b ∈ S.erase a, g b) = ∏ b ∈ S.erase a, f b :=
      Finset.prod_congr rfl fun b hb => hOther b (Finset.ne_of_mem_erase hb).symm
    rw [hTail, mul_assoc]
  · have hOne : f a = 1 := adaptiveTapePrefixMass_unseen M ref hRef i t a hSeen
    rw [Finset.prod_insert hSeen, hNew, hOne, one_mul]
    have hTail : (∏ b ∈ S, g b) = ∏ b ∈ S, f b :=
      Finset.prod_congr rfl fun b hb => hOther b fun he => hSeen (he ▸ hb)
    rw [hTail, mul_comm]

/-- The next observed symbol of the combined parser stream has exactly
the Markov transition probability given its fixed previous output. -/
theorem adaptiveTape_output_next_probability {s : ℕ} (M : PosMarkov s) (ref : StackFeed s)
    (hRef : ∀ j k, ref j k 0 = j) (i : Fin s) (t : ℕ) :
    independentMarkovTapeLaw M {v |
      ∀ k ≤ t + 1, adaptiveStreamLetter ref (adaptiveStreamRun ref i k) =
        adaptiveStreamLetter (markovTapeFeed v) (adaptiveStreamRun (markovTapeFeed v) i k)} =
    independentMarkovTapeLaw M {v |
      ∀ k ≤ t, adaptiveStreamLetter ref (adaptiveStreamRun ref i k) =
        adaptiveStreamLetter (markovTapeFeed v) (adaptiveStreamRun (markovTapeFeed v) i k)} *
      adaptiveStreamTransitionProbability M ref i t := by
  simp_rw [adaptiveTape_output_prefix_probability M ref hRef i]
  exact adaptiveTapePrefixProduct_succ M ref hRef i t

end InfoTheory.PaperProofs.MarkovLz78Oscillations
