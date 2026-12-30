import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerSourceMinima
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerFaceCap
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerFaceCount
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerThresholdContinuation

/-! # Prepare all exact threshold scalars on the installed source bank -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerThresholdPreamble

open RationalRegisters
open ReducerPositiveMinimum (MinimaLayout LoadedMinima minimaRoutine minimaResult minimaTime)
open ReducerThresholds (Register sourceState loaded)

variable {R : Type} [DecidableEq R] [Fintype R]

/-- The minimum and cap output fields are the input fields of the checked
relaxation schedule. Its two target tapes remain outside that schedule. -/
structure Layout (R : Type) where
  fields : Register ↪ R
  source : MinimaLayout R
  probAlias : source.pMin = fields .sourceMinimum
  distAlias : source.dMin = fields .distortionMinimum
  firstOutside : ¬ ∃ f, fields f = source.first
  secondOutside : ¬ ∃ f, fields f = source.second
  targetsSeparate : source.first ≠ source.second
  scratchOutside : ∀ f, fields f ≠ source.difference
  oneCount : source.one ≠ fields .zeroCount
  oneCap : source.one ≠ fields .cap

omit [DecidableEq R] [Fintype R] in
private theorem distortion_ne_cap (a : Layout R) : a.source.dMin ≠ a.fields .cap := by
  rw [a.distAlias]
  exact a.fields.injective.ne (by decide)

omit [DecidableEq R] [Fintype R] in
private theorem firstCap (a : Layout R) : a.source.first ≠ a.fields .cap :=
  fun h => a.firstOutside ⟨.cap, h.symm⟩

omit [DecidableEq R] [Fintype R] in
private theorem secondCap (a : Layout R) : a.source.second ≠ a.fields .cap :=
  fun h => a.secondOutside ⟨.cap, h.symm⟩

def afterCap (a : Layout R) (s : RegisterState R) : RegisterState R :=
  ReducerFaceCap.capState a.source.dMin a.source.first a.source.second (a.fields .cap) (minimaResult a.source s)

def result (a : Layout R) (s : RegisterState R) : RegisterState R :=
  ReducerFaceCount.faceCountState (afterCap a s) a.source.first a.source.second a.source.one (a.fields .zeroCount)

def routine (solver : KhachiyanBinarySolver) (a : Layout R) : Routine (Alphabet solver R) :=
  (minimaRoutine solver a.source).followedBy
    ((ReducerFaceCap.capRoutine solver (distortion_ne_cap a) (firstCap a) (secondCap a)).followedBy
      (ReducerFaceCount.faceCountRoutine solver a.source.first a.source.second a.source.one (a.fields .zeroCount)))

abbrev minWidth (B : ℕ) : ℕ := 2 * B + 1
abbrev countWidth (B : ℕ) : ℕ := minWidth B + minWidth B + 1
abbrev finalWidth (B : ℕ) : ℕ := countWidth B + countWidth B + 1

def time (solver : KhachiyanBinarySolver) (a : Layout R) (B : ℕ) : ℕ :=
  minimaTime solver a.source B +
    (3 * (3 * (4 * minWidth B + 7) + 6) + 2 * (stepBudget solver (countWidth B) + 3))

/-- Physically load the minima, chosen cap, and count from the source table
and target slots, retaining the source at each stage. -/
def inTime (solver : KhachiyanBinarySolver) (a : Layout R) (s : RegisterState R)
    {B : ℕ} (h : BankFits B s) :
    (routine solver a).Runs (memory solver s) (memory solver (result a s)) (time solver a B) ×
    PLift (BankFits (finalWidth B) (result a s)) := by
  have first := ReducerPositiveMinimum.minimaInTime solver a.source s h
  have mid := ReducerFaceCap.capInTimeWithBounds solver (minimaResult a.source s) (distortion_ne_cap a) (firstCap a) (secondCap a)
    first.2.down
  have midFit := ReducerFaceCap.capState_fits a.source.dMin a.source.first a.source.second (a.fields .cap)
    (minimaResult a.source s) first.2.down
  have last := ReducerFaceCount.faceCountInTimeWithBounds solver a.source.first a.source.second a.source.one
    (a.fields .zeroCount) (afterCap a s) midFit
  exact ⟨Routine.followedByInTime _ _ first.1 (Routine.followedByInTime _ _ mid last.1), last.2⟩

omit [Fintype R] in
theorem result_other (a : Layout R) (s : RegisterState R) {f : R}
    (hP : f ≠ a.source.pMin) (hD : f ≠ a.source.dMin) (hScratch : f ≠ a.source.difference)
    (hCap : f ≠ a.fields .cap) (hCount : f ≠ a.fields .zeroCount) :
    (result a s).bank f = s.bank f :=
  (ReducerFaceCount.faceCountState_other _ _ _ _ _ _ hCount).trans
    ((ReducerFaceCap.capState_other _ _ _ _ _ hCap).trans
      (ReducerPositiveMinimum.minimaResult_other _ _ hP hD hScratch))

/-- The table words and permanent constants are already in their canonical
locations when the source preamble begins. -/
structure LoadedInput (a : Layout R) (s : RegisterState R) (I : RationalTwoWayInput) : Prop where
  minima : LoadedMinima a.source s I
  countZero : s.bank (a.fields .zeroCount) = 0
  firstValid : 0 ≤ I.D.1
  secondValid : 0 ≤ I.D.2
  constants : ∀ f, f ≠ .sourceMinimum → f ≠ .distortionMinimum → f ≠ .cap → f ≠ .zeroCount →
    s.bank (a.fields f) = loaded (I.k * I.l : ℕ) I.pmin I.dmin I.relaxationCap I.tolerance
      (rationalHardZeroCount I.D) f

/-- Every input field read while preparing the source-dependent thresholds.
These locations can be protected by preceding cut-set and distortion stages. -/
def ReadSlot (a : Layout R) (f : R) : Prop :=
  f ∈ [a.source.one, a.source.pMin, a.source.dMin, a.source.first, a.source.second] ∨
    (∃ j, a.fields j = f) ∨
    f ∈ (a.source.probabilities.map Subtype.val ++ a.source.dOne.map Subtype.val ++ a.source.dTwo.map Subtype.val)

omit [DecidableEq R] [Fintype R] in
theorem LoadedInput.transport {a : Layout R} {s t : RegisterState R} {I : RationalTwoWayInput}
    (h : LoadedInput a s I) (preserved : ∀ f, ReadSlot a f → t.bank f = s.bank f) : LoadedInput a t I := by
  have hOne := (preserved a.source.one (Or.inl (by simp))).trans h.minima.oneWord
  have hP := (preserved a.source.pMin (Or.inl (by simp))).trans h.minima.pZero
  have hD := (preserved a.source.dMin (Or.inl (by simp))).trans h.minima.dZero
  have hFirst := (preserved a.source.first (Or.inl (by simp))).trans h.minima.firstWord
  have hSecond := (preserved a.source.second (Or.inl (by simp))).trans h.minima.secondWord
  have hProb : a.source.probabilities.map (fun f => t.bank f.val) =
      a.source.probabilities.map (fun f => s.bank f.val) := by
    apply List.map_congr_left
    intro f hf
    exact preserved f.val (Or.inr (Or.inr (by
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hf)))))
  have hLeft : a.source.dOne.map (fun f => t.bank f.val) =
      a.source.dOne.map (fun f => s.bank f.val) := by
    apply List.map_congr_left
    intro f hf
    exact preserved f.val (Or.inr (Or.inr (by
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hf)))))
  have hRight : a.source.dTwo.map (fun f => t.bank f.val) =
      a.source.dTwo.map (fun f => s.bank f.val) := by
    apply List.map_congr_left
    intro f hf
    exact preserved f.val (Or.inr (Or.inr (List.mem_append_right _ (List.mem_map_of_mem hf))))
  have minima : LoadedMinima a.source t I :=
    ⟨hOne, hP, hD, hFirst, hSecond, hProb.trans h.minima.probTable, hLeft.trans h.minima.oneTable,
      hRight.trans h.minima.twoTable, h.minima.separateMinima, h.minima.firstStable, h.minima.secondStable,
      h.minima.oneTableStable, h.minima.twoTableStable⟩
  refine ⟨minima, (preserved _ (Or.inr (Or.inl ⟨.zeroCount, rfl⟩))).trans h.countZero,
    h.firstValid, h.secondValid, ?_⟩
  intro f hp hd hc hj
  exact (preserved _ (Or.inr (Or.inl ⟨f, rfl⟩))).trans (h.constants f hp hd hc hj)

omit [Fintype R] in
theorem result_loaded (a : Layout R) (s : RegisterState R) (I : RationalTwoWayInput)
    (input : LoadedInput a s I) :
    (sourceState a.fields (result a s)).bank =
      loaded (I.k * I.l : ℕ) I.pmin I.dmin I.relaxationCap I.tolerance (rationalHardZeroCount I.D) := by
  let p := minimaResult a.source s
  let d := afterCap a s
  have hp := ReducerPositiveMinimum.minima_exact a.source s I input.minima
  have hPMin : d.bank (a.fields .sourceMinimum) = I.pmin := by
    have h := ReducerFaceCap.capState_other a.source.dMin a.source.first a.source.second (a.fields .cap) p
      (a.fields.injective.ne (by decide : Register.sourceMinimum ≠ .cap))
    exact h.trans (a.probAlias ▸ hp.1)
  have hDMin : d.bank (a.fields .distortionMinimum) = I.dmin := by
    have h := ReducerFaceCap.capState_other a.source.dMin a.source.first a.source.second (a.fields .cap) p
      (a.fields.injective.ne (by decide : Register.distortionMinimum ≠ .cap))
    exact h.trans (a.distAlias ▸ hp.2)
  have hMinimaFirst : p.bank a.source.first = I.D.1 :=
    (ReducerPositiveMinimum.minimaResult_other a.source s input.minima.firstStable.1
      (by rw [a.distAlias]; exact fun h => a.firstOutside ⟨.distortionMinimum, h.symm⟩) input.minima.firstStable.2).trans
      input.minima.firstWord
  have hMinimaSecond : p.bank a.source.second = I.D.2 :=
    (ReducerPositiveMinimum.minimaResult_other a.source s input.minima.secondStable.1
      input.minima.secondStable.2.1 input.minima.secondStable.2.2).trans input.minima.secondWord
  have hCap : d.bank (a.fields .cap) = I.relaxationCap :=
    ReducerFaceCap.capState_exact a.source.dMin a.source.first a.source.second (a.fields .cap) p I
      (firstCap a) (secondCap a) hMinimaFirst hMinimaSecond hp.2 input.firstValid input.secondValid
  have hFirst : d.bank a.source.first = I.D.1 :=
    (ReducerFaceCap.capState_other a.source.dMin a.source.first a.source.second _ p (firstCap a)).trans hMinimaFirst
  have hSecond : d.bank a.source.second = I.D.2 :=
    (ReducerFaceCap.capState_other a.source.dMin a.source.first a.source.second _ p (secondCap a)).trans hMinimaSecond
  have hCount : d.bank (a.fields .zeroCount) = 0 :=
    (ReducerFaceCap.capState_other _ _ _ _ p (a.fields.injective.ne (by decide : Register.zeroCount ≠ .cap))).trans
      ((ReducerPositiveMinimum.minimaResult_other a.source s
        (by rw [a.probAlias]; exact a.fields.injective.ne (by decide))
        (by rw [a.distAlias]; exact a.fields.injective.ne (by decide)) (a.scratchOutside _)).trans input.countZero)
  have hOne : d.bank a.source.one = 1 :=
    (ReducerFaceCap.capState_other _ _ _ _ p a.oneCap).trans
      ((ReducerPositiveMinimum.minimaResult_other a.source s a.source.oneProb a.source.oneDist a.source.oneDiff).trans
        input.minima.oneWord)
  have hJ := ReducerFaceCount.faceCountState_exact d a.source.first a.source.second a.source.one (a.fields .zeroCount)
    (fun h => a.secondOutside ⟨.zeroCount, h.symm⟩) a.oneCount hOne hCount
  rw [hFirst, hSecond] at hJ
  funext f
  change (result a s).bank (a.fields f) = _
  by_cases hpmin : f = .sourceMinimum
  · subst f
    rw [result, ReducerFaceCount.faceCountState_other _ _ _ _ _ _ (a.fields.injective.ne (by decide))]
    exact hPMin
  by_cases hdmin : f = .distortionMinimum
  · subst f
    rw [result, ReducerFaceCount.faceCountState_other _ _ _ _ _ _ (a.fields.injective.ne (by decide))]
    exact hDMin
  by_cases hcap : f = .cap
  · subst f
    rw [result, ReducerFaceCount.faceCountState_other _ _ _ _ _ _ (a.fields.injective.ne (by decide))]
    exact hCap
  by_cases hcount : f = .zeroCount
  · subst f
    exact hJ
  rw [result_other a s (by rw [a.probAlias]; exact a.fields.injective.ne hpmin)
    (by rw [a.distAlias]; exact a.fields.injective.ne hdmin) (a.scratchOutside f)
    (a.fields.injective.ne hcap) (a.fields.injective.ne hcount)]
  exact input.constants f hpmin hdmin hcap hcount

omit [DecidableEq R] [Fintype R] in
private theorem candidate_first (a : Layout R) : a.fields .candidate ≠ a.source.first :=
  fun h => a.firstOutside ⟨.candidate, h⟩

omit [DecidableEq R] [Fintype R] in
private theorem candidate_second (a : Layout R) : a.fields .candidate ≠ a.source.second :=
  fun h => a.secondOutside ⟨.candidate, h⟩

def completeRoutine (solver : KhachiyanBinarySolver) (a : Layout R) : Routine (Alphabet solver R) :=
  (routine solver a).followedBy
    (ReducerThresholds.preparedTargetsRoutine solver a.fields (candidate_first a) (candidate_second a))

noncomputable def completeResult (a : Layout R) (s : RegisterState R) : RegisterState R :=
  ReducerThresholds.preparedTargetsResult a.fields (result a s) a.source.first a.source.second

def completeTime (solver : KhachiyanBinarySolver) (a : Layout R) (B : ℕ) : ℕ :=
  let W := 8192 * (finalWidth B + 1)
  time solver a B + (((13 * stepBudget solver W + 1) + (3 * (4 * W + 7) + 6)) + (6 * (4 * W + 7) + 12))

/-- Through the original table scans and the exact rational repair schedule,
both target tapes receive the canonical positive distortion words. -/
noncomputable def completeInTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (a : Layout R) (s : RegisterState R) {B : ℕ} (fit : BankFits B s) (h : LoadedInput a s I) :
    (completeRoutine solver a).Runs (memory solver s) (memory solver (completeResult a s)) (completeTime solver a B) ×
    PLift ((completeResult a s).bank a.source.first = I.interiorBudget.1 ∧
      (completeResult a s).bank a.source.second = I.interiorBudget.2) := by
  let mid := result a s
  have first := inTime solver a s fit
  have hMid : BankFits (finalWidth B) (sourceState a.fields mid) :=
    ⟨fun f => first.2.down.values (a.fields f), first.2.down.held⟩
  have hFirst : mid.bank a.source.first = I.D.1 :=
    (result_other a s h.minima.firstStable.1
      (by rw [a.distAlias]; exact fun he => a.firstOutside ⟨.distortionMinimum, he.symm⟩)
      h.minima.firstStable.2 (firstCap a) (fun he => a.firstOutside ⟨.zeroCount, he.symm⟩)).trans h.minima.firstWord
  have hSecond : mid.bank a.source.second = I.D.2 :=
    (result_other a s h.minima.secondStable.1 h.minima.secondStable.2.1 h.minima.secondStable.2.2
      (secondCap a) (fun he => a.secondOutside ⟨.zeroCount, he.symm⟩)).trans h.minima.secondWord
  have exactWord := ReducerThresholds.preparedTargets_exact a.fields mid I a.targetsSeparate
    a.firstOutside a.secondOutside hFirst hSecond (result_loaded a s I h)
  have run := ReducerThresholds.preparedTargetsInTime solver a.fields mid hMid (candidate_first a) (candidate_second a)
    a.targetsSeparate a.firstOutside a.secondOutside
  let W := 8192 * (finalWidth B + 1)
  have hw : finalWidth B ≤ W := by dsimp [W]; omega
  have wordLength {q : ℚ} (hq : BernsteinRatHeight q W) : (encodeRational q).length ≤ 4 * W + 7 := by
    simpa only [encodeRational_length, bernsteinRatBitLength] using hq.bitLength_le
  have hwFirst := wordLength ((first.2.down.values a.source.first).mono hw)
  have hwSecond := wordLength ((first.2.down.values a.source.second).mono hw)
  change (encodeRational (mid.bank a.source.first)).length ≤ 4 * W + 7 at hwFirst
  change (encodeRational (mid.bank a.source.second)).length ≤ 4 * W + 7 at hwSecond
  have hwCandidate : (encodeRational ((ReducerThresholds.installedSelection a.fields mid).bank
      (a.fields .candidate))).length ≤ 4 * W + 7 := by
    change (encodeRational ((installed a.fields mid.bank
      (ReducerThresholds.selectedAfter (sourceState a.fields mid))).bank (a.fields .candidate))).length ≤ _
    rw [installed_at]
    exact wordLength ((ReducerThresholds.selectedAfter_fits _ hMid).values .candidate)
  refine ⟨TimedTransducer.enlargeTime (Routine.followedByInTime _ _ first.1 run) ?_,
    ⟨⟨congrArg Prod.fst exactWord, congrArg Prod.snd exactWord⟩⟩⟩
  change time solver a B + (((13 * stepBudget solver W + 1) + (3 * (4 * W + 7) + 6)) +
      ((encodeRational (mid.bank a.source.first)).length + (encodeRational (mid.bank a.source.second)).length +
        4 * (encodeRational ((ReducerThresholds.installedSelection a.fields mid).bank (a.fields .candidate))).length + 12)) ≤ _
  change _ ≤ time solver a B + (((13 * stepBudget solver W + 1) + (3 * (4 * W + 7) + 6)) + (6 * (4 * W + 7) + 12))
  omega

omit [Fintype R] in
theorem completeResult_other (a : Layout R) (s : RegisterState R) {f : R}
    (hP : f ≠ a.source.pMin) (hD : f ≠ a.source.dMin) (hScratch : f ≠ a.source.difference)
    (hCap : f ≠ a.fields .cap) (hCount : f ≠ a.fields .zeroCount)
    (hFirst : f ≠ a.source.first) (hSecond : f ≠ a.source.second) (hPower : f ≠ a.fields .powerWork)
    (hDenominator : f ≠ a.fields .denominatorWork) (hCandidate : f ≠ a.fields .candidate) :
    (completeResult a s).bank f = s.bank f :=
  (ReducerThresholds.preparedTargetsResult_other _ _ hFirst hSecond hPower hDenominator hCandidate).trans
    (result_other a s hP hD hScratch hCap hCount)

theorem completeResult_fits (solver : KhachiyanBinarySolver) (a : Layout R) (s : RegisterState R) {B : ℕ}
    (h : BankFits B s) : BankFits (8192 * (finalWidth B + 1)) (completeResult a s) :=
  ReducerThresholds.preparedTargetsResult_fits _ _ _ _ (inTime solver a s h).2.down

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerThresholdPreamble
