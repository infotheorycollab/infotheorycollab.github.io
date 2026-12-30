import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerThresholdTargets
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerRegisterEmbedding
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerRegisterBounds

/-! # Run the exact threshold selection on the bank produced by the source preamble -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerThresholds

open RationalRegisters TimedTransducer

/-- The threshold schedule accepts the cached operand tapes left by the source
preamble. It selects the canonical minimum on the resulting bank. -/
def selectedAfter (s : RegisterState Register) : RegisterState Register :=
  selectedState (sequenceResult instructions s)

theorem selectedAfter_value (s : RegisterState Register) (K pmin dmin cap γ : ℚ) (J : ℕ)
    (hLoaded : s.bank = loaded K pmin dmin cap γ J) :
    (selectedAfter s).bank .candidate = zeroFaceRelaxation K pmin dmin cap γ J := by
  have hBank : (sequenceResult instructions s).bank = result K pmin dmin cap γ J := by
    rw [sequenceResult_bank, result, hLoaded]
  rw [← selected_eq]
  by_cases h : 0 ≤ result K pmin dmin cap γ J .denominatorWork
  · simp [selectedAfter, selectedState, selected, hBank, h, not_lt_of_ge h, replaceRegister]
  · simp [selectedAfter, selectedState, selected, hBank, h, lt_of_not_ge h]

private theorem wordLength_le {q : ℚ} {B : ℕ} (hq : BernsteinRatHeight q B) :
    (encodeRational q).length ≤ 4 * B + 7 := by
  simpa only [encodeRational_length, bernsteinRatBitLength] using hq.bitLength_le

/-- The thirteen candidate instructions and the conditional copy have one
bound in the height of the actual incoming words and cached operands. -/
def selectedAfterInTime (solver : KhachiyanBinarySolver) (s : RegisterState Register) {B : ℕ}
    (h : BankFits B s) :
    let W := 8192 * (B + 1)
    ((routine solver instructions).followedBy (selectMinimum solver)).Runs (memory solver s)
      (memory solver (selectedAfter s)) ((13 * stepBudget solver W + 1) + (3 * (4 * W + 7) + 6)) := by
  let W := 8192 * (B + 1)
  let middle := sequenceResult instructions s
  have hTrace := shortSequenceFits instructions s h.values h.held
    (B := W) (by rw [instructions_length]; rfl)
  have hRun := sequenceInPolynomialTime solver instructions s hTrace
  have hMid : BankFits W middle := by
    simpa only [listHeight, instructions_length, W, middle, show (2 : ℕ) ^ 13 = 8192 by decide] using (fixedList_bounds instructions s h).2
  have hSelect := selectRegisterInTime solver Register.denominatorWork
    (source := Register.cap) (destination := Register.candidate) (by decide) middle
  have hCap := wordLength_le (hMid.values .cap)
  have hCandidate := wordLength_le (hMid.values .candidate)
  have first : (routine solver instructions).Runs (memory solver s) (memory solver middle) (13 * stepBudget solver W + 1) := by
    simpa only [instructions_length] using hRun
  have last : (selectMinimum solver).Runs (memory solver middle) (memory solver (selectedAfter s)) (3 * (4 * W + 7) + 6) :=
    enlargeTime hSelect (by omega)
  exact Routine.followedByInTime _ _ first last

/-- The output candidate is either the exact computed candidate or the
original canonical cap. Both fit the fixed arithmetic width. -/
theorem selectedAfter_fits (s : RegisterState Register) {B : ℕ} (h : BankFits B s) :
    BankFits (8192 * (B + 1)) (selectedAfter s) := by
  let middle := sequenceResult instructions s
  have hm : BankFits (8192 * (B + 1)) middle := by
    simpa only [middle, listHeight, instructions_length, show (2 : ℕ) ^ 13 = 8192 by decide] using
      (fixedList_bounds instructions s h).2
  change BankFits (8192 * (B + 1)) (selectedState middle)
  unfold selectedState
  split
  · refine ⟨?_, hm.held⟩
    intro f
    by_cases hf : f = .candidate
    · subst f
      simpa [replaceRegister] using hm.values .cap
    · simpa only [replaceRegister, Function.update_of_ne hf] using hm.values f
  · exact hm

theorem selectedAfter_other (s : RegisterState Register) {f : Register}
    (hPower : f ≠ .powerWork) (hDenominator : f ≠ .denominatorWork) (hCandidate : f ≠ .candidate) :
    (selectedAfter s).bank f = s.bank f := by
  let middle := sequenceResult instructions s
  have hMiddle : middle.bank f = s.bank f := by
    apply sequenceResult_other
    intro i hi
    simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with a | a | a | a | a | a | a | a | a | a | a | a | a <;>
      subst i <;> first | exact hPower | exact hDenominator | exact hCandidate
  change (selectedState middle).bank f = _
  unfold selectedState
  split
  · exact (Function.update_of_ne hCandidate _ _).trans hMiddle
  · exact hMiddle

section Ambient

open ReducerThresholdTargets

variable {R : Type} [DecidableEq R]

/-- The two output thresholds are kept in their original source slots. -/
def preparedTargetsRoutine (solver : KhachiyanBinarySolver) (fields : Register ↪ R) {first second : R}
    (h₁ : fields .candidate ≠ first) (h₂ : fields .candidate ≠ second) : Routine (Alphabet solver R) :=
  (RoutineTapeEmbedding.routine (registerWiring solver fields)
    ((routine solver instructions).followedBy (selectMinimum solver))).followedBy
      ((replacementRoutine solver h₁).followedBy (replacementRoutine solver h₂))

def sourceState (fields : Register ↪ R) (base : RegisterState R) : RegisterState Register :=
  ⟨base.bank ∘ fields, base.held⟩

noncomputable def installedSelection (fields : Register ↪ R) (base : RegisterState R) : RegisterState R :=
  installed fields base.bank (selectedAfter (sourceState fields base))

noncomputable def preparedTargetsResult (fields : Register ↪ R) (base : RegisterState R) (first second : R) :
    RegisterState R :=
  effectiveTargetsState (installedSelection fields base) (fields .candidate) first second

/-- The prepared target words agree with the exact interior-budget formula
once the actual source scalars have been placed in their designated fields. -/
theorem preparedTargets_exact (fields : Register ↪ R) (base : RegisterState R) (I : RationalTwoWayInput)
    {first second : R} (h₁₂ : first ≠ second) (h₁ : ¬ ∃ f, fields f = first) (h₂ : ¬ ∃ f, fields f = second)
    (hFirst : base.bank first = I.D.1) (hSecond : base.bank second = I.D.2)
    (hSource : (sourceState fields base).bank = loaded (I.k * I.l : ℕ) I.pmin I.dmin I.relaxationCap
      I.tolerance (rationalHardZeroCount I.D)) :
    ((preparedTargetsResult fields base first second).bank first,
      (preparedTargetsResult fields base first second).bank second) = I.interiorBudget := by
  let m := installedSelection fields base
  have hc : fields .candidate ≠ first := fun h => h₁ ⟨.candidate, h⟩
  have hD₁ : m.bank first = I.D.1 := (installed_other _ _ _ h₁).trans hFirst
  have hD₂ : m.bank second = I.D.2 := (installed_other _ _ _ h₂).trans hSecond
  have hSel : m.bank (fields .candidate) = ReducerThresholds.selected (I.k * I.l : ℕ)
      I.pmin I.dmin I.relaxationCap I.tolerance (rationalHardZeroCount I.D) := by
    change (installed fields base.bank (selectedAfter (sourceState fields base))).bank (fields .candidate) = _
    rw [installed_at, selectedAfter_value _ _ _ _ _ _ _ hSource, ← selected_eq]
  change ((effectiveTargetsState m (fields .candidate) first second).bank first,
    (effectiveTargetsState m (fields .candidate) first second).bank second) = _
  rw [effectiveTargets_eq m hc h₁₂, hD₁, hD₂, hSel]
  exact replaceSelected_exact I

/-- The clock charges the fixed analytic schedule, one minimum selection, and
both actual encoded-word replacements. -/
noncomputable def preparedTargetsInTime (solver : KhachiyanBinarySolver) (fields : Register ↪ R)
    (base : RegisterState R) {B : ℕ} (h : BankFits B (sourceState fields base))
    {first second : R} (h₁ : fields .candidate ≠ first) (h₂ : fields .candidate ≠ second) (h₁₂ : first ≠ second)
    (hKeep₁ : ¬ ∃ f, fields f = first) (hKeep₂ : ¬ ∃ f, fields f = second) :
    let W := 8192 * (B + 1)
    let m := installedSelection fields base
    (preparedTargetsRoutine solver fields h₁ h₂).Runs (memory solver base)
      (memory solver (preparedTargetsResult fields base first second))
      (((13 * stepBudget solver W + 1) + (3 * (4 * W + 7) + 6)) +
        ((encodeRational (base.bank first)).length + (encodeRational (base.bank second)).length +
          4 * (encodeRational (m.bank (fields .candidate))).length + 12)) := by
  let m := installedSelection fields base
  have selected := registerRunFromInTime solver fields _ base
    (selectedAfterInTime solver (sourceState fields base) h) (fun _ => rfl) rfl
  have put := effectiveTargetsInTime solver m h₁ h₂ h₁₂
  have hm₁ : m.bank first = base.bank first := installed_other _ _ _ hKeep₁
  have hm₂ : m.bank second = base.bank second := installed_other _ _ _ hKeep₂
  change ((replacementRoutine solver h₁).followedBy (replacementRoutine solver h₂)).Runs
    (memory solver m) (memory solver (effectiveTargetsState m (fields .candidate) first second))
    ((encodeRational (m.bank first)).length + (encodeRational (m.bank second)).length +
      4 * (encodeRational (m.bank (fields .candidate))).length + 12) at put
  rw [hm₁, hm₂] at put
  simpa only [preparedTargetsRoutine, preparedTargetsResult, installedSelection, m] using
    Routine.followedByInTime _ _ selected put

theorem preparedTargetsResult_other (fields : Register ↪ R) (base : RegisterState R) {first second f : R}
    (hFirst : f ≠ first) (hSecond : f ≠ second) (hPower : f ≠ fields .powerWork)
    (hDenominator : f ≠ fields .denominatorWork) (hCandidate : f ≠ fields .candidate) :
    (preparedTargetsResult fields base first second).bank f = base.bank f := by
  unfold preparedTargetsResult effectiveTargetsState
  rw [replaceZero_other _ _ _ _ hSecond, replaceZero_other _ _ _ _ hFirst]
  change (installed fields base.bank (selectedAfter (sourceState fields base))).bank f = _
  by_cases h : ∃ j, fields j = f
  · obtain ⟨j, rfl⟩ := h
    rw [installed_at]
    exact selectedAfter_other _ (fun he => hPower (congrArg fields he))
      (fun he => hDenominator (congrArg fields he)) (fun he => hCandidate (congrArg fields he))
  · exact installed_other _ _ _ h

private theorem replaceZero_fits (s : RegisterState R) (relaxation target : R) {B : ℕ}
    (h : BankFits B s) : BankFits B (replaceZero s relaxation target) := by
  unfold replaceZero
  split
  · refine ⟨?_, h.held⟩
    intro f
    by_cases hf : f = target
    · subst f
      simpa [replaceRegister] using h.values relaxation
    · simpa only [replaceRegister, Function.update_of_ne hf] using h.values f
  · exact h

/-- The continuation changes the two target words by copying the bounded
selected relaxation, with no larger intermediate arithmetic word. -/
theorem preparedTargetsResult_fits (fields : Register ↪ R) (base : RegisterState R) (first second : R)
    {B : ℕ} (h : BankFits B base) :
    BankFits (8192 * (B + 1)) (preparedTargetsResult fields base first second) := by
  let W := 8192 * (B + 1)
  have hLocal := selectedAfter_fits (sourceState fields base) ⟨fun f => h.values (fields f), h.held⟩
  have hW : B ≤ W := by dsimp only [W]; omega
  have hMid : BankFits W (installedSelection fields base) := by
    refine ⟨?_, hLocal.held⟩
    intro f
    change BernsteinRatHeight ((installed fields base.bank (selectedAfter (sourceState fields base))).bank f) W
    by_cases hf : ∃ j, fields j = f
    · obtain ⟨j, rfl⟩ := hf
      rw [installed_at]
      exact hLocal.values j
    · rw [installed_other _ _ _ hf]
      exact (h.values f).mono hW
  exact replaceZero_fits _ _ _ (replaceZero_fits _ _ _ hMid)

end Ambient

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerThresholds
