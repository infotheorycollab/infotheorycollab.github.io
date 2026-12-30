import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerCutSetPreparation
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerCutSetExecution
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerRegisterEmbedding

/-! # Use the measured input length and original source words for the timed cut-set value -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerCutSetPreparation

open RationalRegisters ReducerEntropyLayout
open ReducerSourcePrecision (Field termInstruction)
open ReducerNormalizedLog (WidthField widthInstructions)
open ReducerEntropyQueries (Query)
open ReducerEntropyMassVisit (RoundField)
open scoped BigOperators

variable {R : Type} [DecidableEq R] [Fintype R]

/-- Known layout connections wire the preamble results directly into the
fixed-alphabet entropy machine. -/
structure SourceLayout (k l : ℕ) (R : Type) where
  inputFields : Field ↪ R
  widthFields : WidthField ↪ R
  entropyFields : Register k l ↪ R
  heightAlias : widthFields .height = inputFields .height
  termsAlias : widthFields .terms = inputFields .termCount
  termsOutput : entropyFields (constant 4) = widthFields .terms
  heightOutput : entropyFields (constant 5) = widthFields .termBound

/-- A protected field lies outside the actual writes of the preamble. -/
structure StableField (input : Field ↪ R) (width : WidthField ↪ R) (f : R) : Prop where
  initialization : ∀ i ∈ ReducerSourcePrecision.instructions input, f ≠ i.destination
  ratio : f ≠ input .ratio
  count : f ≠ input .precision
  flag : f ≠ input .difference
  terms : f ≠ input .termCount
  widths : ∀ i ∈ widthInstructions width, f ≠ i.destination

omit [Fintype R] in
theorem StableField.value {input : Field ↪ R} {width : WidthField ↪ R} {f : R}
    (h : StableField input width f) (s : RegisterState R) (I : RationalTwoWayInput) :
    (result input width s I).bank f = s.bank f :=
  result_preserves input width s I h.initialization h.ratio h.count h.flag h.terms h.widths

/-- The original data needed by the preamble already occupy canonical source
slots. The encoded length includes the original tolerance word. -/
structure LoadedSource (I : RationalTwoWayInput) (layout : SourceLayout I.k I.l R) (s : RegisterState R) : Prop where
  tolerance : s.bank (layout.inputFields .tolerance) = I.tolerance
  lengthWord : s.bank (layout.inputFields .inputLength) = I.binaryEncoding.length
  alphabetWord : s.bank (layout.inputFields .alphabetSize) = (I.k * I.l : ℕ)
  thirtyTwoWord : s.bank (layout.inputFields .thirtyTwo) = 32
  oneWord : s.bank (layout.inputFields .one) = 1
  twoWord : s.bank (layout.inputFields .two) = 2
  eightWord : s.bank (layout.inputFields .eight) = 8
  zeroCount : s.bank (layout.inputFields .precision) = 0
  probabilities : ∀ z, s.bank (layout.entropyFields (probability z)) = I.p z ∧
    StableField layout.inputFields layout.widthFields (layout.entropyFields (probability z))
  entropyZero : s.bank (layout.entropyFields (constant 0)) = 0 ∧
    StableField layout.inputFields layout.widthFields (layout.entropyFields (constant 0))
  entropyOne : s.bank (layout.entropyFields (constant 1)) = 1 ∧
    StableField layout.inputFields layout.widthFields (layout.entropyFields (constant 1))
  entropyTwo : s.bank (layout.entropyFields (constant 2)) = 2 ∧
    StableField layout.inputFields layout.widthFields (layout.entropyFields (constant 2))
  entropyAlphabet : s.bank (layout.entropyFields (constant 3)) = (I.k * I.l : ℕ) ∧
    StableField layout.inputFields layout.widthFields (layout.entropyFields (constant 3))
  widthOne : (withTerms layout.inputFields s I).bank (layout.widthFields .one) = 1
  widthTwo : (withTerms layout.inputFields s I).bank (layout.widthFields .two) = 2
  widthThree : (withTerms layout.inputFields s I).bank (layout.widthFields .three) = 3
  widthFour : (withTerms layout.inputFields s I).bank (layout.widthFields .four) = 4
  widthFive : (withTerms layout.inputFields s I).bank (layout.widthFields .five) = 5
  widthEight : (withTerms layout.inputFields s I).bank (layout.widthFields .eight) = 8
  widthTwelve : (withTerms layout.inputFields s I).bank (layout.widthFields .twelve) = 12
  accumulators : ∀ i, s.bank (layout.entropyFields (sum i)) = 0 ∧
    StableField layout.inputFields layout.widthFields (layout.entropyFields (sum i))
  workspaces : ∀ q ∈ cutSetQueries I.k I.l, ∀ f : RoundField,
    s.bank (layout.entropyFields (localAt q (.inr (.inl f)))) = 0 ∧
      StableField layout.inputFields layout.widthFields (layout.entropyFields (localAt q (.inr (.inl f))))

def entropyView {k l : ℕ} (layout : SourceLayout k l R) (s : RegisterState R) : RegisterState (Register k l) :=
  ⟨s.bank ∘ layout.entropyFields, s.held⟩

omit [Fintype R] in
theorem loaded_after (I : RationalTwoWayInput) (layout : SourceLayout I.k I.l R) (s : RegisterState R)
    (h : LoadedSource I layout s) :
    SourceWords I (entropyView layout (result layout.inputFields layout.widthFields s I)) := by
  let input := layout.inputFields
  let width := layout.widthFields
  let state := result input width s I
  have hTerms := result_terms input width s I layout.termsAlias h.twoWord
  have hH : (withTerms input s I).bank (width .height) = I.cutSetWordHeight := by
    rw [layout.heightAlias]
    exact withTerms_height input s I h.lengthWord h.alphabetWord h.oneWord h.twoWord h.eightWord
  have hp : (withTerms input s I).bank (width .terms) = (truncationBits I + 2 : ℕ) := by
    rw [layout.termsAlias]
    exact withTerms_term input s I h.twoWord
  have hWidth := ReducerNormalizedLog.widthInstructions_exact width (withTerms input s I)
    I.cutSetWordHeight (truncationBits I + 2) hH hp h.widthOne h.widthTwo h.widthThree h.widthFour h.widthFive
    h.widthEight h.widthTwelve
  refine ⟨fun z => ((h.probabilities z).2.value s I).trans (h.probabilities z).1,
    (h.entropyZero.2.value s I).trans h.entropyZero.1, (h.entropyOne.2.value s I).trans h.entropyOne.1,
    (h.entropyTwo.2.value s I).trans h.entropyTwo.1, (h.entropyAlphabet.2.value s I).trans h.entropyAlphabet.1, ?_, ?_⟩
  · change state.bank (layout.entropyFields (constant 4)) = _
    rw [layout.termsOutput]
    exact hTerms
  · change state.bank (layout.entropyFields (constant 5)) = _
    rw [layout.heightOutput]
    exact hWidth

def sourceRoutine (solver : KhachiyanBinarySolver) {k l : ℕ} (layout : SourceLayout k l R) :
    Routine (Alphabet solver R) :=
  (routine solver layout.inputFields layout.widthFields).followedBy
    (RoutineTapeEmbedding.routine (registerWiring solver layout.entropyFields)
      (ReducerEntropyLayout.cutSetRoutine solver k l))

noncomputable def sourceResult (I : RationalTwoWayInput) (layout : SourceLayout I.k I.l R) (s : RegisterState R) : RegisterState R :=
  let state := result layout.inputFields layout.widthFields s I
  installed layout.entropyFields state.bank (cutSetResult I (entropyView layout state))

/-- The counted precision preamble and the finite entropy tour execute on a
single bank. The final tape contains the exact canonical cut-set word. -/
noncomputable def sourceInTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (layout : SourceLayout I.k I.l R) (s : RegisterState R) {B : ℕ}
    (loaded : LoadedSource I layout s) (fit : BankFits B s) (hk : 0 < I.k) (hl : 0 < I.l)
    (hγ : 0 < I.tolerance) (hP0 : ∀ z, 0 ≤ I.p z) (hP1 : ∑ z, I.p z = 1) :
    let time := traversalBudget solver I.cutSetWordHeight (truncationBits I) (cutSetQueries I.k I.l) (finalHeight B)
    (sourceRoutine solver layout).Runs (memory solver s) (memory solver (sourceResult I layout s))
      (timeBudget solver (I.binaryEncoding.length + 5) B +
        (time.1 + (4 * stepBudget solver (16 * (time.2 + 1)) + 1))) ×
    PLift (memory solver (sourceResult I layout s) (slot (layout.entropyFields (constant 5))) =
      encodeRational (cutSetApproximation I.tolerance I.p)) := by
  let middle := result layout.inputFields layout.widthFields s I
  let view := entropyView layout middle
  have first := inTime solver layout.inputFields layout.widthFields s I fit
    loaded.tolerance loaded.thirtyTwoWord loaded.oneWord loaded.zeroCount hγ
  have hFit : BankFits (finalHeight B) view :=
    ⟨fun r => first.2.down.values (layout.entropyFields r), first.2.down.held⟩
  have last := cutSetInTime solver I view hk hl hγ hP0 hP1 (loaded_after I layout s loaded) hFit
    (fun j => ((loaded.accumulators j).2.value s I).trans (loaded.accumulators j).1)
    (fun q hq f => ((loaded.workspaces q hq f).2.value s I).trans (loaded.workspaces q hq f).1)
  have hLast := registerRunFromInTime solver layout.entropyFields (ReducerEntropyLayout.cutSetRoutine solver I.k I.l)
    middle last.1 (fun _ => rfl) rfl
  refine ⟨Routine.followedByInTime _ _ first.1 hLast, ⟨?_⟩⟩
  change memory solver (installed layout.entropyFields middle.bank (cutSetResult I view))
    (slot (layout.entropyFields (constant 5))) = _
  rw [memory_slot, installed_at]
  exact last.2.down

/-- Width of the whole physical bank after the cut-set routine. -/
def sourceResultWidth (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) (B : ℕ) : ℕ :=
  let W := finalHeight B
  let t := traversalBudget solver I.cutSetWordHeight (truncationBits I) (cutSetQueries I.k I.l) W
  W + 16 * (t.2 + 1)

omit [Fintype R] in
theorem sourceResult_other (I : RationalTwoWayInput) (layout : SourceLayout I.k I.l R) (s : RegisterState R)
    {f : R} (stable : StableField layout.inputFields layout.widthFields f)
    (keep : ∀ j, layout.entropyFields j = f → j ≠ constant 5 ∧
      ∀ q ∈ cutSetQueries I.k I.l, j ≠ sum (sumIndex q) ∧ ∀ g, j ≠ localAt q g) :
    (sourceResult I layout s).bank f = s.bank f := by
  let middle := result layout.inputFields layout.widthFields s I
  let view := entropyView layout middle
  change (installed layout.entropyFields middle.bank (cutSetResult I view)).bank f = _
  by_cases h : ∃ j, layout.entropyFields j = f
  · obtain ⟨j, rfl⟩ := h
    rw [installed_at, cutSetResult_other I view (keep j rfl).1 (keep j rfl).2]
    exact stable.value s I
  · rw [installed_other _ _ _ h]
    exact stable.value s I

/-- The generic ambient data fields and the actual arithmetic cache satisfy
one polynomial postcondition for the next metadata stage. -/
theorem sourceResult_fits (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (layout : SourceLayout I.k I.l R) (s : RegisterState R) {B : ℕ}
    (loaded : LoadedSource I layout s) (fit : BankFits B s) (hk : 0 < I.k) (hl : 0 < I.l)
    (hγ : 0 < I.tolerance) (hP0 : ∀ z, 0 ≤ I.p z) (hP1 : ∑ z, I.p z = 1) :
    BankFits (sourceResultWidth solver I B) (sourceResult I layout s) := by
  let middle := result layout.inputFields layout.widthFields s I
  let view := entropyView layout middle
  have hMiddle := (inTime solver layout.inputFields layout.widthFields s I fit
    loaded.tolerance loaded.thirtyTwoWord loaded.oneWord loaded.zeroCount hγ).2.down
  have hView : BankFits (finalHeight B) view :=
    ⟨fun r => hMiddle.values (layout.entropyFields r), hMiddle.held⟩
  have hFinal := cutSetResult_fits solver I view hk hl hγ hP0 hP1 (loaded_after I layout s loaded) hView
    (fun q hq f => ((loaded.workspaces q hq f).2.value s I).trans (loaded.workspaces q hq f).1)
  let t := traversalBudget solver I.cutSetWordHeight (truncationBits I) (cutSetQueries I.k I.l) (finalHeight B)
  have vBound : 16 * (t.2 + 1) ≤ sourceResultWidth solver I B := by
    change 16 * (t.2 + 1) ≤ finalHeight B + 16 * (t.2 + 1)
    omega
  have mBound : finalHeight B ≤ sourceResultWidth solver I B := by
    change finalHeight B ≤ finalHeight B + 16 * (t.2 + 1)
    omega
  have hF := hFinal.mono vBound
  refine ⟨?_, hF.held⟩
  intro f
  change BernsteinRatHeight ((installed layout.entropyFields middle.bank (cutSetResult I view)).bank f) _
  by_cases h : ∃ j, layout.entropyFields j = f
  · obtain ⟨j, rfl⟩ := h
    rw [installed_at]
    exact hF.values j
  · rw [installed_other _ _ _ h]
    exact (hMiddle.values f).mono mBound

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerCutSetPreparation
