import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerCanonicalExecution
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerMetadataFrames

/-! # Emit the exact prepared reducer metadata frame from the canonical bank -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerCanonicalLayout

open RationalRegisters TimedTransducer
open ReducerEntropyLayout (constant)

local instance (solver : KhachiyanBinarySolver) : DecidableEq solver.machine.tm.K :=
  solver.machine.tm.kDecidableEq

variable {k l : ℕ}

abbrev FrameExtra := Bool ⊕ Unit
abbrev FrameExtraAlphabet : FrameExtra → Type
  | .inl _ => Bool
  | .inr _ => Option Bool

abbrev FrameTape (solver : KhachiyanBinarySolver) (k l : ℕ) := Tape solver k l ⊕ FrameExtra
abbrev FrameAlphabet (solver : KhachiyanBinarySolver) (k l : ℕ) :=
  LPCallMachine.Alphabet (MemoryAlphabet solver k l) FrameExtraAlphabet

instance frameTapeDecidableEq (solver : KhachiyanBinarySolver) (k l : ℕ) :
    DecidableEq (FrameTape solver k l) := by
  letI : DecidableEq (Tape solver k l) := canonicalTapeDecidableEq solver k l
  exact instDecidableEqSum

local instance frameRegisterDecidableEq (k l : ℕ) :
    DecidableEq (ReducerMetadataFrames.Tape (Register k l)) := by
  letI : DecidableEq (Register k l) := inferInstance
  exact instDecidableEqSum

abbrev metadataFrameTape {solver : KhachiyanBinarySolver} : FrameTape solver k l := .inr (.inr ())

/-- Read the four metadata words in place; only the frame and its two work tapes are written. -/
def frameWiring (solver : KhachiyanBinarySolver) :
    RoutineTapeEmbedding.Layout (ReducerMetadataFrames.Alphabet (Register k l)) (FrameAlphabet solver k l) where
  tape := ⟨fun
    | .inl r => .inl (.inl (slot r))
    | .inr t => .inr t, by
      rintro (r | a) (s | b) e <;> cases e <;> rfl⟩
  alphabet
    | .inl _ => Equiv.refl Bool
    | .inr (.inl _) => Equiv.refl Bool
    | .inr (.inr _) => Equiv.refl (Option Bool)

noncomputable def frameStore (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (s : RegisterState (Register I.k I.l)) (frame : List (Option Bool)) :
    ∀ t, List (FrameAlphabet solver I.k I.l t)
  | .inl t => storeWith solver I (memory solver s) t
  | .inr (.inl _) => []
  | .inr (.inr _) => frame

private def bankWords (s : RegisterState (Register k l)) (r : Register k l) : List Bool :=
  encodeRational (s.bank r)

private theorem frameCompatible (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (s : RegisterState (Register I.k I.l)) (old frame : List (Option Bool)) :
    RoutineTapeEmbedding.tapes (frameWiring solver) (frameStore solver I s old)
      (ReducerMetadataFrames.tapes (bankWords s) frame) = frameStore solver I s frame := by
  let w := frameWiring (k := I.k) (l := I.l) solver
  funext t
  by_cases ht : ∃ j, w.tape j = t
  · obtain ⟨j, rfl⟩ := ht
    rw [RoutineTapeEmbedding.tapes_at]
    rcases j with r | (b | ⟨⟩)
    · exact List.map_id _
    · rfl
    · exact List.map_id _
  · rw [RoutineTapeEmbedding.tapes_other _ _ _ ht]
    rcases t with t | t
    · rfl
    · exact False.elim (ht ⟨.inr t, rfl⟩)

abbrev multiplierSlot : Register k l := entropyFields (constant 3)
abbrev cutSetResultSlot : Register k l := ReducerSourceMetadata.cutSetSlot layout

def frameFields (k l : ℕ) : List (Register k l) := [multiplierSlot, cutSetResultSlot, firstTarget, secondTarget]

/-- The canonical alphabet product is retained by the numerical metadata preamble. -/
theorem multiplier_result (I : RationalTwoWayInput) :
    (result I).bank multiplierSlot = (I.k * I.l : ℕ) := by
  have seedWord := (cutSetLoaded I).entropyAlphabet
  have safe : ReducerSourceMetadata.ReadOnly (layout (k := I.k) (l := I.l)) multiplierSlot := by
    refine ⟨⟨⟨seedWord.2, ?_⟩, ?_, ?_⟩, ?_⟩
    · intro j he
      have hj : j = constant 3 := entropyFields.injective he
      subst j
      have atEnd : (constant 3 : ReducerEntropyLayout.Register I.k I.l) ≠ constant 5 := by
        intro e
        have h : (3 : Fin 6) = 5 := Sum.inr.inj (Sum.inl.inj e)
        cases h
      refine ⟨atEnd, fun q _ => ⟨?_, ?_⟩⟩
      · intro e; cases e
      · intro _ e; cases e
    · intro h; cases h
    · intro h; cases h
    · change entropyWork (constant 3) ∉ [thresholdWork .sourceMinimum, thresholdWork .distortionMinimum,
        minimumScratch, thresholdWork .cap, thresholdWork .zeroCount, firstTarget, secondTarget,
        thresholdWork .powerWork, thresholdWork .denominatorWork, thresholdWork .candidate]
      simp
  exact (ReducerSourceMetadata.result_other I layout (seed I) safe).trans seedWord.1

private theorem frameWords_exact (I : RationalTwoWayInput) (h : ReducerSourceMetadata.ResultWords I layout (result I)) :
    (frameFields I.k I.l).map (bankWords (result I)) = I.reducerScalarWords := by
  rw [I.reducerScalarWords_exact]
  have h₁ : (result I).bank firstTarget = I.interiorBudget.1 := h.first
  have h₂ : (result I).bank secondTarget = I.interiorBudget.2 := h.second
  simp only [frameFields, List.map_cons, List.map_nil, bankWords, multiplier_result, h.cutSet, h₁, h₂]

def frameRoutine (solver : KhachiyanBinarySolver) (k l : ℕ) : Routine (FrameAlphabet solver k l) :=
  RoutineTapeEmbedding.routine (frameWiring solver) (ReducerMetadataFrames.fieldsRoutine (frameFields k l))

noncomputable def frameTime (I : RationalTwoWayInput) : ℕ :=
  ReducerMetadataFrames.fieldsTime (frameFields I.k I.l) (bankWords (result I))

/-- Produce the exact frame consumed by the timed reply reducer. Every original
source tape and both axis-ready targets retain their canonical contents. -/
noncomputable def frameInTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (h : ReducerSourceMetadata.ResultWords I layout (result I)) :
    (frameRoutine solver I.k I.l).Runs (frameStore solver I (result I) [])
      (frameStore solver I (result I) I.reducerScalarFrame) (frameTime I) := by
  have run := RoutineTapeEmbedding.inTime (frameWiring solver)
    (ReducerMetadataFrames.fieldsRoutine (frameFields I.k I.l)) (frameStore solver I (result I) [])
    (ReducerMetadataFrames.fieldsInTime (frameFields I.k I.l) (bankWords (result I)) [])
  rw [frameCompatible, frameCompatible, frameWords_exact I h, List.append_nil] at run
  exact run

@[simp] theorem frameStore_input (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (s : RegisterState (Register I.k I.l)) (frame : List (Option Bool)) :
    frameStore solver I s frame (.inl (inputTape solver)) = I.binaryEncoding :=
  preserve_original solver I (memory solver s)

@[simp] theorem frameStore_bank (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (s : RegisterState (Register I.k I.l)) (frame : List (Option Bool)) (r : Register I.k I.l) :
    frameStore solver I s frame (.inl (.inl (slot r))) = encodeRational (s.bank r) := rfl

@[simp] theorem frameStore_output (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (s : RegisterState (Register I.k I.l)) (frame : List (Option Bool)) :
    frameStore solver I s frame metadataFrameTape = frame := rfl

theorem frameFiniteAlphabet (solver : KhachiyanBinarySolver)
    (finite : ∀ j, Finite (solver.machine.tm.Γ j)) (t : FrameTape solver k l) :
    Finite (FrameAlphabet solver k l t) := by
  rcases t with t | (b | ⟨⟩)
  · exact finiteAlphabet solver finite t
  · exact inferInstanceAs (Finite Bool)
  · exact inferInstanceAs (Finite (Option Bool))

/-- The exact framing overhead is linear in the certified rational operand height. -/
theorem frameTime_le (I : RationalTwoWayInput) {B : ℕ} (fit : BankFits B (result I)) :
    frameTime I ≤ 48 * B + 101 := by
  have hw (r : Register I.k I.l) : (bankWords (result I) r).length ≤ 4 * B + 7 := by
    simpa only [bankWords, encodeRational_length, bernsteinRatBitLength] using (fit.values r).bitLength_le
  have h₁ := hw multiplierSlot
  have h₂ := hw cutSetResultSlot
  have h₃ := hw firstTarget
  have h₄ := hw secondTarget
  simp only [frameTime, ReducerMetadataFrames.fieldsTime, frameFields, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
  omega

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerCanonicalLayout
