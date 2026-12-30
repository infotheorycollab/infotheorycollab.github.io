import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveSourceCanonicalInput
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveEncodedInputLengthRational

/-! # Measure the retained input and preserve each canonical source register -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.SourceCanonicalParsing

open TimedTransducer RationalRegisters SourceRationalTemplate

abbrev MeasuredTrack (k l : ℕ) := Track k l ⊕ EncodedInputLength.RationalTape
abbrev MeasuredAlphabet (k l : ℕ) : MeasuredTrack k l → Type :=
  LPCallMachine.Alphabet (Alphabet k l) (fun _ => Bool)

abbrev measuredSource {k l : ℕ} : MeasuredTrack k l := .inl sourceTape
abbrev measuredLength {k l : ℕ} : MeasuredTrack k l := .inr EncodedInputLength.lengthTape

private def inputWiring (k l : ℕ) : RoutineTapeEmbedding.Layout (Alphabet k l) (MeasuredAlphabet k l) where
  tape := Function.Embedding.inl
  alphabet _ := Equiv.refl _

private def lengthIndex {k l : ℕ} : EncodedInputLength.RationalTape → MeasuredTrack k l
  | .inl .source => measuredSource
  | .inl .reversed => .inr (.inl .reversed)
  | .inl .count => .inr (.inl .count)
  | .inl .carry => .inr (.inl .carry)
  | .inr t => .inr (.inr t)

private def lengthWiring (k l : ℕ) :
    RoutineTapeEmbedding.Layout EncodedInputLength.RationalAlphabet (MeasuredAlphabet k l) where
  tape := ⟨lengthIndex, by
    rintro (a | t) (b | u) h
    · cases a <;> cases b <;> cases h <;> rfl
    · cases a <;> cases h
    · cases b <;> cases h
    · cases h; rfl⟩
  alphabet
    | .inl .source => Equiv.refl Bool
    | .inl .reversed => Equiv.refl Bool
    | .inl .count => Equiv.refl Bool
    | .inl .carry => Equiv.refl Bool
    | .inr _ => Equiv.refl Bool

private def storage {k l : ℕ} (raw : ∀ t, List (Alphabet k l t)) :
    ∀ t, List (MeasuredAlphabet k l t) := LPCallMachine.joinTapes raw (fun _ => [])

private theorem inputStorage {k l : ℕ} (raw : ∀ t, List (Alphabet k l t)) :
    RoutineTapeEmbedding.tapes (inputWiring k l) (fun _ => []) raw = storage raw := by
  funext t
  rcases t with t | t
  · exact (RoutineTapeEmbedding.tapes_at (inputWiring k l) _ raw t).trans (List.map_id _)
  · have h : ¬ ∃ j, (inputWiring k l).tape j = .inr t := by
      rintro ⟨j, hj⟩
      cases hj
    exact RoutineTapeEmbedding.tapes_other (inputWiring k l) _ raw h

private theorem lengthStart (I : RationalTwoWayInput) :
    let before := storage (memory (SourceFixedStorage.installed I).stk I.binaryEncoding
      (SourceCanonicalFields.word I))
    RoutineTapeEmbedding.tapes (lengthWiring I.k I.l) before (EncodedInputLength.start I.binaryEncoding) =
      before := by
  dsimp only
  apply RoutineTapeEmbedding.tapes_eq_of_compatible
  rintro (t | t)
  · cases t
    · change I.binaryEncoding = (EncodedInputLength.start I.binaryEncoding EncodedInputLength.sourceTape).map id
      rw [EncodedInputLength.start_source, List.map_id]
    · have h : (Sum.inl EncodedInputLength.Tape.reversed : EncodedInputLength.RationalTape) ≠
          EncodedInputLength.sourceTape := by decide
      exact congrArg (fun x : List Bool => x.map id) (EncodedInputLength.start_other _ h).symm
    · have h : (Sum.inl EncodedInputLength.Tape.count : EncodedInputLength.RationalTape) ≠
          EncodedInputLength.sourceTape := by decide
      exact congrArg (fun x : List Bool => x.map id) (EncodedInputLength.start_other _ h).symm
    · have h : (Sum.inl EncodedInputLength.Tape.carry : EncodedInputLength.RationalTape) ≠
          EncodedInputLength.sourceTape := by decide
      exact congrArg (fun x : List Bool => x.map id) (EncodedInputLength.start_other _ h).symm
  · have h : (Sum.inr t : EncodedInputLength.RationalTape) ≠ EncodedInputLength.sourceTape :=
      Sum.inr_ne_inl
    exact congrArg (fun x : List Bool => x.map id) (EncodedInputLength.start_other _ h).symm

def measuredStart (I : RationalTwoWayInput) (bank : RationalField I.k I.l → List Bool) :
    ∀ t, List (MeasuredAlphabet I.k I.l t) :=
  storage (memory (fun _ => []) I.binaryEncoding bank)

noncomputable def measuredFinish (I : RationalTwoWayInput) : ∀ t, List (MeasuredAlphabet I.k I.l t) :=
  RoutineTapeEmbedding.tapes (lengthWiring I.k I.l)
    (storage (memory (SourceFixedStorage.installed I).stk I.binaryEncoding (SourceCanonicalFields.word I)))
    (EncodedInputLength.finish I.binaryEncoding)

/-- Read, retain, and measure the exact original source bytes in one source-only routine. -/
def measuredRoutine (k l : ℕ) : Routine (MeasuredAlphabet k l) :=
  (inputAmbientRoutine (inputWiring k l)).followedBy
    (RoutineTapeEmbedding.routine (lengthWiring k l) EncodedInputLength.rationalRoutine)

def measureTime (L : ℕ) : ℕ := L * (2 * L + 3) + L + 2 + (6 * L + 29)

def measuredTime (I : RationalTwoWayInput) (bank : RationalField I.k I.l → List Bool) : ℕ :=
  inputTime I bank + measureTime I.binaryEncoding.length

noncomputable def measuredInTime (I : RationalTwoWayInput) (bank : RationalField I.k I.l → List Bool)
    (hBank : ∀ i, (bank i).length ≤ I.binaryEncoding.length) :
    (measuredRoutine I.k I.l).Runs (measuredStart I bank) (measuredFinish I) (measuredTime I bank) := by
  have hInput := binaryAmbientInTime I (inputWiring I.k I.l) (fun _ => []) bank hBank
  rw [inputStorage, inputStorage] at hInput
  have hMeasure := RoutineTapeEmbedding.inTime (lengthWiring I.k I.l) EncodedInputLength.rationalRoutine
    (storage (memory (SourceFixedStorage.installed I).stk I.binaryEncoding (SourceCanonicalFields.word I)))
    (EncodedInputLength.rationalInPolynomialTime I.binaryEncoding)
  rw [lengthStart] at hMeasure
  exact Routine.followedByInTime _ _ hInput hMeasure

theorem measuredTime_le (I : RationalTwoWayInput) (bank : RationalField I.k I.l → List Bool)
    (hBank : ∀ i, (bank i).length ≤ I.binaryEncoding.length) :
    measuredTime I bank ≤
      16 * I.binaryEncoding.length + 12 +
        (payloadCount I.k I.l * (6 * I.binaryEncoding.length + 20) + 1) + measureTime I.binaryEncoding.length :=
  Nat.add_le_add_right (inputTime_le I bank hBank) _

@[simp] theorem measuredFinish_source (I : RationalTwoWayInput) :
    measuredFinish I measuredSource = I.binaryEncoding := by
  unfold measuredFinish
  change RoutineTapeEmbedding.tapes (lengthWiring I.k I.l) _ _
      ((lengthWiring I.k I.l).tape EncodedInputLength.sourceTape) = _
  rw [RoutineTapeEmbedding.tapes_at, EncodedInputLength.finish_source]
  exact List.map_id _

/-- The retained numeric input length includes the rational tolerance field. -/
@[simp] theorem measuredFinish_length (I : RationalTwoWayInput) :
    measuredFinish I measuredLength = encodeRational (I.binaryEncoding.length : ℚ) := by
  unfold measuredFinish
  change RoutineTapeEmbedding.tapes (lengthWiring I.k I.l) _ _
      ((lengthWiring I.k I.l).tape EncodedInputLength.lengthTape) = _
  rw [RoutineTapeEmbedding.tapes_at, EncodedInputLength.finish_length]
  exact List.map_id _

private theorem other_input (I : RationalTwoWayInput) {t : Track I.k I.l} (h : t ≠ sourceTape) :
    measuredFinish I (.inl t) =
      (memory (SourceFixedStorage.installed I).stk I.binaryEncoding (SourceCanonicalFields.word I)) t := by
  have hIndex : ¬ ∃ j, (lengthWiring I.k I.l).tape j = .inl t := by
    rintro ⟨j, e⟩
    rcases j with j | j
    · cases j
      · exact h (Sum.inl.inj e).symm
      · cases e
      · cases e
      · cases e
    · cases e
  exact RoutineTapeEmbedding.tapes_other (lengthWiring I.k I.l) _ _ hIndex

@[simp] theorem measuredFinish_raw (I : RationalTwoWayInput) (j : RawField I.k I.l) :
    measuredFinish I (.inl (rawTape j)) = words I j :=
  other_input I (by simp [rawTape, sourceTape])

@[simp] theorem measuredFinish_canonical (I : RationalTwoWayInput) (i : RationalField I.k I.l) :
    measuredFinish I (.inl (canonicalTape i)) = SourceCanonicalFields.word I i :=
  other_input I (by simp [canonicalTape, sourceTape])

theorem measuredFiniteAlphabet {k l : ℕ} (t : MeasuredTrack k l) : Finite (MeasuredAlphabet k l t) := by
  rcases t with t | t
  · exact finiteAlphabet t
  · exact inferInstanceAs (Finite Bool)

section Ambient

variable {J : Type} [DecidableEq J] {Γ : J → Type}

/-- Share the canonical fields and measured length with an independently wired client. -/
noncomputable def measuredAmbientInTime (I : RationalTwoWayInput)
    (w : RoutineTapeEmbedding.Layout (MeasuredAlphabet I.k I.l) Γ) (base : ∀ j, List (Γ j))
    (bank : RationalField I.k I.l → List Bool) (hBank : ∀ i, (bank i).length ≤ I.binaryEncoding.length) :
    (RoutineTapeEmbedding.routine w (measuredRoutine I.k I.l)).Runs
      (RoutineTapeEmbedding.tapes w base (measuredStart I bank))
      (RoutineTapeEmbedding.tapes w base (measuredFinish I)) (measuredTime I bank) :=
  RoutineTapeEmbedding.inTime w _ base (measuredInTime I bank hBank)

end Ambient

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.SourceCanonicalParsing
