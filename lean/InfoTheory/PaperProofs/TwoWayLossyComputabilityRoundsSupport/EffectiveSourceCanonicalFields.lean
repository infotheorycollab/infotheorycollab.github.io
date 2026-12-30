import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveSourceRationalTemplateWords
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRoutineTapeEmbedding
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveSolverResultTransfer

/-! # Load the canonical rational source words into a shared register bank -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.SourceCanonicalFields

open Turing TimedTransducer RationalRegisters SourceRationalTemplate

abbrev Track (k l : ℕ) := TapeTemplate.Track (RawField k l) ⊕ RationalField k l
abbrev Alphabet (k l : ℕ) : Track k l → Type := fun _ => Bool

/-- The original raw fields are retained, independently of the canonical destination words. -/
def tapes {k l : ℕ} (raw : RawField k l → List Bool)
    (bank : RationalField k l → List Bool) (output : List Bool) : ∀ t, List (Alphabet k l t)
  | .inl (.inl j) => raw j
  | .inl (.inr (.inl _)) => []
  | .inl (.inr (.inr _)) => output
  | .inr i => bank i

private def emitWiring (k l : ℕ) :
    RoutineTapeEmbedding.Layout (fun _ : TapeTemplate.Track (RawField k l) => Bool) (Alphabet k l) where
  tape := ⟨Sum.inl, Sum.inl_injective⟩
  alphabet _ := Equiv.refl Bool

private def emitter {k l : ℕ} (i : RationalField k l) :
    Routine (fun _ : TapeTemplate.Track (RawField k l) => Bool) :=
  let m := TapeTemplate.machine (template i)
  letI := m.ΛFin
  letI := m.σFin
  {Label := m.Λ, State := m.σ, entry := m.main, initialState := m.initialState,
    finalState := m.initialState, code := m.m}

private def emitStore {k l : ℕ} (raw : RawField k l → List Bool) (output : List Bool) :
    TapeTemplate.Track (RawField k l) → List Bool
  | .inl j => raw j
  | .inr (.inl false) => []
  | .inr (.inl true) => []
  | .inr (.inr _) => output

private theorem emitTapes {k l : ℕ} (raw : RawField k l → List Bool)
    (bank : RationalField k l → List Bool) (output : List Bool) :
    RoutineTapeEmbedding.tapes (emitWiring k l) (tapes raw bank [])
      (emitStore (l := l) raw output) = tapes raw bank output := by
  funext t
  rcases t with t | j
  · rw [show Sum.inl t = (emitWiring k l).tape t from rfl, RoutineTapeEmbedding.tapes_at]
    rcases t with j | phase
    · exact List.map_id _
    · rcases phase with b | ⟨⟩
      · cases b <;> rfl
      · exact List.map_id _
  · rw [RoutineTapeEmbedding.tapes_other _ _ _ (by rintro ⟨t, ht⟩; cases ht)]
    rfl

private noncomputable def emitInTime (I : RationalTwoWayInput) (i : RationalField I.k I.l)
    (bank : RationalField I.k I.l → List Bool) :
    (RoutineTapeEmbedding.routine (emitWiring I.k I.l) (emitter i)).Runs
      (tapes (words I) bank []) (tapes (words I) bank (encodeRational (fieldValue I i)))
      (TapeTemplate.stepBound (template i) (words I)) := by
  let out := TapeTemplate.output (template i) (words I)
  have h : (emitter i).Runs (TapeTemplate.initial (template i) (words I)).stk
      (TapeTemplate.finished (template i) (words I) out).stk
      (TapeTemplate.stepBound (template i) (words I)) :=
    TapeTemplate.outputsInTime (template i) (words I)
  have start : (TapeTemplate.initial (template i) (words I)).stk = emitStore (l := I.l) (words I) [] := by
    funext t
    rcases t with j | (b | ⟨⟩)
    · rfl
    · cases b <;> rfl
    · rfl
  have finish : (TapeTemplate.finished (template i) (words I) out).stk = emitStore (l := I.l) (words I) out := by
    funext t
    rcases t with j | (b | ⟨⟩)
    · rfl
    · cases b <;> rfl
    · rfl
  have hStore : (emitter i).Runs (emitStore (l := I.l) (words I) [])
      (emitStore (l := I.l) (words I) out) (TapeTemplate.stepBound (template i) (words I)) := by
    rw [← start, ← finish]
    exact h
  have hw := RoutineTapeEmbedding.inTime (emitWiring I.k I.l) (emitter i) (tapes (words I) bank []) hStore
  dsimp only [out] at hw
  rw [emitTapes, emitTapes, template_output] at hw
  exact hw

private def moveLayout {k l : ℕ} (i : RationalField k l) : SolverResultTransfer.Layout (Alphabet k l) where
  source := .inl TapeTemplate.outputTape
  destination := .inr i
  scratch := .inl TapeTemplate.scratchTape
  source_ne_destination := by simp
  source_ne_scratch := by intro h; cases h
  destination_ne_scratch := by simp
  sourceAlphabet := Equiv.refl Bool
  destinationAlphabet := Equiv.refl Bool
  scratchAlphabet := Equiv.refl Bool

private def mover {k l : ℕ} (i : RationalField k l) : Routine (Alphabet k l) :=
  let m := SolverResultTransfer.machine (moveLayout i)
  letI := m.ΛFin
  letI := m.σFin
  {Label := m.Λ, State := m.σ, entry := m.main, initialState := m.initialState,
    finalState := m.initialState, code := m.m}

private theorem moveTapes {k l : ℕ} (i : RationalField k l) (raw : RawField k l → List Bool)
    (bank : RationalField k l → List Bool) (output destination : List Bool) :
    SolverResultTransfer.tapes (moveLayout i) (tapes raw bank []) output destination [] =
      tapes raw (Function.update bank i destination) output := by
  funext t
  rcases t with t | j
  · rcases t with j | phase
    · rw [SolverResultTransfer.tapes_other]
      · rfl
      · simp [moveLayout]
      · simp [moveLayout]
      · simp [moveLayout]
    · rcases phase with b | ⟨⟩
      · cases b
        · exact SolverResultTransfer.tapes_scratch (moveLayout i) _ _ _ _
        · rw [SolverResultTransfer.tapes_other]
          · rfl
          · simp [moveLayout]
          · simp [moveLayout]
          · simp [moveLayout]
      · exact (SolverResultTransfer.tapes_source (moveLayout i) _ _ _ _).trans (List.map_id _)
  · by_cases h : j = i
    · subst j
      rw [show Sum.inr i = (moveLayout i).destination from rfl, SolverResultTransfer.tapes_destination]
      change destination.map id = Function.update bank i destination i
      rw [Function.update_self, List.map_id]
    · rw [SolverResultTransfer.tapes_other]
      · exact (Function.update_of_ne h _ _).symm
      · simp [moveLayout]
      · simpa [moveLayout] using h
      · simp [moveLayout]

private def moveInTime {k l : ℕ} (i : RationalField k l) (raw : RawField k l → List Bool)
    (bank : RationalField k l → List Bool) (word : List Bool) :
    (mover i).Runs (tapes raw bank word) (tapes raw (Function.update bank i word) [])
      ((bank i).length + 2 * word.length + 3) := by
  have h := SolverResultTransfer.moveInTime (moveLayout i) (tapes raw bank []) word (bank i)
  change (mover i).Runs (SolverResultTransfer.tapes (moveLayout i) (tapes raw bank []) word (bank i) [])
    (SolverResultTransfer.tapes (moveLayout i) (tapes raw bank []) [] word [])
    ((bank i).length + 2 * word.length + 3) at h
  have unchanged : Function.update bank i (bank i) = bank := Function.update_eq_self _ _
  rw [moveTapes, moveTapes, unchanged] at h
  exact h

/-- Visit one exact source field, retaining every raw field and the other canonical registers. -/
def visit {k l : ℕ} (i : RationalField k l) : Routine (Alphabet k l) :=
  (RoutineTapeEmbedding.routine (emitWiring k l) (emitter i)).followedBy (mover i)

def word (I : RationalTwoWayInput) (i : RationalField I.k I.l) : List Bool :=
  encodeRational (fieldValue I i)

def visitResult (I : RationalTwoWayInput) (i : RationalField I.k I.l)
    (bank : RationalField I.k I.l → List Bool) : RationalField I.k I.l → List Bool :=
  Function.update bank i (word I i)

def visitTime (I : RationalTwoWayInput) (i : RationalField I.k I.l)
    (bank : RationalField I.k I.l → List Bool) : ℕ :=
  TapeTemplate.stepBound (template i) (words I) + ((bank i).length + 2 * (word I i).length + 3)

noncomputable def visitInTime (I : RationalTwoWayInput) (i : RationalField I.k I.l)
    (bank : RationalField I.k I.l → List Bool) :
    (visit i).Runs (tapes (words I) bank []) (tapes (words I) (visitResult I i bank) [])
      (visitTime I i bank) :=
  Routine.followedByInTime _ _ (emitInTime I i bank) (moveInTime i (words I) bank (word I i))

theorem visitTime_le (I : RationalTwoWayInput) (i : RationalField I.k I.l)
    (bank : RationalField I.k I.l → List Bool) (B : ℕ) (h : (bank i).length ≤ B) :
    visitTime I i bank ≤ B + 5 * I.binaryEncoding.length + 20 := by
  have hEmit := TapeTemplate.stepBound_le (template i) (words I)
  rw [template_output] at hEmit
  have hT : (template i).length = 5 := rfl
  rw [hT] at hEmit
  have hWord := fieldValue_word_length I i
  unfold visitTime word
  omega

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.SourceCanonicalFields
