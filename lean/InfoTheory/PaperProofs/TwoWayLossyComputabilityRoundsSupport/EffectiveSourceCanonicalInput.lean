import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveSourceCanonicalParsing

/-! # Run the canonical source loader from one retained binary input tape -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.SourceCanonicalParsing

open Turing TimedTransducer RationalRegisters SourceRationalTemplate

private def copyTemplate : List (TapeTemplate.Piece Unit) := [.copy ()]

private def copyWiring (k l : ℕ) :
    RoutineTapeEmbedding.Layout (fun _ : TapeTemplate.Track Unit => Bool) (Alphabet k l) where
  tape := ⟨fun
    | .inl _ => sourceTape
    | .inr (.inl b) => .inr (.inl (.inl b))
    | .inr (.inr _) => parserTape, by
      rintro (⟨⟩ | (a | ⟨⟩)) (⟨⟩ | (b | ⟨⟩)) h <;> simp [sourceTape, parserTape] at h <;> subst_vars <;> rfl⟩
  alphabet
    | .inl _ => Equiv.refl Bool
    | .inr (.inl _) => Equiv.refl Bool
    | .inr (.inr _) => Equiv.refl Bool

/-- A tape copy that keeps the original word on its source tape. -/
def copier : Routine (fun _ : TapeTemplate.Track Unit => Bool) :=
  let tm := TapeTemplate.machine copyTemplate
  letI := tm.ΛFin
  letI := tm.σFin
  {Label := tm.Λ, State := tm.σ, entry := tm.main, initialState := tm.initialState,
    finalState := (none, false), code := tm.m}

def copyStore (source out : List Bool) : TapeTemplate.Track Unit → List Bool
  | .inl _ => source
  | .inr (.inl _) => []
  | .inr (.inr _) => out

private theorem compileCopyStore {k l : ℕ} (source out : List Bool) (bank : RationalField k l → List Bool) :
    RoutineTapeEmbedding.tapes (copyWiring k l) (memory (fun _ => []) source bank) (copyStore source out) =
      memory (isolatedStack (Parser k l) (Parser k l).k₀ out) source bank := by
  let w := copyWiring k l
  funext t
  by_cases h : ∃ j, w.tape j = t
  · obtain ⟨j, rfl⟩ := h
    rw [RoutineTapeEmbedding.tapes_at]
    rcases j with ⟨⟩ | (b | ⟨⟩)
    · exact List.map_id _
    · rfl
    · exact (List.map_id _).trans (isolatedStack_at (Parser k l) (Parser k l).k₀ out).symm
  · rw [RoutineTapeEmbedding.tapes_other _ _ _ h]
    rcases t with j | t
    · have hj : j ≠ (Parser k l).k₀ := by
        intro eq
        subst j
        exact h ⟨TapeTemplate.outputTape, rfl⟩
      change [] = isolatedStack (Parser k l) (Parser k l).k₀ out j
      exact (Function.update_of_ne (β := fun j => List ((Parser k l).Γ j)) hj out (fun _ => [])).symm
    · rcases t with t | (i | ⟨⟩) <;> rfl

private theorem copyOutput (source : List Bool) :
    TapeTemplate.output copyTemplate (fun _ => source) = source := by
  simp [copyTemplate, TapeTemplate.output, TapeTemplate.Piece.copy, TapeTemplate.Piece.output]

def copyTime (source : List Bool) : ℕ := TapeTemplate.stepBound copyTemplate (fun _ => source)

/-- Copy a binary word while restoring the original tape and clearing both work tapes. -/
def copyWordInTime (source : List Bool) :
    copier.Runs (copyStore source []) (copyStore source source) (copyTime source) := by
  have h : copier.Runs (TapeTemplate.initial copyTemplate (fun _ => source)).stk
      (TapeTemplate.finished copyTemplate (fun _ => source) source).stk (copyTime source) := by
    have run := TapeTemplate.outputsInTime copyTemplate (fun _ => source)
    rw [copyOutput] at run
    exact run
  have hs : (TapeTemplate.initial copyTemplate (fun _ => source)).stk = copyStore source [] := by
    funext t
    rcases t with ⟨⟩ | (b | ⟨⟩)
    · rfl
    · cases b <;> rfl
    · rfl
  have he : (TapeTemplate.finished copyTemplate (fun _ => source) source).stk = copyStore source source := by
    funext t
    rcases t with ⟨⟩ | (b | ⟨⟩)
    · rfl
    · cases b <;> rfl
    · rfl
  rw [← hs, ← he]
  exact h

theorem copyTime_le (source : List Bool) : copyTime source ≤ 3 * source.length + 5 := by
  have h := TapeTemplate.stepBound_le copyTemplate (fun _ => source)
  rw [copyOutput] at h
  change copyTime source ≤ 3 * 1 + 3 * source.length + 2 at h
  omega

/-- Wire the protected copy directly to a client's original and input tapes. -/
noncomputable def copyAmbientInTime {J : Type} [DecidableEq J] {Γ : J → Type}
    (w : RoutineTapeEmbedding.Layout (fun _ : TapeTemplate.Track Unit => Bool) Γ)
    (base : ∀ j, List (Γ j)) (source : List Bool) :
    (RoutineTapeEmbedding.routine w copier).Runs (RoutineTapeEmbedding.tapes w base (copyStore source []))
      (RoutineTapeEmbedding.tapes w base (copyStore source source)) (copyTime source) :=
  RoutineTapeEmbedding.inTime w copier base (copyWordInTime source)

private noncomputable def copyInTime (I : RationalTwoWayInput) (bank : RationalField I.k I.l → List Bool) :
    (RoutineTapeEmbedding.routine (copyWiring I.k I.l) copier).Runs
      (memory (fun _ => []) I.binaryEncoding bank)
      (memory (initList (Parser I.k I.l) I.binaryEncoding).stk I.binaryEncoding bank)
      (copyTime I.binaryEncoding) := by
  let source := I.binaryEncoding
  have hh := copyAmbientInTime (copyWiring I.k I.l) (memory (fun _ => []) source bank) source
  rw [compileCopyStore, compileCopyStore] at hh
  let p := Parser I.k I.l
  have hStart : memory (isolatedStack p p.k₀ []) source bank = memory (fun _ => []) source bank :=
    congrArg (fun ts => memory ts source bank) (isolatedStack_nil p p.k₀)
  have hEnd : memory (isolatedStack p p.k₀ source) source bank =
      memory (initList p source).stk source bank :=
    congrArg (fun ts => memory ts source bank) (init_stacks p source).symm
  exact hEnd ▸ hStart ▸ hh

/-- This source-only routine reads the original bytes, preserves them and the
parsed raw words, and stores each canonical rational on its own output tape. -/
def inputRoutine (k l : ℕ) : Routine (Alphabet k l) :=
  (RoutineTapeEmbedding.routine (copyWiring k l) copier).followedBy (parseAndLoadRoutine k l)

theorem finiteAlphabet {k l : ℕ} (t : Track k l) : Finite (Alphabet k l t) := by
  rcases t with t | t
  · exact SourceRationalTemplate.finiteAlphabet ([] : List (TapeTemplate.Piece (RawField k l))) (.inl t)
  · exact inferInstanceAs (Finite Bool)

def inputTime (I : RationalTwoWayInput) (bank : RationalField I.k I.l → List Bool) : ℕ :=
  copyTime I.binaryEncoding + ((13 * I.binaryEncoding.length + 7) + SourceCanonicalFields.loadTime I bank)

noncomputable def binaryInputInTime (I : RationalTwoWayInput) (bank : RationalField I.k I.l → List Bool)
    (hBank : ∀ i, (bank i).length ≤ I.binaryEncoding.length) :
    (inputRoutine I.k I.l).Runs (memory (fun _ => []) I.binaryEncoding bank)
      (memory (SourceFixedStorage.installed I).stk I.binaryEncoding (SourceCanonicalFields.word I))
      (inputTime I bank) :=
  Routine.followedByInTime _ _ (copyInTime I bank) (parseAndLoadInTime I bank hBank)

/-- All charges use the full encoded binary input length, including the tolerance. -/
theorem inputTime_le (I : RationalTwoWayInput) (bank : RationalField I.k I.l → List Bool)
    (hBank : ∀ i, (bank i).length ≤ I.binaryEncoding.length) :
    inputTime I bank ≤
      16 * I.binaryEncoding.length + 12 +
        (payloadCount I.k I.l * (6 * I.binaryEncoding.length + 20) + 1) := by
  have h := copyTime_le I.binaryEncoding
  have hLoad := SourceCanonicalFields.loadTime_le I bank hBank
  unfold inputTime
  omega

section Ambient

variable {J : Type} [DecidableEq J] {Γ : J → Type}

def inputAmbientRoutine {k l : ℕ} (w : RoutineTapeEmbedding.Layout (Alphabet k l) Γ) : Routine Γ :=
  RoutineTapeEmbedding.routine w (inputRoutine k l)

/-- Clients choose the same physical canonical destinations as their later
arithmetic routines. The source input tape can also be shared with the length counter. -/
noncomputable def binaryAmbientInTime (I : RationalTwoWayInput)
    (w : RoutineTapeEmbedding.Layout (Alphabet I.k I.l) Γ) (base : ∀ j, List (Γ j))
    (bank : RationalField I.k I.l → List Bool) (hBank : ∀ i, (bank i).length ≤ I.binaryEncoding.length) :
    (inputAmbientRoutine w).Runs
      (RoutineTapeEmbedding.tapes w base (memory (fun _ => []) I.binaryEncoding bank))
      (RoutineTapeEmbedding.tapes w base
        (memory (SourceFixedStorage.installed I).stk I.binaryEncoding (SourceCanonicalFields.word I)))
      (inputTime I bank) :=
  RoutineTapeEmbedding.inTime w _ base (binaryInputInTime I bank hBank)

omit [DecidableEq J] in
@[simp] theorem ambient_original (I : RationalTwoWayInput)
    (w : RoutineTapeEmbedding.Layout (Alphabet I.k I.l) Γ) (base : ∀ j, List (Γ j)) :
    RoutineTapeEmbedding.tapes w base
      (memory (SourceFixedStorage.installed I).stk I.binaryEncoding (SourceCanonicalFields.word I))
      (w.tape sourceTape) = I.binaryEncoding.map (w.alphabet sourceTape).symm :=
  RoutineTapeEmbedding.tapes_at w _ _ _

omit [DecidableEq J] in
@[simp] theorem ambient_canonical (I : RationalTwoWayInput)
    (w : RoutineTapeEmbedding.Layout (Alphabet I.k I.l) Γ) (base : ∀ j, List (Γ j))
    (i : RationalField I.k I.l) :
    RoutineTapeEmbedding.tapes w base
      (memory (SourceFixedStorage.installed I).stk I.binaryEncoding (SourceCanonicalFields.word I))
      (w.tape (canonicalTape i)) = (SourceCanonicalFields.word I i).map (w.alphabet (canonicalTape i)).symm :=
  RoutineTapeEmbedding.tapes_at w _ _ _

end Ambient

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.SourceCanonicalParsing
