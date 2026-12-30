import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveSourceCanonicalLoad
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveSourceRationalTransfer

/-! # Parse and load the binary source on shared tapes -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.SourceCanonicalParsing

open Turing TimedTransducer RationalRegisters SourceRationalTemplate

abbrev Parser (k l : ℕ) := SourceFixedStorage.machine k l
abbrev Extra (k l : ℕ) := (Bool ⊕ Unit) ⊕ (RationalField k l ⊕ Unit)
abbrev Track (k l : ℕ) := (Parser k l).K ⊕ Extra k l
abbrev Alphabet (k l : ℕ) : Track k l → Type :=
  LPCallMachine.Alphabet (Parser k l).Γ (fun _ => Bool)

abbrev sourceTape {k l : ℕ} : Track k l := .inr (.inr (.inr ()))
abbrev parserTape {k l : ℕ} : Track k l := .inl (Parser k l).k₀
abbrev rawTape {k l : ℕ} (j : RawField k l) : Track k l := .inl (sourceIndex j)
abbrev canonicalTape {k l : ℕ} (i : RationalField k l) : Track k l := .inr (.inr (.inl i))

def memory {k l : ℕ} (parser : ∀ j, List ((Parser k l).Γ j)) (source : List Bool)
    (bank : RationalField k l → List Bool) : ∀ t, List (Alphabet k l t)
  | .inl j => parser j
  | .inr (.inl _) => []
  | .inr (.inr (.inl i)) => bank i
  | .inr (.inr (.inr _)) => source

private def parserWiring (k l : ℕ) : RoutineTapeEmbedding.Layout (Parser k l).Γ (Alphabet k l) where
  tape := Function.Embedding.inl
  alphabet _ := Equiv.refl _

private def parser (k l : ℕ) : Routine (Parser k l).Γ :=
  let m := Parser k l
  letI := m.ΛFin
  letI := m.σFin
  {Label := m.Λ, State := m.σ, entry := m.main, initialState := m.initialState,
    finalState := (SourceFieldMachine.auxiliary.tm.initialState, (none, none)), code := m.m}

private theorem parserMemory {k l : ℕ} (base selected : ∀ j, List ((Parser k l).Γ j)) (source : List Bool)
    (bank : RationalField k l → List Bool) :
    RoutineTapeEmbedding.tapes (parserWiring k l) (memory base source bank) selected = memory selected source bank := by
  funext t
  rcases t with j | rest
  · exact (RoutineTapeEmbedding.tapes_at (parserWiring k l) (memory base source bank) selected j).trans
      (List.map_id _)
  · have h : ¬ ∃ j, (parserWiring k l).tape j = .inr rest := by
      rintro ⟨j, hj⟩
      change Sum.inl j = Sum.inr rest at hj
      cases hj
    rw [RoutineTapeEmbedding.tapes_other (parserWiring k l) _ _ h]
    rcases rest with t | (i | ⟨⟩) <;> rfl

private noncomputable def parseInTime (I : RationalTwoWayInput) (bank : RationalField I.k I.l → List Bool) :
    (RoutineTapeEmbedding.routine (parserWiring I.k I.l) (parser I.k I.l)).Runs
      (memory (initList (Parser I.k I.l) I.binaryEncoding).stk I.binaryEncoding bank)
      (memory (SourceFixedStorage.installed I).stk I.binaryEncoding bank) (13 * I.binaryEncoding.length + 7) := by
  have h : (parser I.k I.l).Runs (initList (Parser I.k I.l) I.binaryEncoding).stk
      (SourceFixedStorage.installed I).stk (13 * I.binaryEncoding.length + 7) :=
    SourceFixedStorage.installSourceInTime I
  have hh := RoutineTapeEmbedding.inTime (parserWiring I.k I.l) (parser I.k I.l)
    (memory (fun _ => []) I.binaryEncoding bank) h
  rw [parserMemory, parserMemory] at hh
  exact hh

/-- The loader reads the parser's raw field stacks in place. -/
def loaderWiring (k l : ℕ) : RoutineTapeEmbedding.Layout (SourceCanonicalFields.Alphabet k l) (Alphabet k l) where
  tape := ⟨fun
    | .inl (.inl j) => rawTape j
    | .inl (.inr t) => .inr (.inl t)
    | .inr i => canonicalTape i, by
      rintro ((a | t) | i) ((b | u) | j) h <;> cases h <;> rfl⟩
  alphabet
    | .inl (.inl _) => Equiv.refl Bool
    | .inl (.inr _) => Equiv.refl Bool
    | .inr _ => Equiv.refl Bool

private theorem loaderMemory (I : RationalTwoWayInput)
    (base bank : RationalField I.k I.l → List Bool) :
    RoutineTapeEmbedding.tapes (loaderWiring I.k I.l)
      (memory (SourceFixedStorage.installed I).stk I.binaryEncoding base)
      (SourceCanonicalFields.tapes (words I) bank []) =
    memory (SourceFixedStorage.installed I).stk I.binaryEncoding bank := by
  let w := loaderWiring I.k I.l
  funext t
  by_cases h : ∃ j, w.tape j = t
  · obtain ⟨j, rfl⟩ := h
    rw [RoutineTapeEmbedding.tapes_at]
    rcases j with (j | t) | i
    · exact List.map_id _
    · rcases t with b | ⟨⟩
      · rfl
      · rfl
    · exact List.map_id _
  · rw [RoutineTapeEmbedding.tapes_other _ _ _ h]
    rcases t with j | (t | (i | ⟨⟩))
    · rfl
    · rfl
    · exact False.elim (h ⟨.inr i, rfl⟩)
    · rfl

/-- Parse a supplied copy of the source tape and load every canonical field,
retaining the original binary tape independently. -/
def parseAndLoadRoutine (k l : ℕ) : Routine (Alphabet k l) :=
  (RoutineTapeEmbedding.routine (parserWiring k l) (parser k l)).followedBy
    (SourceCanonicalFields.ambientRoutine (loaderWiring k l))

noncomputable def parseAndLoadInTime (I : RationalTwoWayInput) (bank : RationalField I.k I.l → List Bool)
    (hBank : ∀ i, (bank i).length ≤ I.binaryEncoding.length) :
    (parseAndLoadRoutine I.k I.l).Runs
      (memory (initList (Parser I.k I.l) I.binaryEncoding).stk I.binaryEncoding bank)
      (memory (SourceFixedStorage.installed I).stk I.binaryEncoding (SourceCanonicalFields.word I))
      ((13 * I.binaryEncoding.length + 7) + SourceCanonicalFields.loadTime I bank) := by
  have h := SourceCanonicalFields.loadAmbientInTime I (loaderWiring I.k I.l)
    (memory (SourceFixedStorage.installed I).stk I.binaryEncoding bank) bank hBank
  rw [loaderMemory, loaderMemory] at h
  exact Routine.followedByInTime _ _ (parseInTime I bank) h

@[simp] theorem memory_original {k l : ℕ} (parser : ∀ j, List ((Parser k l).Γ j)) (source : List Bool)
    (bank : RationalField k l → List Bool) :
    memory parser source bank sourceTape = source := rfl

@[simp] theorem memory_raw (I : RationalTwoWayInput) (bank : RationalField I.k I.l → List Bool)
    (j : RawField I.k I.l) :
    memory (SourceFixedStorage.installed I).stk I.binaryEncoding bank (rawTape j) = words I j := rfl

@[simp] theorem memory_canonical {k l : ℕ} (parser : ∀ j, List ((Parser k l).Γ j)) (source : List Bool)
    (bank : RationalField k l → List Bool) (i : RationalField k l) :
    memory parser source bank (canonicalTape i) = bank i := rfl

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.SourceCanonicalParsing
