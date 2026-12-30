import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerCanonicalBankInstall
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveSourceCanonicalMeasure

/-! # Share the measured source outputs with the physical metadata register bank -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerCanonicalLayout

open RationalRegisters TimedTransducer SourceRationalTemplate

local instance (solver : KhachiyanBinarySolver) : DecidableEq solver.machine.tm.K :=
  solver.machine.tm.kDecidableEq
open SourceCanonicalParsing (MeasuredTrack MeasuredAlphabet measuredSource measuredLength canonicalTape)

abbrev Tape (solver : KhachiyanBinarySolver) (k l : ℕ) := Stack solver (Register k l) ⊕ MeasuredTrack k l
abbrev MemoryAlphabet (solver : KhachiyanBinarySolver) (k l : ℕ) :=
  LPCallMachine.Alphabet (Alphabet solver (Register k l)) (MeasuredAlphabet k l)

variable {k l : ℕ} (solver : KhachiyanBinarySolver)

instance canonicalTapeDecidableEq (k l : ℕ) :
    DecidableEq (Tape solver k l) := by
  letI : DecidableEq (Stack solver (Register k l)) := canonicalStackDecidableEq solver k l
  letI : DecidableEq (MeasuredTrack k l) := inferInstance
  exact instDecidableEqSum

private def loan : MeasuredTrack k l → Option (Register k l)
  | .inl (.inr (.inr (.inl i))) => some (original i)
  | .inr (.inr (.inr _)) => some inputLength
  | _ => none

private def position (t : MeasuredTrack k l) : Tape solver k l :=
  match loan t with
  | some r => .inl (slot r)
  | none => .inr t

private def recovered : Tape solver k l → MeasuredTrack k l
  | .inl (.inr (.inl (.inl i))) => .inl (canonicalTape i)
  | .inl (.inr (.inl (.inr (.inl i)))) => if i = 0 then measuredLength else measuredSource
  | .inl _ => measuredSource
  | .inr t => t

private theorem recovered_position (t : MeasuredTrack k l) :
    recovered solver (position solver t) = t := by
  rcases t with (p | (u | (i | ⟨⟩))) | (c | (b | ⟨⟩)) <;> rfl

/-- Canonical words and measured length are routed directly to the arithmetic registers. -/
def sourceWiring :
    RoutineTapeEmbedding.Layout (MeasuredAlphabet k l) (MemoryAlphabet solver k l) where
  tape := ⟨position solver, Function.LeftInverse.injective (recovered_position solver)⟩
  alphabet
    | .inl (.inl _) => Equiv.refl _
    | .inl (.inr (.inl _)) => Equiv.refl _
    | .inl (.inr (.inr (.inl _))) => Equiv.refl Bool
    | .inl (.inr (.inr (.inr _))) => Equiv.refl Bool
    | .inr (.inl _) => Equiv.refl _
    | .inr (.inr (.inl _)) => Equiv.refl _
    | .inr (.inr (.inr _)) => Equiv.refl Bool

def metadataWiring : RoutineTapeEmbedding.Layout (Alphabet solver (Register k l)) (MemoryAlphabet solver k l) where
  tape := Function.Embedding.inl
  alphabet _ := Equiv.refl _

noncomputable def measuredStorage (I : RationalTwoWayInput) : ∀ t, List (MemoryAlphabet solver I.k I.l t) :=
  RoutineTapeEmbedding.tapes (sourceWiring solver) (fun _ => []) (SourceCanonicalParsing.measuredFinish I)

/-- The retained raw and original input tapes are shared unchanged through all numerical work. -/
noncomputable def storeWith (I : RationalTwoWayInput) (s : ∀ r, List (Alphabet solver (Register I.k I.l) r)) :
    ∀ t, List (MemoryAlphabet solver I.k I.l t) :=
  LPCallMachine.joinTapes s (fun t => measuredStorage solver I (.inr t))

theorem metadataStorage (I : RationalTwoWayInput) (base s : ∀ r, List (Alphabet solver (Register I.k I.l) r)) :
    RoutineTapeEmbedding.tapes (metadataWiring solver) (storeWith solver I base) s = storeWith solver I s := by
  funext t
  rcases t with t | t
  · exact (RoutineTapeEmbedding.tapes_at (metadataWiring solver) _ _ t).trans (List.map_id _)
  · have h : ¬ ∃ j, (metadataWiring solver).tape j = .inr t := by
      rintro ⟨j, e⟩
      cases e
    exact RoutineTapeEmbedding.tapes_other (metadataWiring solver) _ s h

private theorem measured_other (I : RationalTwoWayInput) {t : Stack solver (Register I.k I.l)}
    (hOrig : ∀ i, t ≠ slot (original i)) (hLength : t ≠ slot inputLength) :
    measuredStorage solver I (.inl t) = [] := by
  have h : ¬ ∃ j, (sourceWiring solver).tape j = .inl t := by
    rintro ⟨j, e⟩
    change position solver j = .inl t at e
    rcases j with (p | (u | (i | ⟨⟩))) | (c | (b | ⟨⟩))
    · cases e
    · cases e
    · exact hOrig i (Sum.inl.inj e).symm
    · cases e
    · cases e
    · cases e
    · exact hLength (Sum.inl.inj e).symm
  exact RoutineTapeEmbedding.tapes_other (sourceWiring solver) _ _ h

theorem measured_on_bank (I : RationalTwoWayInput) :
    measuredStorage solver I = storeWith solver I (parsedStore solver I) := by
  funext t
  rcases t with (a | (r | ⟨⟩)) | t
  · exact measured_other solver I (by intro i e; cases e) (by intro e; cases e)
  · rcases r with i | (j | r)
    · have h := RoutineTapeEmbedding.tapes_at (sourceWiring solver) (fun _ => [])
        (SourceCanonicalParsing.measuredFinish I) (.inl (canonicalTape i))
      change measuredStorage solver I (.inl (slot (original i))) =
        (SourceCanonicalParsing.measuredFinish I (.inl (canonicalTape i))).map id at h
      rw [SourceCanonicalParsing.measuredFinish_canonical, List.map_id] at h
      exact h
    · by_cases h : j = 0
      · subst j
        have hL := RoutineTapeEmbedding.tapes_at (sourceWiring solver) (fun _ => [])
          (SourceCanonicalParsing.measuredFinish I) measuredLength
        change measuredStorage solver I (.inl (slot inputLength)) =
          (SourceCanonicalParsing.measuredFinish I measuredLength).map id at hL
        rw [SourceCanonicalParsing.measuredFinish_length, List.map_id] at hL
        exact hL
      · have hL : (slot (extra j) : Stack solver (Register I.k I.l)) ≠ slot inputLength := by
          intro e
          exact h (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj (Sum.inr.inj e))))
        have ht := measured_other solver I (t := slot (extra j)) (by intro i e; cases e) hL
        simpa [storeWith, LPCallMachine.joinTapes, parsedStore, parsedWords, h] using ht
    · exact measured_other solver I (by intro i e; cases e) (by intro e; cases e)
  · exact measured_other solver I (by intro i e; cases e) (by intro e; cases e)
  · rfl

/-- The first run starts with the original input and every other source or arithmetic tape empty. -/
noncomputable def startMemory (I : RationalTwoWayInput) : ∀ t, List (MemoryAlphabet solver I.k I.l t) :=
  RoutineTapeEmbedding.tapes (sourceWiring solver) (fun _ => [])
    (SourceCanonicalParsing.measuredStart I (fun _ => []))

noncomputable def measuredOnBankInTime (I : RationalTwoWayInput) :
    (RoutineTapeEmbedding.routine (sourceWiring solver)
      (SourceCanonicalParsing.measuredRoutine I.k I.l)).Runs (startMemory solver I)
      (storeWith solver I (parsedStore solver I)) (SourceCanonicalParsing.measuredTime I (fun _ => [])) := by
  have h := SourceCanonicalParsing.measuredAmbientInTime I (sourceWiring solver) (fun _ => []) (fun _ => [])
    (fun _ => Nat.zero_le _)
  exact measured_on_bank solver I ▸ h

theorem preserve_original (I : RationalTwoWayInput) (store : ∀ r, List (Alphabet solver (Register I.k I.l) r)) :
    storeWith solver I store (.inr measuredSource) = I.binaryEncoding := by
  have h := RoutineTapeEmbedding.tapes_at (sourceWiring solver) (fun _ => [])
    (SourceCanonicalParsing.measuredFinish I) measuredSource
  change measuredStorage solver I (.inr measuredSource) =
    (SourceCanonicalParsing.measuredFinish I measuredSource).map id at h
  rw [SourceCanonicalParsing.measuredFinish_source, List.map_id] at h
  exact h

abbrev inputTape : Tape solver k l := .inr measuredSource

@[simp] theorem startMemory_source (I : RationalTwoWayInput) :
    startMemory solver I (inputTape solver) = I.binaryEncoding := by
  exact (RoutineTapeEmbedding.tapes_at (sourceWiring solver) (fun _ => [])
    (SourceCanonicalParsing.measuredStart I (fun _ => [])) measuredSource).trans (List.map_id _)

theorem startMemory_other (I : RationalTwoWayInput) {t : Tape solver I.k I.l} (h : t ≠ inputTape solver) :
    startMemory solver I t = [] := by
  let w := sourceWiring (k := I.k) (l := I.l) solver
  by_cases ht : ∃ j, w.tape j = t
  · obtain ⟨j, rfl⟩ := ht
    change RoutineTapeEmbedding.tapes w (fun _ => [])
      (SourceCanonicalParsing.measuredStart I (fun _ => [])) (w.tape j) = []
    rw [RoutineTapeEmbedding.tapes_at]
    have hj : j ≠ measuredSource := fun e => h (by subst j; rfl)
    have empty : SourceCanonicalParsing.measuredStart I (fun _ => []) j = [] := by
      rcases j with (p | (u | (i | ⟨⟩))) | t
      all_goals first | rfl | exact False.elim (hj rfl)
    rw [empty, List.map_nil]
  · exact RoutineTapeEmbedding.tapes_other w _ _ ht

theorem finiteAlphabet (finite : ∀ j, Finite (solver.machine.tm.Γ j)) (t : Tape solver k l) :
    Finite (MemoryAlphabet solver k l t) := by
  rcases t with (t | t) | t
  · exact RationalPrimitiveTemplate.executionMachine_finiteAlphabet solver .add finite t
  · exact inferInstanceAs (Finite Bool)
  · exact SourceCanonicalParsing.measuredFiniteAlphabet t

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerCanonicalLayout
