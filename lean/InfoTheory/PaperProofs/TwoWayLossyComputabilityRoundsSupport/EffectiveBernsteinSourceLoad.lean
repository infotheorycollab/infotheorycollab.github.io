import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinSourceLayout
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveSourceCanonicalMeasure

/-! # Measured canonical source parsing on the physical Bernstein tapes -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram

open LPFieldProducer
open SourceCanonicalParsing (MeasuredTrack MeasuredAlphabet)
open SourceRationalTemplate (RationalField RawField words)

abbrev SourceTrack (solver : KhachiyanBinarySolver) (k l : ℕ) :=
  MeasuredTrack k l ⊕ (Stack solver (PhysicalBank k l) ⊕ Bool)

abbrev SourceAlphabet (solver : KhachiyanBinarySolver) (k l : ℕ) :=
  LPCallMachine.Alphabet (MeasuredAlphabet k l) (StreamAlphabet solver (PhysicalBank k l))

instance sourceTrackDecidableEq (solver : KhachiyanBinarySolver) (k l : ℕ) : DecidableEq (SourceTrack solver k l) := by
  letI := (SourceCanonicalParsing.Parser k l).kDecidableEq
  letI : DecidableEq (Stack solver (PhysicalBank k l)) := RegisterEmbedding.stackDecidableEq solver
  exact instDecidableEqSum

instance sourceTrackFintype (solver : KhachiyanBinarySolver) (k l : ℕ) : Fintype (SourceTrack solver k l) := by
  letI := (SourceCanonicalParsing.Parser k l).kFin
  letI := solver.machine.tm.kFin
  letI : Fintype (SourceCanonicalParsing.Track k l) :=
    inferInstanceAs (Fintype ((SourceCanonicalParsing.Parser k l).K ⊕ SourceCanonicalParsing.Extra k l))
  letI : Fintype (MeasuredTrack k l) :=
    inferInstanceAs (Fintype (SourceCanonicalParsing.Track k l ⊕ EncodedInputLength.RationalTape))
  change Fintype (MeasuredTrack k l ⊕ (Stack solver (PhysicalBank k l) ⊕ Bool))
  infer_instance

abbrev sourceInput (solver : KhachiyanBinarySolver) (k l : ℕ) : SourceTrack solver k l :=
  .inl SourceCanonicalParsing.measuredSource

private def sourceLoadTrack (solver : KhachiyanBinarySolver) (k l : ℕ) : MeasuredTrack k l → SourceTrack solver k l
  | .inl (.inr (.inr (.inl i))) => .inr (.inl (slot (sourceAddress k l i)))
  | .inr (.inr (.inr ())) => .inr (.inl (slot (BernsteinTerminalSetup.sourceHeight (physicalTerminal k l))))
  | r => .inl r


private noncomputable def sourceLoadTrackBack (solver : KhachiyanBinarySolver) (k l : ℕ) :
    SourceTrack solver k l → MeasuredTrack k l
  | .inl r => r
  | .inr (.inl (.inr (.inl r))) => by
    classical
    exact if h : ∃ i, sourceAddress k l i = r then
      .inl (SourceCanonicalParsing.canonicalTape h.choose)
    else SourceCanonicalParsing.measuredLength
  | _ => SourceCanonicalParsing.measuredLength

private theorem sourceLoadTrack_injective (solver : KhachiyanBinarySolver) (k l : ℕ) :
    Function.Injective (sourceLoadTrack solver k l) := by
  classical
  apply Function.LeftInverse.injective (g := sourceLoadTrackBack solver k l)
  rintro (a | a)
  · rcases a with (a | (a | (a | ⟨⟩)))
    · rfl
    · rfl
    · have hit : ∃ i, sourceAddress k l i = sourceAddress k l a := ⟨a, rfl⟩
      change (if h : ∃ i, sourceAddress k l i = sourceAddress k l a then
        Sum.inl (SourceCanonicalParsing.canonicalTape h.choose) else SourceCanonicalParsing.measuredLength) = _
      rw [dite_eq_left hit, (sourceAddress k l).injective hit.choose_spec]
    · rfl
  · rcases a with a | (a | ⟨⟩)
    · rfl
    · rfl
    · have absent : ¬ ∃ i, sourceAddress k l i = BernsteinTerminalSetup.sourceHeight (physicalTerminal k l) :=
        fun ⟨i, h⟩ => sourceAddress_neq_length k l i h
      change (if h : ∃ i, sourceAddress k l i = BernsteinTerminalSetup.sourceHeight (physicalTerminal k l) then
        Sum.inl (SourceCanonicalParsing.canonicalTape h.choose) else SourceCanonicalParsing.measuredLength) = _
      rw [dite_eq_right absent]

def sourceLoadWiring (solver : KhachiyanBinarySolver) (k l : ℕ) :
    RoutineTapeEmbedding.Layout (MeasuredAlphabet k l) (SourceAlphabet solver k l) where
  tape := ⟨sourceLoadTrack solver k l, sourceLoadTrack_injective solver k l⟩
  alphabet
    | .inl (.inl _) => Equiv.refl _
    | .inl (.inr (.inl _)) => Equiv.refl Bool
    | .inl (.inr (.inr (.inl _))) => Equiv.refl Bool
    | .inl (.inr (.inr (.inr _))) => Equiv.refl Bool
    | .inr (.inl _) => Equiv.refl Bool
    | .inr (.inr (.inl _)) => Equiv.refl Bool
    | .inr (.inr (.inr _)) => Equiv.refl Bool

abbrev SourceTapes (solver : KhachiyanBinarySolver) (k l : ℕ) :=
  ∀ t, List (SourceAlphabet solver k l t)

noncomputable def sourceLoadStart (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) : SourceTapes solver I.k I.l :=
  RoutineTapeEmbedding.tapes (sourceLoadWiring solver I.k I.l) (fun _ => [])
    (SourceCanonicalParsing.measuredStart I (fun _ => []))

@[simp] theorem sourceLoadStart_input (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) :
    sourceLoadStart solver I (sourceInput solver I.k I.l) = I.binaryEncoding :=
  (RoutineTapeEmbedding.tapes_at (sourceLoadWiring solver I.k I.l) (fun _ => [])
    (SourceCanonicalParsing.measuredStart I (fun _ => [])) SourceCanonicalParsing.measuredSource).trans (List.map_id _)

theorem sourceLoadStart_other (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    {t : SourceTrack solver I.k I.l} (h : t ≠ sourceInput solver I.k I.l) :
    sourceLoadStart solver I t = [] := by
  let w := sourceLoadWiring solver I.k I.l
  by_cases loaded : ∃ j, w.tape j = t
  · obtain ⟨j, rfl⟩ := loaded
    change RoutineTapeEmbedding.tapes w (fun _ => [])
      (SourceCanonicalParsing.measuredStart I (fun _ => [])) (w.tape j) = []
    rw [RoutineTapeEmbedding.tapes_at]
    have hj : j ≠ SourceCanonicalParsing.measuredSource := fun eq => h (by subst j; rfl)
    have empty : SourceCanonicalParsing.measuredStart I (fun _ => []) j = [] := by
      rcases j with (j | (u | (i | ⟨⟩))) | j
      all_goals first | rfl | exact False.elim (hj rfl)
    rw [empty, List.map_nil]
  · exact RoutineTapeEmbedding.tapes_other w _ _ loaded

noncomputable def sourceLoadFinish (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) : SourceTapes solver I.k I.l :=
  RoutineTapeEmbedding.tapes (sourceLoadWiring solver I.k I.l) (fun _ => []) (SourceCanonicalParsing.measuredFinish I)

def sourceLoadRoutine (solver : KhachiyanBinarySolver) (k l : ℕ) : Routine (SourceAlphabet solver k l) :=
  RoutineTapeEmbedding.routine (sourceLoadWiring solver k l) (SourceCanonicalParsing.measuredRoutine k l)

noncomputable def sourceLoadInTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) :
    (sourceLoadRoutine solver I.k I.l).Runs (sourceLoadStart solver I) (sourceLoadFinish solver I)
      (SourceCanonicalParsing.measuredTime I (fun _ => [])) :=
  SourceCanonicalParsing.measuredAmbientInTime I (sourceLoadWiring solver I.k I.l) (fun _ => []) (fun _ => [])
    (fun _ => Nat.zero_le _)

@[simp] theorem sourceLoadFinish_canonical (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (i : RationalField I.k I.l) :
    sourceLoadFinish solver I (.inr (.inl (slot (sourceAddress I.k I.l i)))) = SourceCanonicalFields.word I i := by
  have h := RoutineTapeEmbedding.tapes_at (sourceLoadWiring solver I.k I.l) (fun _ => [])
    (SourceCanonicalParsing.measuredFinish I) (.inl (SourceCanonicalParsing.canonicalTape i))
  change sourceLoadFinish solver I (.inr (.inl (slot (sourceAddress I.k I.l i)))) =
    (SourceCanonicalParsing.measuredFinish I (.inl (SourceCanonicalParsing.canonicalTape i))).map id at h
  exact h.trans ((List.map_id _).trans (SourceCanonicalParsing.measuredFinish_canonical I i))

@[simp] theorem sourceLoadFinish_length (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) :
    sourceLoadFinish solver I (.inr (.inl (slot (BernsteinTerminalSetup.sourceHeight (physicalTerminal I.k I.l))))) =
      encodeRational (I.binaryEncoding.length : ℚ) := by
  have h := RoutineTapeEmbedding.tapes_at (sourceLoadWiring solver I.k I.l) (fun _ => [])
    (SourceCanonicalParsing.measuredFinish I) SourceCanonicalParsing.measuredLength
  change sourceLoadFinish solver I (.inr (.inl (slot (BernsteinTerminalSetup.sourceHeight (physicalTerminal I.k I.l))))) =
    (SourceCanonicalParsing.measuredFinish I SourceCanonicalParsing.measuredLength).map id at h
  exact h.trans ((List.map_id _).trans (SourceCanonicalParsing.measuredFinish_length I))

@[simp] theorem sourceLoadFinish_raw (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (j : RawField I.k I.l) :
    sourceLoadFinish solver I (.inl (.inl (SourceCanonicalParsing.rawTape j))) = words I j := by
  have h := RoutineTapeEmbedding.tapes_at (sourceLoadWiring solver I.k I.l) (fun _ => [])
    (SourceCanonicalParsing.measuredFinish I) (.inl (SourceCanonicalParsing.rawTape j))
  change sourceLoadFinish solver I (.inl (.inl (SourceCanonicalParsing.rawTape j))) =
    (SourceCanonicalParsing.measuredFinish I (.inl (SourceCanonicalParsing.rawTape j))).map id at h
  exact h.trans ((List.map_id _).trans (SourceCanonicalParsing.measuredFinish_raw I j))

/-- The source loader writes no unassigned physical register. -/
theorem sourceLoadFinish_unused (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (r : PhysicalBank I.k I.l) (unassigned : ∀ i, r ≠ sourceAddress I.k I.l i)
    (notLength : r ≠ BernsteinTerminalSetup.sourceHeight (physicalTerminal I.k I.l)) :
    sourceLoadFinish solver I (.inr (.inl (slot r))) = [] := by
  apply RoutineTapeEmbedding.tapes_other
  rintro ⟨(a | (a | (a | ⟨⟩))) | (a | (a | ⟨⟩)), h⟩
  · cases h
  · cases h
  · exact unassigned a ((Sum.inl.inj (Sum.inr.inj (Sum.inl.inj (Sum.inr.inj h)))).symm)
  · cases h
  · cases h
  · cases h
  · exact notLength ((Sum.inl.inj (Sum.inr.inj (Sum.inl.inj (Sum.inr.inj h)))).symm)

theorem sourceLoadFinish_nonregister (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (t : Stack solver (PhysicalBank I.k I.l)) (outside : ∀ r, t ≠ slot r) :
    sourceLoadFinish solver I (.inr (.inl t)) = [] := by
  apply RoutineTapeEmbedding.tapes_other
  rintro ⟨(a | (a | (a | ⟨⟩))) | (a | (a | ⟨⟩)), h⟩
  · cases h
  · cases h
  · exact outside _ (Sum.inl.inj (Sum.inr.inj h)).symm
  · cases h
  · cases h
  · cases h
  · exact outside _ (Sum.inl.inj (Sum.inr.inj h)).symm

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram
