import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerMetadataFrame
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerMetadata
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRoutineTapeEmbedding
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPBatchExecution

/-! # Write the prepared scalar metadata frame while retaining every source register -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerMetadataFrames

open RationalRegisters TimedTransducer

variable {F : Type} [DecidableEq F]

abbrev Tape (F : Type) := F ⊕ (Bool ⊕ Unit)

def Alphabet (F : Type) : Tape F → Type
  | .inl _ | .inr (.inl _) => Bool
  | .inr (.inr ()) => Option Bool

/-- The source field stays in its original slot, with shared reverse and scratch tapes. -/
def wiring (f : F) : RoutineTapeEmbedding.Layout ReducerMetadataFrame.Alphabet (Alphabet F) where
  tape :=
    { toFun := fun
        | .word => .inl f
        | .reversed => .inr (.inl false)
        | .scratch => .inr (.inl true)
        | .framed => .inr (.inr ())
      inj' := by intro p q h; cases p <;> cases q <;> cases h <;> rfl }
  alphabet
    | .word | .reversed | .scratch => Equiv.refl Bool
    | .framed => Equiv.refl (Option Bool)

def tapes (words : F → List Bool) (framed : List (Option Bool)) : ∀ t, List (Alphabet F t)
  | .inl f => words f
  | .inr (.inl _) => []
  | .inr (.inr ()) => framed

omit [DecidableEq F] in
private theorem tapesCompat (f : F) (words : F → List Bool) (initial framed : List (Option Bool)) :
    RoutineTapeEmbedding.tapes (wiring f) (tapes words initial) (ReducerMetadataFrame.tapes (words f) [] framed) =
      tapes words framed := by
  funext t
  rcases t with f' | (b | ⟨⟩)
  · by_cases h : f' = f
    · subst f'
      rw [show (Sum.inl f : Tape F) = (wiring f).tape .word by rfl, RoutineTapeEmbedding.tapes_at]
      exact List.map_id _
    · exact RoutineTapeEmbedding.tapes_other (wiring f) _ _ (by
        rintro ⟨k, eq⟩
        cases k
        · exact h (Sum.inl.inj eq).symm
        · cases eq
        · cases eq
        · cases eq)
  · cases b
    · exact RoutineTapeEmbedding.tapes_at (wiring f) _ _ .reversed
    · exact RoutineTapeEmbedding.tapes_at (wiring f) _ _ .scratch
  · rw [show (Sum.inr (.inr ()) : Tape F) = (wiring f).tape .framed by rfl, RoutineTapeEmbedding.tapes_at]
    exact List.map_id _

private def oneField (f : F) : Routine (Alphabet F) :=
  RoutineTapeEmbedding.routine (wiring f) ReducerMetadataFrame.frameRoutine

private noncomputable def oneFieldInTime (f : F) (words : F → List Bool) (framed : List (Option Bool)) :
    (oneField f).Runs (tapes words framed) (tapes words ((words f).map some ++ (none :: framed)))
      (3 * (words f).length + 4) := by
  have h := RoutineTapeEmbedding.inTime (wiring f) ReducerMetadataFrame.frameRoutine (tapes words framed)
    (ReducerMetadataFrame.frameInTime (words f) framed)
  rw [tapesCompat, tapesCompat] at h
  exact h

/-- Prefixing fields in reverse traversal order emits their frame in source order. -/
def fieldsRoutine : List F → Routine (Alphabet F)
  | [] => Routine.idle _
  | f :: fields => (fieldsRoutine fields).followedBy (oneField f)

def fieldsTime (fields : List F) (words : F → List Bool) : ℕ :=
  3 * (fields.map fun f => (words f).length).sum + 4 * fields.length + 1

noncomputable def fieldsInTime (fields : List F) (words : F → List Bool) (framed : List (Option Bool)) :
    (fieldsRoutine fields).Runs (tapes words framed)
      (tapes words (frameLPBitLists (fields.map words) ++ framed)) (fieldsTime fields words) := by
  induction fields generalizing framed with
  | nil => exact Routine.idleInTime (tapes words framed)
  | cons f fields ih =>
    have h := Routine.followedByInTime _ _ (ih framed) (oneFieldInTime f words (frameLPBitLists (fields.map words) ++ framed))
    simp only [fieldsRoutine, frameLPBitLists, List.map_cons, List.flatMap_cons, List.append_assoc, List.singleton_append]
    refine enlargeTime h ?_
    simp only [fieldsTime, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add]
    omega

/-- The four scalar fields needed by the finite rate reducer before its first visit. -/
def scalarFields : List RateVisitField := [.multiplier, .cutSet, .targetOne, .targetTwo]

/-- Emit the exact scalar metadata from the four prepared register words. -/
noncomputable def scalarFieldsInTime (I : RationalTwoWayInput) (words : RateVisitField → List Bool)
    (h : scalarFields.map words = I.reducerScalarWords) :
    (fieldsRoutine scalarFields).Runs (tapes words []) (tapes words I.reducerScalarFrame) (fieldsTime scalarFields words) := by
  simpa only [h, RationalTwoWayInput.reducerScalarFrame, frameLPBitLists, List.append_nil] using
    fieldsInTime scalarFields words []

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerMetadataFrames
