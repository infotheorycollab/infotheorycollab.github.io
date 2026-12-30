import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveEncodedInputLength
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRoutineTapeEmbedding
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveTapeTemplate

/-! # Store the actual binary input length in the canonical rational codec -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.EncodedInputLength

open Computability Turing RationalRegisters TimedTransducer

/-- Add only the canonical output tape and the emitter's two temporary tapes. -/
abbrev RationalTape := Tape ⊕ (Bool ⊕ Unit)
abbrev RationalAlphabet (_ : RationalTape) := Bool

abbrev sourceTape : RationalTape := .inl .source
abbrev lengthTape : RationalTape := .inr (.inr ())

private def widthTemplate : List (TapeTemplate.Piece Unit) :=
  [.literal [false], .lengthPrefix (), .copy (), .literal (encodeSizedNat 1)]

private theorem natRationalEncoding (n : ℕ) :
    encodeRational (n : ℚ) = false :: (encodeSizedNat n ++ encodeSizedNat 1) := by
  simp [encodeRational, not_lt_of_ge (Int.natCast_nonneg n)]

private theorem output_eq (n : ℕ) :
    TapeTemplate.output widthTemplate (fun _ => encodeNat n) = encodeRational (n : ℚ) := by
  rw [natRationalEncoding]
  simp only [widthTemplate, TapeTemplate.output, List.flatMap_cons, List.flatMap_nil,
    TapeTemplate.Piece.lengthPrefix, TapeTemplate.Piece.copy, TapeTemplate.Piece.output,
    List.append_nil, List.singleton_append]
  rw [← List.append_assoc, TapeTemplate.unaryLengthPrefix_encodeNat]

private def countWiring : RoutineTapeEmbedding.Layout Alphabet RationalAlphabet where
  tape := Function.Embedding.inl
  alphabet := fun _ => Equiv.refl Bool

private def templateWiring : RoutineTapeEmbedding.Layout (fun _ : TapeTemplate.Track Unit => Bool) RationalAlphabet where
  tape :=
    ⟨fun | .inl _ => .inl .count | .inr t => .inr t, by
      rintro (⟨⟩ | t) (⟨⟩ | s) h <;> cases h <;> rfl⟩
  alphabet := fun _ => Equiv.refl Bool

private def emitter : Routine (fun _ : TapeTemplate.Track Unit => Bool) :=
  let m := TapeTemplate.machine widthTemplate
  letI := m.ΛFin
  letI := m.σFin
  { Label := m.Λ, State := m.σ, entry := m.main, initialState := m.initialState,
    finalState := (none, false), code := m.m }

private def emitterInTime (n : ℕ) :
    emitter.Runs (TapeTemplate.initial widthTemplate (fun _ => encodeNat n)).stk
      (TapeTemplate.finished widthTemplate (fun _ => encodeNat n) (encodeRational (n : ℚ))).stk
        (TapeTemplate.stepBound widthTemplate (fun _ => encodeNat n)) := by
  have run := TapeTemplate.outputsInTime widthTemplate (fun _ => encodeNat n)
  rw [output_eq n] at run
  exact run

noncomputable def start (source : List Bool) : RationalTape → List Bool :=
  RoutineTapeEmbedding.tapes countWiring (fun _ => []) (tapes source [] [] [])

@[simp] theorem start_source (source : List Bool) : start source sourceTape = source :=
  (RoutineTapeEmbedding.tapes_at countWiring _ _ Tape.source).trans (List.map_id _)

theorem start_other (source : List Bool) {t : RationalTape} (h : t ≠ sourceTape) :
    start source t = [] := by
  rcases t with t | t
  · change RoutineTapeEmbedding.tapes countWiring _ _ (countWiring.tape t) = _
    rw [RoutineTapeEmbedding.tapes_at]
    cases t <;> first | exact False.elim (h rfl) | rfl
  · exact RoutineTapeEmbedding.tapes_other countWiring _ _ (by rintro ⟨i, hi⟩; cases hi)

noncomputable def counted (source : List Bool) : RationalTape → List Bool :=
  RoutineTapeEmbedding.tapes countWiring (fun _ => []) (tapes source [] (encodeNat source.length) [])

private def templateFinishTapes (source : List Bool) : TapeTemplate.Track Unit → List Bool :=
  (TapeTemplate.finished widthTemplate (fun _ => encodeNat source.length) (encodeRational (source.length : ℚ))).stk

noncomputable def finish (source : List Bool) : RationalTape → List Bool :=
  RoutineTapeEmbedding.tapes templateWiring (counted source) (templateFinishTapes source)

@[simp] theorem finish_source (source : List Bool) : finish source sourceTape = source := by
  have h : ¬ ∃ t, templateWiring.tape t = sourceTape := by
    rintro ⟨t, h⟩
    rcases t with ⟨⟩ | t <;> cases h
  calc
    _ = counted source sourceTape := RoutineTapeEmbedding.tapes_other templateWiring _ _ h
    _ = source := (RoutineTapeEmbedding.tapes_at countWiring _ _ Tape.source).trans (List.map_id source)

@[simp] theorem finish_length (source : List Bool) : finish source lengthTape = encodeRational (source.length : ℚ) :=
  (RoutineTapeEmbedding.tapes_at templateWiring (counted source) (templateFinishTapes source)
    (Sum.inr (Sum.inr ()))).trans (List.map_id _)

/-- A single preamble counts and restores the source, then writes its canonical
rational width into a separate tape without scanning the original input again. -/
def rationalRoutine : Routine RationalAlphabet :=
  (RoutineTapeEmbedding.routine countWiring routine).followedBy (RoutineTapeEmbedding.routine templateWiring emitter)

noncomputable def rationalInTime (source : List Bool) :
    rationalRoutine.Runs (start source) (finish source)
      ((source.length * (2 * source.length + 3) + source.length + 2) +
        TapeTemplate.stepBound widthTemplate (fun _ => encodeNat source.length)) := by
  have first := RoutineTapeEmbedding.inTime countWiring routine (fun _ => []) (inTime source)
  have last := RoutineTapeEmbedding.inTime templateWiring emitter (counted source) (emitterInTime source.length)
  have compatible : ∀ t, counted source (templateWiring.tape t) =
      ((TapeTemplate.initial widthTemplate (fun _ => encodeNat source.length)).stk t).map (templateWiring.alphabet t).symm := by
    rintro (⟨⟩ | t)
    · change RoutineTapeEmbedding.tapes countWiring _ _ (countWiring.tape Tape.count) = _
      rw [RoutineTapeEmbedding.tapes_at]
      rfl
    · rw [counted, RoutineTapeEmbedding.tapes_other _ _ _ (by rintro ⟨i, hi⟩; cases hi)]
      rcases t with (b | ⟨⟩)
      · cases b <;> rfl
      · rfl
  rw [RoutineTapeEmbedding.tapes_eq_of_compatible _ _ _ compatible] at last
  simpa only [rationalRoutine, start, counted, finish, templateFinishTapes] using Routine.followedByInTime _ _ first last

/-- The complete preamble has a quadratic transition bound in the length of
the original binary instance. The source and length tapes are both canonical. -/
noncomputable def rationalInPolynomialTime (source : List Bool) :
    rationalRoutine.Runs (start source) (finish source)
      (source.length * (2 * source.length + 3) + source.length + 2 + (6 * source.length + 29)) := by
  have hEmit := TapeTemplate.stepBound_le widthTemplate (fun _ => encodeNat source.length)
  rw [output_eq] at hEmit
  have hWord : (encodeRational (source.length : ℚ)).length ≤ 2 * source.length + 5 := by
    have h := count_length_le source.length
    have hOne : (encodeNat 1).length = 1 := rfl
    simp [natRationalEncoding, encodeSizedNat, List.length_append, hOne]
    omega
  refine enlargeTime (rationalInTime source) ?_
  have hClock : TapeTemplate.stepBound widthTemplate (fun _ => encodeNat source.length) ≤
      6 * source.length + 29 := hEmit.trans (by
    change 3 * 4 + 3 * (encodeRational (source.length : ℚ)).length + 2 ≤ _
    omega)
  omega

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.EncodedInputLength
