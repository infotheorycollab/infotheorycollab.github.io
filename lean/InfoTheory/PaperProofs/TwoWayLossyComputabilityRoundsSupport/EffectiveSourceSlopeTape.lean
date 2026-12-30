import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveSourceSlopeLP
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPBitBudget

/-! # Compile the exact slope LP to a fixed source-field template -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.SourceSlopeLP

open SourceRationalTemplate

/-- Entry order of the solver serialization, retaining source field addresses. -/
def entryFields (k l : ℕ) : List (Field k l) :=
  List.ofFn (objectiveFields k l) ++
    (List.ofFn fun i : Fin (rowCount k l) =>
      List.ofFn (coefficientFields ((rowIndex k l).symm i)) ++ [boundField ((rowIndex k l).symm i)]).flatten

theorem entryFields_values (I : RationalTwoWayInput) :
    (entryFields I.k I.l).map (field I) = (program I).entries := by
  simp [entryFields, EncodedRationalLP.entries, program, Function.comp_def]

private def fieldPieces {k l : ℕ} : Field k l → List (TapeTemplate.Piece (RawField k l))
  | .inl c => [.literal (encodeRational (c.value k l))]
  | .inr i => SourceRationalTemplate.template i

private theorem fieldPieces_output (I : RationalTwoWayInput) (entry : Field I.k I.l) :
    TapeTemplate.output (fieldPieces entry) (words I) = encodeRational (field I entry) := by
  cases entry with
  | inl c => simp [fieldPieces, TapeTemplate.output, TapeTemplate.Piece.output, field]
  | inr i => exact SourceRationalTemplate.template_output I i

/-- The request consists only of literal bits and copies of original source fields. -/
def requestTemplate (k l : ℕ) : List (TapeTemplate.Piece (RawField k l)) :=
  .literal (encodeSizedNat 3 ++ encodeSizedNat (rowCount k l)) ::
    (entryFields k l).flatMap fieldPieces

theorem requestTemplate_output (I : RationalTwoWayInput) :
    TapeTemplate.output (requestTemplate I.k I.l) (words I) = (program I).encode := by
  have h : TapeTemplate.output ((entryFields I.k I.l).flatMap fieldPieces) (words I) =
      (program I).entries.flatMap encodeRational := by
    unfold TapeTemplate.output
    rw [List.flatMap_assoc, ← entryFields_values, List.flatMap_map]
    exact List.flatMap_congr fun entry _ => fieldPieces_output I entry
  simpa only [requestTemplate, TapeTemplate.output, List.flatMap_cons, TapeTemplate.Piece.output,
    EncodedRationalLP.encode, program, List.append_assoc] using
    congrArg (fun body => encodeSizedNat 3 ++ encodeSizedNat (rowCount I.k I.l) ++ body) h

private theorem pieces_length_le {k l : ℕ} (entries : List (Field k l)) :
    (entries.flatMap fieldPieces).length ≤ 5 * entries.length := by
  induction entries with
  | nil => simp
  | cons x xs ih =>
    have hx : (fieldPieces x).length ≤ 5 := by
      rcases x with c | i <;> simp [fieldPieces, SourceRationalTemplate.template]
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem requestTemplate_length_le (I : RationalTwoWayInput) :
    (requestTemplate I.k I.l).length ≤ 1 + 5 * (3 + rowCount I.k I.l * 4) := by
  have hentries : (entryFields I.k I.l).length = 3 + rowCount I.k I.l * 4 := by
    rw [← List.length_map (f := field I), entryFields_values, EncodedRationalLP.entries_length]
    rfl
  have h := pieces_length_le (entryFields I.k I.l)
  rw [hentries] at h
  unfold requestTemplate
  simp only [List.length_cons]
  omega

/-- Fixed bit allowance for literal coefficients at the chosen alphabets. -/
def literalWidth (k l : ℕ) : ℕ :=
  (encodeRational (Literal.zero.value k l)).length +
    (encodeRational (Literal.one.value k l)).length +
    (encodeRational (Literal.negOne.value k l)).length +
    (encodeRational (Literal.alphabetLog.value k l)).length

private theorem field_width_le (I : RationalTwoWayInput) (entry : Field I.k I.l) :
    (encodeRational (field I entry)).length ≤ I.binaryEncoding.length + literalWidth I.k I.l := by
  rcases entry with literal | slot
  · change (encodeRational (literal.value I.k I.l)).length ≤ _
    cases literal <;> unfold literalWidth <;> omega
  · exact (fieldValue_word_length I slot).trans (Nat.le_add_right _ _)

theorem program_width_le (I : RationalTwoWayInput) :
    (program I).maxBitLength ≤ I.binaryEncoding.length + literalWidth I.k I.l :=
  (program I).maxBitLength_le
    (fun _ _ => field_width_le I _) (fun _ => field_width_le I _) (fun _ => field_width_le I _)

/-- A linear upper bound on the actual solver request length. -/
def requestWidth (k l B : ℕ) : ℕ :=
  2 * (3 + rowCount k l) + 2 + (3 + rowCount k l * 4) * (B + literalWidth k l)

theorem program_request_length_le (I : RationalTwoWayInput) :
    (program I).encode.length ≤ requestWidth I.k I.l I.binaryEncoding.length := by
  refine (program I).encoded_length_le.trans ?_
  change 2 * (3 + rowCount I.k I.l) + 2 + (3 + rowCount I.k I.l * 4) * (program I).maxBitLength ≤ _
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (program_width_le I)) _

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.SourceSlopeLP
