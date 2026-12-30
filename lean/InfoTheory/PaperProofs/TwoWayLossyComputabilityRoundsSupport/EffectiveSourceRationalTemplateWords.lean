import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveSourceFixedStorage
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveTapeTemplateWords

/-! # Canonical rational words from installed source slots -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.SourceRationalTemplate

open TapeTemplate
open SourceFixedStorage (fieldCount)

/-- Number of rational input entries at the fixed alphabet sizes. -/
def payloadCount (k l : ℕ) : ℕ := k * l + k * k + l * l + 3

abbrev RawField (k l : ℕ) := Fin (fieldCount k l)
abbrev RationalField (k l : ℕ) := Fin (payloadCount k l)

/-- Physical source position of a sign, numerator or denominator word. -/
def rawSlot {k l : ℕ} (i : RationalField k l) (j : Fin 3) : RawField k l :=
  ⟨2 + 3 * i.val + j.val, by
    have hi := i.isLt
    have hj := j.isLt
    change i.val < payloadCount k l at hi
    change 2 + 3 * i.val + j.val < 2 + 3 * payloadCount k l
    omega⟩

/-- The five pieces implementing the canonical rational codec. -/
def template {k l : ℕ} (i : RationalField k l) : List (Piece (RawField k l)) :=
  [.copy (rawSlot i 0), .lengthPrefix (rawSlot i 1), .copy (rawSlot i 1),
    .lengthPrefix (rawSlot i 2), .copy (rawSlot i 2)]

/-- Read the original raw words from the verified installed configuration. -/
def words (I : RationalTwoWayInput) (j : RawField I.k I.l) : List Bool :=
  (SourceFixedStorage.installed I).stk (.inr (.inl (.inl j)))

theorem payloadCount_eq (I : RationalTwoWayInput) :
    payloadCount I.k I.l = (ArithmeticWork.sourcePayload I).length :=
  (ArithmeticWork.sourcePayload_length I).symm

/-- Rational value for the same physical data index in the original input. -/
def fieldValue (I : RationalTwoWayInput) (i : RationalField I.k I.l) : ℚ :=
  (ArithmeticWork.sourcePayload I)[i.val]'(by rw [← payloadCount_eq]; exact i.isLt)

theorem rawSlot_word (I : RationalTwoWayInput) (i : RationalField I.k I.l) (j : Fin 3) :
    words I (rawSlot i j) =
      (SourceFixedStorage.rationalWords (fieldValue I i))[j.val]'(by exact j.isLt) := by
  let i' : Fin (ArithmeticWork.sourcePayload I).length := Fin.cast (payloadCount_eq I) i
  have hSlot : rawSlot i j = SourceFixedStorage.rationalSlot I i' j := Fin.ext rfl
  rw [hSlot]
  exact SourceFixedStorage.installed_rational_slot I i' j

@[simp] theorem template_output (I : RationalTwoWayInput) (i : RationalField I.k I.l) :
    output (template i) (words I) = encodeRational (fieldValue I i) := by
  let q := fieldValue I i
  have hs : words I (rawSlot i 0) = [decide (q.num < 0)] := rawSlot_word I i 0
  have hn : words I (rawSlot i 1) = Computability.encodeNat q.num.natAbs := rawSlot_word I i 1
  have hd : words I (rawSlot i 2) = Computability.encodeNat q.den := rawSlot_word I i 2
  simp only [template, output, List.flatMap_cons, List.flatMap_nil, Piece.copy, Piece.lengthPrefix,
    Piece.output, hs, hn, hd, unaryLengthPrefix, List.map_const', List.append_nil,
    encodeRational, encodeSizedNat, List.append_assoc, List.cons_append, List.nil_append]
  rfl

private theorem encodedEntry_length_le (payload : List ℚ) {q : ℚ} (hq : q ∈ payload) :
    (encodeRational q).length ≤ (payload.flatMap encodeRational).length := by
  induction payload with
  | nil => simp at hq
  | cons a payload ih =>
    simp only [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp hq with he | hq'
    · subst a
      exact Nat.le_add_right _ _
    · exact (ih hq').trans (Nat.le_add_left _ _)

theorem fieldValue_word_length (I : RationalTwoWayInput) (i : RationalField I.k I.l) :
    (encodeRational (fieldValue I i)).length ≤ I.binaryEncoding.length := by
  refine (encodedEntry_length_le (ArithmeticWork.sourcePayload I) ?_).trans ?_
  · unfold fieldValue
    exact List.getElem_mem _
  · rw [ArithmeticWork.binaryEncoding_fields]
    simp only [List.length_append]
    omega

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.SourceRationalTemplate
