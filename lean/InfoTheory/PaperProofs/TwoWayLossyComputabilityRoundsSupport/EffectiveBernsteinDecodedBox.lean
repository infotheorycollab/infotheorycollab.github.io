import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinAcceptedRow
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinRowField
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldRowView

/-! # The accepted box branch reads the exact signed matrix ranks -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank

variable {R : Type} [DecidableEq R] [Fintype R] {k l n N J : ℕ}

def guardedRow (e : Register k l ↪ R) : BernsteinRowField.Layout k l R :=
  ⟨rowView e, output e, output_outside_row e⟩

theorem boxRowWords (i : Fin (paddedBernsteinRowCount k l n N J)) (sign : Bool)
    (digits : BernsteinLPColumn (dimension k l) n) (accept : paddedBernsteinRow i = some (.inl (sign, digits))) :
    let w := BernsteinRowContinuation.words k l n J i.val
    w.remainder = (finFunctionFinEquiv digits).val ∧ w.quotient = if sign then 1 else 0 := by
  let w := BernsteinRowContinuation.words k l n J i.val
  have mode : BernsteinRowContinuation.activeMode k l n J i.val = .box :=
    BernsteinRowContinuation.accepted_mode i accept
  have tag : w.tag = 0 := by
    rw [← BernsteinRowContinuation.activeMode_number, mode]
    rfl
  have ranks := (BernsteinRowRegisters.rowWords_exact i).trans
    (BernsteinRowContinuation.accepted_box_ranks i sign digits accept)
  change w.ranks = _ at ranks
  rw [BernsteinRowRegisters.RowWords.ranks, tag] at ranks
  injection ranks with signEq remainderEq
  have hWithin := BernsteinRowRegisters.rowWords_serializer_within i
  change w.Within _ _ _ _ at hWithin
  rw [BernsteinRowRegisters.RowWords.Within, tag] at hWithin
  refine ⟨remainderEq, ?_⟩
  cases sign
  · have h : w.quotient ≠ 1 := by simpa using signEq
    have lt : w.quotient < 2 := hWithin.1
    have zero : w.quotient = 0 := by omega
    exact zero
  · simpa using signEq

theorem boxCoefficientLoadedFromRow (e : Register k l ↪ R) (s : RegisterState R)
    (i : Fin (paddedBernsteinRowCount k l n N J)) (sign : Bool)
    (digits : BernsteinLPColumn (dimension k l) n) (accept : paddedBernsteinRow i = some (.inl (sign, digits)))
    (column : Fin ((n + 1) ^ dimension k l)) {B H K : ℕ}
    (load : BernsteinRowContinuation.Loaded (rowView e) s n N J i.val B H K)
    (columnWord : s.bank ((flatView e).address .column) = (column.val : ℚ))
    (one : (BernsteinRowField.ready (guardedRow e) s H K).bank (boxView e .one) = 1)
    (two : (BernsteinRowField.ready (guardedRow e) s H K).bank (boxView e .two) = 2) :
    BernsteinFields.BoxCoefficientLoaded (boxView e) (BernsteinRowField.ready (guardedRow e) s H K)
      (finFunctionFinEquiv digits).val column.val sign := by
  have box := boxRowWords i sign digits accept
  have ranks := BernsteinRowContinuation.result_ranks load
  have diffRow : boxView e .row ≠ output e := fun he => by cases e.injective he
  have diffSide : boxView e .unsignedSide ≠ output e := fun he => by cases e.injective he
  have diffCol : boxView e .column ≠ output e := fun he => by cases e.injective he
  have viewEq : (guardedRow e).row = rowView e := rfl
  constructor
  · rw [BernsteinRowField.ready_other _ _ _ _ diffRow, viewEq, box_row_alias, ranks.remainder_eq, box.1]
  · rw [BernsteinRowField.ready_other _ _ _ _ diffCol, viewEq, box_column,
      BernsteinRowContinuation.result_preservesOutside load (flat_column_outside_row e)]
    exact columnWord
  · rw [BernsteinRowField.ready_other _ _ _ _ diffSide, viewEq, box_side_alias, ranks.quotient_eq, box.2]
    cases sign <;> rfl
  · exact one
  · exact two

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank
