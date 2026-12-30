import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldGuards

/-! # Recover coefficient inputs from the validated row and exact column digits -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram

open BernsteinFieldBank (Register dimension persistent output rowView columnView flatView guardedRow)
open BernsteinFields
open BernsteinRowContinuation (Side Direction accepted_loaded accepted_simplexWords accepted_leftDirection accepted_rightDirection)

variable {R : Type} [DecidableEq R] [Fintype R]
variable {k l n N J : ℕ}

private def columnSlot : Register k l → Prop
  | .workspace .column _ | .persistent .columnBase | .flat .column | .columnResidual _ | .columnDigit _ => True
  | _ => False

omit [DecidableEq R] [Fintype R] in
private theorem columnRange (e : Register k l ↪ R) (r : Register k l) (h : ¬ columnSlot r) :
    e r ∉ Set.range (columnView e) := by
  rintro ⟨x, eq⟩
  apply h
  have localEq := e.injective eq
  rcases x with x | (⟨⟩ | (i | i))
  · cases localEq
    trivial
  · cases localEq
    trivial
  · cases i using Fin.cases <;> cases localEq <;> trivial
  · cases localEq
    trivial

private theorem columnKeeps {e : Register k l ↪ R} {s : RegisterState R} {C : ℕ}
    {c : Fin ((n + 1) ^ dimension k l)} (load : ColumnLoaded (columnView e) s c C)
    (r : Register k l) (h : ¬ columnSlot r) :
    (columnResult (columnView e) s C).bank (e r) = s.bank (e r) :=
  column_preservesOutside load (columnRange e r h)

structure CoefficientLiterals (e : Register k l ↪ R) (s : RegisterState R) (n N J : ℕ) : Prop where
  zero : s.bank (persistent e .zero) = 0
  one : s.bank (persistent e .one) = 1
  two : s.bank (persistent e .two) = 2
  degree : s.bank (persistent e .degree) = (n : ℚ)
  grid : s.bank (persistent e .grid) = (N : ℚ)
  directions : s.bank (persistent e .directions) = (J : ℚ)

theorem acceptedSimplexOnReady (e : Register k l ↪ R) (s : RegisterState R)
    (i : Fin (paddedBernsteinRowCount k l n N J)) (m : BernsteinSimplexNumerators k l N)
    (d : Direction k l J) {B H K : ℕ}
    (load : BernsteinRowContinuation.Loaded (rowView e) s n N J i.val B H K)
    (accept : paddedBernsteinRow i = some (.inr (m, d))) (j : Fin (dimension k l)) :
    (BernsteinRowField.ready (guardedRow e) s H K).bank ((rowView e).simplexDigit j) = ((m.val j).val : ℚ) := by
  rw [BernsteinRowField.ready_other _ _ _ _ (fun eq => by cases e.injective eq)]
  exact accepted_simplexWords (d := d) (accepted_loaded i m d load accept) j

private theorem columnKeepsDirection (e : Register k l ↪ R) (s : RegisterState R)
    {C : ℕ} {c : Fin ((n + 1) ^ dimension k l)} (load : ColumnLoaded (columnView e) s c C)
    (side : Side) (j : Fin (side.dimension k l)) :
    (columnResult (columnView e) s C).bank ((rowView e).directionDigit side j) =
      s.bank ((rowView e).directionDigit side j) := by
  cases side
  · exact columnKeeps load (.directionDigit (j.castLE (le_max_left _ _))) (by rintro ⟨⟩)
  · exact columnKeeps load (.directionDigit (j.castLE (le_max_right _ _))) (by rintro ⟨⟩)

theorem coefficientInputsFromDigits (e : Bank k l ↪ R) (s : RegisterState R)
    (i : Fin (paddedBernsteinRowCount k l n N J)) (c : Fin ((n + 1) ^ dimension k l))
    (row : BernsteinLPRow k l n N J) (accept : paddedBernsteinRow i = some row) {B H K C : ℕ}
    (load : BernsteinRowContinuation.Loaded (rowView (core e)) s n N J i.val B H K)
    (columnWord : s.bank ((flatView (core e)).address .column) = (c.val : ℚ))
    (literal : CoefficientLiterals (core e) (BernsteinRowField.ready (guardedRow (core e)) s H K) n N J)
    (col : ColumnLoaded (columnView (core e)) (BernsteinRowField.ready (guardedRow (core e)) s H K) c C) :
    CoefficientInputs e (columnResult (columnView (core e)) (BernsteinRowField.ready (guardedRow (core e)) s H K) C) c row := by
  let a := core e
  let ready := BernsteinRowField.ready (guardedRow a) s H K
  have one := (columnKeeps col (.persistent .one) (by rintro ⟨⟩)).trans literal.one
  have two := (columnKeeps col (.persistent .two) (by rintro ⟨⟩)).trans literal.two
  have zero := (columnKeeps col (.persistent .zero) (by rintro ⟨⟩)).trans literal.zero
  have degree := (columnKeeps col (.persistent .degree) (by rintro ⟨⟩)).trans literal.degree
  have grid := (columnKeeps col (.persistent .grid) (by rintro ⟨⟩)).trans literal.grid
  have directions := (columnKeeps col (.persistent .directions) (by rintro ⟨⟩)).trans literal.directions
  have simplexWord (m : BernsteinSimplexNumerators k l N) (d : Direction k l J)
      (h : paddedBernsteinRow i = some (.inr (m, d))) (j : Fin (dimension k l)) :=
    (columnKeeps col (.simplexDigit j) (by rintro ⟨⟩)).trans (acceptedSimplexOnReady a s i m d load h j)
  refine ⟨column_value col, degree, grid, one, ?_, ?_, ?_⟩
  · intro sign digits hr
    have before := BernsteinFieldBank.boxCoefficientLoadedFromRow a s i sign digits (accept.trans (congrArg some hr))
      c load columnWord literal.one literal.two
    exact ⟨(columnKeeps col (.row .remainder) (by rintro ⟨⟩)).trans before.row_eq,
      BernsteinUnrankExecution.result_rank col,
      (columnKeeps col (.row .quotient) (by rintro ⟨⟩)).trans before.side_eq, one, two⟩
  · intro m d hr
    exact simplexWord m d (accept.trans (congrArg some hr))
  · intro side m v hr
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [BernsteinCurvatureBank.degree_alias]
      exact degree
    · intro j
      rw [BernsteinCurvatureBank.literal_alias]
      fin_cases j
      · exact zero
      · exact one
      · exact two
    · intro j
      rw [BernsteinCurvatureBank.column_alias]
      exact column_value col j
    · intro j
      rw [BernsteinCurvatureBank.simplex_alias]
      cases side
      · exact simplexWord m (.inr (.inl v)) (accept.trans (congrArg some hr)) j
      · exact simplexWord m (.inr (.inr v)) (accept.trans (congrArg some hr)) j
    · rw [BernsteinCurvatureBank.grid_alias]
      exact grid
    · intro j
      rw [BernsteinCurvatureBank.direction_alias]
      have keeps := columnKeepsDirection a ready col side j
      have notOutput : (rowView a).directionDigit side j ≠ output a := by
        intro eq
        cases side <;> cases a.injective eq
      have onReady := BernsteinRowField.ready_other (guardedRow a) s H K notOutput
      cases side
      · exact keeps.trans (onReady.trans (accepted_leftDirection v
          (accepted_loaded i m (.inr (.inl v)) load (accept.trans (congrArg some hr))) j))
      · exact keeps.trans (onReady.trans (accepted_rightDirection v
          (accepted_loaded i m (.inr (.inr v)) load (accept.trans (congrArg some hr))) j))
    · rw [BernsteinCurvatureBank.directions_alias]
      exact directions

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram
