import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldProgram
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldSetupBounds

/-! # Load the field decoders from the saved dimensions and workspace words -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram

open BernsteinFieldBank (Persistent Workspace dimension persistent uniform rowView columnView objectiveView
  flatView dispatchLiteral flatWidth dispatchInputWidth rowWidth unrankWidth columnWidth columnEnvelopeSteps
  WorkspaceWords)
open BernsteinFields

variable {R : Type} [DecidableEq R] [Fintype R]
variable {k l n N J B : ℕ}

/-- Immutable dimensions and literal words shared across all matrix entries. -/
structure FixedWords (e : Bank k l ↪ R) (s : RegisterState R) (n N J B : ℕ) : Prop where
  zero : s.bank (persistent (core e) .zero) = 0
  one : s.bank (persistent (core e) .one) = 1
  two : s.bank (persistent (core e) .two) = 2
  three : s.bank (persistent (core e) .three) = 3
  degree : s.bank (persistent (core e) .degree) = (n : ℚ)
  grid : s.bank (persistent (core e) .grid) = (N : ℚ)
  directions : s.bank (persistent (core e) .directions) = (J : ℚ)
  columnBase : s.bank (persistent (core e) .columnBase) = (n + 1 : ℕ)
  simplexBase : s.bank (persistent (core e) .simplexBase) = (N + 1 : ℕ)
  directionBase : s.bank (persistent (core e) .directionBase) = (2 * J + 1 : ℕ)
  columns : s.bank (persistent (core e) .columnCount) = ((n + 1) ^ dimension k l : ℕ)
  left : s.bank (persistent (core e) .leftDirections) = ((2 * J + 1) ^ (k - 1) : ℕ)
  sides : s.bank (persistent (core e) .directionsPerPoint) = (1 + ((2 * J + 1) ^ (k - 1) + (2 * J + 1) ^ (l - 1)) : ℕ)
  validZero : s.bank (persistent (core e) .validationZero) = 0
  validOne : s.bank (persistent (core e) .validationOne) = 1
  validTwo : s.bank (persistent (core e) .validationTwo) = 2
  point : ∀ i, s.bank (uniform (core e) i) = bernsteinUniformPoint k l i
  flat : WorkspaceWords (core e) .flat s (flatWidth B)
  row : WorkspaceWords (core e) .row s (rowWidth B)
  simplex : WorkspaceWords (core e) .simplex s (unrankWidth B)
  direction : WorkspaceWords (core e) .direction s (unrankWidth B)
  column : WorkspaceWords (core e) .column s (columnWidth (columnEnvelopeSteps (rowView (core e))) B)

def dispatchColumnWidth (e : Bank k l ↪ R) (B : ℕ) : ℕ :=
  columnWidth (columnEnvelopeSteps (rowView (core e))) B

omit [DecidableEq R] [Fintype R] in
theorem FixedWords.literal {e : Bank k l ↪ R} {s : RegisterState R} (load : FixedWords e s n N J B)
    (m : BernsteinRowContinuation.Mode) : s.bank (dispatchLiteral (core e) m) = (m.number : ℚ) := by
  cases m
  · exact load.zero
  · exact load.one
  · exact load.two
  · exact load.three

omit [DecidableEq R] [Fintype R] in
theorem FixedWords.flatLoaded {e : Bank k l ↪ R} {s : RegisterState R} {i : ℕ}
    (load : FixedWords e s n N J B) (ordinal : s.bank (persistent (core e) .ordinal) = (i : ℚ))
    (fit : BankFits B s) :
    LPFlatField.Loaded (flatView (core e)) s ((n + 1) ^ dimension k l) i B (flatWidth B) :=
  ⟨⟨ordinal, load.columns, load.zero, load.one, load.two⟩, fit, le_rfl,
    load.flat.height_eq, load.flat.precision_eq, load.flat.zero_eq, load.flat.one_eq, load.flat.two_eq⟩

omit [DecidableEq R] [Fintype R] in
theorem FixedWords.rowLoaded {e : Bank k l ↪ R} {s : RegisterState R} {i : ℕ}
    (load : FixedWords e s n N J B) (ordinal : s.bank ((flatView (core e)).address .row) = (i : ℚ))
    (fit : BankFits (dispatchInputWidth B) s) :
    BernsteinRowContinuation.Loaded (rowView (core e)) s n N J i (dispatchInputWidth B) (rowWidth B) (unrankWidth B) := by
  refine ⟨⟨⟨ordinal, load.columns, load.left, load.sides, load.zero, load.one, load.two, load.three⟩,
      fit, le_rfl, load.row.height_eq, load.row.precision_eq, load.row.zero_eq, load.row.one_eq, load.row.two_eq⟩,
    le_rfl, ⟨load.simplexBase, load.simplex.precision_eq, load.simplex.height_eq,
      load.simplex.zero_eq, load.simplex.one_eq, load.simplex.two_eq⟩, ?_,
    ⟨load.validZero, load.validOne, load.validTwo, load.grid, load.directions⟩⟩
  intro side
  exact ⟨load.directionBase, load.direction.precision_eq, load.direction.height_eq,
    load.direction.zero_eq, load.direction.one_eq, load.direction.two_eq⟩

omit [DecidableEq R] [Fintype R] in
theorem FixedWords.columnLiterals {e : Bank k l ↪ R} {s : RegisterState R}
    (load : FixedWords e s n N J B) :
    BernsteinRowContinuation.UnrankLiterals (columnView (core e)) s (n + 1) (dispatchColumnWidth e B) :=
  ⟨load.columnBase, load.column.precision_eq, load.column.height_eq,
    load.column.zero_eq, load.column.one_eq, load.column.two_eq⟩

omit [Fintype R] in
theorem FixedWords.objectiveLoaded {e : Bank k l ↪ R} {s : RegisterState R}
    (load : FixedWords e s n N J B) (c : Fin ((n + 1) ^ dimension k l))
    (col : s.bank ((flatView (core e)).address .column) = (c.val : ℚ))
    (fit : BankFits (dispatchInputWidth B) s) :
    ObjectiveLoaded (objectiveView (core e)) s c (dispatchColumnWidth e B) :=
  ⟨load.columnLiterals.loaded (fit.mono (BernsteinFieldBank.dispatchInputWidth_le_columnWidth _ _)) col,
    load.degree, load.one, load.point⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram
