import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinDecodedCoefficients
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldInputs
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldDecoderFrames

/-! # Keep the fixed LP inputs when decoding either address -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram

open BernsteinFieldBank (Register Protected dimension output persistent uniform workspace rowView flatView columnView
  guardedRow dispatchGuard rowWidth unrankWidth WorkspaceWords)
open BernsteinFields
open BernsteinRowContinuation (accepted_mode)

variable {R : Type} [DecidableEq R] [Fintype R]
variable {k l n N J B : ℕ}

/-- The exact physical register writes of the LP counter initialization. -/
def counterWriteSlots (k l : ℕ) : List (Register k l) :=
  [.persistent .counterStride, .persistent .total, .persistent .remaining, .persistent .ordinal]

/-- The inputs used by `FixedWords` survive both counter setup and each counter advance. -/
def FixedInput (r : Register k l) : Prop :=
  Protected r ∧ r ∉ counterWriteSlots k l

omit [DecidableEq R] [Fintype R] in
private theorem keepWorkspace {e : Register k l ↪ R} {w : BernsteinFieldBank.Workspace}
    {s t : RegisterState R} {W : ℕ} (before : WorkspaceWords e w s W)
    (keep : ∀ r, FixedInput r → t.bank (e r) = s.bank (e r)) : WorkspaceWords e w t W := by
  have field (f : DyadicRounding.InputField)
      (h : (Sum.inl f : BernsteinIndexExecution.IndexField) ∉ BernsteinIndexExecution.resetFields) :
      t.bank (workspace e w f) = s.bank (workspace e w f) :=
    keep (.workspace w f) ⟨h, by simp [counterWriteSlots]⟩
  exact ⟨(field _ (by decide)).trans before.height_eq,
    (field _ (by decide)).trans before.precision_eq,
    (field _ (by decide)).trans before.zero_eq,
    (field _ (by decide)).trans before.one_eq,
    (field _ (by decide)).trans before.two_eq⟩

omit [DecidableEq R] [Fintype R] in
theorem FixedWords.preserve {e : Bank k l ↪ R} {s t : RegisterState R}
    (before : FixedWords e s n N J B) (keep : ∀ r, FixedInput r → t.bank (core e r) = s.bank (core e r)) :
    FixedWords e t n N J B :=
  ⟨(keep (.persistent .zero) (by simp [FixedInput, Protected, counterWriteSlots])).trans before.zero,
    (keep (.persistent .one) (by simp [FixedInput, Protected, counterWriteSlots])).trans before.one,
    (keep (.persistent .two) (by simp [FixedInput, Protected, counterWriteSlots])).trans before.two,
    (keep (.persistent .three) (by simp [FixedInput, Protected, counterWriteSlots])).trans before.three,
    (keep (.persistent .degree) (by simp [FixedInput, Protected, counterWriteSlots])).trans before.degree,
    (keep (.persistent .grid) (by simp [FixedInput, Protected, counterWriteSlots])).trans before.grid,
    (keep (.persistent .directions) (by simp [FixedInput, Protected, counterWriteSlots])).trans before.directions,
    (keep (.persistent .columnBase) (by simp [FixedInput, Protected, counterWriteSlots])).trans before.columnBase,
    (keep (.persistent .simplexBase) (by simp [FixedInput, Protected, counterWriteSlots])).trans before.simplexBase,
    (keep (.persistent .directionBase) (by simp [FixedInput, Protected, counterWriteSlots])).trans before.directionBase,
    (keep (.persistent .columnCount) (by simp [FixedInput, Protected, counterWriteSlots])).trans before.columns,
    (keep (.persistent .leftDirections) (by simp [FixedInput, Protected, counterWriteSlots])).trans before.left,
    (keep (.persistent .directionsPerPoint) (by simp [FixedInput, Protected, counterWriteSlots])).trans before.sides,
    (keep (.persistent .validationZero) (by simp [FixedInput, Protected, counterWriteSlots])).trans before.validZero,
    (keep (.persistent .validationOne) (by simp [FixedInput, Protected, counterWriteSlots])).trans before.validOne,
    (keep (.persistent .validationTwo) (by simp [FixedInput, Protected, counterWriteSlots])).trans before.validTwo,
    fun i => (keep (.uniform i) (by simp [FixedInput, Protected, counterWriteSlots])).trans (before.point i),
    keepWorkspace before.flat keep, keepWorkspace before.row keep, keepWorkspace before.simplex keep,
    keepWorkspace before.direction keep, keepWorkspace before.column keep⟩

omit [DecidableEq R] [Fintype R] in
private theorem protected_ne_output {r : Register k l} (hp : Protected r) : r ≠ .output := by
  rintro rfl
  exact hp

theorem rowReady_preserves_protected (e : Bank k l ↪ R) {s : RegisterState R} {i C H K : ℕ}
    (load : BernsteinRowContinuation.Loaded (rowView (core e)) s n N J i C H K)
    (r : Register k l) (hp : Protected r) :
    (BernsteinRowField.ready (guardedRow (core e)) s H K).bank (core e r) = s.bank (core e r) :=
  (BernsteinRowField.ready_other _ _ _ _ (fun eq => protected_ne_output hp ((core e).injective eq))).trans
    (BernsteinFieldBank.row_preserves_protected (core e) load hp)

theorem rowReady_fits (e : Bank k l ↪ R) {s : RegisterState R} {i C H K : ℕ}
    (load : BernsteinRowContinuation.Loaded (rowView (core e)) s n N J i C H K) :
    BankFits (BernsteinRowField.width (guardedRow (core e)) K) (BernsteinRowField.ready (guardedRow (core e)) s H K) := by
  let a := guardedRow (core e)
  let decoded := BernsteinRowContinuation.result a.row s H K
  let clear : Instruction R := ⟨.sub, a.output, a.output, a.output⟩
  exact (fixedList_bounds [clear] decoded (BernsteinRowContinuation.result_fit load)).2

theorem rowReady_column (e : Bank k l ↪ R) {s : RegisterState R} {i C H K : ℕ}
    (load : BernsteinRowContinuation.Loaded (rowView (core e)) s n N J i C H K) :
    (BernsteinRowField.ready (guardedRow (core e)) s H K).bank ((flatView (core e)).address .column) =
      s.bank ((flatView (core e)).address .column) :=
  (BernsteinRowField.ready_other _ _ _ _ (fun eq => by cases (core e).injective eq)).trans
    (BernsteinRowContinuation.result_preservesOutside load (BernsteinFieldBank.flat_column_outside_row (core e)))

theorem columnStageFromFixedWords (e : Bank k l ↪ R) (s : RegisterState R)
    (r : Fin (paddedBernsteinRowCount k l n N J)) (c : Fin ((n + 1) ^ dimension k l))
    (load : BernsteinRowContinuation.Loaded (rowView (core e)) s n N J r.val
      (BernsteinFieldBank.dispatchInputWidth B) (rowWidth B) (unrankWidth B))
    (fixed : FixedWords e s n N J B)
    (rank : s.bank ((flatView (core e)).address .column) = (c.val : ℚ)) :
    ColumnStageInputs e s r c (rowWidth B) (unrankWidth B) (dispatchColumnWidth e B) := by
  let ready := BernsteinRowField.ready (guardedRow (core e)) s (rowWidth B) (unrankWidth B)
  have readyWords : FixedWords e ready n N J B := fixed.preserve (fun r h => rowReady_preserves_protected e load r h.1)
  have cap := BernsteinFieldBank.rowInitializer_le_columnWidth (rowView (core e)) B
  have col := readyWords.columnLiterals.loaded ((rowReady_fits e load).mono cap) ((rowReady_column e load).trans rank)
  have readyGuard := BernsteinRowField.ready_guards (guardedRow (core e)) r s load
  have colGuard := column_retainsRowGuards e ready col readyGuard
  let literals : CoefficientLiterals (core e) ready n N J :=
    ⟨readyWords.zero, readyWords.one, readyWords.two, readyWords.degree, readyWords.grid, readyWords.directions⟩
  have coeff row h := coefficientInputsFromDigits e s r c row h load rank literals col
  refine ⟨fun _ => col, coeff, colGuard, ?_⟩
  change ∀ row, paddedBernsteinRow r = some row →
    BernsteinRowContinuation.GuardWords (rowView (core e)).guard
      (coefficientResult e (finFunctionFinEquiv.symm c) (columnResult (columnView (core e)) ready
        (dispatchColumnWidth e B)) row) (BernsteinRowContinuation.typedMode row)
  intro row h
  rw [accepted_mode r h] at colGuard
  exact coefficient_retainsRowGuards e _ c row (coeff row h) colGuard

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram
