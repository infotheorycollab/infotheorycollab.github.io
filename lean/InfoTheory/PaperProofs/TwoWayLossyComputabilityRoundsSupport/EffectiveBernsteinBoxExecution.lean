import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinColumnField
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinBoxFields
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPSerialization

/-! # Timed coefficient and right-hand side of a padded box row -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFields

variable {R : Type} [DecidableEq R]

abbrev BoxView (R : Type) := BernsteinBoxFields.Register ↪ R

abbrev boxOutput (view : BoxView R) : R := view .output

/-- The input row rank and unsigned side come from the row decoder and the column rank from the flat field decoder. -/
structure BoxCoefficientLoaded (view : BoxView R) (s : RegisterState R) (row column : ℕ) (side : Bool) : Prop where
  row_eq : s.bank (view .row) = row
  column_eq : s.bank (view .column) = column
  side_eq : s.bank (view .unsignedSide) = (if side then 1 else 0)
  one_eq : s.bank (view .one) = 1
  two_eq : s.bank (view .two) = 2

structure BoxRhsLoaded (view : BoxView R) (s : RegisterState R) (M : ℚ) : Prop where
  upper_eq : s.bank (view .upper) = M
  one_eq : s.bank (view .one) = 1

def boxCoefficientRoutine (solver : KhachiyanBinarySolver) (view : BoxView R) : Routine (Alphabet solver R) :=
  RoutineTapeEmbedding.routine (registerWiring solver view) (BernsteinBoxFields.coefficientRoutine solver)

def boxRhsRoutine (solver : KhachiyanBinarySolver) (view : BoxView R) : Routine (Alphabet solver R) :=
  RoutineTapeEmbedding.routine (registerWiring solver view) (routine solver (BernsteinBoxFields.rhsCode .box))

noncomputable def boxCoefficientResult (view : BoxView R) (s : RegisterState R) : RegisterState R :=
  installed view s.bank (BernsteinBoxFields.coefficientOutput (readView view s))

noncomputable def boxRhsResult (view : BoxView R) (s : RegisterState R) : RegisterState R :=
  installed view s.bank (sequenceResult (BernsteinBoxFields.rhsCode .box) (readView view s))

def boxCoefficientTime (solver : KhachiyanBinarySolver) (B : ℕ) : ℕ :=
  (2 * stepBudget solver (listHeight 2 B) + 1) +
    (2 * stepBudget solver (listHeight 2 (listHeight 2 B)) + 1 + 3)

def boxRhsTime (solver : KhachiyanBinarySolver) (B : ℕ) : ℕ := stepBudget solver (listHeight 1 B) + 1

def boxCoefficientWidth (B : ℕ) : ℕ := listHeight 2 (listHeight 2 B)

def boxRhsWidth (B : ℕ) : ℕ := listHeight 1 B

noncomputable def boxCoefficientInTime (solver : KhachiyanBinarySolver) (view : BoxView R) (s : RegisterState R)
    {B : ℕ} (fit : BankFits B s) :
    (boxCoefficientRoutine solver view).Runs (memory solver s) (memory solver (boxCoefficientResult view s))
      (boxCoefficientTime solver B) :=
  viewInTime solver view _ s (BernsteinBoxFields.coefficientInTime solver _ (readView_fits view fit))

noncomputable def boxRhsInTime (solver : KhachiyanBinarySolver) (view : BoxView R) (s : RegisterState R)
    {B : ℕ} (fit : BankFits B s) :
    (boxRhsRoutine solver view).Runs (memory solver s) (memory solver (boxRhsResult view s)) (boxRhsTime solver B) := by
  have run : (routine solver (BernsteinBoxFields.rhsCode .box)).Runs (memory solver (readView view s))
      (memory solver (sequenceResult (BernsteinBoxFields.rhsCode .box) (readView view s))) (boxRhsTime solver B) := by
    simpa [boxRhsTime, BernsteinBoxFields.rhsCode] using
      BernsteinBoxFields.rhsInTime solver .box (readView view s) (readView_fits view fit)
  exact viewInTime solver view _ s run

private def comparisonCode : List (Instruction BernsteinBoxFields.Register) :=
  [⟨.sub, .row, .column, .rankDifference⟩, ⟨.sub, .one, .one, .output⟩]

private def signCode : List (Instruction BernsteinBoxFields.Register) :=
  [⟨.mul, .two, .unsignedSide, .output⟩, ⟨.sub, .output, .one, .output⟩]

omit [DecidableEq R] in
theorem boxCoefficient_fits (view : BoxView R) {s : RegisterState R} {B : ℕ} (h : BankFits B s) :
    BankFits (boxCoefficientWidth B) (boxCoefficientResult view s) := by
  have hout : BankFits (boxCoefficientWidth B) (BernsteinBoxFields.coefficientOutput (readView view s)) := by
    let p := sequenceResult comparisonCode (readView view s)
    have hp : BankFits (listHeight 2 B) p := (fixedList_bounds comparisonCode _ (readView_fits view h)).2
    change BankFits (boxCoefficientWidth B)
      (if p.bank .rankDifference = 0 then sequenceResult signCode p else p)
    split
    · exact (fixedList_bounds signCode p hp).2
    · exact hp.mono (le_listHeight 2 _)
  exact installed_fits view (h.mono ((le_listHeight 2 B).trans (le_listHeight 2 _))) hout

omit [DecidableEq R] in
theorem boxRhs_fits (view : BoxView R) {s : RegisterState R} {B : ℕ} (h : BankFits B s) :
    BankFits (boxRhsWidth B) (boxRhsResult view s) :=
  installed_fits view (h.mono (le_listHeight 1 B))
    (fixedList_bounds (BernsteinBoxFields.rhsCode .box) (readView view s) (readView_fits view h)).2

omit [DecidableEq R] in
theorem boxCoefficient_preservesOutside (view : BoxView R) (s : RegisterState R) {r : R} (h : r ∉ Set.range view) :
    (boxCoefficientResult view s).bank r = s.bank r :=
  installed_other view _ _ h

omit [DecidableEq R] in
theorem boxRhs_preservesOutside (view : BoxView R) (s : RegisterState R) {r : R} (h : r ∉ Set.range view) :
    (boxRhsResult view s).bank r = s.bank r :=
  installed_other view _ _ h

omit [DecidableEq R] in
/-- The box coefficient routine writes only the rank difference and result cells. -/
theorem boxCoefficient_retains (view : BoxView R) (s : RegisterState R) (r : BernsteinBoxFields.Register)
    (hOutput : r ≠ .output) (hDifference : r ≠ .rankDifference) :
    (boxCoefficientResult view s).bank (view r) = s.bank (view r) := by
  rw [boxCoefficientResult, installed_at]
  let original := readView view s
  let prepared := sequenceResult comparisonCode original
  have hPrep : prepared.bank r = original.bank r := by
    simp [prepared, comparisonCode, sequenceResult_bank, Instruction.execute, Function.update_of_ne, hOutput, hDifference]
  change (if prepared.bank .rankDifference = 0 then sequenceResult signCode prepared else prepared).bank r =
    original.bank r
  split
  · simpa [signCode, sequenceResult_bank, Instruction.execute, Function.update_of_ne, hOutput] using hPrep
  · exact hPrep

omit [DecidableEq R] in
theorem boxRhs_retains (view : BoxView R) (s : RegisterState R) (r : BernsteinBoxFields.Register)
    (h : r ≠ .output) : (boxRhsResult view s).bank (view r) = s.bank (view r) := by
  simp [boxRhsResult, BernsteinBoxFields.rhsCode, sequenceResult_bank, Instruction.execute, Function.update_of_ne,
    readView, h]

omit [DecidableEq R] in
/-- The actual result is the signed unit coefficient selected by the decoded box rank. -/
theorem boxCoefficient_value (view : BoxView R) (s : RegisterState R) {d n : ℕ}
    (row column : Fin ((n + 1) ^ d)) (side : Bool) (h : BoxCoefficientLoaded view s row.val column.val side) :
    (boxCoefficientResult view s).bank (boxOutput view) =
      if side then bernsteinUnitColumn (finFunctionFinEquiv.symm row) (finFunctionFinEquiv.symm column)
      else -(bernsteinUnitColumn (finFunctionFinEquiv.symm row) (finFunctionFinEquiv.symm column)) := by
  rw [boxCoefficientResult, installed_at]
  exact BernsteinBoxFields.coefficient_exact row column side (readView view s)
    h.row_eq h.column_eq h.side_eq h.one_eq h.two_eq

omit [DecidableEq R] in
theorem boxRhs_value (view : BoxView R) (s : RegisterState R) {M : ℚ} (h : BoxRhsLoaded view s M) :
    (boxRhsResult view s).bank (boxOutput view) = M + 1 := by
  rw [boxRhsResult, installed_at]
  simp [BernsteinBoxFields.rhsCode, sequenceResult_bank, Instruction.execute, AtanhOperation.eval, readView,
    h.upper_eq, h.one_eq]

omit [DecidableEq R] in
/-- The canonical coefficient word equals the actual coefficient of the padded row. -/
theorem boxCoefficient_exact (view : BoxView R) (s : RegisterState R) {k l n N J : ℕ}
    (i : Fin (paddedBernsteinRowCount k l n N J)) (row column : Fin ((n + 1) ^ ((k - 1) + (l - 1)))) (side : Bool)
    (hRow : paddedBernsteinRanksAt i = .box side row.val) (h : BoxCoefficientLoaded view s row.val column.val side)
    (hn : 2 ≤ n) (M ε : ℚ) (F : BernsteinSimplexNumerators k l N → ℚ) :
    (boxCoefficientResult view s).bank (boxOutput view) = (mkRationalBernsteinLP k l n N J hn M ε F).toEncoded.coef i column := by
  have hm := paddedBernsteinRow_of_box_rank i side row hRow
  simpa [RationalBernsteinLP.toEncoded, hm, mkRationalBernsteinLP] using boxCoefficient_value view s row column side h

omit [DecidableEq R] in
/-- Both signed box rows use the same exact right-hand side. -/
theorem boxRhs_exact (view : BoxView R) (s : RegisterState R) {k l n N J : ℕ}
    (i : Fin (paddedBernsteinRowCount k l n N J)) (row : Fin ((n + 1) ^ ((k - 1) + (l - 1)))) (side : Bool)
    (hRow : paddedBernsteinRanksAt i = .box side row.val) {M : ℚ} (h : BoxRhsLoaded view s M) (hn : 2 ≤ n)
    (ε : ℚ) (F : BernsteinSimplexNumerators k l N → ℚ) :
    (boxRhsResult view s).bank (boxOutput view) = (mkRationalBernsteinLP k l n N J hn M ε F).toEncoded.rhs i := by
  have hm := paddedBernsteinRow_of_box_rank i side row hRow
  simpa [RationalBernsteinLP.toEncoded, hm, mkRationalBernsteinLP] using boxRhs_value view s h

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFields
