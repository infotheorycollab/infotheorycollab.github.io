import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinConstraintEntries
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldInputs

/-! # Assemble exact entries on the decoded branch of the flat LP selector -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram

open BernsteinFieldBank (dimension output rowView objectiveView boxView guardedRow dispatchInputWidth
  flatWidth rowWidth unrankWidth persistent)
open BernsteinFields
open BernsteinRowContinuation (GuardWords Mode typedMode)

variable {R : Type} [DecidableEq R] [Fintype R]
variable {k l n N J : ℕ}

abbrev Row (k l n N J : ℕ) := Fin (paddedBernsteinRowCount k l n N J)
abbrev Column (k l n : ℕ) := Fin ((n + 1) ^ dimension k l)

def fieldWidth (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R) (ix : Fin k) (iy : Fin l)
    (n B logWidth bits : ℕ) : ℕ :=
  max (objectiveWidth (dimension k l) n (dispatchColumnWidth e B))
    (max (constraintCoefficientWidth e n (unrankWidth B) (dispatchColumnWidth e B))
      (constraintRhsWidth solver e ix iy (unrankWidth B) logWidth bits))

noncomputable def fieldResult (e : Bank k l ↪ R) (ix : Fin k) (iy : Fin l)
    (B logWidth bits : ℕ) (w : LPFlatField.Words) (s : RegisterState R) : RegisterState R :=
  if w.tag = 0 then objectiveResult (objectiveView (core e)) s (dispatchColumnWidth e B)
  else if hr : w.row < paddedBernsteinRowCount k l n N J then
    if w.tag = 2 then constraintRhsResult e s (⟨w.row, hr⟩ : Row k l n N J) ix iy
      (rowWidth B) (unrankWidth B) logWidth bits
    else if hc : w.column < (n + 1) ^ dimension k l then
      constraintCoefficientResult e s (⟨w.row, hr⟩ : Row k l n N J) ⟨w.column, hc⟩
        (rowWidth B) (unrankWidth B) (dispatchColumnWidth e B)
    else s
  else s

def coefficientClock (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R) (n B : ℕ) : ℕ :=
  constraintCoefficientTime solver e n (dispatchInputWidth B) (rowWidth B) (unrankWidth B) (dispatchColumnWidth e B)

def rhsClock (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R) (ix : Fin k) (iy : Fin l)
    (B H bits : ℕ) : ℕ :=
  constraintRhsTime solver e ix iy (dispatchInputWidth B) (rowWidth B) (unrankWidth B) H bits

def fieldTime (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R) (ix : Fin k) (iy : Fin l)
    (n B H bits : ℕ) : ℕ :=
  LPFieldDispatch.time solver B (flatWidth B) (objectiveTime solver (dimension k l) n (dispatchColumnWidth e B))
    (coefficientClock solver e n B) (rhsClock solver e ix iy B H bits)

structure RowInputs (e : Bank k l ↪ R) (ix : Fin k) (iy : Fin l) (s : RegisterState R)
    (row : Row k l n N J) (M ε : ℚ) (p : Fin k × Fin l → ℚ)
    (dx : Fin k → Fin k → ℚ) (dy : Fin l → Fin l → ℚ) (penalties : ℚ × ℚ) (B H : ℕ) : Prop where
  box : BoxRhsLoaded (boxView (core e)) (BernsteinRowField.ready (guardedRow (core e)) s (rowWidth B) (unrankWidth B)) M
  eps : (BernsteinRowField.ready (guardedRow (core e)) s (rowWidth B) (unrankWidth B)).bank (persistent (core e) .tolerance) = ε
  denom : (BernsteinRowField.ready (guardedRow (core e)) s (rowWidth B) (unrankWidth B)).bank
    (persistent (core e) .curvatureDenominator) = 16 * ((dimension k l : ℚ) + 1)
  major : ∀ m, paddedBernsteinRow row = some (.inr (m, .inl ())) →
    BernsteinTerminal.GridRhsInputs (BernsteinTerminal.gridLayout (majorant e)) ix iy
      (BernsteinRowField.ready (guardedRow (core e)) s (rowWidth B) (unrankWidth B)) m p dx dy penalties ε H
  guards : ∀ r, paddedBernsteinRow row = some r →
    GuardWords (rowView (core e)).guard
      (rhsResult e ix iy H (binaryPrecision (ε / 64))
        (BernsteinRowField.ready (guardedRow (core e)) s (rowWidth B) (unrankWidth B)) r) (typedMode r)

structure SelectionInputs (e : Bank k l ↪ R) (ix : Fin k) (iy : Fin l) (retained : RegisterState R → Prop)
    (M ε : ℚ) (p : Fin k × Fin l → ℚ) (dx : Fin k → Fin k → ℚ) (dy : Fin l → Fin l → ℚ)
    (penalties : ℚ × ℚ) (n N J B H : ℕ) : Prop where
  words : ∀ s, retained s → FixedWords e s n N J B
  coef : ∀ s, retained s → ∀ (r : Row k l n N J) (c : Column k l n),
    BernsteinRowContinuation.Loaded (rowView (core e)) s n N J r.val (dispatchInputWidth B) (rowWidth B) (unrankWidth B) →
    s.bank ((BernsteinFieldBank.flatView (core e)).address .column) = (c.val : ℚ) →
    ColumnStageInputs e s r c (rowWidth B) (unrankWidth B) (dispatchColumnWidth e B)
  rhs : ∀ s, retained s → ∀ r : Row k l n N J,
    BernsteinRowContinuation.Loaded (rowView (core e)) s n N J r.val (dispatchInputWidth B) (rowWidth B) (unrankWidth B) →
    RowInputs e ix iy s r M ε p dx dy penalties B H
  guard : ∀ s, retained s → ∀ w, w.Within ((n + 1) ^ dimension k l) (paddedBernsteinRowCount k l n N J) →
    LPFlatField.Outputs (dispatch e).addressing s w →
    GuardWords (dispatch e).guard s (Mode.ofNumber w.tag) →
    BankFits (dispatchInputWidth B) s →
    GuardWords (dispatch e).guard (fieldResult (n := n) (N := N) (J := J) e ix iy B H
      (binaryPrecision (ε / 64)) w s) (Mode.ofNumber w.tag)

noncomputable def selector [Nonempty (Fin k)] [Nonempty (Fin l)]
    (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R) (ix : Fin k) (iy : Fin l)
    (hn : 2 ≤ n) (retained : RegisterState R → Prop)
    (M ε : ℚ) (p : Fin k × Fin l → ℚ) (dx : Fin k → Fin k → ℚ) (dy : Fin l → Fin l → ℚ)
    (penalties : ℚ × ℚ) {B H : ℕ} (inputs : SelectionInputs e ix iy retained M ε p dx dy penalties n N J B H) :
    let bits := binaryPrecision (ε / 64)
    LPFieldDispatch.Branch solver (dispatch e) (bernsteinComputedMatrix n N J hn M ε p dx dy penalties).toEncoded
      (objectiveRoutine solver (objectiveView (core e))) (constraintCoefficientRoutine solver e)
      (constraintRhsRoutine solver e ix iy) (output (core e)) retained (flatWidth B) (fieldWidth solver e ix iy n B H bits)
      (objectiveTime solver (dimension k l) n (dispatchColumnWidth e B))
      (coefficientClock solver e n B) (rhsClock solver e ix iy B H bits) := by
  let bits := binaryPrecision (ε / 64)
  let lp := (bernsteinComputedMatrix n N J hn M ε p dx dy penalties).toEncoded
  let obj := objectiveView (core e)
  let C := dispatchColumnWidth e B
  have objectiveLoad (s : RegisterState R) (c : Column k l n) (load : FixedWords e s n N J B)
      (hc : s.bank ((BernsteinFieldBank.flatView (core e)).address .column) = (c.val : ℚ))
      (fit : BankFits (dispatchInputWidth B) s) := load.objectiveLoaded c hc fit
  have coefRun (s : RegisterState R) (r : Row k l n N J) (c : Column k l n)
      (keep : retained s) (hr : s.bank ((BernsteinFieldBank.flatView (core e)).address .row) = (r.val : ℚ))
      (hc : s.bank ((BernsteinFieldBank.flatView (core e)).address .column) = (c.val : ℚ))
      (fit : BankFits (dispatchInputWidth B) s) :=
    let row := (inputs.words s keep).rowLoaded hr fit
    constraintCoefficientInTime solver e s r c hn M ε (bernsteinComputedReward p dx dy penalties ε)
      row (inputs.coef s keep r c row hc)
  have rhsRun (s : RegisterState R) (r : Row k l n N J) (keep : retained s)
      (hr : s.bank ((BernsteinFieldBank.flatView (core e)).address .row) = (r.val : ℚ))
      (fit : BankFits (dispatchInputWidth B) s) :=
    let row := (inputs.words s keep).rowLoaded hr fit
    let h := inputs.rhs s keep r row
    constraintRhsInTime solver e s r ix iy hn M ε p dx dy penalties row h.box h.eps h.denom h.major h.guards
  refine ⟨fieldResult (n := n) (N := N) (J := J) e ix iy B H bits, ?_, ?_⟩
  · rintro ⟨(_ | _ | _ | tag), r, c⟩ s bound addr guard fit keep
    · exact objectiveInTime solver obj s (objectiveLoad s ⟨c, bound⟩ (inputs.words s keep) addr.column_eq fit)
    · have run := (coefRun s ⟨r, bound.1⟩ ⟨c, bound.2⟩ keep addr.row_eq addr.column_eq fit).1
      change (constraintCoefficientRoutine solver e).Runs (memory solver s) (memory solver (fieldResult (n := n) (N := N) (J := J) e ix iy B H bits _ s))
        (coefficientClock solver e n B)
      simpa [fieldResult, coefficientClock, bound.1, bound.2] using run
    · have run := (rhsRun s ⟨r, bound.1⟩ keep addr.row_eq fit).1
      change (constraintRhsRoutine solver e ix iy).Runs (memory solver s) (memory solver (fieldResult (n := n) (N := N) (J := J) e ix iy B H bits _ s))
        (rhsClock solver e ix iy B H bits)
      simpa [fieldResult, rhsClock, bits, bound.1] using run
    · exact False.elim bound
  · rintro ⟨(_ | _ | _ | tag), r, c⟩ s bound addr guard fit keep
    · have load := objectiveLoad s ⟨c, bound⟩ (inputs.words s keep) addr.column_eq fit
      refine ⟨?_, (objective_fits solver load).mono (le_max_left _ _), inputs.guard s keep _ bound addr guard fit⟩
      change (objectiveResult obj s C).bank (output (core e)) = _
      have value := objective_exact (J := J) load hn M ε (bernsteinComputedReward (N := N) p dx dy penalties ε)
      have columnInRange : c < (n + 1) ^ ((k - 1) + (l - 1)) := bound
      simpa [LPFlatField.Words.value, lp, columnInRange, obj, C, bernsteinComputedMatrix] using value
    · have run := (coefRun s ⟨r, bound.1⟩ ⟨c, bound.2⟩ keep addr.row_eq addr.column_eq fit).2.down
      refine ⟨?_, ?_, inputs.guard s keep _ bound addr guard fit⟩
      · simpa [fieldResult, LPFlatField.Words.value, lp, bound.1, bound.2, bernsteinComputedMatrix] using run.2
      · simpa [fieldResult, fieldWidth, bound.1, bound.2] using run.1.mono ((le_max_left _ _).trans (le_max_right _ _))
    · have run := (rhsRun s ⟨r, bound.1⟩ keep addr.row_eq fit).2.down
      refine ⟨?_, ?_, inputs.guard s keep _ bound addr guard fit⟩
      · simpa [fieldResult, LPFlatField.Words.value, lp, bits, bound.1] using run.2
      · simpa [fieldResult, fieldWidth, bits, bound.1] using run.1.mono ((le_max_right _ _).trans (le_max_right _ _))
    · exact False.elim bound

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram
