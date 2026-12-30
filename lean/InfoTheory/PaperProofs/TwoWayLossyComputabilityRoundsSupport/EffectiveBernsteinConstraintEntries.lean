import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinCoefficientBranches
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinRhsBranches

/-! # Timed serialization of coefficient and right-hand-side entries, including inert rows -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram

open BernsteinFieldBank (dimension output columnView rowView boxView guardedRow)
open BernsteinFields
open BernsteinRowContinuation (typedMode activeMode GuardWords dispatchInTime dispatchBudget)

variable {R : Type} [DecidableEq R] [Fintype R]
variable {k l n N J : ℕ}

noncomputable def constraintCoefficientResult (e : Bank k l ↪ R) (s : RegisterState R)
    (i : Fin (paddedBernsteinRowCount k l n N J)) (c : Fin ((n + 1) ^ dimension k l)) (H K C : ℕ) : RegisterState R :=
  BernsteinRowField.result (guardedRow (core e)) i s H K fun z =>
    BernsteinRowField.selected i (coefficientResult e (finFunctionFinEquiv.symm c)
      (columnResult (columnView (core e)) z C)) z

def constraintCoefficientTime (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R) (n B H K C : ℕ) : ℕ :=
  BernsteinRowField.time solver (guardedRow (core e)) B H K
    (BernsteinUnrankExecution.budget solver (dimension k l) C + dispatchBudget (coefficientCost solver k l n C))

def constraintCoefficientWidth (e : Bank k l ↪ R) (n K C : ℕ) : ℕ :=
  max (coefficientHeight k l n C) (BernsteinRowField.width (guardedRow (core e)) K)

structure ColumnStageInputs (e : Bank k l ↪ R) (s : RegisterState R)
    (i : Fin (paddedBernsteinRowCount k l n N J)) (c : Fin ((n + 1) ^ dimension k l)) (H K C : ℕ) : Prop where
  column : (paddedBernsteinRow i).isSome →
    ColumnLoaded (columnView (core e)) (BernsteinRowField.ready (guardedRow (core e)) s H K) c C
  coefficients : let z := columnResult (columnView (core e)) (BernsteinRowField.ready (guardedRow (core e)) s H K) C
    ∀ row, paddedBernsteinRow i = some row → CoefficientInputs e z c row
  columnGuards : let z := columnResult (columnView (core e)) (BernsteinRowField.ready (guardedRow (core e)) s H K) C
    GuardWords (rowView (core e)).guard z (activeMode k l n J i.val)
  resultGuards : let z := columnResult (columnView (core e)) (BernsteinRowField.ready (guardedRow (core e)) s H K) C
    ∀ row, paddedBernsteinRow i = some row →
      GuardWords (rowView (core e)).guard (coefficientResult e (finFunctionFinEquiv.symm c) z row) (typedMode row)

/-- Column unranking uses one shared-width call and precedes the four
coefficient branches. An inert padded row writes zero without unranking. -/
noncomputable def constraintCoefficientInTime (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R)
    (s : RegisterState R) (i : Fin (paddedBernsteinRowCount k l n N J)) (c : Fin ((n + 1) ^ dimension k l))
    (hn : 2 ≤ n) (M ε : ℚ) (F : BernsteinSimplexNumerators k l N → ℚ) {B H K C : ℕ}
    (load : BernsteinRowContinuation.Loaded (rowView (core e)) s n N J i.val B H K)
    (inputs : ColumnStageInputs e s i c H K C) :
    (constraintCoefficientRoutine solver e).Runs (memory solver s) (memory solver (constraintCoefficientResult e s i c H K C))
      (constraintCoefficientTime solver e n B H K C) ×
      PLift (BankFits (constraintCoefficientWidth e n K C) (constraintCoefficientResult e s i c H K C) ∧
        (constraintCoefficientResult e s i c H K C).bank (output (core e)) =
          (mkRationalBernsteinLP k l n N J hn M ε F).toEncoded.coef i c) := by
  let a := guardedRow (core e)
  let z := BernsteinRowField.ready a s H K
  let withColumn := columnResult (columnView (core e)) z C
  let final : BernsteinLPRow k l n N J → RegisterState R := coefficientResult e (finFunctionFinEquiv.symm c) withColumn
  let accept := fun w : RegisterState R => BernsteinRowField.selected i
    (coefficientResult e (finFunctionFinEquiv.symm c) (columnResult (columnView (core e)) w C)) w
  let value := fun row => (mkRationalBernsteinLP k l n N J hn M ε F).coef row (finFunctionFinEquiv.symm c)
  have body (row : BernsteinLPRow k l n N J) (h : paddedBernsteinRow i = some row)
      (accepted : (paddedBernsteinRow i).isSome) :=
    coefficientBranchInTime solver e withColumn c row hn M ε F (column_fits (inputs.column accepted))
      (inputs.coefficients row h)
  have runValid (h : (paddedBernsteinRow i).isSome) (_ : BankFits (BernsteinRowField.width a K) z) :
      (validCoefficientRoutine solver e).Runs (memory solver z) (memory solver (accept z))
        (BernsteinUnrankExecution.budget solver (dimension k l) C + dispatchBudget (coefficientCost solver k l n C)) := by
    cases selected : paddedBernsteinRow i with
    | none => simp [selected] at h
    | some row =>
      have assigned := columnInTime solver (columnView (core e)) z (inputs.column h)
      have typed := BernsteinRowContinuation.accepted_mode i selected
      have guard : GuardWords (rowView (core e)).guard withColumn (typedMode row) := by
        rw [← typed]
        exact inputs.columnGuards
      have branch := dispatchInTime solver (rowView (core e)).guard (coefficientBody solver e)
        (coefficientCost solver k l n C) (typedMode row) withColumn (final row) guard (inputs.resultGuards row selected)
        (body row selected h).1
      simpa only [validCoefficientRoutine, accept, BernsteinRowField.selected, selected, Option.map_some, Option.getD_some]
        using Routine.followedByInTime _ _ assigned branch
  have values (row : BernsteinLPRow k l n N J) (h : paddedBernsteinRow i = some row)
      (_ : BankFits (BernsteinRowField.width a K) z) :
      (accept z).bank a.output = value row ∧ BankFits (coefficientHeight k l n C) (accept z) := by
    have accepted : (paddedBernsteinRow i).isSome := by simp [h]
    have claim := (body row h accepted).2.down
    simp only [value, accept, BernsteinRowField.selected, h, Option.map_some, Option.getD_some]
    exact ⟨claim.2, claim.1⟩
  have finalized := BernsteinRowField.inTime solver a (validCoefficientRoutine solver e) i s load accept value runValid values
  refine ⟨finalized.1, ⟨finalized.2.down.2, ?_⟩⟩
  change (BernsteinRowField.result a i s H K accept).bank a.output = _
  rw [finalized.2.down.1]
  cases h : paddedBernsteinRow i <;> simp [h, value]

noncomputable def constraintRhsResult (e : Bank k l ↪ R) (s : RegisterState R)
    (i : Fin (paddedBernsteinRowCount k l n N J)) (ix : Fin k) (iy : Fin l) (H K logWidth bits : ℕ) : RegisterState R :=
  BernsteinRowField.result (guardedRow (core e)) i s H K fun z =>
    BernsteinRowField.selected i (rhsResult e ix iy logWidth bits z) z

def constraintRhsTime (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R) (ix : Fin k) (iy : Fin l)
    (B H K logWidth bits : ℕ) : ℕ :=
  let a := guardedRow (core e)
  BernsteinRowField.time solver a B H K (dispatchBudget (rhsCost solver ix iy (BernsteinRowField.width a K) logWidth bits))

def constraintRhsWidth (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R) (ix : Fin k) (iy : Fin l)
    (K logWidth bits : ℕ) : ℕ :=
  let W := BernsteinRowField.width (guardedRow (core e)) K
  max (rhsHeight solver ix iy W logWidth bits) W

noncomputable def constraintRhsInTime [Nonempty (Fin k)] [Nonempty (Fin l)]
    (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R) (s : RegisterState R)
    (i : Fin (paddedBernsteinRowCount k l n N J)) (ix : Fin k) (iy : Fin l) (hn : 2 ≤ n) (M ε : ℚ)
    (p : Fin k × Fin l → ℚ) (dx : Fin k → Fin k → ℚ) (dy : Fin l → Fin l → ℚ) (penalty : ℚ × ℚ)
    {B H K logWidth : ℕ} (load : BernsteinRowContinuation.Loaded (rowView (core e)) s n N J i.val B H K)
    (box : BoxRhsLoaded (boxView (core e)) (BernsteinRowField.ready (guardedRow (core e)) s H K) M)
    (eps : (BernsteinRowField.ready (guardedRow (core e)) s H K).bank
      (BernsteinFieldBank.persistent (core e) .tolerance) = ε)
    (denom : (BernsteinRowField.ready (guardedRow (core e)) s H K).bank
      (BernsteinFieldBank.persistent (core e) .curvatureDenominator) = 16 * ((dimension k l : ℚ) + 1))
    (major : ∀ m, paddedBernsteinRow i = some (.inr (m, .inl ())) →
      BernsteinTerminal.GridRhsInputs (BernsteinTerminal.gridLayout (majorant e)) ix iy
        (BernsteinRowField.ready (guardedRow (core e)) s H K) m p dx dy penalty ε logWidth)
    (keep : ∀ row, paddedBernsteinRow i = some row →
      GuardWords (rowView (core e)).guard
        (rhsResult e ix iy logWidth (binaryPrecision (ε / 64))
          (BernsteinRowField.ready (guardedRow (core e)) s H K) row) (typedMode row)) :
    let bits := binaryPrecision (ε / 64)
    (constraintRhsRoutine solver e ix iy).Runs (memory solver s) (memory solver (constraintRhsResult e s i ix iy H K logWidth bits))
      (constraintRhsTime solver e ix iy B H K logWidth bits) ×
      PLift (BankFits (constraintRhsWidth solver e ix iy K logWidth bits)
        (constraintRhsResult e s i ix iy H K logWidth bits) ∧
      (constraintRhsResult e s i ix iy H K logWidth bits).bank (output (core e)) =
        (bernsteinComputedMatrix n N J hn M ε p dx dy penalty).toEncoded.rhs i) := by
  let a := guardedRow (core e)
  let z := BernsteinRowField.ready a s H K
  let bits := binaryPrecision (ε / 64)
  let clock := rhsCost solver ix iy (BernsteinRowField.width a K) logWidth bits
  let height := rhsHeight solver ix iy (BernsteinRowField.width a K) logWidth bits
  let value := (bernsteinComputedMatrix n N J hn M ε p dx dy penalty).rhs
  have branch (row : BernsteinLPRow k l n N J) (h : paddedBernsteinRow i = some row)
      (fit : BankFits (BernsteinRowField.width a K) z) :=
    rhsBranchInTime solver e ix iy z row hn M ε p dx dy penalty fit box eps denom (fun m eq => major m (h.trans (congrArg some eq)))
  let client : BernsteinRowField.Client solver a (rhsBody solver e ix iy) clock s i H K height value :=
    { output := rhsResult e ix iy logWidth bits z
      run := fun row h fit => (branch row h fit).1
      fits := fun row h fit => (branch row h fit).2.down.1
      field := fun row h fit => (branch row h fit).2.down.2
      guards := keep }
  have finalized := BernsteinRowField.dispatchRowInTime solver a (rhsBody solver e ix iy) clock s i load value client
  have destination : (BernsteinRowField.result a i s H K (fun z => BernsteinRowField.selected i client.output z)) =
      constraintRhsResult e s i ix iy H K logWidth bits := by
    unfold constraintRhsResult BernsteinRowField.result
    split <;> rfl
  have field := finalized.2.down.1
  rw [destination] at field
  refine ⟨destination ▸ finalized.1, ⟨destination ▸ finalized.2.down.2, field.trans ?_⟩⟩
  cases h : paddedBernsteinRow i <;> simp [h, value]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram
