import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldProgram
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinLPComputedCertificate

/-! # Exact branch values for the rational Bernstein right-hand side -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram

open BernsteinFieldBank (dimension persistent output boxView)
open BernsteinFields
open BernsteinRowContinuation (typedMode)

variable {R : Type} [DecidableEq R] [Fintype R]
variable {k l n N J : ℕ}

noncomputable def curvatureRhsResult (e : Bank k l ↪ R) (s : RegisterState R) : RegisterState R :=
  let a := boxView (core e)
  installed a s.bank (sequenceResult (BernsteinBoxFields.rhsCode .curvature) (readView a s))

def curvatureRhsTime (solver : KhachiyanBinarySolver) (B : ℕ) : ℕ :=
  3 * stepBudget solver (listHeight 3 B) + 1

def curvatureRhsWidth (B : ℕ) : ℕ := listHeight 3 B

noncomputable def curvatureRhsInTime (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R) (s : RegisterState R)
    {B : ℕ} (fit : BankFits B s) :
    (curvatureRhsRoutine solver e).Runs (memory solver s) (memory solver (curvatureRhsResult e s)) (curvatureRhsTime solver B) ×
      PLift (BankFits (curvatureRhsWidth B) (curvatureRhsResult e s)) := by
  let a := boxView (core e)
  let code := BernsteinBoxFields.rhsCode .curvature
  have hSize : code.length = 3 := rfl
  have localFit := readView_fits a fit
  have run := viewInTime solver a _ s (BernsteinBoxFields.rhsInTime solver .curvature _ localFit)
  have cap := (fixedList_bounds code _ localFit).2
  refine ⟨?_, ⟨?_⟩⟩
  · simpa only [curvatureRhsRoutine, curvatureRhsTime, curvatureRhsResult, a, code, hSize] using run
  · exact installed_fits a (fit.mono (le_listHeight 3 B)) cap

omit [DecidableEq R] [Fintype R] in
theorem curvatureRhs_value (e : Bank k l ↪ R) (s : RegisterState R) (ε : ℚ)
    (eps : s.bank (persistent (core e) .tolerance) = ε)
    (hw : s.bank (persistent (core e) .curvatureDenominator) = 16 * ((dimension k l : ℚ) + 1)) :
    (curvatureRhsResult e s).bank (output (core e)) = -(ε / (16 * ((dimension k l : ℚ) + 1))) := by
  let a := boxView (core e)
  change (installed a s.bank (sequenceResult (BernsteinBoxFields.rhsCode .curvature) (readView a s))).bank (a .output) = _
  rw [installed_at]
  have hE : (readView a s).bank .epsilon = ε := eps
  have hD : (readView a s).bank .curvatureDenom = 16 * ((dimension k l : ℚ) + 1) := hw
  simp [BernsteinBoxFields.rhsCode, sequenceResult_bank, Instruction.execute, AtanhOperation.eval, hE, hD]

noncomputable def rhsResult (e : Bank k l ↪ R) (ix : Fin k) (iy : Fin l) (logHeight bits : ℕ)
    (s : RegisterState R) (row : BernsteinLPRow k l n N J) : RegisterState R :=
  match row with
  | .inl _ => boxRhsResult (boxView (core e)) s
  | .inr (_, .inl _) => BernsteinTerminal.gridRhsOutput (BernsteinTerminal.gridLayout (majorant e))
      (Nat.zero_lt_of_lt ix.isLt) (Nat.zero_lt_of_lt iy.isLt) s ix iy logHeight bits
  | .inr (_, .inr _) => curvatureRhsResult e s

def rhsCost (solver : KhachiyanBinarySolver) (ix : Fin k) (iy : Fin l) (B H bits : ℕ) :
    BernsteinRowContinuation.Mode → ℕ
  | .box => boxRhsTime solver B
  | .plain => BernsteinTerminal.gridRhsTime solver (Nat.zero_lt_of_lt ix.isLt) (Nat.zero_lt_of_lt iy.isLt) B H bits
  | .left => curvatureRhsTime solver B
  | .right => curvatureRhsTime solver B

def rhsHeight (solver : KhachiyanBinarySolver) (ix : Fin k) (iy : Fin l) (B H bits : ℕ) : ℕ :=
  max (boxRhsWidth B) (max (curvatureRhsWidth B)
    (BernsteinTerminal.gridRhsWidth solver (Nat.zero_lt_of_lt ix.isLt) (Nat.zero_lt_of_lt iy.isLt) B H bits))

noncomputable def rhsBranchInTime [Nonempty (Fin k)] [Nonempty (Fin l)] (solver : KhachiyanBinarySolver)
    (e : Bank k l ↪ R) (ix : Fin k) (iy : Fin l) (s : RegisterState R)
    (row : BernsteinLPRow k l n N J) (hn : 2 ≤ n) (M ε : ℚ)
    (p : Fin k × Fin l → ℚ) (dx : Fin k → Fin k → ℚ) (dy : Fin l → Fin l → ℚ) (penalty : ℚ × ℚ)
    {B H : ℕ} (fit : BankFits B s)
    (box : BoxRhsLoaded (boxView (core e)) s M)
    (hE : s.bank (persistent (core e) .tolerance) = ε)
    (hDenom : s.bank (persistent (core e) .curvatureDenominator) = 16 * ((dimension k l : ℚ) + 1))
    (major : ∀ m, row = .inr (m, .inl ()) →
      BernsteinTerminal.GridRhsInputs (BernsteinTerminal.gridLayout (majorant e)) ix iy s m p dx dy penalty ε H) :
    let bits := binaryPrecision (ε / 64)
    (rhsBody solver e ix iy (typedMode row)).Runs (memory solver s) (memory solver (rhsResult e ix iy H bits s row))
      (rhsCost solver ix iy B H bits (typedMode row)) ×
      PLift (BankFits (rhsHeight solver ix iy B H bits) (rhsResult e ix iy H bits s row) ∧
        (rhsResult e ix iy H bits s row).bank (output (core e)) =
          (bernsteinComputedMatrix n N J hn M ε p dx dy penalty).rhs row) := by
  let bits := binaryPrecision (ε / 64)
  rcases row with b | ⟨m, ⟨⟩ | (v | v)⟩
  · have run := boxRhsInTime solver (boxView (core e)) s fit
    have h := boxRhs_fits (boxView (core e)) fit
    exact ⟨run, ⟨h.mono (le_max_left _ _), boxRhs_value (boxView (core e)) s box⟩⟩
  · let a := BernsteinTerminal.gridLayout (majorant e)
    have ready := major m rfl
    have run := BernsteinTerminal.gridRhsInTime solver a (Nat.zero_lt_of_lt ix.isLt) (Nat.zero_lt_of_lt iy.isLt)
      ix iy s m p dx dy penalty ε ready.loaded fit ready.terms ready.mass ready.settings ready.finish
    refine ⟨run.1, ⟨run.2.down.1.mono ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩⟩
    have field := run.2.down.2
    have sharedOutput : a.rightHandSide.finish .output = output (core e) := rfl
    rw [sharedOutput] at field
    simpa only [rhsResult, bernsteinComputedMatrix, mkRationalBernsteinLP,
      bernsteinComputedReward, bits, a] using field
  · have run := curvatureRhsInTime solver e s fit
    exact ⟨run.1, ⟨run.2.down.mono ((le_max_left _ _).trans (le_max_right _ _)),
      curvatureRhs_value e s ε hE hDenom⟩⟩
  · have run := curvatureRhsInTime solver e s fit
    exact ⟨run.1, ⟨run.2.down.mono ((le_max_left _ _).trans (le_max_right _ _)),
      curvatureRhs_value e s ε hE hDenom⟩⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram
