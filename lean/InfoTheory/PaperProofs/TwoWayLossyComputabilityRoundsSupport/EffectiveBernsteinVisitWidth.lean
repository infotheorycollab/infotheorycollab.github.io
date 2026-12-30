import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinVisitInputs
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerSelection

/-! # Install the exact visit width from the measured length and loaded axis counts -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram

open BernsteinFieldBank.Prefix
open TimedTransducer

def visitWidthFactor : ℕ := 2 ^ (RateEnvelopeInput.code.length + 4)

def visitWidthCoefficients (k l : ℕ) : BernsteinAffineHeight.Coefficients :=
  let c := dualWidthCoefficients k l (fieldLiteralWidth k l + 1)
  ⟨visitWidthFactor * c.left, visitWidthFactor * c.right, visitWidthFactor * (c.offset + 1)⟩

/-- The scale reserves enough space for the maximum, tolerance scaling and
both penalty operands of the already loaded visit. -/
def visitWidth (k l length scale : ℕ) : ℕ :=
  (visitWidthCoefficients k l).eval length scale

theorem visitWidth_formula (k l length scale : ℕ) :
    visitWidth k l length scale = visitWidthFactor *
      (dualSourceWidth k l (fieldLiteralWidth k l + 1) length scale + 1) := by
  simp only [visitWidth, visitWidthCoefficients, BernsteinAffineHeight.Coefficients.eval, dualSourceWidth]
  ring

theorem visitWidth_dominatesScalars (k l length scale : ℕ) :
    listHeight 1 (RateEnvelopeInput.width
      (2 * dualSourceWidth k l (fieldLiteralWidth k l + 1) length scale + 1)) ≤ visitWidth k l length scale := by
  rw [visitWidth_formula]
  simp [listHeight, RateEnvelopeInput.width, visitWidthFactor, RateEnvelopeInput.code]
  omega

private theorem visitWidth_separate (k l : ℕ) :
    (physicalHeight k l).arithmetic .output ≠ (physicalHeight k l).arithmetic .left :=
  (physicalHeight k l).arithmetic.injective.ne (by decide : BernsteinAffineHeight.Field.output ≠ .left)

noncomputable def visitWidthRoutine (solver : KhachiyanBinarySolver) (k l : ℕ) :
    Routine (Alphabet solver (PhysicalBank k l)) :=
  let a := (physicalHeight k l).arithmetic
  (BernsteinAffineHeight.routine solver a (visitWidthCoefficients k l)).followedBy
    (copyRoutine (registerCopyLayout solver (a .output) (a .left) (visitWidth_separate k l)))

def visitWidthState {k l : ℕ} (s : RegisterState (PhysicalBank k l)) : RegisterState (PhysicalBank k l) :=
  let a := (physicalHeight k l).arithmetic
  replaceRegister (BernsteinAffineHeight.result a (visitWidthCoefficients k l) s) (a .output) (a .left)

def visitWidthTime (solver : KhachiyanBinarySolver) (k l B W : ℕ) : ℕ :=
  BernsteinAffineHeight.budget solver (visitWidthCoefficients k l) B + (3 * (4 * W + 7) + 3)

private theorem visitWidth_fit {k l B length scale : ℕ} {s : RegisterState (PhysicalBank k l)}
    (loaded : BernsteinAffineHeight.Loaded (physicalHeight k l).arithmetic s length scale)
    (fit : BankFits B s) (h : B ≤ visitWidth k l length scale) :
    BankFits (visitWidth k l length scale)
      (BernsteinAffineHeight.result (physicalHeight k l).arithmetic (visitWidthCoefficients k l) s) := by
  apply BernsteinAffineHeight.result_fits_declared loaded _ fit h
  · simp [visitWidth, visitWidthCoefficients, BernsteinAffineHeight.Coefficients.eval, dualWidthCoefficients,
      visitWidthFactor, RateEnvelopeInput.code]
    omega
  · simp [visitWidth, visitWidthCoefficients, BernsteinAffineHeight.Coefficients.eval, dualWidthCoefficients,
      visitWidthFactor, RateEnvelopeInput.code]
    omega

/-- Both the natural width calculation and the final canonical copy onto the
terminal input-width register are charged to this visit. -/
noncomputable def visitWidthInTime {k l B length scale : ℕ} (solver : KhachiyanBinarySolver)
    (s : RegisterState (PhysicalBank k l))
    (loaded : BernsteinAffineHeight.Loaded (physicalHeight k l).arithmetic s length scale)
    (fit : BankFits B s) (h : B ≤ visitWidth k l length scale) :
    let W := visitWidth k l length scale
    (visitWidthRoutine solver k l).Runs (memory solver s) (memory solver (visitWidthState s))
      (visitWidthTime solver k l B W) × PLift (BankFits W (visitWidthState s) ∧
        (visitWidthState s).bank (BernsteinTerminalSetup.sourceHeight (physicalTerminal k l)) = (W : ℚ)) := by
  intro W
  let a := (physicalHeight k l).arithmetic
  let c := visitWidthCoefficients k l
  let t := BernsteinAffineHeight.result a c s
  have affine := BernsteinAffineHeight.inTime solver a c s fit
  have ready := visitWidth_fit loaded fit h
  have copied := registerCopyInTime solver (visitWidth_separate k l) t
  have hWord (r : PhysicalBank k l) : (encodeRational (t.bank r)).length ≤ 4 * W + 7 := by
    simpa only [encodeRational_length, bernsteinRatBitLength] using (ready.values r).bitLength_le
  have copyBound : (encodeRational (t.bank (a .left))).length +
      2 * (encodeRational (t.bank (a .output))).length + 3 ≤ 3 * (4 * W + 7) + 3 := by
    have len₁ := hWord (a .left)
    have len₂ := hWord (a .output)
    omega
  have exactWidth := (BernsteinAffineHeight.result_exact loaded c).height
  refine ⟨Routine.followedByInTime _ _ affine (enlargeTime copied copyBound), ⟨⟨?_, ready.held⟩, ?_⟩⟩
  · intro r
    change BernsteinRatHeight (Function.update t.bank (a .left) (t.bank (a .output)) r) W
    by_cases same : r = a .left
    · subst r
      rw [Function.update_self]
      exact ready.values (a .output)
    · rw [Function.update_of_ne same]
      exact ready.values r
  · change Function.update t.bank (a .left) (t.bank (a .output)) (a .left) = (W : ℚ)
    exact (Function.update_self _ _ _).trans exactWidth

theorem visitWidth_state_exact {k l length scale : ℕ} (s : RegisterState (PhysicalBank k l))
    (loaded : BernsteinAffineHeight.Loaded (physicalHeight k l).arithmetic s length scale) :
    (visitWidthState s).bank (BernsteinTerminalSetup.sourceHeight (physicalTerminal k l)) =
      (visitWidth k l length scale : ℚ) := by
  let a := (physicalHeight k l).arithmetic
  let c := visitWidthCoefficients k l
  let t := BernsteinAffineHeight.result a c s
  change Function.update t.bank (a .left) (t.bank (a .output)) (a .left) = (visitWidth k l length scale : ℚ)
  exact (Function.update_self _ _ _).trans (BernsteinAffineHeight.result_exact loaded c).height

theorem visitWidth_preserves {k l : ℕ} (s : RegisterState (PhysicalBank k l)) {r : PhysicalBank k l}
    (outside : r ∉ fieldHeightWrites (physicalHeight k l)) (notWidth : r ≠ BernsteinTerminalSetup.sourceHeight (physicalTerminal k l)) :
    (visitWidthState s).bank r = s.bank r := by
  let a := (physicalHeight k l).arithmetic
  let c := visitWidthCoefficients k l
  let t := BernsteinAffineHeight.result a c s
  change Function.update t.bank (a .left) (t.bank (a .output)) r = _
  have other : r ≠ a .left := notWidth
  rw [Function.update_of_ne other]
  exact BernsteinAffineHeight.result_preserves a c s (fun hm => outside (List.mem_cons_of_mem _ hm))

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram
