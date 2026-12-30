import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerNormalizedLog

/-! # Bound the actual raw logarithm words for the initialized dyadic routine -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

namespace ReducerRawLog

private theorem lowerHeight {q : ℚ} {B : ℕ} (hq : BernsteinRatHeight q B) (terms : ℕ) :
    BernsteinRatHeight (atanhLogLower terms q) (ratioHeight B terms) :=
  (atanhPartialSum_height hq (show terms ≤ terms by rfl)).mono (by
    unfold ratioHeight ReducerAtanhLoop.visitHeight
    have hm : terms * (atanhTermHeight B terms + 1) ≤ (terms + 1) * (atanhTermHeight B terms + 1) :=
      Nat.mul_le_mul_right _ (Nat.le_succ terms)
    omega)

private theorem tailHeight {q : ℚ} {B : ℕ} (hq : BernsteinRatHeight q B) (terms : ℕ) :
    BernsteinRatHeight (atanhLogTail terms q) (ratioHeight B terms) :=
  (atanhLogTail_height hq terms).mono (by unfold ratioHeight; omega)

/-- A common polynomial height for the two exact dyadic-rounding inputs. -/
def rawHeight (B terms : ℕ) : ℕ := 4 * ratioHeight B terms + 2

theorem result_height {q n : ℚ} {B : ℕ} (hq : BernsteinRatHeight q B) (hn : BernsteinRatHeight n B)
    (h₂ : BernsteinRatHeight 2 B) (terms : ℕ) (held : Bool → List Bool) :
    BernsteinRatHeight ((result q n terms held).bank (ratioFields .lower)) (rawHeight B terms) ∧
      BernsteinRatHeight ((result q n terms held).bank (ratioFields .upper)) (rawHeight B terms) := by
  have hn' : BernsteinRatHeight n (ratioHeight B terms) := hn.mono (by unfold ratioHeight; omega)
  rw [result_lower, result_upper]
  constructor
  · exact (((lowerHeight hq terms).div ((lowerHeight h₂ terms).add (tailHeight h₂ terms))).sub hn').mono (by
      unfold rawHeight
      omega)
  · exact ((((lowerHeight hq terms).add (tailHeight hq terms)).div (lowerHeight h₂ terms)).sub hn').mono (by
      unfold rawHeight
      omega)

/-- The last raw-ratio operation retains the unshifted upper ratio and the
binary range-reduction count. Both cached words fit the rounding input budget. -/
theorem held_height {q n : ℚ} {B : ℕ} (hq : BernsteinRatHeight q B) (hn : BernsteinRatHeight n B)
    (h₂ : BernsteinRatHeight 2 B) (terms : ℕ) (held : Bool → List Bool) :
    ∀ side, ((result q n terms held).held side).length ≤ 4 * rawHeight B terms + 7 := by
  have hU : BernsteinRatHeight
      ((atanhLogLower terms q + atanhLogTail terms q) / atanhLogLower terms 2) (rawHeight B terms) :=
    (((lowerHeight hq terms).add (tailHeight hq terms)).div (lowerHeight h₂ terms)).mono (by
      unfold rawHeight
      omega)
  have hN := hn.mono (show B ≤ rawHeight B terms by unfold rawHeight ratioHeight; omega)
  intro side
  change (RationalPrimitiveTemplate.operands
    (encodeRational ((atanhLogLower terms q + atanhLogTail terms q) / atanhLogLower terms 2))
    (encodeRational n) side).length ≤ _
  cases side
  · simpa only [RationalPrimitiveTemplate.operands, encodeRational_length, bernsteinRatBitLength] using hU.bitLength_le
  · simpa only [RationalPrimitiveTemplate.operands, encodeRational_length, bernsteinRatBitLength] using hN.bitLength_le

end ReducerRawLog

namespace ReducerNormalizedLog

open RationalRegisters

/-- The actual range-reduced machine's two outputs satisfy a width polynomial
in the original rational input height and the truncation count. -/
theorem result_height {q : ℚ} {H : ℕ} (hq : 0 < q) (hQ : BernsteinRatHeight q H)
    (terms : ℕ) (held : Bool → List Bool) :
    let out := result q terms held
    let B := ReducerRawLog.rawHeight (2 * H + 1) terms
    BernsteinRatHeight (out.bank (rawFields (ReducerRawLog.ratioFields .lower))) B ∧
      BernsteinRatHeight (out.bank (rawFields (ReducerRawLog.ratioFields .upper))) B := by
  let n := binaryPrecision q
  let B := 2 * H + 1
  have hn : n ≤ H := binaryPrecision_bound hq hQ.2
  have hM : BernsteinRatHeight (ReducerPrecisionExecution.scaled q n) B :=
    (rescaledWord_height hQ n).mono (by dsimp [B]; omega)
  have hN : BernsteinRatHeight (n : ℚ) B :=
    (BernsteinRatHeight.natCast (hn.trans (Nat.lt_two_pow_self (n := H)).le)).mono (by dsimp [B]; omega)
  have hTwo := (BernsteinRatHeight.natCast (n := 2) (B := 1) (by decide)).mono (show 1 ≤ B by dsimp [B]; omega)
  have h := ReducerRawLog.result_height hM hN hTwo terms (state q terms n held).held
  simpa only [result, installed_at, n, B] using h

/-- The selected logarithm starts the outward-rounding stage with a certified
bound for the actual cached operands left by the preceding machine. -/
theorem result_held {q : ℚ} {H : ℕ} (hq : 0 < q) (hQ : BernsteinRatHeight q H)
    (terms : ℕ) (held : Bool → List Bool) :
    ∀ side, ((result q terms held).held side).length ≤ 4 * ReducerRawLog.rawHeight (2 * H + 1) terms + 7 := by
  let n := binaryPrecision q
  let B := 2 * H + 1
  have hn : n ≤ H := binaryPrecision_bound hq hQ.2
  have hM : BernsteinRatHeight (ReducerPrecisionExecution.scaled q n) B :=
    (rescaledWord_height hQ n).mono (by dsimp [B]; omega)
  have hN : BernsteinRatHeight (n : ℚ) B :=
    (BernsteinRatHeight.natCast (hn.trans (Nat.lt_two_pow_self (n := H)).le)).mono (by dsimp [B]; omega)
  have hTwo := (BernsteinRatHeight.natCast (n := 2) (B := 1) (by decide)).mono (show 1 ≤ B by dsimp [B]; omega)
  have h := ReducerRawLog.held_height hM hN hTwo terms (state q terms n held).held
  exact h

/-- Registers used to compute the canonical height word supplied to dyadic rounding. -/
inductive WidthField where
  | height | terms | one | two | three | four | five | eight | twelve | termBound | part | factor
  deriving DecidableEq

variable {R : Type} [DecidableEq R]

/-- Compute the common endpoint height from the stored input bound and the
stored series length. All arithmetic is on canonical natural rationals. -/
def widthInstructions (a : WidthField ↪ R) : List (Instruction R) :=
  [⟨.mul, a .four, a .height, a .termBound⟩,
    ⟨.add, a .termBound, a .five, a .termBound⟩,
    ⟨.mul, a .two, a .terms, a .factor⟩,
    ⟨.add, a .factor, a .one, a .factor⟩,
    ⟨.mul, a .termBound, a .factor, a .termBound⟩,
    ⟨.add, a .termBound, a .one, a .part⟩,
    ⟨.add, a .terms, a .one, a .factor⟩,
    ⟨.mul, a .part, a .factor, a .part⟩,
    ⟨.mul, a .three, a .termBound, a .termBound⟩,
    ⟨.add, a .termBound, a .part, a .termBound⟩,
    ⟨.mul, a .eight, a .height, a .part⟩,
    ⟨.add, a .part, a .twelve, a .part⟩,
    ⟨.add, a .termBound, a .part, a .termBound⟩,
    ⟨.mul, a .four, a .termBound, a .termBound⟩,
    ⟨.add, a .termBound, a .two, a .termBound⟩]

/-- The height program's output is exactly the upper bound used in `result_height`. -/
theorem widthInstructions_exact (a : WidthField ↪ R) (s : RegisterState R) (H terms : ℕ)
    (hH : s.bank (a .height) = H) (hTerms : s.bank (a .terms) = terms)
    (hOne : s.bank (a .one) = 1) (hTwo : s.bank (a .two) = 2) (hThree : s.bank (a .three) = 3)
    (hFour : s.bank (a .four) = 4) (hFive : s.bank (a .five) = 5)
    (hEight : s.bank (a .eight) = 8) (hTwelve : s.bank (a .twelve) = 12) :
    (sequenceResult (widthInstructions a) s).bank (a .termBound) =
      (ReducerRawLog.rawHeight (2 * H + 1) terms : ℕ) := by
  simp [sequenceResult_bank, widthInstructions, Instruction.execute, Function.update,
    a.apply_eq_iff_eq, AtanhOperation.eval, hH, hTerms, hOne, hTwo, hThree, hFour, hFive, hEight, hTwelve,
    ReducerRawLog.rawHeight, ReducerRawLog.ratioHeight, ReducerAtanhLoop.visitHeight, atanhTermHeight]
  ring

/-- The machine computes the width before rounding using fifteen rational calls. -/
def widthInstructionsInTime [Fintype R] (solver : KhachiyanBinarySolver) (a : WidthField ↪ R)
    (s : RegisterState R) {B : ℕ} (hBank : ∀ r, BernsteinRatHeight (s.bank r) B)
    (hHeld : ∀ side, (s.held side).length ≤ 4 * B + 7) :
    (RationalRegisters.routine solver (widthInstructions a)).Runs (memory solver s)
      (memory solver (sequenceResult (widthInstructions a) s)) (15 * stepBudget solver (32768 * (B + 1)) + 1) := by
  have hLen : (widthInstructions a).length = 15 := rfl
  have hTrace := ReducerThresholds.shortSequenceFits (widthInstructions a) s hBank hHeld
    (B := 32768 * (B + 1)) (by rw [hLen]; rfl)
  simpa only [hLen] using sequenceInPolynomialTime solver (widthInstructions a) s hTrace

end ReducerNormalizedLog
end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
