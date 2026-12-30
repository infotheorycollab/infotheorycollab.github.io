import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveCountedRationalLoop
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerThresholdExecution

/-! # Exact timed rational atanh series on canonical registers -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerAtanhLoop

open scoped BigOperators
open RationalRegisters RationalPrimitiveTemplate

inductive Register where
  | remaining | one | two | denominator | oddPower | square | sum | term
  deriving DecidableEq

instance : Fintype Register :=
  ⟨{.remaining, .one, .two, .denominator, .oddPower, .square, .sum, .term}, by
    intro r
    cases r <;> simp⟩

/-- One visit accumulates a summand and advances the odd exponent and the loop counter. -/
def instructions : List (Instruction Register) :=
  [⟨.div, .oddPower, .denominator, .term⟩,
    ⟨.add, .sum, .term, .sum⟩,
    ⟨.mul, .oddPower, .square, .oddPower⟩,
    ⟨.add, .denominator, .two, .denominator⟩,
    ⟨.sub, .remaining, .one, .remaining⟩]

@[simp] theorem instructions_length : instructions.length = 5 := rfl

def summand (q : ℚ) (j : ℕ) : ℚ :=
  atanhArgument q ^ (2 * j + 1) / (2 * (j : ℚ) + 1)

def visited (terms remaining : ℕ) : ℕ := terms - remaining

/-- At the start of a visit the denominator and odd power match the index
of the next summand. `remaining` is the canonical unsigned loop counter. -/
def bank (q : ℚ) (terms remaining : ℕ) : Register → ℚ
  | .remaining => remaining
  | .one => 1
  | .two => 2
  | .denominator => 2 * (visited terms remaining : ℚ) + 1
  | .oddPower => atanhArgument q ^ (2 * visited terms remaining + 1)
  | .square => atanhArgument q ^ 2
  | .sum => ∑ j ∈ Finset.range (visited terms remaining), summand q j
  | .term => if remaining = terms then 0 else summand q (visited terms remaining - 1)

def state (q : ℚ) (terms remaining : ℕ) (held : Bool → List Bool) : RegisterState Register :=
  ⟨bank q terms remaining, if remaining = terms then held else
    operands (encodeRational ((remaining + 1 : ℕ) : ℚ)) (encodeRational 1)⟩

theorem state_step (q : ℚ) (terms remaining : ℕ) (held : Bool → List Bool) (h : remaining < terms) :
    sequenceResult instructions (state q terms (remaining + 1) held) = state q terms remaining held := by
  have hIndex : visited terms remaining = visited terms (remaining + 1) + 1 := by
    unfold visited
    omega
  have hNe : remaining ≠ terms := Nat.ne_of_lt h
  change RegisterState.mk _ _ = RegisterState.mk _ _
  rw [RegisterState.mk.injEq]
  constructor
  · funext r
    cases r <;> simp [state, RegisterState.next, Instruction.execute,
      Function.update, AtanhOperation.eval, bank, summand, hNe, pow_add, hIndex,
      Finset.sum_range_succ, Nat.cast_add] <;> ring
  · simp [state, RegisterState.next, Instruction.execute,
      Function.update, bank, AtanhOperation.eval, hNe]

/-- This height budget covers every visit using the sum and power formulas. -/
def visitHeight (B terms : ℕ) : ℕ :=
  2 * atanhTermHeight B terms + (terms + 1) * (atanhTermHeight B terms + 1) + 2

private theorem atanhPower_height {q : ℚ} {B terms j : ℕ} (hq : BernsteinRatHeight q B)
    (hj : j ≤ terms) : BernsteinRatHeight (atanhArgument q ^ (2 * j + 1)) (atanhTermHeight B terms) := by
  refine ((atanhArgument_height hq).pow _).mono ?_
  unfold atanhTermHeight
  rw [Nat.mul_comm (2 * j + 1) (2 * B + 2)]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem bank_height {q : ℚ} {B terms remaining : ℕ} (hq : BernsteinRatHeight q B)
    (hRem : remaining ≤ terms) : ∀ r, BernsteinRatHeight (bank q terms remaining r) (visitHeight B terms) := by
  let W := atanhTermHeight B terms
  have hJ : visited terms remaining ≤ terms := Nat.sub_le ..
  have hW : W ≤ visitHeight B terms := by unfold visitHeight; omega
  have hOdd : 2 * terms + 1 ≤ W := by
    unfold W atanhTermHeight
    simpa only [Nat.one_mul] using
      (Nat.mul_le_mul_right (2 * terms + 1) (show 1 ≤ 2 * B + 3 by omega))
  intro r
  cases r
  · exact (BernsteinRatHeight.natCast (n := remaining) (B := remaining) Nat.lt_two_pow_self.le).mono (by omega)
  · exact BernsteinRatHeight.one.mono (Nat.zero_le _)
  · exact (BernsteinRatHeight.natCast (n := 2) (B := 1) (by decide)).mono (by unfold visitHeight; omega)
  · have ht : BernsteinRatHeight ((2 * visited terms remaining + 1 : ℕ) : ℚ)
        (2 * visited terms remaining + 1) := BernsteinRatHeight.natCast Nat.lt_two_pow_self.le
    push_cast at ht
    exact ht.mono (by omega)
  · exact (atanhPower_height hq hJ).mono hW
  · have hBase : 2 * B + 3 ≤ W := by
      unfold W atanhTermHeight
      conv_lhs => rw [← Nat.mul_one (2 * B + 3)]
      exact Nat.mul_le_mul_left _ (by omega)
    refine ((atanhArgument_height hq).pow 2).mono ?_
    unfold visitHeight
    omega
  · have hb := BernsteinRatHeight.sum (Finset.range (visited terms remaining)) (summand q)
      (B := W) (fun j hj => atanhTerm_height hq ((Finset.mem_range.mp hj).le.trans hJ))
    simp only [Finset.card_range] at hb
    exact hb.mono (by
      change visited terms remaining * (W + 1) ≤ 2 * W + (terms + 1) * (W + 1) + 2
      have hm : visited terms remaining * (W + 1) ≤ (terms + 1) * (W + 1) :=
        Nat.mul_le_mul_right (W + 1) (hJ.trans (Nat.le_succ terms))
      omega)
  · change BernsteinRatHeight (if remaining = terms then 0 else summand q (visited terms remaining - 1)) _
    split
    · exact BernsteinRatHeight.zero.mono (Nat.zero_le _)
    · exact (atanhTerm_height hq (show visited terms remaining - 1 ≤ terms by omega)).mono hW

theorem held_bound {q : ℚ} {B terms remaining : ℕ} (hRem : remaining ≤ terms)
    (held : Bool → List Bool) (hHeld : ∀ side, (held side).length ≤ 4 * visitHeight B terms + 7) :
    ∀ side, ((state q terms remaining held).held side).length ≤ 4 * visitHeight B terms + 7 := by
  intro side
  by_cases h : remaining = terms
  · simpa [state, h] using hHeld side
  have hSize : remaining + 1 ≤ visitHeight B terms := by
    have hm : 2 * terms + 1 ≤ atanhTermHeight B terms := by
      unfold atanhTermHeight
      simpa only [Nat.one_mul] using
        Nat.mul_le_mul_right (2 * terms + 1) (show 1 ≤ 2 * B + 3 by omega)
    unfold visitHeight
    omega
  have hNat : BernsteinRatHeight ((remaining + 1 : ℕ) : ℚ) (visitHeight B terms) :=
    (BernsteinRatHeight.natCast (Nat.lt_two_pow_self (n := remaining + 1)).le).mono hSize
  have hOne : BernsteinRatHeight (1 : ℚ) (visitHeight B terms) := BernsteinRatHeight.one.mono (Nat.zero_le _)
  cases side
  · simpa [state, h, operands, encodeRational_length, bernsteinRatBitLength] using hNat.bitLength_le
  · simpa [state, h, operands, encodeRational_length, bernsteinRatBitLength] using hOne.bitLength_le

def seriesRoutine (solver : KhachiyanBinarySolver) : Routine (Alphabet solver Register) :=
  CountedLoop.routine (routine solver instructions) (slot .remaining) (Equiv.refl Bool)

/-- Starting at the canonical zero-sum bank, a single fixed loop calculates the
series and the next odd power. Control and register alphabets do not grow with
precision. The bound is polynomial in the truncation count and word height. -/
def seriesInTime (solver : KhachiyanBinarySolver) {q : ℚ} {B : ℕ} (hQ : BernsteinRatHeight q B)
    (terms : ℕ) (held : Bool → List Bool) (hHeld : ∀ side, (held side).length ≤ 4 * visitHeight B terms + 7) :
    let cap := 32 * (visitHeight B terms + 1)
    (seriesRoutine solver).Runs (memory solver (state q terms terms held))
      (memory solver (state q terms 0 held)) (terms * (2 + (5 * stepBudget solver cap + 1)) + 2) := by
  let cap := 32 * (visitHeight B terms + 1)
  let time := 5 * stepBudget solver cap + 1
  let stores j := memory solver (state q terms j held)
  have hWord (j : ℕ) (_hj : j ≤ terms) : stores j (slot (solver := solver) Register.remaining) =
      (encodeRational (j : ℚ)).map (Equiv.refl Bool).symm := by
    simp [stores, state, bank]
  have hRun (j : ℕ) (hj : j < terms) :
      (routine solver instructions).Runs (stores (j + 1)) (stores j) time := by
    have hPrev := Nat.succ_le_of_lt hj
    have hTrace := ReducerThresholds.shortSequenceFits instructions (state q terms (j + 1) held)
      (bank_height hQ hPrev) (held_bound hPrev held hHeld) (B := cap) (by rw [instructions_length]; rfl)
    have run := sequenceInPolynomialTime solver instructions (state q terms (j + 1) held) hTrace
    rw [state_step q terms j held hj] at run
    simpa only [instructions_length] using run
  exact CountedLoop.inTime (routine solver instructions) (slot (solver := solver) Register.remaining)
    (Equiv.refl Bool) stores (fun _ => time) terms time hWord hRun (fun _ _ => le_rfl)

/-- The two output formulas of the series stage, before the final fixed multiplication and division. -/
theorem seriesOutput (q : ℚ) (terms : ℕ) (held : Bool → List Bool) :
    2 * (state q terms 0 held).bank .sum = atanhLogLower terms q ∧
      (state q terms 0 held).bank .oddPower = atanhArgument q ^ (2 * terms + 1) := by
  simp [state, bank, visited, summand, atanhLogLower]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerAtanhLoop
