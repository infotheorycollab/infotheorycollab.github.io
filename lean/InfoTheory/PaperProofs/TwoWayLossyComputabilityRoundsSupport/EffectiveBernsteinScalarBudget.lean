import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinScalarControl
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterBounds

/-! # Widths of the bank and scratch words after a Bernstein product -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters

variable {R : Type} [DecidableEq R] [Fintype R]

/-- The decrement in the final nonempty iteration caches the two unit words. -/
theorem ProductTrace.finalHeld (slot : ProductTrace.Field ↪ R) (factor : ProductTrace.Field)
    (initial : RegisterState R) (expected : ℕ → R → ℚ) (n : ℕ) (start : initial.bank = expected (n + 1))
    (step : ∀ i < n + 1, (ProductTrace.code slot factor).foldl (fun b op => op.execute b)
      (expected (i + 1)) = expected i)
    (counter : expected 1 (slot .counter) = 1) (one : expected 1 (slot .one) = 1) :
    (ProductTrace.stateAfter (ProductTrace.code slot factor) initial (n + 1)).held =
      RationalPrimitiveTemplate.operands (encodeRational 1) (encodeRational 1) := by
  let previous := ProductTrace.stateAfter (ProductTrace.code slot factor) initial n
  let multiply : Instruction R := ⟨.mul, slot .accumulator, slot factor, slot .accumulator⟩
  have hBank : previous.bank = expected 1 :=
    ProductTrace.final_bank slot factor initial (fun i => expected (i + 1)) n start
      (fun i hi => step (i + 1) (Nat.succ_lt_succ hi))
  have hLeft : (previous.next multiply).bank (slot .counter) = 1 := by
    change multiply.execute previous.bank (slot .counter) = 1
    rw [multiply.execute_other _ (slot.injective.ne (by decide :
      ProductTrace.Field.counter ≠ ProductTrace.Field.accumulator)), hBank, counter]
  have hRight : (previous.next multiply).bank (slot .one) = 1 := by
    change multiply.execute previous.bank (slot .one) = 1
    rw [multiply.execute_other _ (slot.injective.ne (by decide :
      ProductTrace.Field.one ≠ ProductTrace.Field.accumulator)), hBank, one]
  change RationalPrimitiveTemplate.operands (encodeRational ((previous.next multiply).bank (slot .counter)))
    (encodeRational ((previous.next multiply).bank (slot .one))) = _
  rw [hLeft, hRight]

namespace BernsteinInstruction

omit [DecidableEq R] [Fintype R] in
private theorem cacheFits {s : RegisterState R} {B : ℕ}
    (h : s.held = RationalPrimitiveTemplate.operands (encodeRational 1) (encodeRational 1)) :
    ∀ side, (s.held side).length ≤ 4 * B + 7 := by
  intro side
  have hOne : (encodeRational 1).length ≤ 7 := by
    simpa only [encodeRational_length, bernsteinRatBitLength, Nat.mul_zero, Nat.zero_add] using
      BernsteinRatHeight.one.bitLength_le
  rw [h]
  cases side <;> simp [RationalPrimitiveTemplate.operands] <;> omega

theorem power_stateFits (slot : ProductTrace.Field ↪ R) (initial : RegisterState R)
    (values : R → ℚ) (n B : ℕ) (start : initial.bank = ProductTrace.powerBank slot values n n)
    (one : values (slot .one) = 1) (count : n ≤ 2 ^ B) (h : BankFits B initial)
    (height : ∀ r, BernsteinRatHeight (values r) B) :
    BankFits ((n + 1) * B) (ProductTrace.stateAfter (ProductTrace.code slot .base) initial n) := by
  constructor
  · rw [ProductTrace.final_bank slot .base initial (ProductTrace.powerBank slot values n) n start
      (fun _ hi => ProductTrace.power_next slot values one hi)]
    exact ProductTrace.powerBank_height slot values (Nat.zero_le n) count height
  · cases n with
    | zero => simpa [ProductTrace.stateAfter] using h.held
    | succ n =>
      apply cacheFits
      apply ProductTrace.finalHeld slot .base initial (ProductTrace.powerBank slot values (n + 1)) n start
        (fun _ hi => ProductTrace.power_next slot values one hi)
      · simp [ProductTrace.powerBank]
      · rw [ProductTrace.powerBank, ProductTrace.bank_other _ _ _ _
          (slot.injective.ne (by decide : ProductTrace.Field.one ≠ ProductTrace.Field.counter))
          (slot.injective.ne (by decide : ProductTrace.Field.one ≠ ProductTrace.Field.accumulator)), one]

theorem factorial_stateFits (slot : ProductTrace.Field ↪ R) (initial : RegisterState R)
    (values : R → ℚ) (n B : ℕ) (start : initial.bank = ProductTrace.factorialBank slot values n n)
    (one : values (slot .one) = 1) (count : n ≤ 2 ^ B) (h : BankFits B initial)
    (height : ∀ r, BernsteinRatHeight (values r) B) :
    BankFits ((n + 1) * B) (ProductTrace.stateAfter (ProductTrace.code slot .counter) initial n) := by
  constructor
  · rw [ProductTrace.final_bank slot .counter initial (ProductTrace.factorialBank slot values n) n start
      (fun _ hi => ProductTrace.factorial_next slot values one hi)]
    exact ProductTrace.factorialBank_height slot values (Nat.zero_le n) count height
  · cases n with
    | zero => simpa [ProductTrace.stateAfter] using h.held
    | succ n =>
      apply cacheFits
      apply ProductTrace.finalHeld slot .counter initial (ProductTrace.factorialBank slot values (n + 1)) n start
        (fun _ hi => ProductTrace.factorial_next slot values one hi)
      · simp [ProductTrace.factorialBank]
      · rw [ProductTrace.factorialBank, ProductTrace.bank_other _ _ _ _
          (slot.injective.ne (by decide : ProductTrace.Field.one ≠ ProductTrace.Field.counter))
          (slot.injective.ne (by decide : ProductTrace.Field.one ≠ ProductTrace.Field.accumulator)), one]

/-- Arithmetic needs no discrete guard. A product needs a canonical natural
counter and the unit value in both its accumulator and constant register. -/
def ValidControl (maxCount : ℕ) : BernsteinInstruction R → RegisterState R → Prop
  | .arithmetic _, _ => True
  | .power slot, state | .factorial slot, state =>
    ∃ n ≤ maxCount, state.bank (slot .counter) = (n : ℚ) ∧ state.bank (slot .accumulator) = 1 ∧
      state.bank (slot .one) = 1

private theorem width_gt (n B : ℕ) : B ≤ width n B := by
  have h := Nat.le_mul_of_pos_left B (by omega : 0 < n + 1)
  unfold width
  omega

omit [DecidableEq R] [Fintype R] in
private theorem fits_of_control {maxCount B : ℕ} {op : BernsteinInstruction R} {state : RegisterState R}
    (control : ValidControl maxCount op state) (fits : BankFits B state) : FitsAt maxCount B op state := by
  have product (slot : ProductTrace.Field ↪ R)
      (h : ∃ n ≤ maxCount, state.bank (slot .counter) = (n : ℚ) ∧ state.bank (slot .accumulator) = 1 ∧
        state.bank (slot .one) = 1) : ProductFits maxCount B slot state := by
    obtain ⟨n, hn, hCounter, hAcc, hOne⟩ := h
    have hNat : n ≤ 2 ^ B := by simpa [hCounter] using (fits.values (slot .counter)).1
    unfold ProductFits
    rw [counter_eq slot state hCounter]
    refine ⟨hn, hCounter, hAcc, hOne, hNat, fits.values, ?_⟩
    intro side
    have hm := width_gt n B
    unfold width at hm
    exact (fits.held side).trans (by omega)
  cases op with
  | arithmetic i => exact (fits.mono (width_gt maxCount B)).instruction i
  | power slot => exact product slot control
  | factorial slot => exact product slot control

private def grownHeight (maxCount B : ℕ) : ℕ := (maxCount + 2) * (B + 1) - 1

private theorem grownHeight_ge_add (maxCount B : ℕ) : B + B + 1 ≤ grownHeight maxCount B := by
  have h := Nat.mul_le_mul_right (B + 1) (by omega : 2 ≤ maxCount + 2)
  unfold grownHeight
  omega

private theorem grownHeight_ge_product {n maxCount B : ℕ} (hn : n ≤ maxCount) :
    (n + 1) * B ≤ grownHeight maxCount B := by
  have h : (n + 1) * B ≤ (maxCount + 1) * (B + 1) :=
    Nat.mul_le_mul (show n + 1 ≤ maxCount + 1 by omega) (Nat.le_succ B)
  unfold grownHeight
  rw [Nat.succ_mul (maxCount + 1) (B + 1)]
  omega

private theorem bank_next {maxCount B : ℕ} {op : BernsteinInstruction R} {state : RegisterState R}
    (control : ValidControl maxCount op state) (fits : BankFits B state) :
    BankFits (grownHeight maxCount B) (execute op state) := by
  cases op with
  | arithmetic i => exact (fits.next i).mono (grownHeight_ge_add _ _)
  | power slot =>
    obtain ⟨n, hn, hCounter, hAcc, one⟩ := control
    have hNat : n ≤ 2 ^ B := by simpa [hCounter] using (fits.values (slot .counter)).1
    have start : state.bank = ProductTrace.powerBank slot state.bank n n := by
      unfold ProductTrace.powerBank ProductTrace.bank
      rw [Nat.sub_self, pow_zero, ← hAcc, Function.update_eq_self, ← hCounter, Function.update_eq_self]
    simpa [execute, counter_eq slot state hCounter] using
      (power_stateFits slot state state.bank n B start one hNat fits fits.values).mono (grownHeight_ge_product hn)
  | factorial slot =>
    obtain ⟨n, hn, hCounter, hAcc, one⟩ := control
    have hNat : n ≤ 2 ^ B := by simpa [hCounter] using (fits.values (slot .counter)).1
    have start : state.bank = ProductTrace.factorialBank slot state.bank n n := by
      unfold ProductTrace.factorialBank ProductTrace.bank
      rw [Nat.sub_self, Nat.descFactorial_zero, Nat.cast_one, ← hAcc, Function.update_eq_self,
        ← hCounter, Function.update_eq_self]
    simpa [execute, counter_eq slot state hCounter] using
      (factorial_stateFits slot state state.bank n B start one hNat fits fits.values).mono (grownHeight_ge_product hn)

/-- The proof of width growth uses only the loaded bank and the canonical loop guards. -/
def scalarHeight (maxCount steps B : ℕ) : ℕ := (maxCount + 2) ^ steps * (B + 1)

private theorem scalarHeight_succ (maxCount steps B : ℕ) :
    scalarHeight maxCount (steps + 1) B = scalarHeight maxCount steps (grownHeight maxCount B) := by
  have h : 1 ≤ (maxCount + 2) * (B + 1) := Nat.succ_le_of_lt (by positivity)
  unfold scalarHeight grownHeight
  rw [Nat.sub_add_cancel h, pow_succ, Nat.mul_assoc]

private theorem le_scalarHeight (maxCount steps B : ℕ) : B ≤ scalarHeight maxCount steps B := by
  unfold scalarHeight
  exact (Nat.le_succ B).trans (Nat.le_mul_of_pos_left (B + 1) (pow_pos (by omega) steps))

theorem scalarTrace_bounds (ops : List (BernsteinInstruction R)) (state : RegisterState R)
    {maxCount B : ℕ} (start : BankFits B state) (control : Routine.validTrace execute (ValidControl maxCount) ops state) :
    Routine.validTrace execute (FitsAt maxCount (scalarHeight maxCount ops.length B)) ops state ∧
      BankFits (scalarHeight maxCount ops.length B) (ops.foldl (fun s op => execute op s) state) := by
  induction ops generalizing state B with
  | nil => exact ⟨trivial, start.mono (le_scalarHeight _ _ _)⟩
  | cons op ops ih =>
    rw [List.length_cons, scalarHeight_succ]
    obtain ⟨trace, final⟩ := ih (execute op state) (bank_next control.1 start) control.2
    have hB : B ≤ scalarHeight maxCount ops.length (grownHeight maxCount B) :=
      (show B ≤ grownHeight maxCount B from (by have h := grownHeight_ge_add maxCount B; omega)).trans
        (le_scalarHeight _ _ _)
    exact ⟨⟨fits_of_control control.1 (start.mono hB), trace⟩, final⟩

end BernsteinInstruction

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters
