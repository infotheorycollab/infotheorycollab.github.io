import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterControl

/-! # Bernstein products as counted rational register updates -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.ProductTrace

inductive Field where
  | accumulator | counter | base | one
  deriving DecidableEq

variable {R : Type} [DecidableEq R]

/-- The two instructions are shared by powers and factorials. The choice of
factor is fixed in the control while the counter is supplied as input. -/
def code (slot : Field ↪ R) (factor : Field) : List (Instruction R) :=
  [⟨.mul, slot .accumulator, slot factor, slot .accumulator⟩,
   ⟨.sub, slot .counter, slot .one, slot .counter⟩]

def bank (slot : Field ↪ R) (initial : R → ℚ) (remaining : ℕ) (accumulator : ℚ) : R → ℚ :=
  Function.update (Function.update initial (slot .accumulator) accumulator) (slot .counter)
    (remaining : ℚ)

@[simp] theorem bank_counter (slot : Field ↪ R) (initial : R → ℚ) (i : ℕ) (a : ℚ) :
    bank slot initial i a (slot .counter) = (i : ℚ) := by simp [bank]

@[simp] theorem bank_accumulator (slot : Field ↪ R) (initial : R → ℚ) (i : ℕ) (a : ℚ) :
    bank slot initial i a (slot .accumulator) = a := by
  simp [bank, slot.injective.ne (by decide : Field.accumulator ≠ Field.counter)]

theorem bank_other (slot : Field ↪ R) (initial : R → ℚ) (i : ℕ) (a : ℚ) {r : R}
    (hc : r ≠ slot .counter) (ha : r ≠ slot .accumulator) : bank slot initial i a r = initial r := by
  simp [bank, hc, ha]

@[simp] theorem bank_base (slot : Field ↪ R) (initial : R → ℚ) (i : ℕ) (a : ℚ) :
    bank slot initial i a (slot .base) = initial (slot .base) :=
  bank_other slot initial i a (slot.injective.ne (by decide : Field.base ≠ Field.counter))
    (slot.injective.ne (by decide : Field.base ≠ Field.accumulator))

private theorem visit (slot : Field ↪ R) (factor : Field) (initial : R → ℚ)
    (hOne : initial (slot .one) = 1) (i : ℕ) (a : ℚ) :
    (code slot factor).foldl (fun b op => op.execute b) (bank slot initial (i + 1) a) =
      bank slot initial i (a * bank slot initial (i + 1) a (slot factor)) := by
  have hc : slot .counter ≠ slot .accumulator := slot.injective.ne (by decide)
  have ho : slot .one ≠ slot .accumulator := slot.injective.ne (by decide)
  simp only [code, List.foldl_cons, List.foldl_nil, Instruction.execute, AtanhOperation.eval,
    Function.update_of_ne hc, Function.update_of_ne ho, bank]
  funext r
  by_cases hcounter : r = slot .counter
  · subst r
    simp [hOne]
  by_cases hacc : r = slot .accumulator
  · subst r
    simp [hcounter]
  · simp [hcounter, hacc]

/-- The accumulator in a run of length `n` after the counter has reached `i`. -/
def powerBank (slot : Field ↪ R) (initial : R → ℚ) (n i : ℕ) : R → ℚ :=
  bank slot initial i (initial (slot .base) ^ (n - i))

theorem power_next (slot : Field ↪ R) (initial : R → ℚ) (hOne : initial (slot .one) = 1)
    {n i : ℕ} (hi : i < n) :
    (code slot .base).foldl (fun b op => op.execute b) (powerBank slot initial n (i + 1)) =
      powerBank slot initial n i := by
  rw [powerBank, visit slot .base initial hOne, bank_base, powerBank]
  have he : n - i = n - (i + 1) + 1 := by omega
  rw [he, pow_succ]

/-- For factorials the next factor is the still-positive counter. -/
def factorialBank (slot : Field ↪ R) (initial : R → ℚ) (n i : ℕ) : R → ℚ :=
  bank slot initial i (n.descFactorial (n - i) : ℚ)

theorem factorial_next (slot : Field ↪ R) (initial : R → ℚ) (hOne : initial (slot .one) = 1)
    {n i : ℕ} (hi : i < n) :
    (code slot .counter).foldl (fun b op => op.execute b) (factorialBank slot initial n (i + 1)) =
      factorialBank slot initial n i := by
  rw [factorialBank, visit slot .counter initial hOne, bank_counter, factorialBank]
  have he : n - i = n - (i + 1) + 1 := by omega
  have hi' : n - (n - (i + 1)) = i + 1 := by omega
  rw [he, Nat.descFactorial_succ, hi', Nat.cast_mul, mul_comm]

@[simp] theorem power_final (slot : Field ↪ R) (initial : R → ℚ) (n : ℕ) :
    powerBank slot initial n 0 (slot .accumulator) = initial (slot .base) ^ n := by simp [powerBank]

@[simp] theorem factorial_final (slot : Field ↪ R) (initial : R → ℚ) (n : ℕ) :
    factorialBank slot initial n 0 (slot .accumulator) = (n.factorial : ℚ) := by
  simp [factorialBank, Nat.descFactorial_self]

theorem powerBank_height (slot : Field ↪ R) (initial : R → ℚ) {B n i : ℕ}
    (hi : i ≤ n) (hn : n ≤ 2 ^ B) (hInit : ∀ r, BernsteinRatHeight (initial r) B) (r : R) :
    BernsteinRatHeight (powerBank slot initial n i r) ((n + 1) * B) := by
  have hB : B ≤ (n + 1) * B := by rw [Nat.succ_mul]; omega
  by_cases hcounter : r = slot .counter
  · subst r
    simpa [powerBank] using (BernsteinRatHeight.natCast (hi.trans hn)).mono hB
  by_cases haccumulator : r = slot .accumulator
  · subst r
    simpa [powerBank] using ((hInit (slot .base)).pow (n - i)).mono
      (Nat.mul_le_mul_right B (by omega : n - i ≤ n + 1))
  · simpa [powerBank, bank_other slot initial i _ hcounter haccumulator] using (hInit r).mono hB

theorem factorialBank_height (slot : Field ↪ R) (initial : R → ℚ) {B n i : ℕ}
    (hi : i ≤ n) (hn : n ≤ 2 ^ B) (hInit : ∀ r, BernsteinRatHeight (initial r) B) (r : R) :
    BernsteinRatHeight (factorialBank slot initial n i r) ((n + 1) * B) := by
  have hB : B ≤ (n + 1) * B := by rw [Nat.succ_mul]; omega
  by_cases hcounter : r = slot .counter
  · subst r
    simpa [factorialBank] using (BernsteinRatHeight.natCast (hi.trans hn)).mono hB
  by_cases haccumulator : r = slot .accumulator
  · subst r
    have hsize : n.descFactorial (n - i) ≤ 2 ^ ((n + 1) * B) := calc
      n.descFactorial (n - i) ≤ n ^ (n - i) := Nat.descFactorial_le_pow n (n - i)
      _ ≤ (2 ^ B) ^ (n - i) := Nat.pow_le_pow_left hn _
      _ = 2 ^ ((n - i) * B) := by rw [← Nat.pow_mul, Nat.mul_comm B]
      _ ≤ 2 ^ ((n + 1) * B) := Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_right B (by omega))
    simpa [factorialBank] using BernsteinRatHeight.natCast hsize
  · simpa [factorialBank, bank_other slot initial i _ hcounter haccumulator] using (hInit r).mono hB

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.ProductTrace
