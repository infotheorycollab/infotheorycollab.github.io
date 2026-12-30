import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerPrecision
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerPrecisionLoop
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerThresholdExecution

/-! # Timed exact binary-precision and logarithm-normalization registers -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerPrecisionExecution

open RationalRegisters RationalPrimitiveTemplate

inductive Position where
  | value | count | difference | one
  deriving DecidableEq

variable {R : Type} [DecidableEq R]

/-- Each pass doubles the scaled rational, increments the exact counter and
recomputes the guard's rational difference from one. -/
def doublingInstructions (register : Position ↪ R) : List (Instruction R) :=
  [⟨.add, register .value, register .value, register .value⟩,
    ⟨.add, register .count, register .one, register .count⟩,
    ⟨.sub, register .value, register .one, register .difference⟩]

def scaled (q : ℚ) (n : ℕ) : ℚ :=
  q * (2 : ℚ) ^ n

private theorem scaled_succ (q : ℚ) (n : ℕ) : scaled q (n + 1) = scaled q n + scaled q n := by
  simp only [scaled, pow_succ]
  ring

/-- The other source registers stay at their original values throughout the
normalization, including the canonical one used by the body. -/
def bankAt (register : Position ↪ R) (base : R → ℚ) (q : ℚ) (n : ℕ) : R → ℚ :=
  Function.update (Function.update (Function.update base (register .value) (scaled q n))
    (register .count) (n : ℚ)) (register .difference) (scaled q n - 1)

@[simp] theorem bankAt_value (register : Position ↪ R) (base : R → ℚ) (q : ℚ) (n : ℕ) :
    bankAt register base q n (register .value) = scaled q n := by
  simp [bankAt, Function.update, register.injective.ne (by decide : Position.value ≠ .count),
    register.injective.ne (by decide : Position.value ≠ .difference)]

@[simp] theorem bankAt_count (register : Position ↪ R) (base : R → ℚ) (q : ℚ) (n : ℕ) :
    bankAt register base q n (register .count) = n := by
  simp [bankAt, Function.update, register.injective.ne (by decide : Position.count ≠ .difference)]

@[simp] theorem bankAt_difference (register : Position ↪ R) (base : R → ℚ) (q : ℚ) (n : ℕ) :
    bankAt register base q n (register .difference) = scaled q n - 1 := by
  simp [bankAt, Function.update]

@[simp] theorem bankAt_one (register : Position ↪ R) (base : R → ℚ) (q : ℚ) (n : ℕ) :
    bankAt register base q n (register .one) = base (register .one) := by
  simp [bankAt, Function.update, register.injective.ne (by decide : Position.one ≠ .value),
    register.injective.ne (by decide : Position.one ≠ .count),
    register.injective.ne (by decide : Position.one ≠ .difference)]

theorem bankAt_other (register : Position ↪ R) (base : R → ℚ) (q : ℚ) (n : ℕ) (r : R)
    (hv : r ≠ register .value) (hc : r ≠ register .count) (hd : r ≠ register .difference) :
    bankAt register base q n r = base r := by
  simp [bankAt, Function.update, hv, hc, hd]

def stateAt (register : Position ↪ R) (base : R → ℚ) (held : Bool → List Bool)
    (q : ℚ) (n : ℕ) : RegisterState R :=
  ⟨bankAt register base q n, if n = 0 then held else operands (encodeRational (scaled q n)) (encodeRational 1)⟩

theorem stateAt_next (register : Position ↪ R) (base : R → ℚ) (held : Bool → List Bool)
    (q : ℚ) (n : ℕ) (hOne : base (register .one) = 1) :
    sequenceResult (doublingInstructions register) (stateAt register base held q n) =
      stateAt register base held q (n + 1) := by
  have hvc := register.injective.ne (by decide : Position.value ≠ .count)
  have hov := register.injective.ne (by decide : Position.one ≠ .value)
  have hoc := register.injective.ne (by decide : Position.one ≠ .count)
  simp only [doublingInstructions, sequenceResult, List.foldl_cons, List.foldl_nil, RegisterState.next, stateAt,
    Instruction.execute, Function.update_of_ne hvc, Function.update_of_ne hvc.symm,
    Function.update_of_ne hov, Function.update_of_ne hoc, Function.update_self, bankAt_value,
    bankAt_count, bankAt_one, hOne, AtanhOperation.eval, Nat.add_one_ne_zero, ite_false]
  congr 1
  · funext r
    by_cases hv : r = register .value <;> by_cases hc : r = register .count <;>
      by_cases hd : r = register .difference <;>
        simp [bankAt, Function.update, hv, hc, hd, scaled_succ]
  · simp [scaled_succ]


theorem stateAt_bank_height (register : Position ↪ R) (base : R → ℚ) (held : Bool → List Bool)
    {q : ℚ} {H n : ℕ} (hQ : BernsteinRatHeight q H) (hN : n ≤ H)
    (hBase : ∀ r, BernsteinRatHeight (base r) H) :
    ∀ r, BernsteinRatHeight ((stateAt register base held q n).bank r) (2 * H + 1) := by
  have hValue : BernsteinRatHeight (scaled q n) (2 * H) :=
    (rescaledWord_height hQ n).mono (by omega)
  have hCount : BernsteinRatHeight (n : ℚ) H :=
    BernsteinRatHeight.natCast (hN.trans (Nat.lt_two_pow_self.le))
  have hOne : BernsteinRatHeight (1 : ℚ) 0 := by simp [BernsteinRatHeight]
  intro r
  change BernsteinRatHeight (bankAt register base q n r) _
  by_cases hv : r = register .value
  · subst r
    rw [bankAt_value]
    exact hValue.mono (by omega)
  by_cases hc : r = register .count
  · subst r
    rw [bankAt_count]
    exact hCount.mono (by omega)
  by_cases hd : r = register .difference
  · subst r
    rw [bankAt_difference]
    exact (hValue.sub hOne).mono (by omega)
  rw [bankAt_other register base q n r hv hc hd]
  exact (hBase r).mono (by omega)

theorem stateAt_held_bound (register : Position ↪ R) (base : R → ℚ) (held : Bool → List Bool)
    {q : ℚ} {H n : ℕ} (hQ : BernsteinRatHeight q H) (hN : n ≤ H)
    (hHeld : ∀ side, (held side).length ≤ 4 * H + 7) :
    ∀ side, ((stateAt register base held q n).held side).length ≤ 4 * (2 * H + 1) + 7 := by
  have hValue : BernsteinRatHeight (scaled q n) (2 * H + 1) :=
    (rescaledWord_height hQ n).mono (by omega)
  have hOne : BernsteinRatHeight (1 : ℚ) (2 * H + 1) :=
    (show BernsteinRatHeight (1 : ℚ) 0 by simp [BernsteinRatHeight]).mono (Nat.zero_le _)
  intro side
  by_cases hz : n = 0
  · have h := hHeld side
    simp only [stateAt, hz, ite_true]
    omega
  · cases side <;> simp only [stateAt, ite_eq_right hz, operands, encodeRational_length]
    · exact hValue.bitLength_le
    · exact hOne.bitLength_le

def precisionRoutine [Fintype R] (solver : KhachiyanBinarySolver) (register : Position ↪ R) :
    Routine (Alphabet solver R) :=
  NegativeLoop.routine (routine solver (doublingInstructions register)) (slot (register .difference))
    (Equiv.refl Bool)

/-- From a configured positive rational, compute the exact precision and
mantissa together. The tapes of every unrelated register remain available. -/
def precisionInTime [Fintype R] (solver : KhachiyanBinarySolver) (register : Position ↪ R)
    (base : R → ℚ) (held : Bool → List Bool) {q : ℚ} {H : ℕ}
    (hq : 0 < q) (hQ : BernsteinRatHeight q H)
    (hBase : ∀ r, BernsteinRatHeight (base r) H) (hOne : base (register .one) = 1)
    (hHeld : ∀ side, (held side).length ≤ 4 * H + 7) :
    let n := binaryPrecision q
    (precisionRoutine solver register).Runs (memory solver (stateAt register base held q 0))
      (memory solver (stateAt register base held q n))
      (n * (3 * stepBudget solver (16 * H + 16) + 3) + 2) := by
  let n := binaryPrecision q
  let body := routine solver (doublingInstructions register)
  let stores (j : ℕ) := memory solver (stateAt register base held q j)
  let compare (j : ℕ) := scaled q j - 1
  have hN : n ≤ H := binaryPrecision_bound hq hQ.2
  have hEncode (j : ℕ) (_hj : j ≤ n) :
      stores j (slot (solver := solver) (register .difference)) = (encodeRational (compare j)).map id := by
    change (storage solver (stateAt register base held q j) [])
      (slot (solver := solver) (register .difference)) = _
    rw [storage_slot, List.map_id]
    simp [stateAt, compare]
  have hContinue : ∀ j < n, compare j < 0 := by
    intro j hj
    exact sub_neg.mpr (lt_of_not_ge fun h => (not_le_of_gt hj) ((binaryPrecision_le_iff_scale hq j).mpr h))
  have hStop : 0 ≤ compare n := sub_nonneg.mpr ((binaryPrecision_le_iff_scale hq n).mp le_rfl)
  have hStep (j : ℕ) (hj : j < n) :
      body.Runs (stores j) (stores (j + 1)) (3 * stepBudget solver (16 * H + 16) + 1) := by
    have hJ : j ≤ H := (Nat.le_of_lt hj).trans hN
    have hTrace := ReducerThresholds.shortSequenceFits (doublingInstructions register)
      (stateAt register base held q j) (stateAt_bank_height register base held hQ hJ hBase)
      (stateAt_held_bound register base held hQ hJ hHeld)
      (show 2 ^ (doublingInstructions register).length * (2 * H + 1 + 1) ≤ 16 * H + 16 by
        simp only [doublingInstructions, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reducePow]
        omega)
    have run := sequenceInPolynomialTime solver (doublingInstructions register) (stateAt register base held q j) hTrace
    rw [stateAt_next register base held q j hOne] at run
    exact run
  have run := NegativeLoop.inTime body (slot (solver := solver) (register .difference)) (Equiv.refl Bool)
    body.initialState stores compare n (3 * stepBudget solver (16 * H + 16) + 1)
    (fun j hj => hEncode j hj) hContinue hStop hStep
  exact TimedTransducer.enlargeTime run (by
    change n * (2 + (3 * stepBudget solver (16 * H + 16) + 1)) + 2 ≤
      n * (3 * stepBudget solver (16 * H + 16) + 3) + 2
    rw [show 2 + (3 * stepBudget solver (16 * H + 16) + 1) =
      3 * stepBudget solver (16 * H + 16) + 3 by omega])

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerPrecisionExecution
