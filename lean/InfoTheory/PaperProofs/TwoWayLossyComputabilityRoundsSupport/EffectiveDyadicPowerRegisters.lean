import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveDyadicRegisterBounds
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalProductExecution

/-! # Construct a dyadic power from a canonical loaded natural exponent -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.DyadicRounding.PowerRegisters

open StateTransition Turing TimedTransducer RationalRegisters

abbrev Address := ProductTrace.Field ⊕ Bool

variable {R : Type} [DecidableEq R] [Fintype R]

abbrev product (a : Address ↪ R) : ProductTrace.Field ↪ R :=
  ⟨fun f => a (.inl f), fun _ _ h => Sum.inl.inj (a.injective h)⟩

abbrev exponent (a : Address ↪ R) : R := a (.inr false)
abbrev zero (a : Address ↪ R) : R := a (.inr true)

def setup (a : Address ↪ R) : List (Instruction R) :=
  [ins a .add (.inr false) (.inr true) (.inl .counter),
    ins a .add (.inl .one) (.inr true) (.inl .accumulator)]

def ready (a : Address ↪ R) (s : RegisterState R) : RegisterState R := sequenceResult (setup a) s

def result (a : Address ↪ R) (s : RegisterState R) (n : ℕ) : RegisterState R :=
  ProductTrace.stateAfter (ProductTrace.code (product a) .base) (ready a s) n

def Loaded (a : Address ↪ R) (s : RegisterState R) (n : ℕ) : Prop :=
  s.bank (exponent a) = (n : ℚ) ∧ s.bank (zero a) = 0 ∧
    s.bank (product a .base) = 2 ∧ s.bank (product a .one) = 1

omit [Fintype R] in
private theorem ready_bank {a : Address ↪ R} {s : RegisterState R} {n : ℕ} (h : Loaded a s n) :
    (ready a s).bank = ProductTrace.powerBank (product a) s.bank n n := by
  obtain ⟨hExp, hZero, _, hOne⟩ := h
  change s.bank (a (.inl .one)) = 1 at hOne
  simp only [ready, sequenceResult_bank, setup, List.foldl_cons, List.foldl_nil, ins, Instruction.execute,
    AtanhOperation.eval, ProductTrace.powerBank, ProductTrace.bank, Nat.sub_self, pow_zero]
  rw [hExp, hZero, add_zero]
  rw [Function.update_of_ne (a.injective.ne (by decide : (Sum.inl ProductTrace.Field.one : Address) ≠ .inl .counter)),
    Function.update_of_ne (a.injective.ne (by decide : (Sum.inr true : Address) ≠ .inl .counter)),
    hOne, hZero, add_zero]
  rw [Function.update_comm (a.injective.ne (by decide : (Sum.inl ProductTrace.Field.counter : Address) ≠ .inl .accumulator))]
  rfl

omit [Fintype R] in
private theorem setup_fits {a : Address ↪ R} {s : RegisterState R} {n B : ℕ}
    (h : Loaded a s n) (hn : n ≤ B) (hWidth : Width (Function.Embedding.refl R) B s) :
    Routine.validTrace (fun i v => v.next i) (Fits B) (setup a) s ∧
      Width (Function.Embedding.refl R) B (ready a s) := by
  obtain ⟨hnRead, hz, _, ho⟩ := h
  let first := s.next (ins a .add (.inr false) (.inr true) (.inl .counter))
  have hCount : BernsteinRatHeight (AtanhOperation.add.eval (s.bank (exponent a)) (s.bank (zero a))) B := by
    simp only [AtanhOperation.eval, hnRead, hz, add_zero]
    exact BernsteinRatHeight.natCast (hn.trans (Nat.lt_two_pow_self (n := B)).le)
  have hFirst := width_next hWidth .add (exponent a) (zero a) (product a .counter) hCount
  have hFirstOne : first.bank (product a .one) = 1 :=
    (next_ne a .add (.inr false) (.inr true) (.inl .counter) (.inl .one) s (by decide)).trans ho
  have hFirstZero : first.bank (zero a) = 0 :=
    (next_ne a .add (.inr false) (.inr true) (.inl .counter) (.inr true) s (by decide)).trans hz
  have hOne : BernsteinRatHeight
      (AtanhOperation.add.eval (first.bank (product a .one)) (first.bank (zero a))) B := by
    simp only [AtanhOperation.eval, hFirstOne, hFirstZero, add_zero]
    exact BernsteinRatHeight.one.mono (Nat.zero_le _)
  have hSecond := width_next hFirst.2 .add (product a .one) (zero a) (product a .accumulator) hOne
  exact ⟨⟨hFirst.1, hSecond.1, trivial⟩, hSecond.2⟩

omit [Fintype R] in
private theorem power_width {a : Address ↪ R} {s : RegisterState R} {B n i : ℕ}
    (h : Loaded a s n) (hn : n ≤ B) (hi : i ≤ n)
    (hWidth : Width (Function.Embedding.refl R) B s) (r : R) :
    BernsteinRatHeight (ProductTrace.powerBank (product a) s.bank n i r) B := by
  by_cases hc : r = product a .counter
  · subst r
    rw [ProductTrace.powerBank, ProductTrace.bank_counter]
    exact BernsteinRatHeight.natCast ((hi.trans hn).trans (Nat.lt_two_pow_self (n := B)).le)
  by_cases ha : r = product a .accumulator
  · subst r
    rw [ProductTrace.powerBank, ProductTrace.bank_accumulator, h.2.2.1]
    have hp : BernsteinRatHeight ((2 : ℚ) ^ (n - i)) (n - i) := by
      simpa [zpow_natCast] using binaryPower_height ((n - i : ℕ) : ℤ)
    exact hp.mono (by omega)
  rw [ProductTrace.powerBank, ProductTrace.bank_other _ _ _ _ hc ha]
  exact hWidth.1 r

theorem result_bank {a : Address ↪ R} {s : RegisterState R} {n : ℕ} (h : Loaded a s n) :
    (result a s n).bank = ProductTrace.powerBank (product a) s.bank n 0 :=
  ProductTrace.final_bank (product a) .base (ready a s) (ProductTrace.powerBank (product a) s.bank n)
    n (ready_bank h) (fun _ hi => ProductTrace.power_next (product a) s.bank h.2.2.2 hi)

theorem result_accumulator {a : Address ↪ R} {s : RegisterState R} {n : ℕ} (h : Loaded a s n) :
    (result a s n).bank (product a .accumulator) = (2 : ℚ) ^ n := by
  rw [result_bank h, ProductTrace.power_final, h.2.2.1]

theorem result_other {a : Address ↪ R} {s : RegisterState R} {n : ℕ} (h : Loaded a s n)
    {r : R} (hc : r ≠ product a .counter) (ha : r ≠ product a .accumulator) :
    (result a s n).bank r = s.bank r := by
  rw [result_bank h, ProductTrace.powerBank, ProductTrace.bank_other _ _ _ _ hc ha]

theorem result_width {a : Address ↪ R} {s : RegisterState R} {B n : ℕ}
    (h : Loaded a s n) (hn : n ≤ B) (hWidth : Width (Function.Embedding.refl R) B s) :
    Width (Function.Embedding.refl R) B (result a s n) := by
  refine ⟨?_, ?_⟩
  · intro r
    change BernsteinRatHeight ((result a s n).bank r) B
    rw [result_bank h]
    exact power_width h hn (Nat.zero_le _) hWidth r
  · cases n with
    | zero => exact (setup_fits h hn hWidth).2.2
    | succ n =>
      let f := product a
      let prior := ProductTrace.stateAfter (ProductTrace.code f .base) (ready a s) n
      have hBank : prior.bank = ProductTrace.powerBank f s.bank (n + 1) 1 :=
        ProductTrace.final_bank f .base (ready a s) (fun i => ProductTrace.powerBank f s.bank (n + 1) (i + 1))
          n (ready_bank h) (fun _ hi => ProductTrace.power_next f s.bank h.2.2.2 (by omega))
      let mul : Instruction R := ⟨.mul, f .accumulator, f .base, f .accumulator⟩
      have hCounter : (prior.next mul).bank (f .counter) = 1 := by
        change mul.execute prior.bank (f .counter) = _
        rw [mul.execute_other _ (f.injective.ne (by decide)), hBank,
          ProductTrace.powerBank, ProductTrace.bank_counter, Nat.cast_one]
      have hOne : (prior.next mul).bank (f .one) = 1 := by
        change mul.execute prior.bank (f .one) = _
        rw [mul.execute_other _ (f.injective.ne (by decide)), hBank, ProductTrace.powerBank]
        exact (ProductTrace.bank_other _ _ _ _ (f.injective.ne (by decide)) (f.injective.ne (by decide))).trans h.2.2.2
      intro side
      change (((prior.next mul).next ⟨.sub, f .counter, f .one, f .counter⟩).held side).length ≤ 4 * B + 7
      have hOneLength : (encodeRational 1).length ≤ 4 * B + 7 := by
        simpa only [encodeRational_length, bernsteinRatBitLength] using
          (BernsteinRatHeight.one.mono (Nat.zero_le B)).bitLength_le
      cases side
      · change (encodeRational ((prior.next mul).bank (f .counter))).length ≤ _
        rwa [hCounter]
      · change (encodeRational ((prior.next mul).bank (f .one))).length ≤ _
        rwa [hOne]

def routine (solver : KhachiyanBinarySolver) (a : Address ↪ R) : Routine (Alphabet solver R) :=
  (RationalRegisters.routine solver (setup a)).followedBy (ProductTrace.machineRoutine solver (product a) .base)

def budget (solver : KhachiyanBinarySolver) (B n : ℕ) : ℕ :=
  (2 * stepBudget solver B + 1) + (n * (2 + (2 * stepBudget solver (B + B + 1) + 1)) + 2)

/-- Compute the requested power using two setup instructions and one fixed count loop. -/
def inTime (solver : KhachiyanBinarySolver) {a : Address ↪ R} {s : RegisterState R} {B n : ℕ}
    (h : Loaded a s n) (hn : n ≤ B) (hWidth : Width (Function.Embedding.refl R) B s) :
    (routine solver a).Runs (memory solver s) (memory solver (result a s n)) (budget solver B n) := by
  have hSetup := setup_fits h hn hWidth
  have hRunSetup := sequenceInPolynomialTime solver (setup a) s hSetup.1
  have hRunPower := ProductTrace.machineInTime solver (product a) .base (ready a s)
    (ProductTrace.powerBank (product a) s.bank n) n B (ready_bank h)
    (fun side => (hSetup.2.2 side).trans (by omega))
    (fun _ _ => ProductTrace.bank_counter _ _ _ _)
    (fun _ hi => ProductTrace.power_next (product a) s.bank h.2.2.2 hi)
    (fun _ hi => power_width h hn hi hWidth)
  exact Routine.followedByInTime _ _ hRunSetup hRunPower

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.DyadicRounding.PowerRegisters
