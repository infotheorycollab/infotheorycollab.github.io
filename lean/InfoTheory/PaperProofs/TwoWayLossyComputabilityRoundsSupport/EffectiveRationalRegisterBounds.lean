import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterSequence

/-! # Polynomial bounds for fixed rational instruction lists -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters

variable {R : Type}

/-- The register values and both retained operand tapes fit a common height bound. -/
structure BankFits (B : ℕ) (s : RegisterState R) : Prop where
  values : ∀ r, BernsteinRatHeight (s.bank r) B
  held : ∀ side, (s.held side).length ≤ 4 * B + 7

theorem BankFits.loaded {B : ℕ} {bank : R → ℚ} (h : ∀ r, BernsteinRatHeight (bank r) B) :
    BankFits B (RegisterState.loaded bank) :=
  ⟨h, fun _ => Nat.zero_le _⟩

theorem BankFits.mono {B C : ℕ} {s : RegisterState R} (h : BankFits B s) (hBC : B ≤ C) :
    BankFits C s :=
  ⟨fun r => (h.values r).mono hBC, fun side => (h.held side).trans (by omega)⟩

theorem BankFits.instruction {B : ℕ} {s : RegisterState R} (h : BankFits B s) (i : Instruction R) :
    Fits B i s :=
  ⟨h.values i.left, h.values i.right, h.values i.destination, h.held⟩

variable [DecidableEq R]

theorem BankFits.next {s : RegisterState R} {B : ℕ} (h : BankFits B s) (i : Instruction R) :
    BankFits (B + B + 1) (s.next i) := by
  constructor
  · intro r
    by_cases hr : r = i.destination
    · subst r
      have hInputs : AtanhArithmeticStep.InputsFit B ⟨i.op, s.bank i.left, s.bank i.right⟩ :=
        ⟨h.values i.left, h.values i.right⟩
      simpa [RegisterState.next, AtanhArithmeticStep.value] using hInputs.value
    · simpa [RegisterState.next, i.execute_other s.bank hr] using (h.values r).mono (by omega)
  · intro side
    have hEncode (r : R) : (encodeRational (s.bank r)).length ≤ 4 * B + 7 := by
      simpa only [encodeRational_length, bernsteinRatBitLength] using (h.values r).bitLength_le
    cases side
    · exact (hEncode i.left).trans (by omega)
    · exact (hEncode i.right).trans (by omega)

/-- A linear height bound in the initial height for any fixed list length. -/
def listHeight (steps B : ℕ) : ℕ := 2 ^ steps * (B + 1)

theorem le_listHeight (steps B : ℕ) : B ≤ listHeight steps B :=
  (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))

private theorem listHeight_succ (steps B : ℕ) :
    listHeight (steps + 1) B = listHeight steps (B + B + 1) := by
  unfold listHeight
  rw [pow_succ]
  ring

/-- One initial width certificate bounds every actual incoming state of the
compiled list and its final register bank. -/
theorem fixedList_bounds (code : List (Instruction R)) (s : RegisterState R) {B : ℕ} (h : BankFits B s) :
    Routine.validTrace (fun i s => s.next i) (Fits (listHeight code.length B)) code s ∧
      BankFits (listHeight code.length B) (sequenceResult code s) := by
  induction code generalizing s B with
  | nil => exact ⟨trivial, h.mono (le_listHeight _ _)⟩
  | cons i tail ih =>
    rw [List.length_cons, listHeight_succ]
    obtain ⟨hTrace, hFinal⟩ := ih (s.next i) (h.next i)
    have hInc : B ≤ listHeight tail.length (B + B + 1) :=
      (show B ≤ B + B + 1 by omega).trans (le_listHeight _ _)
    exact ⟨⟨(h.mono hInc).instruction i, hTrace⟩, hFinal⟩

variable [Fintype R]

/-- Run a fixed code list using only the initial bank and cached-tape widths. -/
def fixedListInTime (solver : KhachiyanBinarySolver) (code : List (Instruction R))
    (s : RegisterState R) {B : ℕ} (h : BankFits B s) :
    (routine solver code).Runs (memory solver s) (memory solver (sequenceResult code s))
      (code.length * stepBudget solver (listHeight code.length B) + 1) :=
  sequenceInPolynomialTime solver code s (fixedList_bounds code s h).1

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters
