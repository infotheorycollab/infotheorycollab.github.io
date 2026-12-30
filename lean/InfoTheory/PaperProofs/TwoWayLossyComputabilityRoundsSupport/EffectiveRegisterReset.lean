import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterBounds

/-! # Reset the working registers between variable-count LP field visits -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.RegisterReset

variable {R : Type} [DecidableEq R]

private def clear (zero r : R) : Instruction R := ⟨.sub, zero, zero, r⟩

/-- The first instruction refreshes the arithmetic operand tapes, including
when the list of scratch registers is empty. -/
def code (zero : R) (scratch : List R) : List (Instruction R) :=
  clear zero zero :: scratch.map (clear zero)

private theorem clear_next (zero r : R) (s : RegisterState R) (hZero : s.bank zero = 0) :
    s.next (clear zero r) = ⟨Function.update s.bank r 0, fun _ => encodeRational 0⟩ := by
  simp [RegisterState.next, clear, Instruction.execute, AtanhOperation.eval, hZero]
  congr 1
  funext side
  cases side <;> rfl

private theorem sweep (zero : R) (scratch : List R) (s : RegisterState R) (hZero : s.bank zero = 0)
    (hHeld : ∀ side, s.held side = encodeRational 0) :
    let out := scratch.foldl (fun b r => b.next (clear zero r)) s
    (∀ r, out.bank r = if r ∈ scratch then 0 else s.bank r) ∧
      (∀ side, out.held side = encodeRational 0) := by
  induction scratch generalizing s with
  | nil => simpa using hHeld
  | cons r rest ih =>
    let next := s.next (clear zero r)
    have op := clear_next zero r s hZero
    have nextZero : next.bank zero = 0 := by
      change (s.next (clear zero r)).bank zero = 0
      rw [op]
      by_cases h : zero = r <;> simp [h, hZero]
    have nextHeld (side : Bool) : next.held side = encodeRational 0 := by
      change (s.next (clear zero r)).held side = _
      rw [op]
    obtain ⟨hBank, hTapes⟩ := ih next nextZero nextHeld
    refine ⟨?_, hTapes⟩
    intro a
    change (rest.foldl (fun b r => b.next (clear zero r)) next).bank a = _
    rw [hBank]
    change (if a ∈ rest then 0 else (s.next (clear zero r)).bank a) = _
    rw [op]
    by_cases hr : a ∈ rest <;> by_cases ha : a = r <;> simp [hr, ha]

theorem output (zero : R) (scratch : List R) (s : RegisterState R) (hZero : s.bank zero = 0) :
    let out := sequenceResult (code zero scratch) s
    (∀ r, out.bank r = if r ∈ scratch then 0 else s.bank r) ∧
      (∀ side, out.held side = encodeRational 0) := by
  let next := s.next (clear zero zero)
  have op := clear_next zero zero s hZero
  have unchanged : next.bank = s.bank := by
    change (s.next (clear zero zero)).bank = _
    rw [op, ← hZero]
    apply Function.update_eq_self
  have operands (side : Bool) : next.held side = encodeRational 0 := by
    change (s.next (clear zero zero)).held side = _
    rw [op]
  have h := sweep zero scratch next (by rw [unchanged, hZero]) operands
  simp only [code, sequenceResult, List.foldl_cons, List.foldl_map]
  simpa only [unchanged] using h

/-- Each field visit can start at a common small height. The prior scratch
values affect the cleanup cost but do not carry over into the next visit. -/
theorem outputFits (zero : R) (scratch : List R) (s : RegisterState R) {B : ℕ} (hZero : s.bank zero = 0)
    (zeroFits : BernsteinRatHeight 0 B) (keepFits : ∀ r ∉ scratch, BernsteinRatHeight (s.bank r) B) :
    BankFits B (sequenceResult (code zero scratch) s) := by
  have ready := output zero scratch s hZero
  constructor
  · intro r
    rw [ready.1]
    by_cases h : r ∈ scratch
    · simpa [h] using zeroFits
    · simpa [h] using keepFits r h
  · intro side
    rw [ready.2 side]
    simpa only [encodeRational_length, bernsteinRatBitLength] using zeroFits.bitLength_le

variable [Fintype R]

def inTime (solver : KhachiyanBinarySolver) (zero : R) (scratch : List R) (s : RegisterState R) {W : ℕ}
    (fit : BankFits W s) :
    (routine solver (code zero scratch)).Runs (memory solver s) (memory solver (sequenceResult (code zero scratch) s))
      ((code zero scratch).length * stepBudget solver (listHeight (code zero scratch).length W) + 1) :=
  fixedListInTime solver (code zero scratch) s fit

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.RegisterReset
