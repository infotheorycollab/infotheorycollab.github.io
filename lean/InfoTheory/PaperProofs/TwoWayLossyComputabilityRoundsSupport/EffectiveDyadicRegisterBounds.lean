import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveDyadicRegisterScan

/-! # Width bounds for each register visit of the midpoint scan -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.DyadicRounding

open RationalRegisters

variable {R : Type} [DecidableEq R]

/-- Only the addressed registers and the two cached operand words enter the charge. -/
def Width {F : Type} (a : F ↪ R) (B : ℕ) (s : RegisterState R) : Prop :=
  (∀ f : F, BernsteinRatHeight (s.bank (a f)) B) ∧
    ∀ side : Bool, (s.held side).length ≤ 4 * B + 7

def ins {F : Type} (a : F ↪ R) (op : AtanhOperation) (left right destination : F) : Instruction R :=
  ⟨op, a left, a right, a destination⟩

theorem next_eq {F : Type} (a : F ↪ R) (op : AtanhOperation) (l r d : F)
    (s : RegisterState R) :
    (s.next (ins a op l r d)).bank (a d) = op.eval (s.bank (a l)) (s.bank (a r)) := by
  exact (ins a op l r d).execute_destination s.bank

theorem next_ne {F : Type} (a : F ↪ R) (op : AtanhOperation) (l r d f : F)
    (s : RegisterState R) (hf : f ≠ d) :
    (s.next (ins a op l r d)).bank (a f) = s.bank (a f) :=
  (ins a op l r d).execute_other s.bank (fun h => hf (a.injective h))

private theorem heldBound {q : ℚ} {B : ℕ} (h : BernsteinRatHeight q B) :
    (encodeRational q).length ≤ 4 * B + 7 := by
  simpa only [encodeRational_length, bernsteinRatBitLength] using h.bitLength_le

theorem width_next {F : Type} {a : F ↪ R} {B : ℕ} {s : RegisterState R}
    (h : Width a B s) (op : AtanhOperation) (l r d : F)
    (hout : BernsteinRatHeight (op.eval (s.bank (a l)) (s.bank (a r))) B) :
    Fits B (ins a op l r d) s ∧ Width a B (s.next (ins a op l r d)) := by
  refine ⟨⟨h.1 l, h.1 r, h.1 d, h.2⟩, ?_, ?_⟩
  · intro f
    by_cases hf : f = d
    · subst f
      rw [next_eq]
      exact hout
    · rw [next_ne a op l r d f s hf]
      exact h.1 f
  · intro side
    cases side
    · exact heldBound (h.1 l)
    · exact heldBound (h.1 r)

private theorem accepted_preserves (a : Field ↪ R) (s : RegisterState R) (f : Field)
    (hLower : f ≠ .lower) (hCandidate : f ≠ .candidate) (hDifference : f ≠ .difference) :
    (accepted a s).bank (a f) = s.bank (a f) := by
  have hCompare := compared_bank a s
  dsimp only at hCompare
  unfold accepted
  split
  · rw [accept_bank, Function.update_of_ne (fun h => hLower (a.injective h)), hCompare]
    rw [Function.update_of_ne (fun h => hDifference (a.injective h)),
      Function.update_of_ne (fun h => hCandidate (a.injective h))]
  · rw [hCompare, Function.update_of_ne (fun h => hDifference (a.injective h)),
      Function.update_of_ne (fun h => hCandidate (a.injective h))]

/-- The interval remains inside a fixed power-of-two range, so both the
conditional write and the temporary subtraction stay within a common width. -/
theorem digit_fits_of_model {a : Field ↪ R} {s : RegisterState R} {q : ℚ} {M n : ℕ} {lo : ℤ}
    (hModel : ScanModel a s q (n + 1) lo) (hBound : Bounded M (n + 1) lo)
    (hQ : BernsteinRatHeight q M) (hn : n ≤ M) (hWidth : Width a (2 * M + 3) s) :
    digitFits a (2 * M + 3) s ∧ Width a (2 * M + 3) (stepState a s) := by
  let B := 2 * M + 3
  let add := ins a .add .lower .step .candidate
  let sub := ins a .sub .value .candidate .difference
  let take := ins a .add .candidate .zero .lower
  let halve := ins a .div .step .two .step
  let decrement := ins a .sub .counter .one .counter
  let first := s.next add
  let comp := first.next sub
  let ready := accepted a s
  let half := ready.next halve
  have hStep : s.bank (a .step) = (2 : ℚ) ^ n := by
    rw [hModel.step, pow_succ, mul_div_cancel_right₀ _ (by norm_num : (2 : ℚ) ≠ 0)]
  have hMid : ((s.bank (a .lower)) + s.bank (a .step)) = (midpoint n lo : ℚ) := by
    rw [hModel.lower, hStep, midpoint_cast]
  have hMidHeight := midpoint_height hBound
  have hAddValue : BernsteinRatHeight (AtanhOperation.add.eval (s.bank (a .lower)) (s.bank (a .step))) B := by
    change BernsteinRatHeight (s.bank (a .lower) + s.bank (a .step)) B
    rw [hMid]
    exact hMidHeight.mono (by dsimp [B]; omega)
  have hAdd := width_next hWidth .add .lower .step .candidate hAddValue
  have hCand : first.bank (a .candidate) = (midpoint n lo : ℚ) := by
    change (s.next add).bank (a .candidate) = _
    rw [next_eq]
    exact hMid
  have hVal : first.bank (a .value) = q :=
    (next_ne a .add .lower .step .candidate .value s (by decide)).trans hModel.value
  have hSubValue : BernsteinRatHeight (AtanhOperation.sub.eval (first.bank (a .value))
      (first.bank (a .candidate))) B := by
    rw [AtanhOperation.eval, hVal, hCand]
    exact (hQ.sub hMidHeight).mono (by dsimp [B]; omega)
  have hSub := width_next hAdd.2 .sub .value .candidate .difference hSubValue
  have hCompare : compared a s = comp := rfl
  have hCompCand : comp.bank (a .candidate) = (midpoint n lo : ℚ) :=
    (next_ne a .sub .value .candidate .difference .candidate first (by decide)).trans hCand
  have hCompZero : comp.bank (a .zero) = 0 :=
    (next_ne a .sub .value .candidate .difference .zero first (by decide)).trans
      ((next_ne a .add .lower .step .candidate .zero s (by decide)).trans hModel.zero)
  have hTakeValue : BernsteinRatHeight (AtanhOperation.add.eval (comp.bank (a .candidate))
      (comp.bank (a .zero))) B := by
    simp only [AtanhOperation.eval, hCompCand, hCompZero, add_zero]
    exact hMidHeight.mono (by dsimp [B]; omega)
  have hTake := width_next hSub.2 .add .candidate .zero .lower hTakeValue
  have hReady : Width a B ready := by
    unfold ready accepted
    rw [hCompare]
    split
    · exact hTake.2
    · exact hSub.2
  have hReadyStep : ready.bank (a .step) = (2 : ℚ) ^ n :=
    (accepted_preserves a s .step (by decide) (by decide) (by decide)).trans hStep
  have hReadyTwo : ready.bank (a .two) = 2 :=
    (accepted_preserves a s .two (by decide) (by decide) (by decide)).trans hModel.two
  have hHalfValue : BernsteinRatHeight (AtanhOperation.div.eval (ready.bank (a .step))
      (ready.bank (a .two))) B := by
    rw [AtanhOperation.eval, hReadyStep, hReadyTwo]
    have hPow : BernsteinRatHeight ((2 : ℚ) ^ n) n := by
      simpa [zpow_natCast] using binaryPower_height (n : ℤ)
    have hTwo : BernsteinRatHeight (2 : ℚ) 1 := BernsteinRatHeight.natCast (by decide : 2 ≤ 2 ^ 1)
    exact (hPow.div hTwo).mono (by dsimp [B]; omega)
  have hHalf := width_next hReady .div .step .two .step hHalfValue
  have hHalfCounter : half.bank (a .counter) = ((n + 1 : ℕ) : ℚ) :=
    (next_ne a .div .step .two .step .counter ready (by decide)).trans
      ((accepted_preserves a s .counter (by decide) (by decide) (by decide)).trans hModel.counter)
  have hHalfOne : half.bank (a .one) = 1 :=
    (next_ne a .div .step .two .step .one ready (by decide)).trans
      ((accepted_preserves a s .one (by decide) (by decide) (by decide)).trans hModel.one)
  have hCountValue : BernsteinRatHeight (AtanhOperation.sub.eval (half.bank (a .counter))
      (half.bank (a .one))) B := by
    simp only [AtanhOperation.eval, hHalfCounter, hHalfOne, Nat.cast_succ, add_sub_cancel_right]
    exact (BernsteinRatHeight.natCast (Nat.lt_two_pow_self (n := n)).le).mono (by dsimp [B]; omega)
  have hCount := width_next hHalf.2 .sub .counter .one .counter hCountValue
  refine ⟨⟨⟨hAdd.1, hSub.1, trivial⟩, ?_, ⟨hHalf.1, hCount.1, trivial⟩⟩, hCount.2⟩
  intro _
  rw [hCompare]
  exact ⟨hTake.1, trivial⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.DyadicRounding
