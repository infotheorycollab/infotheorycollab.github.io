import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerLogHeight
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerRegisterBounds

/-! # Width of all normalized logarithm work registers -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open RationalRegisters

namespace ReducerAtanhLoop

theorem result_bankHeight {q : ℚ} {B : ℕ} (hq : BernsteinRatHeight q B)
    (terms : ℕ) (r : Register) :
    BernsteinRatHeight ((atanhResult q terms).bank r) (32 * (visitHeight B terms + 1)) := by
  have hInitial : ∀ side, (initializedHeld side).length ≤ 4 * visitHeight B terms + 7 := by
    intro side
    have hOne := BernsteinRatHeight.one.mono (Nat.zero_le (visitHeight B terms))
    cases side <;> simpa only [initializedHeld, RationalPrimitiveTemplate.operands, encodeRational_length,
      bernsteinRatBitLength] using hOne.bitLength_le
  have h : BankFits (visitHeight B terms) (state q terms 0 initializedHeld) :=
    ⟨bank_height hq (Nat.zero_le terms), held_bound (Nat.zero_le terms) initializedHeld hInitial⟩
  change BernsteinRatHeight ((sequenceResult finish (state q terms 0 initializedHeld)).bank r) _
  have hf := (fixedList_bounds finish _ h).2.values r
  simpa only [listHeight, finish_length, show (2 : ℕ) ^ 5 = 32 by decide] using hf

end ReducerAtanhLoop

namespace ReducerRawLog

/-- The bound covers unused intermediate series registers as well as the two
selected logarithm endpoints. -/
def bankHeight (B terms : ℕ) : ℕ := 64 * (ratioHeight B terms + 1)

theorem result_bankHeight {q n : ℚ} {B : ℕ} (hq : BernsteinRatHeight q B) (hn : BernsteinRatHeight n B)
    (ht : BernsteinRatHeight 2 B) (terms : ℕ) (held : Bool → List Bool) (r : Register) :
    BernsteinRatHeight ((result q n terms held).bank r) (bankHeight B terms) := by
  let base : RegisterState Register := ⟨inputBank q n terms, held⟩
  let mid := ReducerAtanhPair.result first second base q 2 terms
  let start : RegisterState ReducerLogRatios.Register :=
    ⟨ReducerLogRatios.input n (atanhLogLower terms q) (atanhLogTail terms q)
      (atanhLogLower terms 2) (atanhLogTail terms 2), mid.held⟩
  let C := ratioHeight B terms
  have hSum {x : ℚ} (hx : BernsteinRatHeight x B) : BernsteinRatHeight (atanhLogLower terms x) C :=
    (atanhPartialSum_height hx (show terms ≤ terms by rfl)).mono (by
      have hprod := Nat.mul_le_mul_right (atanhTermHeight B terms + 1) (Nat.le_succ terms)
      change terms * (atanhTermHeight B terms + 1) ≤ (terms + 1) * (atanhTermHeight B terms + 1) at hprod
      unfold C ratioHeight ReducerAtanhLoop.visitHeight
      omega)
  have hTail {x : ℚ} (hx : BernsteinRatHeight x B) : BernsteinRatHeight (atanhLogTail terms x) C :=
    (atanhLogTail_height hx terms).mono (by unfold C ratioHeight; omega)
  have hNC : B ≤ C := by unfold C ratioHeight; omega
  have hStart : BankFits C start := by
    constructor
    · intro f
      cases f
      · exact hn.mono hNC
      · exact hSum hq
      · exact hTail hq
      · exact hSum ht
      · exact hTail ht
    · intro side
      have hCache := ReducerAtanhPair.held_after ht terms side
      change (mid.held side).length ≤ _
      exact hCache.trans (by unfold C ratioHeight; omega)
  have hMid : ∀ f, BernsteinRatHeight (mid.bank f) (bankHeight B terms) := by
    have hBound : 32 * (ReducerAtanhLoop.visitHeight B terms + 1) ≤ bankHeight B terms := by
      unfold bankHeight ratioHeight
      omega
    rintro (f | (f | ⟨⟩))
    · change BernsteinRatHeight (mid.bank (first f)) _
      rw [ReducerAtanhPair.result_first first second base q 2 terms f first_ne_second]
      exact (ReducerAtanhLoop.result_bankHeight hq terms f).mono hBound
    · change BernsteinRatHeight (mid.bank (second f)) _
      rw [ReducerAtanhPair.result_second first second base q 2 terms f]
      exact (ReducerAtanhLoop.result_bankHeight ht terms f).mono hBound
    · rw [ReducerAtanhPair.result_other first second base q 2 terms
        (by simp [first]) (by simp [second])]
      exact hn.mono (by unfold bankHeight ratioHeight; omega)
  change BernsteinRatHeight ((installed ratioFields mid.bank
    (sequenceResult ReducerLogRatios.instructions start)).bank r) _
  by_cases hr : ∃ f, ratioFields f = r
  · obtain ⟨f, rfl⟩ := hr
    rw [installed_at]
    simpa only [listHeight, ReducerLogRatios.instructions_length, bankHeight, C, show (2 : ℕ) ^ 6 = 64 by decide] using
      (fixedList_bounds ReducerLogRatios.instructions start hStart).2.values f
  · rw [installed_other _ _ _ hr]
    exact hMid r

end ReducerRawLog

namespace ReducerNormalizedLog

theorem result_bankHeight {q : ℚ} {H : ℕ} (hq : 0 < q) (hQ : BernsteinRatHeight q H)
    (terms : ℕ) (held : Bool → List Bool) (r : Register) :
    BernsteinRatHeight ((result q terms held).bank r) (ReducerRawLog.bankHeight (2 * H + 1) terms) := by
  let n := binaryPrecision q
  let B := 2 * H + 1
  have hn : n ≤ H := binaryPrecision_bound hq hQ.2
  have hM : BernsteinRatHeight (ReducerPrecisionExecution.scaled q n) B :=
    (rescaledWord_height hQ n).mono (by dsimp [B]; omega)
  have hN : BernsteinRatHeight (n : ℚ) B :=
    (BernsteinRatHeight.natCast (hn.trans (Nat.lt_two_pow_self (n := H)).le)).mono (by dsimp [B]; omega)
  have ht : BernsteinRatHeight 2 B :=
    (BernsteinRatHeight.natCast (n := 2) (B := 1) (by decide)).mono (by dsimp [B]; omega)
  rcases r with f | ⟨⟩
  · change BernsteinRatHeight ((result q terms held).bank (rawFields f)) _
    rw [result, installed_at]
    exact ReducerRawLog.result_bankHeight hM hN ht terms (state q terms n held).held f
  · unfold result
    rw [installed_other rawFields _ _ (by simp [rawFields])]
    change BernsteinRatHeight ((state q terms n held).bank (normalizationFields .difference)) _
    change BernsteinRatHeight (ReducerPrecisionExecution.bankAt normalizationFields (baseBank q terms) q n
      (normalizationFields .difference)) _
    rw [ReducerPrecisionExecution.bankAt_difference]
    exact (hM.sub BernsteinRatHeight.one).mono (by unfold ReducerRawLog.bankHeight ReducerRawLog.ratioHeight; omega)

end ReducerNormalizedLog

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
