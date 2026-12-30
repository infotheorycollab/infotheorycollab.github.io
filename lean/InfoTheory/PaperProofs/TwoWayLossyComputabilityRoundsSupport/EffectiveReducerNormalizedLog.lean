import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerRawLog
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerPrecisionExecution

/-! # Connect exact range reduction to the shared binary logarithm machine -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerNormalizedLog

open RationalRegisters RationalPrimitiveTemplate

abbrev Register := ReducerRawLog.Register ⊕ Unit

instance : DecidableEq Register := inferInstanceAs (DecidableEq (ReducerRawLog.Register ⊕ Unit))
abbrev rawFields : ReducerRawLog.Register ↪ Register := Function.Embedding.inl

def normalizationFields : ReducerPrecisionExecution.Position ↪ Register where
  toFun
    | .value => rawFields (ReducerRawLog.first .oddPower)
    | .count => rawFields (ReducerRawLog.ratioFields .reduction)
    | .difference => .inr ()
    | .one => rawFields (ReducerRawLog.first .one)
  inj' := by intro r s h; cases r <;> cases s <;> cases h <;> rfl

/-- Except for the arithmetic flags, the normalization stage writes the
mantissa and exponent directly into the canonical log-ratio input fields. -/
def baseBank (q : ℚ) (terms : ℕ) : Register → ℚ
  | .inl r => ReducerRawLog.inputBank q 0 terms r
  | .inr () => 0

def state (q : ℚ) (terms n : ℕ) (held : Bool → List Bool) : RegisterState Register :=
  ReducerPrecisionExecution.stateAt normalizationFields (baseBank q terms) held q n

private theorem compatible (q : ℚ) (terms n : ℕ) (held : Bool → List Bool) (r : ReducerRawLog.Register) :
    (state q terms n held).bank (rawFields r) = ReducerRawLog.inputBank (ReducerPrecisionExecution.scaled q n) n terms r := by
  rcases r with r | (r | u)
  · cases r <;> simp [state, ReducerPrecisionExecution.stateAt, ReducerPrecisionExecution.bankAt, normalizationFields,
      Function.update, baseBank, ReducerRawLog.inputBank, ReducerAtanhLoop.inputBank, ReducerRawLog.first, ReducerRawLog.ratioFields]
  · cases r <;> simp [state, ReducerPrecisionExecution.stateAt, ReducerPrecisionExecution.bankAt, normalizationFields,
      Function.update, baseBank, ReducerRawLog.inputBank, ReducerAtanhLoop.inputBank, ReducerRawLog.first, ReducerRawLog.ratioFields]
  · cases u
    simp [state, ReducerPrecisionExecution.stateAt, ReducerPrecisionExecution.bankAt, normalizationFields,
      Function.update, ReducerRawLog.inputBank, ReducerRawLog.ratioFields]

private theorem baseHeight {q : ℚ} {H terms : ℕ} (hQ : BernsteinRatHeight q H) (hTerms : terms ≤ H)
    (hH : 1 ≤ H) : ∀ r, BernsteinRatHeight (baseBank q terms r) H := by
  have hz := BernsteinRatHeight.zero.mono (Nat.zero_le H)
  have ho := BernsteinRatHeight.one.mono (Nat.zero_le H)
  have ht := (BernsteinRatHeight.natCast (B := 1) (n := 2) (by decide)).mono hH
  have hn := BernsteinRatHeight.natCast (hTerms.trans (Nat.lt_two_pow_self (n := H)).le)
  rintro (r | u)
  · rcases r with r | (r | u)
    · cases r <;> first | exact hz | exact ho | exact ht | exact hn | exact hQ
    · cases r <;> first | exact hz | exact ho | exact ht | exact hn
    · exact hz
  · exact hz

def routine (solver : KhachiyanBinarySolver) : Routine (Alphabet solver Register) :=
  (ReducerPrecisionExecution.precisionRoutine solver normalizationFields).followedBy
    (RoutineTapeEmbedding.routine (registerWiring solver rawFields) (ReducerRawLog.routine solver))

noncomputable def result (q : ℚ) (terms : ℕ) (held : Bool → List Bool) : RegisterState Register :=
  let count := binaryPrecision q
  let reduced := state q terms count held
  installed rawFields reduced.bank (ReducerRawLog.result (ReducerPrecisionExecution.scaled q count) count terms reduced.held)

/-- Rounding the two actual output registers outward gives exactly the
logarithm interval used by the entropy and reward definitions. -/
theorem roundedResult_exact (q : ℚ) (hq : 0 < q) (hOne : q ≤ 1) (bits : ℕ) (held : Bool → List Bool) :
    let terms := bits + 2
    let out := result q terms held
    ((⌊(2 : ℚ) ^ terms * out.bank (rawFields (ReducerRawLog.ratioFields .lower))⌋ : ℚ) / (2 : ℚ) ^ terms,
      (⌈(2 : ℚ) ^ terms * out.bank (rawFields (ReducerRawLog.ratioFields .upper))⌉ : ℚ) / (2 : ℚ) ^ terms) =
      (log2Lower bits q, log2Upper bits q) := by
  simpa only [result, installed_at, ReducerRawLog.result_lower, ReducerRawLog.result_upper,
    ReducerPrecisionExecution.scaled, ReducerLogRatios.result_lower, ReducerLogRatios.result_upper] using
    ReducerLogRatios.roundedResult_exact q hq hOne bits held

/-- Preparation, exact power-of-two reduction, and the raw interval are linked
through the same bit-machine fields. Width accounts for the dynamically chosen
precision counter and the normalized mantissa. -/
noncomputable def inTime (solver : KhachiyanBinarySolver) {q : ℚ} {H : ℕ} (hq : 0 < q)
    (hQ : BernsteinRatHeight q H) (hH : 1 ≤ H) (terms : ℕ) (hTerms : terms ≤ H)
    (held : Bool → List Bool) (hHeld : ∀ side, (held side).length ≤ 4 * H + 7) :
    let n := binaryPrecision q
    let B := 2 * H + 1
    (routine solver).Runs (memory solver (state q terms 0 held)) (memory solver (result q terms held))
      ((n * (3 * stepBudget solver (16 * H + 16) + 3) + 2) +
        ((ReducerAtanhPair.clockBound solver B terms + ReducerAtanhPair.clockBound solver B terms) +
          (6 * stepBudget solver (64 * (ReducerRawLog.ratioHeight B terms + 1)) + 1))) := by
  let n := binaryPrecision q
  let B := 2 * H + 1
  let reduced := state q terms n held
  let m := ReducerPrecisionExecution.scaled q n
  have hn : n ≤ H := binaryPrecision_bound hq hQ.2
  have hM : BernsteinRatHeight m B := (rescaledWord_height hQ n).mono (by dsimp [B]; omega)
  have hN : BernsteinRatHeight (n : ℚ) B :=
    (BernsteinRatHeight.natCast (hn.trans (Nat.lt_two_pow_self (n := H)).le)).mono (by dsimp [B]; omega)
  have hTwo := (BernsteinRatHeight.natCast (n := 2) (B := 1) (by decide)).mono (show 1 ≤ B by dsimp [B]; omega)
  have hBV : B ≤ ReducerAtanhLoop.visitHeight B terms := by
    have hBW : 2 * B + 3 ≤ atanhTermHeight B terms := by
      unfold atanhTermHeight
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2 * B + 3) (show 1 ≤ 2 * terms + 1 by omega)
    unfold ReducerAtanhLoop.visitHeight
    omega
  have hReduced : ∀ side, (reduced.held side).length ≤ 4 * ReducerAtanhLoop.visitHeight B terms + 7 := by
    intro side
    by_cases h : n = 0
    · have hs := hHeld side
      simp only [reduced, state, ReducerPrecisionExecution.stateAt, h, ite_true]
      have hHB : H ≤ B := by dsimp [B]; omega
      exact hs.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (hHB.trans hBV)) 7)
    · have hm : BernsteinRatHeight m (ReducerAtanhLoop.visitHeight B terms) := hM.mono hBV
      have ho : BernsteinRatHeight (1 : ℚ) (ReducerAtanhLoop.visitHeight B terms) := BernsteinRatHeight.one.mono (Nat.zero_le _)
      cases side
      · simpa [reduced, state, ReducerPrecisionExecution.stateAt, h, m, operands, encodeRational_length,
          bernsteinRatBitLength] using hm.bitLength_le
      · simpa [reduced, state, ReducerPrecisionExecution.stateAt, h, operands, encodeRational_length,
          bernsteinRatBitLength] using ho.bitLength_le
  have left := ReducerPrecisionExecution.precisionInTime solver normalizationFields (baseBank q terms) held
    hq hQ (baseHeight hQ hTerms hH) (by rfl) hHeld
  have right := registerRunFromInTime solver rawFields (ReducerRawLog.routine solver) reduced
    (ReducerRawLog.inTime solver hM hN hTwo terms reduced.held hReduced) (compatible q terms n held) rfl
  simpa only [routine, result, state, n, B, reduced, m] using Routine.followedByInTime _ _ left right

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerNormalizedLog
