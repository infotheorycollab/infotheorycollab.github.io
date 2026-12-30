import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerRoundedLog
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerEntropyAccumulate

/-! # One timed entropy contribution, including the exact zero-mass case -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerEntropyVisit

open RationalRegisters DyadicRounding TimedTransducer

variable {R : Type} [DecidableEq R] [Fintype R]

abbrev LogField := ReducerNormalizedLog.Register
abbrev WeightField := ReducerEntropyAccumulate.Field

private def positiveRoutine (solver : KhachiyanBinarySolver) (logFields : LogField ↪ R)
    (roundFields : InputField ↪ R) (weight : WeightField ↪ R) (upper : Bool) : Routine (Alphabet solver R) :=
  (ReducerRoundedLog.routine solver logFields roundFields (!upper)).followedBy
    (routine solver (ReducerEntropyAccumulate.addWeighted weight))

/-- A zero-weight contribution leaves every tape intact. A positive weight
runs the real logarithm machine, rounds outward, and updates the sum. -/
def routine (solver : KhachiyanBinarySolver) (logFields : LogField ↪ R)
    (roundFields : InputField ↪ R) (weight : WeightField ↪ R) (upper : Bool) : Routine (Alphabet solver R) :=
  PositiveGuard.routine (positiveRoutine solver logFields roundFields weight upper) (slot (weight .mass))
    (Equiv.refl Bool)

noncomputable def stateAfter (logFields : LogField ↪ R) (roundFields : InputField ↪ R)
    (weight : WeightField ↪ R) (base : RegisterState R) (H bits : ℕ) (upper : Bool) : RegisterState R :=
  let q := base.bank (weight .mass)
  if 0 < q then sequenceResult (ReducerEntropyAccumulate.addWeighted weight)
    (ReducerRoundedLog.result logFields roundFields base q H bits (!upper)) else base

/-- Ready conditions describe the actual canonical registers of the supplied
store and the initializers it feeds. -/
def Ready (logFields : LogField ↪ R) (roundFields : InputField ↪ R) (weight : WeightField ↪ R)
    (base : RegisterState R) (H bits : ℕ) (upper : Bool) : Prop :=
  let q := base.bank (weight .mass)
  let p := bits + 2
  let B := ReducerRawLog.rawHeight (2 * H + 1) p
  (∀ r, base.bank (logFields r) = (ReducerNormalizedLog.state q p 0 base.held).bank r) ∧
    LoadedInput (Function.Embedding.refl InputField)
      (ReducerRoundedLog.roundInput roundFields (ReducerRoundedLog.middle logFields base q bits))
      (ReducerRoundedLog.rawValue q bits base.held (!upper)) B p

def visitTime (solver : KhachiyanBinarySolver) (q : ℚ) (H bits B : ℕ) : ℕ :=
  let p := bits + 2
  let logHeight := ReducerRawLog.rawHeight (2 * H + 1) p
  (ReducerRoundedLog.logTime solver q H p +
    (initializationBudget solver logHeight p + roundingBudget solver (logHeight + p + 1))) +
      (3 * stepBudget solver (8 * (B + 1)) + 1) + 3

/-- Even when the source contains zero probabilities, every visit has a
polynomial bound in the prepared source widths and requested precision. -/
noncomputable def visitInTime (solver : KhachiyanBinarySolver) (logFields : LogField ↪ R)
    (roundFields : InputField ↪ R) (weight : WeightField ↪ R) (base : RegisterState R) {H B : ℕ}
    (bits : ℕ) (upper : Bool) (hH : 1 ≤ H) (hTerms : bits + 2 ≤ H)
    (hMass : BernsteinRatHeight (base.bank (weight .mass)) H)
    (hHeld : ∀ side, (base.held side).length ≤ 4 * H + 7)
    (ready : 0 < base.bank (weight .mass) → Ready logFields roundFields weight base H bits upper)
    (hStep : ∀ _ : 0 < base.bank (weight .mass),
      ∀ r, BernsteinRatHeight ((ReducerRoundedLog.result logFields roundFields base
        (base.bank (weight .mass)) H bits (!upper)).bank r) B)
    (hStepHeld : ∀ _ : 0 < base.bank (weight .mass),
      ∀ side, ((ReducerRoundedLog.result logFields roundFields base
        (base.bank (weight .mass)) H bits (!upper)).held side).length ≤ 4 * B + 7) :
    (routine solver logFields roundFields weight upper).Runs (memory solver base)
      (memory solver (stateAfter logFields roundFields weight base H bits upper))
      (visitTime solver (base.bank (weight .mass)) H bits B) := by
  let q := base.bank (weight .mass)
  let middle := ReducerRoundedLog.result logFields roundFields base q H bits (!upper)
  have run (hq : 0 < q) :=
    Routine.followedByInTime _ _
      (ReducerRoundedLog.inTime solver logFields roundFields base hq hMass hH bits hTerms (!upper)
        (ready hq).1 hHeld (ready hq).2)
      (ReducerEntropyAccumulate.weightedInTime solver weight middle (hStep hq) (hStepHeld hq))
  have word : memory solver base (slot (solver := solver) (weight .mass)) =
      (encodeRational q).map (Equiv.refl Bool).symm := by simp [q]
  have h := PositiveGuard.inTime (positiveRoutine solver logFields roundFields weight upper)
    (slot (solver := solver) (weight .mass)) (Equiv.refl Bool) word run
  dsimp only [stateAfter]
  rw [apply_ite (memory solver)]
  simpa only [routine, visitTime, q, middle] using h

omit [Fintype R] in
/-- The real machine's accumulator equals the entropy contribution used by the
numerical enclosure for both directions of outward rounding. -/
theorem visit_exact (solver : KhachiyanBinarySolver) (logFields : LogField ↪ R)
    (roundFields : InputField ↪ R) (weight : WeightField ↪ R) (base : RegisterState R) {H : ℕ}
    (bits : ℕ) (upper : Bool) (hQ : BernsteinRatHeight (base.bank (weight .mass)) H)
    (hOne : base.bank (weight .mass) ≤ 1) (hZero : base.bank (weight .zero) = 0)
    (hOut : roundFields (.inl output) = weight .logarithm)
    (hLog : ∀ f ∈ ([ReducerEntropyAccumulate.Field.mass, .zero, .sum] : List WeightField), ¬ ∃ t, logFields t = weight f)
    (hRound : ∀ f ∈ ([ReducerEntropyAccumulate.Field.mass, .zero, .sum] : List WeightField), ¬ ∃ t, roundFields t = weight f)
    (ready : 0 < base.bank (weight .mass) → Ready logFields roundFields weight base H bits upper) :
    let q := base.bank (weight .mass)
    (stateAfter logFields roundFields weight base H bits upper).bank (weight .sum) =
      base.bank (weight .sum) + (if upper then entropyTermUpper bits q else entropyTermLower bits q) := by
  let q := base.bank (weight .mass)
  by_cases hq : 0 < q
  · let mid := ReducerRoundedLog.result logFields roundFields base q H bits (!upper)
    have hKeep (f : WeightField) (hf : f ∈ ([ReducerEntropyAccumulate.Field.mass, .zero, .sum] : List WeightField)) :
        mid.bank (weight f) = base.bank (weight f) :=
      ReducerRoundedLog.result_other logFields roundFields base q H bits (!upper) (hLog f hf) (hRound f hf)
    have hMass := hKeep .mass (by decide)
    have hLogWord := ReducerRoundedLog.endpoint_output solver logFields roundFields base hq hOne hQ bits (!upper) (ready hq).2
    rw [hOut, memory_slot] at hLogWord
    have decode (x : ℚ) : decodeRational (encodeRational x) = some (x, []) := by
      simpa using decodeRational_encode x []
    have decoded := congrArg decodeRational hLogWord
    rw [decode, decode] at decoded
    have hLogValue := congrArg Prod.fst (Option.some.inj decoded)
    have hSelected : mid.bank (weight .logarithm) =
        if upper then log2Lower bits (mid.bank (weight .mass)) else log2Upper bits (mid.bank (weight .mass)) := by
      rw [hMass]
      cases upper <;> exact hLogValue
    have h := ReducerEntropyAccumulate.weightedEndpoint weight mid ((hKeep .zero (by decide)).trans hZero)
      (by rw [hMass]; exact hq) bits upper hSelected
    change (stateAfter logFields roundFields weight base H bits upper).bank (weight .sum) = _
    dsimp only [stateAfter]
    rw [ite_eq_left (show 0 < base.bank (weight .mass) from hq)]
    rw [hKeep .sum (by decide), hMass] at h
    exact h
  · have hn : base.bank (weight .mass) ≤ 0 := le_of_not_gt hq
    cases upper <;> simp [stateAfter, entropyTermUpper, entropyTermLower, hn, hq, q]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerEntropyVisit
