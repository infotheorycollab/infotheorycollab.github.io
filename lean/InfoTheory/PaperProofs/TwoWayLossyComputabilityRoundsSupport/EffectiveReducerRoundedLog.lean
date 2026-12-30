import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerLogHeight
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveDyadicRoundingInitialization

/-! # Timed outward rounding of a physically computed base-two logarithm -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerRoundedLog

open RationalRegisters DyadicRounding

abbrev LogField := ReducerNormalizedLog.Register

/-- The entropy sum uses one outward endpoint per mass. -/
def endpointField (above : Bool) : LogField :=
  ReducerNormalizedLog.rawFields (ReducerRawLog.ratioFields (if above then .upper else .lower))

noncomputable def rawValue (q : ℚ) (bits : ℕ) (held : Bool → List Bool) (above : Bool) : ℚ :=
  (ReducerNormalizedLog.result q (bits + 2) held).bank (endpointField above)

theorem rawValue_height {q : ℚ} {H : ℕ} (hq : 0 < q) (hQ : BernsteinRatHeight q H)
    (bits : ℕ) (held : Bool → List Bool) (above : Bool) :
    BernsteinRatHeight (rawValue q bits held above) (ReducerRawLog.rawHeight (2 * H + 1) (bits + 2)) := by
  have h := ReducerNormalizedLog.result_height hq hQ (bits + 2) held
  cases above
  · exact h.1
  · exact h.2

theorem rawValue_rounded (q : ℚ) (hq : 0 < q) (hOne : q ≤ 1) (bits : ℕ)
    (held : Bool → List Bool) (above : Bool) :
    rounded above (bits + 2) (rawValue q bits held above) = if above then log2Upper bits q else log2Lower bits q := by
  have h := ReducerNormalizedLog.roundedResult_exact q hq hOne bits held
  cases above
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

variable {R : Type} [DecidableEq R] [Fintype R]

/-- Reuse the actual raw output tape as the input to the finite dyadic machine. -/
def routine (solver : KhachiyanBinarySolver) (logFields : LogField ↪ R) (roundFields : InputField ↪ R)
    (above : Bool) : Routine (Alphabet solver R) :=
  (RoutineTapeEmbedding.routine (registerWiring solver logFields) (ReducerNormalizedLog.routine solver)).followedBy
    (RoutineTapeEmbedding.routine (registerWiring solver roundFields)
      (fromInputRoutine solver (Function.Embedding.refl InputField) above))

noncomputable def middle (logFields : LogField ↪ R) (base : RegisterState R) (q : ℚ) (bits : ℕ) : RegisterState R :=
  installed logFields base.bank (ReducerNormalizedLog.result q (bits + 2) base.held)

/-- Only the dyadic stage's own registers contribute to its initialization width. -/
def roundInput (roundFields : InputField ↪ R) (base : RegisterState R) : RegisterState InputField :=
  ⟨base.bank ∘ roundFields, base.held⟩

omit [DecidableEq R] [Fintype R] in
/-- The dyadic input aliases the selected raw-log register. Its remaining
settings are already in the caller's canonical store and survive the log stage. -/
theorem ready_of_prepared (logFields : LogField ↪ R) (roundFields : InputField ↪ R)
    (base : RegisterState R) {q : ℚ} {H : ℕ} (hq : 0 < q) (hQ : BernsteinRatHeight q H)
    (bits : ℕ) (above : Bool)
    (hInput : roundFields (.inl input) = logFields (endpointField above))
    (hOther : ∀ f ≠ (Sum.inl input : InputField), ¬ ∃ r, logFields r = roundFields f)
    (hPrecision : base.bank (roundFields precisionField) = (bits + 2 : ℕ))
    (hHeight : base.bank (roundFields heightField) = (ReducerRawLog.rawHeight (2 * H + 1) (bits + 2) : ℕ))
    (hZero : base.bank (roundFields (.inl (.inl .zero))) = 0)
    (hOne : base.bank (roundFields (.inl (.inl .one))) = 1)
    (hTwo : base.bank (roundFields (.inl (.inl .two))) = 2)
    (hWidths : ∀ f ≠ (Sum.inl input : InputField), BernsteinRatHeight (base.bank (roundFields f))
      (ReducerRawLog.rawHeight (2 * H + 1) (bits + 2) + (bits + 2) + 1)) :
    LoadedInput (Function.Embedding.refl InputField) (roundInput roundFields (middle logFields base q bits))
      (rawValue q bits base.held above) (ReducerRawLog.rawHeight (2 * H + 1) (bits + 2)) (bits + 2) := by
  let p := bits + 2
  let B := ReducerRawLog.rawHeight (2 * H + 1) p
  let m := middle logFields base q bits
  let s := roundInput roundFields m
  have eqInput : s.bank (.inl input) = rawValue q bits base.held above := by
    change m.bank (roundFields (.inl input)) = _
    rw [hInput]
    exact installed_at _ _ _ _
  have preserve (f : InputField) (h : f ≠ .inl input) : s.bank f = base.bank (roundFields f) :=
    installed_other _ _ _ (hOther f h)
  refine ⟨eqInput, (preserve precisionField (by decide)).trans hPrecision,
    (preserve heightField (by decide)).trans hHeight, (preserve (.inl (.inl .zero)) (by decide)).trans hZero,
    (preserve (.inl (.inl .one)) (by decide)).trans hOne, (preserve (.inl (.inl .two)) (by decide)).trans hTwo, ?_⟩
  constructor
  · intro f
    change BernsteinRatHeight (s.bank f) (B + p + 1)
    by_cases h : f = .inl input
    · rw [h, eqInput]
      exact (rawValue_height hq hQ bits base.held above).mono (by change B ≤ B + p + 1; omega)
    · rw [preserve f h]
      exact hWidths f h
  · intro side
    have h := ReducerNormalizedLog.result_held hq hQ p base.held side
    change ((ReducerNormalizedLog.result q p base.held).held side).length ≤ 4 * (B + p + 1) + 7
    exact h.trans (by change 4 * B + 7 ≤ 4 * (B + p + 1) + 7; omega)

noncomputable def result (logFields : LogField ↪ R) (roundFields : InputField ↪ R) (base : RegisterState R)
    (q : ℚ) (H bits : ℕ) (above : Bool) : RegisterState R :=
  let p := bits + 2
  let B := ReducerRawLog.rawHeight (2 * H + 1) p
  let state := middle logFields base q bits
  let a := Function.Embedding.refl InputField
  installed roundFields state.bank (finished (roundingFields a) above (B + p + 1)
    (initialized a (roundInput roundFields state) B p))

/-- Steps of range reduction, both atanh expansions, and the exact raw ratios. -/
def logTime (solver : KhachiyanBinarySolver) (q : ℚ) (H p : ℕ) : ℕ :=
  let B := 2 * H + 1
  (binaryPrecision q * (3 * stepBudget solver (16 * H + 16) + 3) + 2) +
    ((ReducerAtanhPair.clockBound solver B p + ReducerAtanhPair.clockBound solver B p) +
      (6 * stepBudget solver (64 * (ReducerRawLog.ratioHeight B p + 1)) + 1))

/-- The loaded precision and height supply the dyadic initializer. This run
performs range reduction, both expansions, exact ratios, and outward rounding
in one finite machine using the shared arithmetic tapes. -/
noncomputable def inTime (solver : KhachiyanBinarySolver) (logFields : LogField ↪ R) (roundFields : InputField ↪ R)
    (base : RegisterState R) {q : ℚ} {H : ℕ} (hq : 0 < q) (hQ : BernsteinRatHeight q H) (hH : 1 ≤ H)
    (bits : ℕ) (hTerms : bits + 2 ≤ H) (above : Bool)
    (bank : ∀ r, base.bank (logFields r) = (ReducerNormalizedLog.state q (bits + 2) 0 base.held).bank r)
    (heldBound : ∀ side, (base.held side).length ≤ 4 * H + 7)
    (ready : LoadedInput (Function.Embedding.refl InputField) (roundInput roundFields (middle logFields base q bits))
      (rawValue q bits base.held above)
      (ReducerRawLog.rawHeight (2 * H + 1) (bits + 2)) (bits + 2)) :
    let p := bits + 2
    let B := ReducerRawLog.rawHeight (2 * H + 1) p
    (routine solver logFields roundFields above).Runs (memory solver base)
      (memory solver (result logFields roundFields base q H bits above))
      (logTime solver q H p + (initializationBudget solver B p + roundingBudget solver (B + p + 1))) := by
  have logRun := registerRunFromInTime solver logFields (ReducerNormalizedLog.routine solver) base
    (ReducerNormalizedLog.inTime solver hq hQ hH (bits + 2) hTerms base.held heldBound) bank rfl
  have roundingRun := fromInputInTime solver (Function.Embedding.refl InputField) above
    (rawValue_height hq hQ bits base.held above) ready
  have hRound := registerRunFromInTime solver roundFields
    (fromInputRoutine solver (Function.Embedding.refl InputField) above)
    (middle logFields base q bits) roundingRun (fun _ => rfl) rfl
  simpa only [routine, middle, result, logTime] using Routine.followedByInTime _ _ logRun hRound

omit [DecidableEq R] [Fintype R] in
/-- The rounded word is the same endpoint used by the estimator under the
positive normalized-mass hypotheses. -/
theorem endpoint_output (solver : KhachiyanBinarySolver) (logFields : LogField ↪ R) (roundFields : InputField ↪ R)
    (base : RegisterState R) {q : ℚ} {H : ℕ} (hq : 0 < q) (hOne : q ≤ 1) (hQ : BernsteinRatHeight q H)
    (bits : ℕ) (above : Bool)
    (ready : LoadedInput (Function.Embedding.refl InputField) (roundInput roundFields (middle logFields base q bits))
      (rawValue q bits base.held above)
      (ReducerRawLog.rawHeight (2 * H + 1) (bits + 2)) (bits + 2)) :
    memory solver (result logFields roundFields base q H bits above) (slot (roundFields (.inl output))) =
      encodeRational (if above then log2Upper bits q else log2Lower bits q) := by
  have h := fromInput_output solver (Function.Embedding.refl InputField) above
    (rawValue_height hq hQ bits base.held above) ready
  simpa only [memory_slot, result, installed_at, Function.Embedding.refl_apply,
    rawValue_rounded q hq hOne bits base.held above] using h

omit [DecidableEq R] [Fintype R] in
/-- Entropy accumulators and the original mass word survive the complete
logarithm stage whenever they lie outside the two work banks. -/
theorem result_other (logFields : LogField ↪ R) (roundFields : InputField ↪ R)
    (base : RegisterState R) (q : ℚ) (H bits : ℕ) (above : Bool) {r : R}
    (hLog : ¬ ∃ f, logFields f = r) (hRound : ¬ ∃ f, roundFields f = r) :
    (result logFields roundFields base q H bits above).bank r = base.bank r := by
  unfold result middle
  rw [installed_other roundFields _ _ hRound, installed_other logFields _ _ hLog]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerRoundedLog
