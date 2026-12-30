import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerEntropyMassVisit

/-! # Exact configuration for a prepared source entropy visit -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerEntropyMassVisit

open RationalRegisters DyadicRounding

variable {R : Type} [DecidableEq R]

/-- The live mass and log fields may be shared intentionally. The remaining
rounding fields and stable source settings stay outside the writes of the
normalization and range-reduction preamble. -/
structure Wiring (r : Layout R) (upper : Bool) : Prop where
  initialMass : r.initial .mass = r.weight .mass
  initialOther : ∀ f ≠ ReducerLogPreparation.InputField.mass, r.initial f ≠ r.weight .mass
  initialDisjoint : ∀ i f, r.initial i ≠ r.log f
  weightMass : ∀ f, r.weight .mass ≠ r.log f
  rawInput : r.round (.inl input) = r.log (ReducerRoundedLog.endpointField (!upper))
  roundStable : ∀ f ≠ (Sum.inl input : DyadicRounding.InputField),
    r.round f ≠ r.weight .mass ∧ ∀ t, r.round f ≠ r.log t

/-- All parameters are canonical words in the ambient store. The precision,
height and constants survive a query, and the other rounding inputs start
inside the certified width. -/
structure Settings (r : Layout R) (s : RegisterState R) (H bits : ℕ) : Prop where
  terms : s.bank (r.initial .terms) = (bits + 2 : ℕ)
  initialZero : s.bank (r.initial .zero) = 0
  initialOne : s.bank (r.initial .one) = 1
  initialTwo : s.bank (r.initial .two) = 2
  roundPrecision : s.bank (r.round precisionField) = (bits + 2 : ℕ)
  roundHeight : s.bank (r.round heightField) = (ReducerRawLog.rawHeight (2 * H + 1) (bits + 2) : ℕ)
  roundZero : s.bank (r.round (.inl (.inl .zero))) = 0
  roundOne : s.bank (r.round (.inl (.inl .one))) = 1
  roundTwo : s.bank (r.round (.inl (.inl .two))) = 2
  roundWidth : ∀ f ≠ (Sum.inl input : DyadicRounding.InputField), BernsteinRatHeight (s.bank (r.round f))
      (ReducerRawLog.rawHeight (2 * H + 1) (bits + 2) + (bits + 2) + 1)

theorem prepared_ready (r : Layout R) (s : RegisterState R) {H bits : ℕ} {upper : Bool}
    (w : Wiring r upper) (setup : Settings r s H bits)
    (hSource : ∀ f ∈ r.source, f ≠ r.weight .mass) (hScale : r.scale ≠ r.weight .mass)
    (hZero : s.bank (r.weight .zero) = 0) (hHeight : BernsteinRatHeight (mass r s) H)
    (positive : 0 < (prepared r s).bank (r.weight .mass)) :
    ReducerEntropyVisit.Ready r.log r.round r.weight (prepared r s) H bits upper := by
  let t := normalized r s
  let start := prepared r s
  let q := start.bank (r.weight .mass)
  have hNorm := normalized_mass r s hSource hScale hZero
  have hPrep := prepared_mass r s hSource hScale hZero w.weightMass
  have hInput : t.bank (r.initial .mass) = q := by
    change (normalized r s).bank (r.initial .mass) = (prepared r s).bank (r.weight .mass)
    rw [w.initialMass, hNorm, hPrep]
  have keepNorm (i : ReducerLogPreparation.InputField) (hi : i ≠ .mass) :
      t.bank (r.initial i) = s.bank (r.initial i) := normalized_other r s (w.initialOther i hi)
  have keepRound (f : DyadicRounding.InputField) (hf : f ≠ .inl input) :
      start.bank (r.round f) = s.bank (r.round f) :=
    prepared_other r s (w.roundStable f hf).1 (w.roundStable f hf).2
  constructor
  · intro f
    have h := ReducerLogPreparation.instructions_ready r.initial r.log w.initialDisjoint t (bits + 2)
      ((keepNorm .terms (by decide)).trans setup.terms)
      ((keepNorm .zero (by decide)).trans setup.initialZero)
      ((keepNorm .one (by decide)).trans setup.initialOne)
      ((keepNorm .two (by decide)).trans setup.initialTwo) f
    rwa [hInput] at h
  · apply ReducerRoundedLog.ready_of_prepared r.log r.round start positive (by rwa [hPrep]) bits (!upper)
      w.rawInput (fun f hf => by rintro ⟨t, ht⟩; exact (w.roundStable f hf).2 t ht.symm)
    · exact (keepRound precisionField (by decide)).trans setup.roundPrecision
    · exact (keepRound heightField (by decide)).trans setup.roundHeight
    · exact (keepRound (.inl (.inl .zero)) (by decide)).trans setup.roundZero
    · exact (keepRound (.inl (.inl .one)) (by decide)).trans setup.roundOne
    · exact (keepRound (.inl (.inl .two)) (by decide)).trans setup.roundTwo
    · intro f hf
      rw [keepRound f hf]
      exact setup.roundWidth f hf

theorem prepared_held (r : Layout R) (s : RegisterState R) {H bits : ℕ} {upper : Bool}
    (w : Wiring r upper) (setup : Settings r s H bits)
    (hSource : ∀ f ∈ r.source, f ≠ r.weight .mass) (hScale : r.scale ≠ r.weight .mass)
    (hZero : s.bank (r.weight .zero) = 0) (hHeight : BernsteinRatHeight (mass r s) H) :
    ∀ side, ((prepared r s).held side).length ≤ 4 * H + 7 := by
  unfold prepared
  rw [ReducerLogPreparation.instructions_held r.initial r.log w.initialDisjoint, w.initialMass,
    normalized_mass r s hSource hScale hZero, normalized_other r s (w.initialOther .one (by decide)),
    setup.initialOne]
  intro side
  have hOne := BernsteinRatHeight.one.mono (Nat.zero_le H)
  cases side
  · simpa only [RationalPrimitiveTemplate.operands, encodeRational_length, bernsteinRatBitLength] using hHeight.bitLength_le
  · simpa only [RationalPrimitiveTemplate.operands, encodeRational_length, bernsteinRatBitLength] using hOne.bitLength_le

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerEntropyMassVisit
