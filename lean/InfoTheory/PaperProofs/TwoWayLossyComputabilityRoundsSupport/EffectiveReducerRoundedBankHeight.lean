import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerRoundedLog
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerLogBankHeight

/-! # Preserve a common bank width across a timed outward logarithm -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerRoundedLog

open RationalRegisters DyadicRounding

/-- Width of the two local banks written by one outward logarithm. -/
def localWidth (H bits : ℕ) : ℕ :=
  let B := 2 * H + 1
  let p := bits + 2
  ReducerRawLog.bankHeight B p + (2 * (ReducerRawLog.rawHeight B p + p + 1) + 3)

variable {R : Type}

theorem result_fits {q : ℚ} {H C : ℕ} (logFields : LogField ↪ R) (roundFields : InputField ↪ R)
    (base : RegisterState R) (hq : 0 < q) (hQ : BernsteinRatHeight q H) (bits : ℕ) (above : Bool)
    (hBase : BankFits C base)
    (ready : LoadedInput (Function.Embedding.refl InputField) (roundInput roundFields (middle logFields base q bits))
      (rawValue q bits base.held above) (ReducerRawLog.rawHeight (2 * H + 1) (bits + 2)) (bits + 2)) :
    BankFits (C + localWidth H bits) (result logFields roundFields base q H bits above) := by
  let p := bits + 2
  let B := ReducerRawLog.rawHeight (2 * H + 1) p
  let m := middle logFields base q bits
  let a := Function.Embedding.refl InputField
  let endRound := finished (roundingFields a) above (B + p + 1)
    (initialized a (roundInput roundFields m) B p)
  have hRound := fromInput_width (rawValue_height hq hQ bits base.held above) ready above
  have bound : 2 * (B + p + 1) + 3 ≤ C + localWidth H bits := by
    change 2 * (B + p + 1) + 3 ≤ C + (ReducerRawLog.bankHeight (2 * H + 1) p + (2 * (B + p + 1) + 3))
    omega
  constructor
  · intro r
    change BernsteinRatHeight ((installed roundFields m.bank endRound).bank r) _
    by_cases hr : ∃ f, roundFields f = r
    · obtain ⟨f, rfl⟩ := hr
      rw [installed_at]
      exact (hRound.1 f).mono bound
    · rw [installed_other _ _ _ hr]
      change BernsteinRatHeight ((installed logFields base.bank (ReducerNormalizedLog.result q p base.held)).bank r) _
      by_cases hl : ∃ f, logFields f = r
      · obtain ⟨f, rfl⟩ := hl
        rw [installed_at]
        exact (ReducerNormalizedLog.result_bankHeight hq hQ p base.held f).mono
          (by change ReducerRawLog.bankHeight (2 * H + 1) p ≤
            C + (ReducerRawLog.bankHeight (2 * H + 1) p + (2 * (B + p + 1) + 3)); omega)
      · rw [installed_other _ _ _ hl]
        exact (hBase.values r).mono (Nat.le_add_right _ _)
  · intro side
    have hLength : (endRound.held side).length ≤ 4 * (2 * (B + p + 1) + 3) + 7 := hRound.2 side
    exact hLength.trans (by omega)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerRoundedLog
