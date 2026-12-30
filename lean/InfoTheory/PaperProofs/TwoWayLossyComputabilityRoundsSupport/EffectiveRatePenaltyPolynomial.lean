import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRatePenaltyProducer
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTimePolynomial

/-! # Polynomial transition budget of the ordered penalty producer -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTiming

/-- The controller budget in the two axis counts, the input width, and the
certified time of one client visit. -/
noncomputable def penaltyTime (solver : KhachiyanBinarySolver) (left right B visit : Poly) : Poly :=
  let instruction := step solver (2 * B + 1)
  let single := instruction + 1
  let pair := 2 * instruction + 1
  let cell := pair + (visit + single)
  let inner := right * (2 + cell) + 2
  let row := pair + (single + (inner + single))
  pair + (visit + (left * (2 + row) + 2))

theorem penaltyTime_eval (solver : KhachiyanBinarySolver) (inputs : Fin 2 → ℕ)
    (g : RatePenaltyProducer.Grid) (left right B visit : Poly)
    (hLeft : MvPolynomial.eval inputs left = g.count false)
    (hRight : MvPolynomial.eval inputs right = g.count true) :
    MvPolynomial.eval inputs (penaltyTime solver left right B visit) =
      RatePenaltyProducer.budget solver g (MvPolynomial.eval inputs B) (MvPolynomial.eval inputs visit) := by
  simp [penaltyTime, RatePenaltyProducer.budget, RatePenaltyProducer.outerTime, RatePenaltyProducer.rowTime,
    RatePenaltyProducer.innerTime, RatePenaltyProducer.cellTime, RatePenaltyProducer.oneInstruction,
    RatePenaltyProducer.twoInstructions, RatePenaltyProducer.width, step_eval, hLeft, hRight]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTiming
