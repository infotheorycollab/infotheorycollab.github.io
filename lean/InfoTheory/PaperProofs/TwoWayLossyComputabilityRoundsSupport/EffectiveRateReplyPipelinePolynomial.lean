import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateReplyPipeline
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRatePenaltyPolynomial

/-! # Polynomial budget for the composed grid and exact estimator reducer -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyPipeline

open RationalRegisters.BernsteinTiming

private theorem requestCount (I : RationalTwoWayInput) :
    I.solverRequestPoints.tail.length =
      (RatePenaltyProducer.Grid.forInput I).count false * (RatePenaltyProducer.Grid.forInput I).count true := by
  simp [RationalTwoWayInput.solverRequestPoints, List.length_product,
    rationalDualAxisPoints, RatePenaltyProducer.Grid.forInput]

noncomputable def reducerClock (solver : KhachiyanBinarySolver) (count H : Poly) : Poly :=
  let B := 4 * (7 * H + 3) + 7
  let call := MvPolynomial.C solver.prefactor * (B + 13) ^ solver.degree
  (232 * B + 284 + call) + (count * (232 * B + 285 + call) + (7 * (B + 1) + 2))

@[simp] theorem reducerClock_eval (solver : KhachiyanBinarySolver) (x : Fin 2 → ℕ) (count H : Poly) :
    MvPolynomial.eval x (reducerClock solver count H) =
      RateReplyReduce.time solver (MvPolynomial.eval x count) (MvPolynomial.eval x H) := by
  simp [reducerClock, RateReplyReduce.time]

/-- The three per-point frames and the final two reversals are charged by their
common word width. The controller and seeded fold use their own verified costs. -/
noncomputable def clock (solver : KhachiyanBinarySolver) (left right B H visit : Poly) : Poly :=
  let width := 4 * H + 7
  let count := left * right
  let scan := 3 * (count + 1) * (width + 1) + 2
  penaltyTime solver left right B (visit + 3 * (2 * width + 2)) +
    (scan + (8 * width + 14 + reducerClock solver count H))

theorem time_le (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] (inputs : Fin 2 → ℕ)
    (left right B H visit : Poly)
    (hLeft : MvPolynomial.eval inputs left = (RatePenaltyProducer.Grid.forInput I).count false)
    (hRight : MvPolynomial.eval inputs right = (RatePenaltyProducer.Grid.forInput I).count true)
    (height : RateReplyReduce.Height solver I (MvPolynomial.eval inputs H)) :
    time solver I (MvPolynomial.eval inputs B) (MvPolynomial.eval inputs H) (MvPolynomial.eval inputs visit) ≤
      MvPolynomial.eval inputs (clock solver left right B H visit) := by
  have words := RateReplyReduce.Height.words solver I height
  have read := RateReplyScalarLoad.time_le solver I height
  have scan := RateReplyClient.deliveryTime_le solver I (4 * MvPolynomial.eval inputs H + 7) words
  have hCount : I.solverRequestPoints.length = 1 + I.solverRequestPoints.tail.length := by
    simp [RationalTwoWayInput.solverRequestPoints, Nat.add_comm]
  rw [hCount, requestCount I, Nat.add_comm 1] at scan
  simp only [clock, map_add, map_mul, map_one, MvPolynomial.eval_ofNat, reducerClock_eval,
    penaltyTime_eval solver inputs (RatePenaltyProducer.Grid.forInput I) left right B _ hLeft hRight,
    RateReplyPipeline.time, RateReplyClient.gridDeliveryTime, RateReplyClient.emitTime, RateReplyFold.time,
    requestCount I, hLeft, hRight]
  omega

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyPipeline
