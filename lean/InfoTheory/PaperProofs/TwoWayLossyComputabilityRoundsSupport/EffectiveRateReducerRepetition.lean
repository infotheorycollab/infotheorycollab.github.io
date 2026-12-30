import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateReducerController

/-! # Iterate the exact reducer visit over ordered dual replies -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReducerController

open StateTransition Turing RateReducerVisit

/-- The next visit keeps the source constants and uses the actual previous maximum. -/
def nextVisit (v : RateReducerVisit) (reply : RationalDualReply) : RateReducerVisit :=
  { v with penalties := reply.1, reply := reply.2, previous := some v.update }

theorem nextVisit_fields (v : RateReducerVisit) (reply : RationalDualReply) :
    RateReducerFieldLoader.loadVisitWords (nextWords v) ((nextVisit v reply).encodedFields .penaltyOne)
      ((nextVisit v reply).encodedFields .penaltyTwo) ((nextVisit v reply).encodedFields .reply) =
      (nextVisit v reply).encodedFields := by
  funext f
  change Function.update (Function.update (Function.update (nextWords v) .penaltyOne
    (encodeRational reply.1.1)) .penaltyTwo (encodeRational reply.1.2)) .reply (encodeRational reply.2) f = _
  cases f <;> simp [nextWords, nextVisit, RateReducerVisit.encodedFields, RateReducerVisit.field,
    Function.update]

def metadataFrames (replies : List RationalDualReply) : List (Option Bool) :=
  replies.flatMap fun r => (encodeRational r.1.1).map some ++
    none :: ((encodeRational r.1.2).map some ++ [none])

def replyFrames (replies : List RationalDualReply) : List (Option Bool) :=
  replies.flatMap fun r => (encodeRational r.2).map some ++ [none]

theorem nextWords_width (v : RateReducerVisit) (B : ℕ)
    (h : ∀ f, (v.encodedFields f).length ≤ B) (hMax : (encodeRational v.update).length ≤ B) (f : RateVisitField) :
    (nextWords v f).length ≤ B := by
  by_cases hf : f = .previous
  · subst f
    simpa [nextWords] using hMax
  · simpa [nextWords, Function.update_of_ne hf] using h f

theorem repeatedUpdate_exact (v : RateReducerVisit) (replies : List RationalDualReply)
    (acc : RationalPostResult) (h : v.update = acc.value) :
    (replies.foldl nextVisit v).update =
      (rationalDualOutputFold v.multiplier v.cutSet v.targets replies acc).value := by
  induction replies generalizing v acc with
  | nil => exact h
  | cons reply more ih =>
    let candidate := rationalDualCandidate v.multiplier v.cutSet v.targets reply
    let step : RationalPostStep := ⟨.maximum, acc.value, candidate.value⟩
    have hUpdate : (nextVisit v reply).update = step.value := by
      change max candidate.value v.update = max acc.value candidate.value
      rw [h, max_comm candidate.value acc.value]
    exact ih (nextVisit v reply) ⟨step.value, step :: (candidate.steps ++ acc.steps)⟩ hUpdate

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReducerController
