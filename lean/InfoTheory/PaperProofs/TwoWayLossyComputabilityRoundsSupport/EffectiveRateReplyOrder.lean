import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateReplyClient
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateReducerRepetition

/-! # The two completed streams have the prepared reducer's exact visit order -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyClient

open RatePenaltyProducer RateReducerController

def visits (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] : List RationalDualReply :=
  I.solverRequestPoints.map (fun p => (p, solver.solve (I.programAt p)))

theorem fold_buffers (optimum : ℚ × ℚ → ℚ) (points : List (ℚ × ℚ)) (b : Buffers) :
    let out := points.foldl (fun b p => append (optimum p) p b) b
    let all := points.map (fun p => (p, optimum p))
    out.metadata = (metadataFrames all).reverse ++ b.metadata ∧
      out.replies = (replyFrames all).reverse ++ b.replies := by
  induction points generalizing b with
  | nil => simp [metadataFrames, replyFrames]
  | cons p more ih =>
    simp only [List.foldl_cons, List.map_cons]
    obtain ⟨hm, hr⟩ := ih (append (optimum p) p b)
    exact ⟨hm.trans (by
      simp [append, Part.add, RateReplyAppend.pushFrame, metadataFrames, List.reverse_append,
        List.map_reverse, List.append_assoc]),
      hr.trans (by
      simp [append, Part.add, RateReplyAppend.pushFrame, replyFrames, List.reverse_append,
        List.map_reverse, List.append_assoc])⟩

theorem result_buffers {R : Type} [DecidableEq R] (solver : KhachiyanBinarySolver)
    (I : RationalTwoWayInput) [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] (a : Field ↪ R)
    (v : Cursor R Buffers) :
    let out := (RatePenaltyProducer.result a (fun p b => append (solver.solve (I.programAt p)) p b)
      (Grid.forInput I) v).payload
    out.metadata = (metadataFrames (visits solver I)).reverse ++ v.payload.metadata ∧
      out.replies = (replyFrames (visits solver I)).reverse ++ v.payload.replies := by
  dsimp only
  rw [result_request_payload]
  exact fold_buffers (fun p => solver.solve (I.programAt p)) I.solverRequestPoints v.payload

theorem frames_height (optimum : ℚ × ℚ → ℚ) (points : List (ℚ × ℚ)) (H : ℕ)
    (bounds : ∀ p ∈ points, (encodeRational p.1).length ≤ H ∧
      (encodeRational p.2).length ≤ H ∧ (encodeRational (optimum p)).length ≤ H) :
    let all := points.map (fun p => (p, optimum p))
    (metadataFrames all).length + (replyFrames all).length ≤ 3 * points.length * (H + 1) := by
  induction points with
  | nil => simp [metadataFrames, replyFrames]
  | cons p more ih =>
    have head := bounds p List.mem_cons_self
    have tail := ih (fun x hx => bounds x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, metadataFrames, replyFrames, List.flatMap_cons, List.length_append,
      List.length_cons, List.length_map, List.length_nil, Nat.mul_succ, Nat.succ_mul] at tail ⊢
    omega

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyClient
