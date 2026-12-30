import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBinaryCodecWork
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPBatchExecution

/-! # Counted binary parsing for the executed ordered LP replies -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
namespace ArithmeticWork

private def replyFrameWork : List (Option Bool) → ArithmeticWork (Option (List Bool × List (Option Bool)))
  | [] => ⟨none, 1⟩
  | none :: tail => ⟨some ([], tail), 1⟩
  | some bit :: tail =>
    let rest := replyFrameWork tail
    ⟨rest.result.map (fun a => (bit :: a.1, a.2)), rest.steps + 2⟩

private theorem replyFrameWork_encoding (bits : List Bool) (tail : List (Option Bool)) :
    let result := replyFrameWork (bits.map some ++ none :: tail)
    result.result = some (bits, tail) ∧ result.steps = 2 * bits.length + 1 := by
  induction bits with
  | nil => exact ⟨rfl, rfl⟩
  | cons b bits ih =>
    obtain ⟨hr, hs⟩ := ih
    simp only [List.map_cons, List.cons_append, replyFrameWork, hr, hs, Option.map_some, List.length_cons]
    exact ⟨True.intro, by omega⟩

/-- Decode the ordered machine replies, charging the framed scan and each
rational field conversion. -/
def framedRationalReplies : ℕ → List (Option Bool) → ArithmeticWork (Option (List ℚ × List (Option Bool)))
  | 0, tail => exact (some ([], tail))
  | n + 1, tape =>
    let frame := replyFrameWork tape
    match frame.result with
    | none => ⟨none, frame.steps + 1⟩
    | some (bits, tail) =>
      let read := rationalWork bits
      match read.result with
      | some (q, []) =>
        let rest := framedRationalReplies n tail
        ⟨rest.result.map (fun qr => (q :: qr.1, qr.2)), frame.steps + read.steps + rest.steps + 2⟩
      | _ => ⟨none, frame.steps + read.steps + 1⟩

theorem framedRationalReplies_encoding (qs : List ℚ) (tail : List (Option Bool)) :
    let frames := frameLPBitLists (qs.map encodeRational)
    let work := framedRationalReplies qs.length (frames ++ tail)
    work.result = some (qs, tail) ∧ work.steps ≤ 5 * frames.length := by
  induction qs with
  | nil => exact ⟨rfl, le_rfl⟩
  | cons q qs ih =>
    obtain ⟨hr, hs⟩ := ih
    have hframe : frameLPBitLists ((q :: qs).map encodeRational) ++ tail =
        (encodeRational q).map some ++ none :: (frameLPBitLists (qs.map encodeRational) ++ tail) := by
      simp [frameLPBitLists, List.append_assoc]
    obtain ⟨hv, hw⟩ := replyFrameWork_encoding (encodeRational q) (frameLPBitLists (qs.map encodeRational) ++ tail)
    obtain ⟨hq, ht⟩ := rationalWork_encoded q []
    simp only [List.append_nil] at hq ht
    simp only [hframe, List.length_cons, framedRationalReplies, hv, hw, hq, hr, Option.map_some]
    have hlength : (frameLPBitLists ((q :: qs).map encodeRational)).length =
        (encodeRational q).length + 1 + (frameLPBitLists (qs.map encodeRational)).length := by
      change ((encodeRational q).map some ++ [none] ++ frameLPBitLists (qs.map encodeRational)).length = _
      simp only [List.length_append, List.length_map, List.length_singleton]
    exact ⟨True.intro, by rw [hlength]; omega⟩

end ArithmeticWork
end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
