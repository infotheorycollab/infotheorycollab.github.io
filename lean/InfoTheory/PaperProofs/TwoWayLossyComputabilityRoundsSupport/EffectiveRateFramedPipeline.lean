import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateFramedReplies

/-! # Binary endpoints for the framed LP stage of the rate estimator -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open InfoTheory
open scoped BigOperators

/-- Prepare the requests from a binary original instance. Singleton alphabets
require no LP calls. -/
def prepareRateRequestTape (source : List Bool) : Option (List (Option Bool)) := do
  let (I, tail) ← RationalTwoWayInput.decodeBinary source
  if !tail.isEmpty then none else
    if hk : 0 < I.k then
      if hl : 0 < I.l then
        if I.k = 1 ∧ I.l = 1 then some [] else
          letI : Nonempty (Fin I.k) := ⟨⟨0, hk⟩⟩
          letI : Nonempty (Fin I.l) := ⟨⟨0, hl⟩⟩
          some (frameLPBitLists (I.solverRequests.map EncodedRationalLP.encode))
      else none
    else none

/-- Decode the reply tape using the original distortion instance as context. -/
def reduceRateReplyTape (source : List Bool) (reply : List (Option Bool)) : Option (List Bool) := do
  let (I, tail) ← RationalTwoWayInput.decodeBinary source
  if !tail.isEmpty then none else
    if I.k = 1 ∧ I.l = 1 then some (encodeRational 0)
    else (I.readRateFromFramedReplies reply).map encodeRational

theorem prepareRateRequestTape_encoding (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) (hdim : 1 ≤ (I.k - 1) + (I.l - 1)) :
    letI : Nonempty (Fin I.k) := ⟨⟨0, hk⟩⟩
    letI : Nonempty (Fin I.l) := ⟨⟨0, hl⟩⟩
    prepareRateRequestTape I.binaryEncoding =
      some (frameLPBitLists (I.solverRequests.map EncodedRationalLP.encode)) := by
  have h := I.decodeBinary_encode []
  rw [List.append_nil] at h
  have hn : ¬(I.k = 1 ∧ I.l = 1) := by omega
  simp [prepareRateRequestTape, h, hk, hl, hn]

theorem reduceRateReplyTape_encoding (I : RationalTwoWayInput) (hdim : 1 ≤ (I.k - 1) + (I.l - 1))
    (reply : List (Option Bool)) :
    reduceRateReplyTape I.binaryEncoding reply = (I.readRateFromFramedReplies reply).map encodeRational := by
  have h := I.decodeBinary_encode []
  rw [List.append_nil] at h
  have hn : ¬(I.k = 1 ∧ I.l = 1) := by omega
  simp [reduceRateReplyTape, h, hn]

/-- On singleton alphabets no LP tape is generated and the output is zero. -/
theorem singletonRateTape (I : RationalTwoWayInput) (hk : I.k = 1) (hl : I.l = 1) :
    prepareRateRequestTape I.binaryEncoding = some [] ∧
      reduceRateReplyTape I.binaryEncoding [] = some (encodeRational 0) := by
  have h := I.decodeBinary_encode []
  rw [List.append_nil] at h
  simp [prepareRateRequestTape, reduceRateReplyTape, h, hk, hl]


/-- The reducer entry point for a transducer retaining the original binary input
as the first block of the tagged output tape. -/
def reduceRetainedRateTape (tape : List (Sum Bool (Option Bool))) : Option (List Bool) :=
  let source := tape.filterMap fun
    | .inl bit => some bit
    | .inr _ => none
  let replies := tape.filterMap fun
    | .inl _ => none
    | .inr bit => some bit
  reduceRateReplyTape source replies

theorem reduceRetainedRateTape_split (source : List Bool) (replies : List (Option Bool)) :
    reduceRetainedRateTape (source.map Sum.inl ++ replies.map Sum.inr) =
      reduceRateReplyTape source replies := by
  simp [reduceRetainedRateTape, List.filterMap_append, List.filterMap_map]


private theorem frameLength_le (words : List (List Bool)) {B : ℕ}
    (h : ∀ bits ∈ words, bits.length ≤ B) :
    (frameLPBitLists words).length ≤ words.length * (B + 1) := by
  induction words with
  | nil => simp [frameLPBitLists]
  | cons bits words ih =>
    have hb := h bits List.mem_cons_self
    have ht := ih (fun w hw => h w (List.mem_cons_of_mem bits hw))
    change (((bits.map some) ++ [none]) ++ frameLPBitLists words).length ≤ _
    simp only [List.length_append, List.length_map, List.length_nil, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    have hh := Nat.add_le_add (Nat.add_le_add_right hb 1) ht
    omega

/-- The exact dispatcher input tape, including its framing symbols, has polynomial length. -/
theorem RationalTwoWayInput.GridMeshBound.request_tape_size {I : RationalTwoWayInput}
    {S : ℕ} (h : I.GridMeshBound S) [Nonempty (Fin I.k)] [Nonempty (Fin I.l)]
    (hk : 0 < I.k) (hl : 0 < I.l) (hD : 0 ≤ I.D) (hγ : 0 < I.tolerance) :
    (frameLPBitLists (I.solverRequests.map EncodedRationalLP.encode)).length ≤
      (S ^ 2 + 1) * (I.gridInputTapeCap S + 1) := by
  obtain ⟨hLen, hWords⟩ := h.request_list_size hk hl hD hγ
  have h := frameLength_le (I.solverRequests.map EncodedRationalLP.encode) (fun bits hb => by
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hb
    exact hWords P hP)
  rw [List.length_map] at h
  exact h.trans (Nat.mul_le_mul_right _ hLen)

/-- The follow-up transducer receives the exact replies plus the unchanged source bits.
The polynomial tape length includes the framing delimiters. -/
theorem RationalTwoWayInput.GridMeshBound.retained_reply_tape_size {I : RationalTwoWayInput}
    {S : ℕ} (h : I.GridMeshBound S) (solver : KhachiyanBinarySolver) [Nonempty (Fin I.k)] [Nonempty (Fin I.l)]
    (hk : 0 < I.k) (hl : 0 < I.l) (hD : 0 ≤ I.D) (hγ : 0 < I.tolerance)
    (hf : ∀ P ∈ I.solverRequests, (∃ x, P.feasible x) ∧ P.objectiveBoundedBelow) :
    let reply := frameLPBitLists (I.solverRequests.map fun P => encodeRational (solver.solve P))
    (I.binaryEncoding.map Sum.inl ++ reply.map Sum.inr).length ≤
      I.binaryEncoding.length + (S ^ 2 + 1) * (I.gridReplyHeightCap solver S + 1) := by
  let calls := I.solverCalls solver hf
  have hr : ∀ bits ∈ calls.map LPBatchMachine.Call.reply, bits.length ≤ I.gridReplyHeightCap solver S := by
    intro bits hm
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
    obtain ⟨⟨P, hP⟩, _, rfl⟩ := List.mem_map.mp hc
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hP
    have hg := solverRequestPoints_mem.mp hg
    exact ((solver.batchCall _ (hf _ hP).1 (hf _ hP).2).reply_length_le).trans
      (Nat.add_le_add (h.input_tape_length hγ hg)
        (Nat.mul_le_mul_right _ (h.solver_step_bound solver hγ hg)))
  have hLen : calls.length ≤ S ^ 2 + 1 := by
    simp only [calls, solverCalls, List.length_map, List.length_attach]
    exact (h.request_list_size hk hl hD hγ).1
  have hOut := frameLength_le (calls.map LPBatchMachine.Call.reply) hr
  rw [List.length_map] at hOut
  rw [show calls.map LPBatchMachine.Call.reply =
    I.solverRequests.map (fun P => encodeRational (solver.solve P)) from I.solverCalls_replies solver hf] at hOut
  simp only [List.length_append, List.length_map]
  exact Nat.add_le_add_left (hOut.trans (Nat.mul_le_mul_right _ hLen)) _

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
