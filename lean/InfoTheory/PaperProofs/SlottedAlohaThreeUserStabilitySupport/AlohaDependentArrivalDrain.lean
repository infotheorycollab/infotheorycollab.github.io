import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryProp1JointLaw

/-! Empty-state support with temporally dependent arrivals. A single
short-arrival block can be followed by a supported access word that
drains the total workload, regardless of the order of the arrivals. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

abbrev AlohaQueuePair := ℕ × ℕ

abbrev AlohaAccessTriple := Bool × Bool × Bool

def alohaQueueTotal (q : AlohaQueuePair) : ℕ := q.1 + q.2

private def singleServiceBits (q : AlohaQueuePair) : AlohaAccessTriple :=
  if q.1 = 0 then (false, false, true) else (false, true, false)

private theorem single_service_bits_supported (P : Params3) (q : AlohaQueuePair) :
    singleServiceBits q ∈ (alohaAccessBitsLaw P).support := by
  rw [PMF.mem_support_iff, alohaAccessBitsLaw, PMF.ofFintype_apply]
  unfold singleServiceBits
  split_ifs
  · change ENNReal.ofReal ((1 - P.p1) * (1 - P.p2) * P.p3) ≠ 0
    exact (ENNReal.ofReal_pos.mpr (mul_pos (mul_pos (sub_pos.mpr P.hp1_lt)
      (sub_pos.mpr P.hp2_lt)) P.hp3_pos)).ne'
  · change ENNReal.ofReal ((1 - P.p1) * P.p2 * (1 - P.p3)) ≠ 0
    exact (ENNReal.ofReal_pos.mpr (mul_pos (mul_pos (sub_pos.mpr P.hp1_lt) P.hp2_pos)
      (sub_pos.mpr P.hp3_lt))).ne'

private theorem total_after_single_service (q a : AlohaQueuePair) (hq : q ≠ (0, 0)) :
    alohaQueueTotal (alohaNextQueues ((q, singleServiceBits q), a)) + 1 =
      alohaQueueTotal q + alohaQueueTotal a := by
  rcases q with ⟨x, y⟩
  by_cases hx : x = 0
  · subst x
    have hy : y ≠ 0 := fun he => hq (by rw [he])
    simp [singleServiceBits, alohaNextQueues, alohaDepartureFromBits, hy, alohaQueueTotal]
    omega
  · simp [singleServiceBits, alohaNextQueues, alohaDepartureFromBits, hx, alohaQueueTotal]
    omega

/-- A finite word sampled from the independent access draws. -/
def alohaAccessWord (P : Params3) : ℕ → PMF (List AlohaAccessTriple)
  | 0 => PMF.pure []
  | n + 1 => (alohaAccessBitsLaw P).bind fun b =>
    (alohaAccessWord P n).map (List.cons b)

/-- Read a queue pair at an index in a block of arrivals and access bits. -/
def alohaBlockState : AlohaQueuePair → List AlohaQueuePair → List AlohaAccessTriple →
    ℕ → AlohaQueuePair
  | q, a :: A, b :: B, n + 1 => alohaBlockState (alohaNextQueues ((q, b), a)) A B n
  | q, _, _, _ => q

private theorem access_word_cons_supported (P : Params3) {b : AlohaAccessTriple}
    {B : List AlohaAccessTriple} {n : ℕ}
    (hb : b ∈ (alohaAccessBitsLaw P).support) (hB : B ∈ (alohaAccessWord P n).support) :
    b :: B ∈ (alohaAccessWord P (n + 1)).support := by
  change b :: B ∈ ((alohaAccessBitsLaw P).bind fun a =>
    (alohaAccessWord P n).map (List.cons a)).support
  exact (PMF.mem_support_bind_iff _ _ _).mpr
    ⟨b, hb, (PMF.mem_support_map_iff _ _ _).mpr ⟨B, hB, rfl⟩⟩

private theorem access_word_support_nonempty (P : Params3) (n : ℕ) :
    (alohaAccessWord P n).support.Nonempty := (alohaAccessWord P n).support_nonempty

theorem aloha_access_word_drains_low_arrivals (P : Params3) (q : AlohaQueuePair)
    (A : List AlohaQueuePair) (hload : alohaQueueTotal q + (A.map alohaQueueTotal).sum < A.length) :
    ∃ B ∈ (alohaAccessWord P A.length).support, ∃ k ≤ A.length,
      alohaBlockState q A B k = (0, 0) := by
  induction A generalizing q with
  | nil =>
    simp at hload
  | cons a A ih =>
    by_cases hq : q = (0, 0)
    · obtain ⟨B, hB⟩ := access_word_support_nonempty P (a :: A).length
      exact ⟨B, hB, 0, Nat.zero_le _, by simpa [alohaBlockState] using hq⟩
    · let b := singleServiceBits q
      let q' := alohaNextQueues ((q, b), a)
      have hT := total_after_single_service q a hq
      have hload' : alohaQueueTotal q' + (List.map alohaQueueTotal A).sum < A.length := by
        change alohaQueueTotal (alohaNextQueues ((q, singleServiceBits q), a)) +
          (List.map alohaQueueTotal A).sum < A.length
        simp only [List.map_cons, List.sum_cons, List.length_cons] at hload
        omega
      obtain ⟨B, hB, k, hk, hzero⟩ := ih q' hload'
      exact ⟨b :: B, access_word_cons_supported P (single_service_bits_supported P q) hB,
        k + 1, Nat.succ_le_succ hk, hzero⟩

/-- The actual independent access draws turn a supported block with
short total workload into positive empty-state probability for any
stationary queue marginal. -/
theorem aloha_stationary_empty_of_low_arrival_block (P : Params3) (π : PMF AlohaQueuePair)
    (n : ℕ) (J : PMF (AlohaQueuePair × List AlohaQueuePair))
    (hstat : ∀ k ≤ n,
      (J.bind (fun z => (alohaAccessWord P n).map
        (fun B => alohaBlockState z.1 z.2 B k))) = π)
    (hshort : ∃ z ∈ J.support, z.2.length = n ∧
      alohaQueueTotal z.1 + (z.2.map alohaQueueTotal).sum < n) :
    (0, 0) ∈ π.support := by
  obtain ⟨z, hz, hlen, hload⟩ := hshort
  rw [← hlen] at hload
  obtain ⟨B, hB, k, hk, h0⟩ := aloha_access_word_drains_low_arrivals P z.1 z.2 hload
  rw [← hstat k (hlen ▸ hk)]
  exact (PMF.mem_support_bind_iff _ _ _).mpr
    ⟨z, hz, (PMF.mem_support_map_iff _ _ _).mpr ⟨B, hlen ▸ hB, h0⟩⟩

open Lean Elab Command in
run_cmd do
  for n in [``aloha_access_word_drains_low_arrivals, ``aloha_stationary_empty_of_low_arrival_block] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
