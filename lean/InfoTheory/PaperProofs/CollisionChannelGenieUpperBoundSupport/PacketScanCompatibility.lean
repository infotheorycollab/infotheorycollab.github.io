import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.AdaptiveCountScan
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.MarkedPacketField
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.MeasurablePacketPolicy
import Lean.Util.CollectAxioms

/-! The spatial count scan and the packet policy agree on feedback and winning packet IDs. -/

open Set
open scoped NNReal

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {Ω ι κ α : Type*} [DecidableEq κ]

private theorem mem_scanPieceUnion {A : Type*} (pieces : List A)
    (ids : A → Finset κ) (k : κ) :
    k ∈ (pieces.foldr (fun p S => ids p ∪ S) ∅) ↔ ∃ p ∈ pieces, k ∈ ids p := by
  induction pieces with
  | nil => simp
  | cons p ps ih => simp [ih]

private theorem card_scanPieceUnion {A : Type*} (pieces : List A)
    (ids : A → Finset κ) (hd : pieces.Pairwise (fun p q => Disjoint (ids p) (ids q))) :
    (pieces.foldr (fun p S => ids p ∪ S) ∅).card = (pieces.map (fun p => (ids p).card)).sum := by
  induction pieces with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hp, hd⟩ := List.pairwise_cons.mp hd
    have hdis : Disjoint (ids p) (ps.foldr (fun q S => ids q ∪ S) ∅) := by
      apply Finset.disjoint_left.mpr
      intro k hk hl
      obtain ⟨q, hq, hkq⟩ := (mem_scanPieceUnion ps ids k).mp hl
      exact Finset.disjoint_left.mp (hp q hq) hk hkq
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    rw [Finset.card_union_of_disjoint hdis, ih hd]

/-- An ordered, disjoint cover of the actual packet IDs accounts for all
transmissions, including those in the uninspected suffix of a stopped scan. -/
theorem CountScanPlan.count_sum_eq_card_of_partition (plan : CountScanPlan Ω ι) (ω : Ω)
    (sent : Finset κ) (ids : ι → Finset κ)
    (hd : plan.pieces.Pairwise (fun p q => Disjoint (ids p.label) (ids q.label)))
    (hcover : ∀ k, k ∈ sent ↔ ∃ p ∈ plan.pieces, k ∈ ids p.label)
    (hcount : ∀ p ∈ plan.pieces, p.count ω = (ids p.label).card) :
    (plan.pieces.map (fun p => p.count ω)).sum = sent.card := by
  have hu : plan.pieces.foldr (fun p S => ids p.label ∪ S) ∅ = sent := by
    ext k
    exact (mem_scanPieceUnion plan.pieces (fun p => ids p.label) k).trans (hcover k).symm
  have he : plan.pieces.map (fun p => p.count ω) =
      plan.pieces.map (fun p => (ids p.label).card) := List.map_congr_left hcount
  rw [he, ← card_scanPieceUnion _ _ hd, hu]

private def GenieCountPiece.atSample (p : GenieCountPiece Ω ι) (ω : Ω) :
    GenieCountPiece Unit ι :=
  ⟨p.label, p.kind, fun _ => p.count ω, fun _ => p.restCount ω⟩

private theorem genieCountTrace_atSample (ω : Ω) (s : GenieScanOutcome ι)
    (pieces : List (GenieCountPiece Ω ι)) :
    genieCountTrace () s (pieces.map (fun p => p.atSample ω)) = genieCountTrace ω s pieces := by
  induction pieces generalizing s with
  | nil => rfl
  | cons p ps ih =>
    by_cases hstop : 2 ≤ s.counter
    · simp [genieCountTrace, hstop]
    · simp [genieCountTrace, hstop, GenieCountPiece.atSample]
      exact ih _

/-- Specialize the spatial pieces to a realized sample, with a lookup from
each singleton piece to its unique packet ID. -/
def CountScanPlan.packetScanOfPartition (plan : CountScanPlan Ω ι) (ω : Ω)
    (sent : Finset κ) (ids : ι → Finset κ)
    (hd : plan.pieces.Pairwise (fun p q => Disjoint (ids p.label) (ids q.label)))
    (hcover : ∀ k, k ∈ sent ↔ ∃ p ∈ plan.pieces, k ∈ ids p.label)
    (hcount : ∀ p ∈ plan.pieces, p.count ω = (ids p.label).card) :
    PacketCountScan ι sent where
  pieces := plan.pieces.map (fun p => p.atSample ω)
  count_sum := by
    simpa only [List.map_map, Function.comp_def, GenieCountPiece.atSample] using
      plan.count_sum_eq_card_of_partition ω sent ids hd hcover hcount
  singletonPacket := fun l => collisionPacketWinner (ids l)
  singleton_mem := by
    intro q hq hsingle
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    have hc : (ids p.label).card = 1 := (hcount p hp).symm.trans hsingle
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hc
    refine ⟨k, (hcover k).mpr ⟨p, hp, ?_⟩, (collisionPacketWinner_eq_some _ _).mpr hk⟩
    simp [hk]

/-- The packet scan uses the spatial plan's ordered labels and its actual
stopped report. -/
theorem CountScanPlan.packetScanOfPartition_report (plan : CountScanPlan Ω ι) (ω : Ω)
    (sent : Finset κ) (ids : ι → Finset κ)
    (hd : plan.pieces.Pairwise (fun p q => Disjoint (ids p.label) (ids q.label)))
    (hcover : ∀ k, k ∈ sent ↔ ∃ p ∈ plan.pieces, k ∈ ids p.label)
    (hcount : ∀ p ∈ plan.pieces, p.count ω = (ids p.label).card) :
    (plan.packetScanOfPartition ω sent ids hd hcover hcount).report =
      ⟨plan.pieces.map GenieCountPiece.label, plan.report ω⟩ := by
  simp only [PacketCountScan.report, CountScanPlan.packetScanOfPartition, List.map_map,
    Function.comp_def, CountScanPlan.report, genieCountTrace_atSample]
  rfl

/-- Decoding a spatial scan and resolving the unique packet in the winning
piece agrees with the ordinary collision rule on the selected packets. -/
theorem CountScanPlan.feedback_winner_of_partition (plan : CountScanPlan Ω ι) (ω : Ω)
    (sent : Finset κ) (ids : ι → Finset κ)
    (hd : plan.pieces.Pairwise (fun p q => Disjoint (ids p.label) (ids q.label)))
    (hcover : ∀ k, k ∈ sent ↔ ∃ p ∈ plan.pieces, k ∈ ids p.label)
    (hcount : ∀ p ∈ plan.pieces, p.count ω = (ids p.label).card) :
    let report : PacketScanReport ι := ⟨plan.pieces.map GenieCountPiece.label, plan.report ω⟩
    (report.feedback, if report.feedback = 1 then
        report.decode.winner.bind (fun l => collisionPacketWinner (ids l)) else none) =
      (min sent.card 2, collisionPacketWinner sent) := by
  let scan := plan.packetScanOfPartition ω sent ids hd hcover hcount
  have hr : scan.report = ⟨plan.pieces.map GenieCountPiece.label, plan.report ω⟩ :=
    plan.packetScanOfPartition_report ω sent ids hd hcover hcount
  have h := scan.feedback_winner_eq
  have hw : scan.winner = if scan.report.feedback = 1 then
      scan.report.decode.winner.bind (fun l => collisionPacketWinner (ids l)) else none := rfl
  dsimp only
  rw [← hr, ← hw]
  exact Prod.ext h.1 h.2

private theorem genieCountTrace_append_stop (ω : Ω) (s : GenieScanOutcome ι)
    (first suffix : List (GenieCountPiece Ω ι))
    (hstop : 2 ≤ (genieCountOutcome ω s first).counter) :
    genieCountTrace ω s (first ++ suffix) = genieCountTrace ω s first := by
  induction first generalizing s with
  | nil =>
    cases suffix <;> simp_all [genieCountOutcome, genieCountTrace]
  | cons p ps ih =>
    by_cases hs : 2 ≤ s.counter
    · simp [genieCountTrace, hs]
    · simp only [genieCountOutcome, hs, ite_false] at hstop
      simp only [List.cons_append, genieCountTrace, hs, ite_false]
      rw [genieReveal_addCount]
      exact congrArg _ (ih _ hstop)

private theorem genieScanStateBefore_append (ω : Ω)
    (first suffix : List (GenieCountPiece Ω ι)) :
    genieScanStateBefore ω (first ++ suffix) ↔
      genieScanStateBefore ω first ∧ genieScanStateBefore ω suffix := by
  induction first with
  | nil => simp [genieScanStateBefore]
  | cons p ps ih => simp [genieScanStateBefore, ih, and_assoc]

/-- If the inspected prefix accounts for at least two transmissions, the
remaining pieces produce no further report and retain their old constraints. -/
theorem genieCountTrace_stop_suffix (ω : Ω)
    (first suffix : List (GenieCountPiece Ω ι))
    (hstop : 2 ≤ (first.map (fun q => q.count ω)).sum) :
    let init : GenieScanOutcome ι := ⟨0, none⟩
    genieCountTrace ω init (first ++ suffix) = genieCountTrace ω init first ∧
      ∀ r, genieScanStateAfter ω init (first ++ suffix) r ↔
        genieScanStateAfter ω init first r ∧ genieScanStateBefore ω suffix := by
  let init : GenieScanOutcome ι := ⟨0, none⟩
  have hcap : 2 ≤ (genieCountOutcome ω init first).counter := by
    rw [genieCountOutcome_counter _ _ _ (Nat.zero_le 2)]
    simp [init, min_eq_right hstop]
  have ht := genieCountTrace_append_stop ω init first suffix hcap
  refine ⟨ht, fun r => ?_⟩
  rw [← genieCountTrace_state_update, ← genieCountTrace_state_update,
    genieScanStateBefore_append, ht]
  tauto

/-- The packet IDs in a spatial region, restricted to a finite set of
available labels. -/
def packetIDsIn (available : Finset κ) (position : κ → α) (region : Set α) : Finset κ := by
  classical
  exact available.filter (fun k => position k ∈ region)

omit [DecidableEq κ] in
@[simp] theorem mem_packetIDsIn (available : Finset κ) (position : κ → α)
    (region : Set α) (k : κ) :
    k ∈ packetIDsIn available position region ↔ k ∈ available ∧ position k ∈ region := by
  classical
  simp [packetIDsIn]

omit [DecidableEq κ] in
private theorem spatialPacketIDs_pairwise (plan : CountScanPlan Ω (Set α))
    (available : Finset κ) (position : κ → α)
    (hd : plan.pieces.Pairwise (fun p q => Disjoint p.label q.label)) :
    plan.pieces.Pairwise (fun p q =>
      Disjoint (packetIDsIn available position p.label) (packetIDsIn available position q.label)) := by
  apply hd.imp
  intro p q hpq
  apply Finset.disjoint_left.mpr
  intro k hp hq
  exact Set.disjoint_left.mp hpq (mem_packetIDsIn _ _ _ _ |>.mp hp).2
    (mem_packetIDsIn _ _ _ _ |>.mp hq).2

omit [DecidableEq κ] in
private theorem packetSlotSuccessCount_succ (winner : ℕ → Ω → Option κ) (ω : Ω) (t : ℕ) :
    packetSlotSuccessCount winner (t + 1) ω = packetSlotSuccessCount winner t ω +
      (if (winner t ω).isSome then 1 else 0) := by
  have ht : t ∉ (Finset.range t).filter (fun s => (winner s ω).isSome) := by simp
  unfold packetSlotSuccessCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs
  · rw [Finset.card_insert_of_notMem ht]
  · simp

/-- The actual cumulative packet success count increases exactly when the
current slot has one enabled, undelivered packet. -/
theorem feedbackPolicy_slot_success_increment
    (policy : Ω → ℕ → List ℕ → Finset κ) (ω : Ω) (t : ℕ) :
    let winner := feedbackRunWinner policy
    let s := collisionPolicyRun (feedbackPolicySlot (policy ω)) t
    let sent := policy ω t s.reports \ s.delivered
    (packetSlotSuccessCount winner (t + 1) ω : ℝ) -
      (packetSlotSuccessCount winner t ω : ℝ) = if sent.card = 1 then 1 else 0 := by
  classical
  let sent := policy ω t (collisionPolicyRun (feedbackPolicySlot (policy ω)) t).reports \
    (collisionPolicyRun (feedbackPolicySlot (policy ω)) t).delivered
  have hw : feedbackRunWinner policy t ω = collisionPacketWinner sent := rfl
  dsimp only
  rw [packetSlotSuccessCount_succ, Nat.cast_add, add_sub_cancel_left, hw]
  change ((if (collisionPacketWinner sent).isSome then 1 else 0 : ℕ) : ℝ) =
    if sent.card = 1 then 1 else 0
  cases he : collisionPacketWinner sent with
  | none =>
    have hc : sent.card ≠ 1 := by
      intro h
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h
      rw [(collisionPacketWinner_eq_some _ _).mpr hk] at he
      contradiction
    simp [hc]
  | some k =>
    have hc := (collisionPacketWinner_eq_some _ _).mp he
    simp [hc]

variable {Ξ Υ β : Type*} [MeasurableSpace Ξ] [MeasurableSpace Υ] [MeasurableSpace β]

omit [MeasurableSpace Υ] in
/-- The Borel decision and previous packet deliveries determine the actual
transmitters. A disjoint spatial partition of those transmitters gives the
same slot result, with every transmitted count supplied by its region. -/
theorem seededPacketPolicy_spatial_slot
    (field : IndexedPacketField Ξ κ β)
    (decision : ℕ → List ℕ → (ℝ≥0 × β) × Υ → Bool)
    (plan : CountScanPlan Ξ (Set (ℝ≥0 × β))) (z : Υ × Ξ) (t : ℕ)
    (s : CollisionPolicyState κ ℕ)
    (hd : plan.pieces.Pairwise (fun p q => Disjoint p.label q.label))
    (hcover : ∀ k ∈ field.arrived t z.2,
      (∃ p ∈ plan.pieces, (field.arrival k z.2, field.mark k z.2) ∈ p.label) ↔
        decision t s.reports ((field.arrival k z.2, field.mark k z.2), z.1) = true ∧ k ∉ s.delivered)
    (hcount : ∀ p ∈ plan.pieces, p.count z.2 =
      (packetIDsIn (field.arrived t z.2) (fun k => (field.arrival k z.2, field.mark k z.2)) p.label).card) :
    let report : PacketScanReport (Set (ℝ≥0 × β)) :=
      ⟨plan.pieces.map GenieCountPiece.label, plan.report z.2⟩
    (report.feedback, if report.feedback = 1 then report.decode.winner.bind (fun l =>
      collisionPacketWinner (packetIDsIn (field.arrived t z.2)
        (fun k => (field.arrival k z.2, field.mark k z.2)) l)) else none) =
      feedbackPolicySlot (seededPacketPolicy field decision z) t s := by
  let ids := packetIDsIn (field.arrived t z.2) (fun k => (field.arrival k z.2, field.mark k z.2))
  let sent := seededPacketPolicy field decision z t s.reports \ s.delivered
  change let report : PacketScanReport (Set (ℝ≥0 × β)) := _
         (report.feedback, if report.feedback = 1 then report.decode.winner.bind
           (fun l => collisionPacketWinner (ids l)) else none) =
           (min sent.card 2, collisionPacketWinner sent)
  refine plan.feedback_winner_of_partition z.2 sent ids (spatialPacketIDs_pairwise _ _ _ hd) ?_ hcount
  intro k
  simp only [sent, seededPacketPolicy, Finset.mem_sdiff, Finset.mem_filter, ids, mem_packetIDsIn]
  constructor
  · rintro ⟨⟨hk, hq⟩, hn⟩
    obtain ⟨p, hp, hmem⟩ := (hcover k hk).mpr ⟨hq, hn⟩
    exact ⟨p, hp, hk, hmem⟩
  · rintro ⟨p, hp, hk, hmem⟩
    obtain ⟨hq, hn⟩ := (hcover k hk).mp ⟨p, hp, hmem⟩
    exact ⟨⟨hk, hq⟩, hn⟩

/-- The ambient Poisson restriction count counts precisely the corresponding
packet IDs in the ordered finite field. -/
theorem poissonConfigurationSplitCount_fst_eq_packetIDsIn
    (z : PoissonCellConfiguration α) (region : Set α) :
    (poissonConfigurationSplitCount region z).1 =
      (packetIDsIn Finset.univ z.2 region).card := by
  classical
  change (poissonPositionMarks region z.2).ncard = _
  have he : poissonPositionMarks region z.2 = ↑(packetIDsIn Finset.univ z.2 region) := by
    ext k
    simp [poissonPositionMarks]
  rw [he, Set.ncard_coe_finset]

variable {τ : Type*}

omit [MeasurableSpace β] in
/-- The finite marked Poisson configuration provides the exact count and
winner in a spatial partition of the enabled packet positions. The covering
condition is on the original labels, including the exclusion of delivered IDs. -/
theorem markedPacketPolicy_spatial_slot (z : PoissonCellConfiguration (τ × β))
    (available : ℕ → Set τ) (decision : ℕ → List ℕ → τ × β → Bool)
    (plan : CountScanPlan (PoissonCellConfiguration (τ × β)) (Set (τ × β)))
    (t : ℕ) (s : CollisionPolicyState (Fin z.1) ℕ)
    (hd : plan.pieces.Pairwise (fun p q => Disjoint p.label q.label))
    (hcover : ∀ k : Fin z.1, (∃ p ∈ plan.pieces, z.2 k ∈ p.label) ↔
      z.2 k ∈ markedPacketTestRegion available decision t s.reports ∧ k ∉ s.delivered)
    (hcount : ∀ p ∈ plan.pieces, p.count z = (poissonConfigurationSplitCount p.label z).1) :
    let report : PacketScanReport (Set (τ × β)) :=
      ⟨plan.pieces.map GenieCountPiece.label, plan.report z⟩
    (report.feedback, if report.feedback = 1 then report.decode.winner.bind (fun l =>
      collisionPacketWinner (packetIDsIn Finset.univ z.2 l)) else none) =
      feedbackPolicySlot (markedPacketPolicy z available decision) t s := by
  let ids := packetIDsIn Finset.univ z.2
  let sent := markedPacketPolicy z available decision t s.reports \ s.delivered
  change let report : PacketScanReport (Set (τ × β)) := _
         (report.feedback, if report.feedback = 1 then report.decode.winner.bind
           (fun l => collisionPacketWinner (ids l)) else none) =
           (min sent.card 2, collisionPacketWinner sent)
  refine plan.feedback_winner_of_partition z sent ids (spatialPacketIDs_pairwise _ _ _ hd) ?_ ?_
  · intro k
    simpa [sent, ids, markedPacketPolicy] using (hcover k).symm
  · intro p hp
    exact (hcount p hp).trans (poissonConfigurationSplitCount_fst_eq_packetIDsIn z p.label)

open Lean Elab Command in
run_cmd do
  for n in [``CountScanPlan.count_sum_eq_card_of_partition,
      ``CountScanPlan.packetScanOfPartition_report, ``CountScanPlan.feedback_winner_of_partition,
      ``genieCountTrace_stop_suffix, ``feedbackPolicy_slot_success_increment,
      ``seededPacketPolicy_spatial_slot,
      ``poissonConfigurationSplitCount_fst_eq_packetIDsIn, ``markedPacketPolicy_spatial_slot] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
