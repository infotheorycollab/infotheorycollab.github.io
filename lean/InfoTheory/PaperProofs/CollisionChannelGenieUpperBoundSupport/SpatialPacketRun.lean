import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialAdaptiveGeometry
import Lean.Util.CollectAxioms

/-! The adaptive spatial transcript and the ordinary packet run agree slot by slot. -/

open MeasureTheory Set
open scoped MeasureTheory

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {α Ω ι : Type*}

private theorem genieDecode_counter_eq_of_length (s : GenieScanOutcome ι)
    (u : GenieScanOutcome Unit) (labels : List ι) (rs : List GenieReveal)
    (hs : s.counter = u.counter) (hlen : rs.length ≤ labels.length) :
    (genieDecode s labels rs).counter = (genieDecode u (rs.map (fun _ => ())) rs).counter := by
  induction rs generalizing labels s u with
  | nil => cases labels <;> exact hs
  | cons r rs ih =>
    cases labels with
    | nil => simp at hlen
    | cons l ls =>
      exact ih _ _ _ (by simp [GenieScanOutcome.addCount, hs]) (Nat.le_of_succ_le_succ hlen)

private theorem genieCountTrace_length_le (ω : Ω) (s : GenieScanOutcome ι)
    (ps : List (GenieCountPiece Ω ι)) : (genieCountTrace ω s ps).length ≤ ps.length := by
  induction ps generalizing s with
  | nil => simp [genieCountTrace]
  | cons p ps ih =>
    by_cases h : 2 ≤ s.counter
    · simp [genieCountTrace, h]
    · simpa [genieCountTrace, h] using
        Nat.succ_le_succ (ih (s.addCount p.label (genieReveal p.kind s.counter (p.count ω)).lowerBound))

/-- The count feedback can be recovered from reveals alone, since the
spatial labels are only used to look up the winning packet. -/
def genieReportFeedback (rs : List GenieReveal) : ℕ :=
  (genieDecode ⟨0, none⟩ (rs.map (fun _ => ())) rs).counter

theorem CountScanPlan.reportFeedback_eq (plan : CountScanPlan Ω ι) (ω : Ω) :
    genieReportFeedback (plan.report ω) =
      (⟨plan.pieces.map GenieCountPiece.label, plan.report ω⟩ : PacketScanReport ι).feedback := by
  have hlen : (plan.report ω).length ≤ (plan.pieces.map GenieCountPiece.label).length := by
    simpa [CountScanPlan.report] using genieCountTrace_length_le ω ⟨0, none⟩ plan.pieces
  exact (genieDecode_counter_eq_of_length (⟨0, none⟩ : GenieScanOutcome ι)
    ⟨0, none⟩ (plan.pieces.map GenieCountPiece.label) (plan.report ω) rfl hlen).symm

private theorem adaptiveCountScanHistory_length (plan : ℕ → List (List GenieReveal) → CountScanPlan Ω ι)
    (t : ℕ) (ω : Ω) : (adaptiveCountScanHistory plan t ω).length = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (List.cons _ (adaptiveCountScanHistory plan t ω)).length = t + 1
    simp [ih]

/-- Counts of packet IDs add on spatially disjoint regions. -/
theorem spatialPacketCount_union (z : PoissonCellConfiguration α) (S T : Set α)
    (h : Disjoint S T) :
    spatialPacketCount (S ∪ T) z = spatialPacketCount S z + spatialPacketCount T z := by
  classical
  let ids := packetIDsIn Finset.univ z.2
  have hu : ids (S ∪ T) = ids S ∪ ids T := by
    ext k
    simp [ids, mem_union]
  have hd : Disjoint (ids S) (ids T) := by
    apply Finset.disjoint_left.mpr
    intro k hs ht
    exact Set.disjoint_left.mp h (mem_packetIDsIn _ _ _ _ |>.mp hs).2
      (mem_packetIDsIn _ _ _ _ |>.mp ht).2
  simp only [spatialPacketCount, poissonConfigurationSplitCount_fst_eq_packetIDsIn]
  change (ids (S ∪ T)).card = (ids S).card + (ids T).card
  rw [hu, Finset.card_union_of_disjoint hd]

variable {τ β : Type*} [MeasurableSpace τ] [MeasurableSpace β]

/-- Apply the original marked-packet decision to the ternary feedback
decoded from each previous count report. -/
def markedSpatialPolicy (available : ℕ → Set τ) (decision : ℕ → List ℕ → τ × β → Bool)
    (h : List (List GenieReveal)) : Set (τ × β) :=
  markedPacketTestRegion available decision h.length (h.map genieReportFeedback)

def markedSpatialPlan (μ : Measure (τ × β)) (available : ℕ → Set τ)
    (decision : ℕ → List ℕ → τ × β → Bool) :
    ℕ → List (List GenieReveal) → CountScanPlan (PoissonCellConfiguration (τ × β)) (Set (τ × β)) :=
  spatialAdaptivePlan μ spatialPacketCount (markedSpatialPolicy available decision)

/-- The skipped null intersections for a realized slot contain no packets. -/
def markedSpatialNullCuts (μ : Measure (τ × β)) (available : ℕ → Set τ)
    (decision : ℕ → List ℕ → τ × β → Bool) (t : ℕ) (z : PoissonCellConfiguration (τ × β)) :
    Prop :=
  let policy := markedSpatialPolicy available decision
  let h := adaptiveCountScanHistory (markedSpatialPlan μ available decision) t z
  let A := policy h
  ∀ c ∈ spatialAdaptiveState μ policy h,
    μ (c.region ∩ A) = 0 → spatialPacketCount (c.region ∩ A) z = 0

/-- The spatial transcript agrees with the ordinary feedback history. At
each horizon the observed packet field satisfies the reconstructed state
event, and the delivered cells describe exactly the run's delivered IDs. -/
theorem markedSpatialRun_invariant (μ : Measure (τ × β)) (available : ℕ → Set τ)
    (decision : ℕ → List ℕ → τ × β → Bool) (z : PoissonCellConfiguration (τ × β))
    (hzero : ∀ t, markedSpatialNullCuts μ available decision t z)
    (t : ℕ) :
    let h := adaptiveCountScanHistory (markedSpatialPlan μ available decision) t z
    let cells := spatialAdaptiveState μ (markedSpatialPolicy available decision) h
    let s := collisionPolicyRun (feedbackPolicySlot (markedPacketPolicy z available decision)) t
    h.map genieReportFeedback = s.reports ∧ z ∈ spatialGenieStateEvent spatialPacketCount cells ∧
      ∀ k, k ∈ s.delivered ↔ z.2 k ∈ spatialDeliveredRegion cells := by
  let policy := markedSpatialPolicy available decision
  let plan := markedSpatialPlan μ available decision
  let step := feedbackPolicySlot (markedPacketPolicy z available decision)
  change let h := adaptiveCountScanHistory plan t z
         let cells := spatialAdaptiveState μ policy h
         let s := collisionPolicyRun step t
         h.map genieReportFeedback = s.reports ∧ z ∈ spatialGenieStateEvent spatialPacketCount cells ∧
           ∀ k, k ∈ s.delivered ↔ z.2 k ∈ spatialDeliveredRegion cells
  induction t with
  | zero =>
    simp [adaptiveCountScanHistory, adaptiveHistory, collisionPolicyRun, spatialAdaptiveState,
      spatialGenieStateEvent, spatialDeliveredRegion]
  | succ t ih =>
    let h := adaptiveCountScanHistory plan t z
    let cells := spatialAdaptiveState μ policy h
    let s := collisionPolicyRun step t
    let A := policy h
    let p := spatialSlotCountPlan μ spatialPacketCount A cells
    let report : PacketScanReport (Set (τ × β)) := ⟨p.pieces.map GenieCountPiece.label, p.report z⟩
    let nextWinner := if report.feedback = 1 then report.decode.winner.bind (fun R =>
      collisionPacketWinner (packetIDsIn Finset.univ z.2 R)) else none
    obtain ⟨hh, hs, hdel⟩ := ih
    have hA : A = markedPacketTestRegion available decision t s.reports := by
      change markedPacketTestRegion available decision h.length (h.map genieReportFeedback) = _
      rw [adaptiveCountScanHistory_length, hh]
    have hslot : (report.feedback, nextWinner) = step t s := by
      simpa only [report, p, nextWinner, hA, step] using
        markedPacketPolicy_spatialSlotCountPlan μ z available decision cells t s
          (spatialAdaptiveState_pairwise μ policy h) hs hdel (by
            dsimp only
            rw [← hA]
            exact hzero t)
    have hf : report.feedback = (step t s).1 := congrArg Prod.fst hslot
    have hw : nextWinner = (step t s).2 := congrArg Prod.snd hslot
    have hb : z ∈ p.before := by
      rw [show p.before = spatialGenieStateEvent spatialPacketCount cells from
        spatialSlotCountPlan_before μ spatialPacketCount A cells spatialPacketCount_union]
      exact hs
    have hr : z ∈ p.after (p.report z) := by
      rw [← p.before_inter_report]
      exact ⟨hb, rfl⟩
    have hsplit (w : PoissonCellConfiguration (τ × β)) (q : SpatialGeniePiece (τ × β))
        (hq : q ∈ spatialSlotPieces μ A cells) :
        spatialPacketCount (q.hit ∪ q.rest) w = spatialPacketCount q.hit w + spatialPacketCount q.rest w :=
      spatialPacketCount_union w _ _ (spatialSlotPieces_split_disjoint μ A cells q hq)
    rw [show p.after (p.report z) = _ from
      spatialSlotCountPlan_after μ spatialPacketCount A cells (p.report z) hsplit] at hr
    obtain ⟨next, hnext, hsnext⟩ := hr
    have hcells : spatialAdaptiveState μ policy (p.report z :: h) = next := by
      change (spatialSlotNext μ A cells (p.report z)).getD [] = next
      rw [hnext]
      rfl
    have hnew : ∀ k, k ∈ (s.advance (step t s)).delivered ↔
        z.2 k ∈ spatialDeliveredRegion next := by
      intro k
      change k ∈ ((step t s).2.elim s.delivered (fun u => insert u s.delivered)) ↔ _
      rw [← hw]
      exact spatialSlotNext_packet_delivered μ A cells next z s.delivered hnext hdel k
    change (genieReportFeedback (p.report z) :: h.map genieReportFeedback) =
        (step t s).1 :: s.reports ∧
      z ∈ spatialGenieStateEvent spatialPacketCount (spatialAdaptiveState μ policy (p.report z :: h)) ∧
      ∀ k, k ∈ (s.advance (step t s)).delivered ↔
        z.2 k ∈ spatialDeliveredRegion (spatialAdaptiveState μ policy (p.report z :: h))
    rw [hcells]
    refine ⟨?_, hsnext, hnew⟩
    rw [hh, p.reportFeedback_eq]
    exact congrArg (fun f => f :: s.reports) hf

/-- The physical slot's feedback is the capped count decoded from the
observed spatial report. -/
theorem markedSpatialRun_feedback (μ : Measure (τ × β)) (available : ℕ → Set τ)
    (decision : ℕ → List ℕ → τ × β → Bool) (z : PoissonCellConfiguration (τ × β))
    (hzero : ∀ t, markedSpatialNullCuts μ available decision t z)
    (t : ℕ) :
    let plan := markedSpatialPlan μ available decision
    let h := adaptiveCountScanHistory plan t z
    let step := feedbackPolicySlot (markedPacketPolicy z available decision)
    genieReportFeedback ((plan t h).report z) = (step t (collisionPolicyRun step t)).1 := by
  let h := adaptiveCountScanHistory (markedSpatialPlan μ available decision) t z
  let p := markedSpatialPlan μ available decision t h
  let step := feedbackPolicySlot (markedPacketPolicy z available decision)
  have hsucc := (markedSpatialRun_invariant μ available decision z hzero (t + 1)).1
  change genieReportFeedback (p.report z) :: h.map genieReportFeedback =
    (step t (collisionPolicyRun step t)).1 :: (collisionPolicyRun step t).reports at hsucc
  exact (List.cons.inj hsucc).1

/-- The ordinary cumulative success count of the finite marked packet
configuration. -/
def markedPacketRunSuccesses (available : ℕ → Set τ) (decision : ℕ → List ℕ → τ × β → Bool)
    (T : ℕ) (z : PoissonCellConfiguration (τ × β)) : ℕ :=
  packetSlotSuccessCount (feedbackRunWinner (fun _ : Unit => markedPacketPolicy z available decision)) T ()

/-- The actual slot contributes one delivery exactly when the spatial
report decodes to one transmission. -/
theorem markedSpatialRun_success_increment (μ : Measure (τ × β)) (available : ℕ → Set τ)
    (decision : ℕ → List ℕ → τ × β → Bool) (z : PoissonCellConfiguration (τ × β))
    (hzero : ∀ t, markedSpatialNullCuts μ available decision t z)
    (t : ℕ) :
    let plan := markedSpatialPlan μ available decision
    let h := adaptiveCountScanHistory plan t z
    (markedPacketRunSuccesses available decision (t + 1) z : ℝ) -
      (markedPacketRunSuccesses available decision t z : ℝ) =
    if genieReportFeedback ((plan t h).report z) = 1 then 1 else 0 := by
  let policy := markedPacketPolicy z available decision
  let s := collisionPolicyRun (feedbackPolicySlot policy) t
  let sent := policy t s.reports \ s.delivered
  have hf := markedSpatialRun_feedback μ available decision z hzero t
  let h := adaptiveCountScanHistory (markedSpatialPlan μ available decision) t z
  let p := markedSpatialPlan μ available decision t h
  change genieReportFeedback (p.report z) = min sent.card 2 at hf
  have hc : sent.card = 1 ↔ genieReportFeedback (p.report z) = 1 := by
    rw [hf]
    omega
  have hnext := feedbackPolicy_slot_success_increment (fun _ : Unit => policy) () t
  change (markedPacketRunSuccesses available decision (t + 1) z : ℝ) -
    (markedPacketRunSuccesses available decision t z : ℝ) = (if sent.card = 1 then 1 else 0) at hnext
  exact hnext.trans (if_congr hc rfl rfl)

/-- Under the almost-sure null-cut property, the packet success increment
agrees almost surely at every slot with the adaptive count-one indicator. -/
theorem markedSpatialRun_success_increment_ae (μ : Measure (τ × β))
    (P : Measure (PoissonCellConfiguration (τ × β))) (available : ℕ → Set τ)
    (decision : ℕ → List ℕ → τ × β → Bool)
    (hzero : ∀ t, ∀ᵐ z ∂P, markedSpatialNullCuts μ available decision t z) :
    ∀ᵐ z ∂P, ∀ t : ℕ,
      let plan := markedSpatialPlan μ available decision
      let h := adaptiveCountScanHistory plan t z
      (markedPacketRunSuccesses available decision (t + 1) z : ℝ) -
        (markedPacketRunSuccesses available decision t z : ℝ) =
      if genieReportFeedback ((plan t h).report z) = 1 then 1 else 0 := by
  filter_upwards [ae_all_iff.mpr hzero] with z hz t
  exact markedSpatialRun_success_increment μ available decision z hz t

open Lean Elab Command in
run_cmd do
  for n in [``CountScanPlan.reportFeedback_eq, ``spatialPacketCount_union,
      ``markedSpatialRun_invariant, ``markedSpatialRun_feedback,
      ``markedSpatialRun_success_increment, ``markedSpatialRun_success_increment_ae] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
