import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialTranscriptPartition

/-! The count report decodes the physical ternary feedback for any spatial policy. -/

open MeasureTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {α : Type*} [MeasurableSpace α]

/-- The count report recovers the number of selected undelivered packets,
capped at two. Intensity-null cuts are required to contain no packets. -/
theorem spatialSlotReport_feedback_eq_selected_count (μ : Measure α) (A : Set α)
    (cells : List (SpatialGenieCell α))
    (hd : cells.Pairwise (fun c d => Disjoint c.region d.region))
    (z : PoissonCellConfiguration α)
    (hs : z ∈ spatialGenieStateEvent spatialSlotCount cells)
    (hzero : ∀ c ∈ cells, μ (c.region ∩ A) = 0 → spatialSlotCount (c.region ∩ A) z = 0) :
    genieReportFeedback ((spatialSlotCountPlan μ spatialSlotCount A cells).report z) =
      min (spatialSlotCount (A \ spatialDeliveredRegion cells) z) 2 := by
  classical
  let plan := spatialSlotCountPlan μ spatialPacketCount A cells
  let ids := packetIDsIn Finset.univ z.2
  let delivered := ids (spatialDeliveredRegion cells)
  let sent := ids (A \ spatialDeliveredRegion cells)
  have hdel (k : Fin z.1) : k ∈ delivered ↔ z.2 k ∈ spatialDeliveredRegion cells := by
    simp [delivered, ids]
  have hcover (k : Fin z.1) : k ∈ sent ↔ ∃ p ∈ plan.pieces, k ∈ ids p.label := by
    simpa only [plan, sent, ids, mem_packetIDsIn, Finset.mem_univ, true_and, mem_sdiff, hdel] using
      (spatialSlotCountPlan_packet_cover μ A cells hd z delivered hs hdel hzero k).symm
  have hdisjoint : plan.pieces.Pairwise (fun p q => Disjoint (ids p.label) (ids q.label)) := by
    apply (spatialSlotCountPlan_pairwise μ spatialSlotCount A cells hd).imp
    intro p q hpq
    apply Finset.disjoint_left.mpr
    intro k hk hl
    exact Set.disjoint_left.mp hpq (mem_packetIDsIn _ _ _ _ |>.mp hk).2
      (mem_packetIDsIn _ _ _ _ |>.mp hl).2
  have hcount (p : GenieCountPiece (PoissonCellConfiguration α) (Set α)) (hp : p ∈ plan.pieces) :
      p.count z = (ids p.label).card := by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    exact poissonConfigurationSplitCount_fst_eq_packetIDsIn z q.hit
  have hfeedback : (⟨plan.pieces.map GenieCountPiece.label, plan.report z⟩ : PacketScanReport (Set α)).feedback =
      min sent.card 2 := congrArg Prod.fst (plan.feedback_winner_of_partition z sent ids hdisjoint hcover hcount)
  have hselected : sent.card = spatialSlotCount (A \ spatialDeliveredRegion cells) z :=
    (poissonConfigurationSplitCount_fst_eq_packetIDsIn z _).symm
  exact (plan.reportFeedback_eq z).trans (hfeedback.trans (congrArg (fun k : ℕ => min k 2) hselected))

/-- For any measurable policy based on the successive report lists, the
actual ternary count is the report decoder at every slot almost surely
under the finite-window Poisson law. -/
theorem spatialAdaptiveReport_feedback_eq_selected_count (μ : Measure α) {C : Set α}
    (hmC : MeasurableSet C) (hfC : μ C ≠ ∞)
    (policy : List (List GenieReveal) → Set α)
    (hmPolicy : ∀ h, MeasurableSet (policy h)) (hPolicy : ∀ h, policy h ⊆ C) :
    let prior := spatialPoissonCellLaw μ C
    let plan := spatialAdaptivePlan μ spatialSlotCount policy
    ∀ᵐ z ∂prior, ∀ t,
      let h := adaptiveCountScanHistory plan t z
      let cells := spatialAdaptiveState μ policy h
      genieReportFeedback ((plan t h).report z) =
        min (spatialSlotCount (policy h \ spatialDeliveredRegion cells) z) 2 := by
  let prior := spatialPoissonCellLaw μ C
  let plan := spatialAdaptivePlan μ spatialSlotCount policy
  have hnull : ∀ᵐ z ∂prior, ∀ h : List (List GenieReveal), ∀ c ∈ spatialAdaptiveState μ policy h,
      μ (c.region ∩ policy h) = 0 → spatialSlotCount (c.region ∩ policy h) z = 0 := by
    rw [ae_all_iff]
    intro h
    let Old := {c : SpatialGenieCell α // c ∈ spatialAdaptiveState μ policy h}
    letI : Countable Old := (spatialAdaptiveState μ policy h).finite_toSet.countable
    have hold : ∀ᵐ z ∂prior, ∀ c : Old,
        μ (c.1.region ∩ policy h) = 0 → spatialSlotCount (c.1.region ∩ policy h) z = 0 := by
      rw [ae_all_iff]
      intro c
      by_cases hz : μ (c.1.region ∩ policy h) = 0
      · have hcut := (spatialAdaptiveState_measurable μ policy hmPolicy h c.1 c.2).inter (hmPolicy h)
        exact (spatialPoissonCell_null_region_count_ae μ hmC hfC hcut hz).mono fun _ hc _ => hc
      · exact Filter.Eventually.of_forall fun _ hc => (hz hc).elim
    exact hold.mono fun _ hz c hc => hz ⟨c, hc⟩
  rw [ae_all_iff]
  intro t
  let f := adaptiveCountScanHistory plan t
  have hstates : ∀ᵐ z ∂prior, ∀ h : List (List GenieReveal), prior (f ⁻¹' {h}) ≠ 0 →
      f z = h → z ∈ spatialGenieStateEvent spatialSlotCount (spatialAdaptiveState μ policy h) := by
    rw [ae_all_iff]
    intro h
    by_cases hp : prior (f ⁻¹' {h}) ≠ 0
    · apply (spatialAdaptiveHistory_state μ prior spatialSlotCount policy spatialPacketCount_union t h hp).mono
      intro z heq _ hz
      exact heq.mp hz
    · exact Filter.Eventually.of_forall fun _ hpos => (hp hpos).elim
  filter_upwards [hnull, hstates, (spatialAdaptiveHistory_positive_partition μ hmC hfC policy hmPolicy hPolicy t).2]
    with z hz hstate hpos
  exact spatialSlotReport_feedback_eq_selected_count μ (policy (f z)) (spatialAdaptiveState μ policy (f z))
    (spatialAdaptiveState_pairwise μ policy (f z)) z (hstate (f z) hpos.1 rfl) (hz (f z))

open Lean Elab Command in
run_cmd do
  for theoremName in [``spatialSlotReport_feedback_eq_selected_count,
      ``spatialAdaptiveReport_feedback_eq_selected_count] do
    let extra := (← Lean.collectAxioms theoremName).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{theoremName} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
