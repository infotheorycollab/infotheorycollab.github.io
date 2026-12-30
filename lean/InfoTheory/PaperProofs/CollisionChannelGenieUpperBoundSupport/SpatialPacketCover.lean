import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialScanPlan
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.PacketScanCompatibility
import Lean.Util.CollectAxioms

/-! Membership and count compatibility for the concrete spatial scan. -/

open MeasureTheory Set

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {α Ω : Type*} [MeasurableSpace α]

/-- A delivered cell contains only a packet already delivered by the run. -/
def spatialDeliveredRegion (cells : List (SpatialGenieCell α)) : Set α :=
  {x | ∃ c ∈ cells, c.status = .delivered ∧ x ∈ c.region}

private theorem SpatialGenieCell.planPiece_hit {μ : Measure α} {A : Set α}
    {c : SpatialGenieCell α} {p : SpatialGeniePiece α} (h : c.planPiece μ A = some p) :
    p.hit = c.region ∩ A ∧ c.status ≠ .delivered := by
  classical
  obtain ⟨C, k⟩ := c
  by_cases hz : μ (C ∩ A) = 0 <;>
    cases k <;> simp [planPiece, SpatialCellStatus.scanKind, hz] at h
  all_goals subst p; simp

private theorem SpatialGenieCell.exists_planPiece {μ : Measure α} {A : Set α}
    (c : SpatialGenieCell α) (he : c.status ≠ .empty) (hd : c.status ≠ .delivered)
    (hz : μ (c.region ∩ A) ≠ 0) :
    ∃ p, c.planPiece μ A = some p := by
  classical
  obtain ⟨C, k⟩ := c
  cases k <;> simp_all [planPiece, SpatialCellStatus.scanKind]

omit [MeasurableSpace α] in
theorem mem_spatialFreshRegion {A : Set α} {cells : List (SpatialGenieCell α)}
    {x : α} :
    x ∈ spatialFreshRegion A cells ↔ x ∈ A ∧ ∀ c ∈ cells, x ∉ c.region := by
  simp only [spatialFreshRegion, mem_sdiff, mem_iUnion, not_exists]

omit [MeasurableSpace α] in
theorem spatialGenieCell_disjoint_of_ne {cells : List (SpatialGenieCell α)}
    (h : cells.Pairwise (fun c d => Disjoint c.region d.region))
    {c d : SpatialGenieCell α} (hc : c ∈ cells) (hd : d ∈ cells) (hne : c ≠ d) :
    Disjoint c.region d.region := by
  induction cells with
  | nil => simp at hc
  | cons a cells ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hc with hca | hcm
    · rcases List.mem_cons.mp hd with hda | hdm
      · exact (hne (hca.trans hda.symm)).elim
      · rw [hca]
        exact hhead _ hdm
    · rcases List.mem_cons.mp hd with hda | hdm
      · rw [hda]
        exact (hhead _ hcm).symm
      · exact ih htail hcm hdm

/-- Old pieces inherit disjointness from their parent cells, and the final
fresh piece is outside every parent cell. -/
theorem spatialSlotPieces_pairwise (μ : Measure α) (A : Set α)
    (cells : List (SpatialGenieCell α))
    (hd : cells.Pairwise (fun c d => Disjoint c.region d.region)) :
    (spatialSlotPieces μ A cells).Pairwise (fun p q => Disjoint p.hit q.hit) := by
  unfold spatialSlotPieces
  apply List.pairwise_append.mpr
  refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
  · exact hd.filterMap (SpatialGenieCell.planPiece μ A) (fun c d h p hp q hq => by
      rw [(SpatialGenieCell.planPiece_hit hp).1, (SpatialGenieCell.planPiece_hit hq).1]
      exact h.mono inter_subset_left inter_subset_left)
  · intro p hp q hq
    have hq' := List.mem_singleton.mp hq
    subst q
    obtain ⟨c, hc, hpc⟩ := List.mem_filterMap.mp hp
    rw [(SpatialGenieCell.planPiece_hit hpc).1]
    exact Set.disjoint_left.mpr fun x hx hfresh =>
      (mem_spatialFreshRegion.mp hfresh).2 c hc hx.1

/-- The corresponding count-piece labels form the same disjoint list of
spatial regions. -/
theorem spatialSlotCountPlan_pairwise (μ : Measure α) (count : Set α → Ω → ℕ)
    (A : Set α) (cells : List (SpatialGenieCell α))
    (hd : cells.Pairwise (fun c d => Disjoint c.region d.region)) :
    (spatialSlotCountPlan μ count A cells).pieces.Pairwise
      (fun p q => Disjoint p.label q.label) :=
  List.pairwise_map.mpr (spatialSlotPieces_pairwise μ A cells hd)

/-- A point in the action is covered by the live pieces exactly when it has
not been delivered, provided skipped empty cells and null cuts contain no
such point. -/
theorem spatialSlotPieces_mem_iff (μ : Measure α) (A : Set α)
    (cells : List (SpatialGenieCell α))
    (hd : cells.Pairwise (fun c d => Disjoint c.region d.region))
    (x : α) (he : ∀ c ∈ cells, c.status = .empty → x ∉ c.region)
    (hzero : ∀ c ∈ cells, μ (c.region ∩ A) = 0 → x ∉ c.region ∩ A) :
    (∃ p ∈ spatialSlotPieces μ A cells, x ∈ p.hit) ↔
      x ∈ A ∧ x ∉ spatialDeliveredRegion cells := by
  classical
  constructor
  · rintro ⟨p, hp, hx⟩
    rcases List.mem_append.mp hp with hold | hfresh
    · obtain ⟨c, hc, hpc⟩ := List.mem_filterMap.mp hold
      obtain ⟨hhit, hlive⟩ := SpatialGenieCell.planPiece_hit hpc
      rw [hhit] at hx
      refine ⟨hx.2, ?_⟩
      rintro ⟨d, hd', hdel, hxd⟩
      have hne : c ≠ d := fun hcd => hlive (by simpa [hcd] using hdel)
      exact Set.disjoint_left.mp (spatialGenieCell_disjoint_of_ne hd hc hd' hne) hx.1 hxd
    · have h := List.mem_singleton.mp hfresh
      subst p
      obtain ⟨ha, hf⟩ := mem_spatialFreshRegion.mp hx
      refine ⟨ha, ?_⟩
      rintro ⟨c, hc, _, hxc⟩
      exact hf c hc hxc
  · rintro ⟨ha, hnot⟩
    by_cases hinside : ∃ c ∈ cells, x ∈ c.region
    · obtain ⟨c, hc, hxc⟩ := hinside
      have hc' : c.status ≠ .empty := fun h => he c hc h hxc
      have hd' : c.status ≠ .delivered := fun h => hnot ⟨c, hc, h, hxc⟩
      have hz : μ (c.region ∩ A) ≠ 0 := fun h => hzero c hc h ⟨hxc, ha⟩
      obtain ⟨p, hp⟩ := c.exists_planPiece hc' hd' hz
      exact ⟨p, List.mem_append_left _ (List.mem_filterMap.mpr ⟨c, hc, hp⟩),
        (SpatialGenieCell.planPiece_hit hp).1.symm ▸ ⟨hxc, ha⟩⟩
    · refine ⟨⟨spatialFreshRegion A cells, ∅, .fresh⟩, by simp [spatialSlotPieces], ?_⟩
      exact mem_spatialFreshRegion.mpr ⟨ha, fun c hc hx => hinside ⟨c, hc, hx⟩⟩

/-- The number of indexed packets in a region of the finite configuration. -/
def spatialPacketCount (R : Set α) (z : PoissonCellConfiguration α) : ℕ :=
  (poissonConfigurationSplitCount R z).1

omit [MeasurableSpace α] in
theorem spatialPacketCount_zero_no_packet (z : PoissonCellConfiguration α)
    (R : Set α) (hz : spatialPacketCount R z = 0) (k : Fin z.1) :
    z.2 k ∉ R := by
  apply fun hk => Finset.notMem_empty k ?_
  have hcard : (packetIDsIn Finset.univ z.2 R).card = 0 :=
    (poissonConfigurationSplitCount_fst_eq_packetIDsIn z R).symm.trans hz
  have hmem : k ∈ packetIDsIn Finset.univ z.2 R := mem_packetIDsIn _ _ _ _ |>.mpr ⟨by simp, hk⟩
  simpa only [Finset.card_eq_zero.mp hcard] using hmem

/-- The live count pieces cover exactly the actual undelivered packet IDs
selected by the current transmission region. Empty old cells are ruled out
by the spatial state event, and null old cuts by their zero packet counts. -/
theorem spatialSlotCountPlan_packet_cover (μ : Measure α) (A : Set α)
    (cells : List (SpatialGenieCell α))
    (hd : cells.Pairwise (fun c d => Disjoint c.region d.region))
    (z : PoissonCellConfiguration α) (delivered : Finset (Fin z.1))
    (hs : z ∈ spatialGenieStateEvent spatialPacketCount cells)
    (hdel : ∀ k, k ∈ delivered ↔ z.2 k ∈ spatialDeliveredRegion cells)
    (hzero : ∀ c ∈ cells, μ (c.region ∩ A) = 0 → spatialPacketCount (c.region ∩ A) z = 0)
    (k : Fin z.1) :
    (∃ p ∈ (spatialSlotCountPlan μ spatialPacketCount A cells).pieces, z.2 k ∈ p.label) ↔
      z.2 k ∈ A ∧ k ∉ delivered := by
  have hcover := spatialSlotPieces_mem_iff μ A cells hd (z.2 k)
    (fun c hc he => spatialPacketCount_zero_no_packet z c.region
      (show spatialPacketCount c.region z = 0 by
        have h := hs c hc
        simpa [he, SpatialCellStatus.allowed] using h) k)
    (fun c hc hz => spatialPacketCount_zero_no_packet z _ (hzero c hc hz) k)
  rw [hdel]
  refine Iff.trans ?_ hcover
  change (∃ p ∈ (spatialSlotPieces μ A cells).map (fun q => q.toCount spatialPacketCount),
      z.2 k ∈ p.label) ↔ _
  constructor
  · rintro ⟨p, hp, hx⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ⟨q, hq, hx⟩
  · rintro ⟨p, hp, hx⟩
    exact ⟨p.toCount spatialPacketCount, List.mem_map.mpr ⟨p, hp, rfl⟩, hx⟩

variable {τ β : Type*} [MeasurableSpace τ] [MeasurableSpace β]

/-- For the actual marked packet policy, the concrete scan produces the
same feedback and packet winner as direct execution of the policy. -/
theorem markedPacketPolicy_spatialSlotCountPlan
    (μ : Measure (τ × β)) (z : PoissonCellConfiguration (τ × β))
    (available : ℕ → Set τ) (decision : ℕ → List ℕ → τ × β → Bool)
    (cells : List (SpatialGenieCell (τ × β))) (t : ℕ)
    (s : CollisionPolicyState (Fin z.1) ℕ)
    (hd : cells.Pairwise (fun c d => Disjoint c.region d.region))
    (hs : z ∈ spatialGenieStateEvent spatialPacketCount cells)
    (hdel : ∀ k, k ∈ s.delivered ↔ z.2 k ∈ spatialDeliveredRegion cells)
    (hzero : let A := markedPacketTestRegion available decision t s.reports
      ∀ c ∈ cells, μ (c.region ∩ A) = 0 → spatialPacketCount (c.region ∩ A) z = 0) :
    let A := markedPacketTestRegion available decision t s.reports
    let plan := spatialSlotCountPlan μ spatialPacketCount A cells
    let report : PacketScanReport (Set (τ × β)) :=
      ⟨plan.pieces.map GenieCountPiece.label, plan.report z⟩
    (report.feedback, if report.feedback = 1 then report.decode.winner.bind (fun l =>
      collisionPacketWinner (packetIDsIn Finset.univ z.2 l)) else none) =
      feedbackPolicySlot (markedPacketPolicy z available decision) t s := by
  let A := markedPacketTestRegion available decision t s.reports
  refine markedPacketPolicy_spatial_slot z available decision
    (spatialSlotCountPlan μ spatialPacketCount A cells) t s
    (spatialSlotCountPlan_pairwise μ spatialPacketCount A cells hd)
    (spatialSlotCountPlan_packet_cover μ A cells hd z s.delivered hs hdel hzero)
    ?_
  intro p hp
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
  rfl

private theorem SpatialGeniePiece.before_not_delivered (p : SpatialGeniePiece α)
    {c : SpatialGenieCell α} (hc : c ∈ p.before) : c.status ≠ .delivered := by
  cases hk : p.kind <;> simp [SpatialGeniePiece.before, hk] at hc
  all_goals subst c; simp

private theorem SpatialGeniePiece.after_not_delivered (p : SpatialGeniePiece α)
    {k : ℕ} {r : GenieReveal} {cells : List (SpatialGenieCell α)}
    (h : p.after k r = some cells) {c : SpatialGenieCell α} (hc : c ∈ cells) :
    c.status ≠ .delivered := by
  classical
  unfold SpatialGeniePiece.after at h
  split at h
  next =>
    obtain rfl := Option.some.inj h
    rcases List.mem_cons.mp hc with rfl | hrest
    · cases r <;> simp [SpatialGeniePiece.hitStatus]
    · cases hk : p.kind <;> cases r <;> simp [SpatialGeniePiece.restCells, hk] at hrest
      all_goals subst c; simp
  next => contradiction

private theorem spatialGenieScanAfter_not_delivered (s : GenieScanOutcome (Set α))
    (ps : List (SpatialGeniePiece α)) (rs : List GenieReveal)
    {cells : List (SpatialGenieCell α)} (h : spatialGenieScanAfter s ps rs = some cells)
    {c : SpatialGenieCell α} (hc : c ∈ cells) : c.status ≠ .delivered := by
  induction ps generalizing s rs cells with
  | nil => cases rs <;> simp_all [spatialGenieScanAfter]
  | cons p ps ih =>
    by_cases hstop : 2 ≤ s.counter
    · cases rs with
      | nil =>
        have hcells : (p :: ps).flatMap SpatialGeniePiece.before = cells := by
          simpa [spatialGenieScanAfter, hstop] using h
        rw [← hcells] at hc
        obtain ⟨q, _, hq⟩ := List.mem_flatMap.mp hc
        exact q.before_not_delivered hq
      | cons r rs => simp [spatialGenieScanAfter, hstop] at h
    · cases rs with
      | nil => simp [spatialGenieScanAfter, hstop] at h
      | cons r rs =>
        cases hp : p.after s.counter r with
        | none => simp [spatialGenieScanAfter, hstop, hp] at h
        | some first =>
          cases ht : spatialGenieScanAfter (s.addCount p.hit r.lowerBound) ps rs with
          | none => simp [spatialGenieScanAfter, hstop, hp, ht] at h
          | some rest =>
            have hcells : first ++ rest = cells := by
              simpa [spatialGenieScanAfter, hstop, hp, ht] using h
            rw [← hcells] at hc
            rcases List.mem_append.mp hc with hc | hc
            · exact p.after_not_delivered hp hc
            · exact ih _ _ ht hc

private theorem genieDecode_winner_counter_one {ι : Type*} (s : GenieScanOutcome ι) (labels : List ι)
    (rs : List GenieReveal) (hs : ∀ i, s.winner = some i → s.counter = 1)
    (i : ι) (hw : (genieDecode s labels rs).winner = some i) :
    (genieDecode s labels rs).counter = 1 := by
  induction labels generalizing s rs with
  | nil => exact hs i hw
  | cons j js ih =>
    cases rs with
    | nil => exact hs i hw
    | cons r rs =>
      apply ih _ rs _ hw
      intro k hk
      change min (s.counter + r.lowerBound) 2 = 1
      by_contra hn
      simp [GenieScanOutcome.addCount, hn] at hk

private theorem spatialGenieScanAfter_winner_held (s : GenieScanOutcome (Set α))
    (ps : List (SpatialGeniePiece α)) (rs : List GenieReveal)
    {cells : List (SpatialGenieCell α)} (h : spatialGenieScanAfter s ps rs = some cells)
    {Q : Set α} (hw : (genieDecode s (ps.map SpatialGeniePiece.hit) rs).winner = some Q)
    (hc : (genieDecode s (ps.map SpatialGeniePiece.hit) rs).counter = 1) :
    (s.counter = 1 ∧ s.winner = some Q) ∨ ⟨Q, .held⟩ ∈ cells := by
  classical
  induction ps generalizing s rs cells with
  | nil => exact Or.inl ⟨hc, hw⟩
  | cons p ps ih =>
    by_cases hstop : 2 ≤ s.counter
    · cases rs with
      | nil => exact Or.inl ⟨hc, hw⟩
      | cons r rs => simp [spatialGenieScanAfter, hstop] at h
    · cases rs with
      | nil => simp [spatialGenieScanAfter, hstop] at h
      | cons r rs =>
        cases hp : p.after s.counter r with
        | none => simp [spatialGenieScanAfter, hstop, hp] at h
        | some first =>
          cases ht : spatialGenieScanAfter (s.addCount p.hit r.lowerBound) ps rs with
          | none => simp [spatialGenieScanAfter, hstop, hp, ht] at h
          | some rest =>
            have hcells : first ++ rest = cells := by
              simpa [spatialGenieScanAfter, hstop, hp, ht] using h
            rcases ih _ _ ht hw hc with ⟨hcounter, hwinner⟩ | hm
            · change min (s.counter + r.lowerBound) 2 = 1 at hcounter
              change (if min (s.counter + r.lowerBound) 2 = 1 then
                (if s.counter = 0 then some p.hit else s.winner) else none) = some Q at hwinner
              by_cases hz : s.counter = 0
              · have hQ : p.hit = Q := by
                  rw [if_pos hcounter, if_pos hz] at hwinner
                  exact Option.some.inj hwinner
                have hlower : r.lowerBound = 1 := by omega
                have hv : p.reportValid s.counter r := by
                  by_contra hn
                  simp [SpatialGeniePiece.after, hn] at hp
                have hr : r = .one := by
                  cases r <;> simp_all [SpatialGeniePiece.reportValid, GenieReveal.lowerBound]
                subst r
                have hfirst : first = ⟨p.hit, .held⟩ :: p.restCells .one := by
                  simpa [SpatialGeniePiece.after, hv, SpatialGeniePiece.hitStatus] using hp.symm
                right
                rw [← hcells, hfirst, hQ]
                simp
              · exact Or.inl ⟨by omega, by simpa [hcounter, hz] using hwinner⟩
            · exact Or.inr (hcells ▸ List.mem_append_right first hm)

omit [MeasurableSpace α] in
private theorem spatialDeliveredRegion_append (xs ys : List (SpatialGenieCell α)) :
    spatialDeliveredRegion (xs ++ ys) = spatialDeliveredRegion xs ∪ spatialDeliveredRegion ys := by
  ext x
  constructor
  · rintro ⟨c, hc, hs, hx⟩
    exact (List.mem_append.mp hc).imp (fun h => ⟨c, h, hs, hx⟩) (fun h => ⟨c, h, hs, hx⟩)
  · rintro (⟨c, hc, hs, hx⟩ | ⟨c, hc, hs, hx⟩)
    · exact ⟨c, List.mem_append_left _ hc, hs, hx⟩
    · exact ⟨c, List.mem_append_right _ hc, hs, hx⟩

private theorem spatialDeliveredRegion_untouched (μ : Measure α) (A : Set α)
    (cells : List (SpatialGenieCell α)) :
    spatialDeliveredRegion (spatialUntouchedCells μ A cells) = spatialDeliveredRegion cells := by
  ext x
  constructor
  · rintro ⟨c, hc, hs, hx⟩
    exact ⟨c, (List.mem_filter.mp hc).1, hs, hx⟩
  · rintro ⟨c, hc, hs, hx⟩
    refine ⟨c, List.mem_filter.mpr ⟨hc, ?_⟩, hs, hx⟩
    simp [SpatialGenieCell.planPiece, hs, SpatialCellStatus.scanKind]

omit [MeasurableSpace α] in
private theorem spatialDeliveredRegion_empty_of_not_delivered (cells : List (SpatialGenieCell α))
    (h : ∀ c ∈ cells, c.status ≠ .delivered) : spatialDeliveredRegion cells = ∅ := by
  ext x
  refine ⟨?_, fun hx => hx.elim⟩
  rintro ⟨c, hc, hs, _⟩
  exact (h c hc hs).elim

omit [MeasurableSpace α] in
private theorem spatialDeliveredRegion_mark_held (cells : List (SpatialGenieCell α))
    (Q : Set α) (hheld : ⟨Q, .held⟩ ∈ cells) (h : ∀ c ∈ cells, c.status ≠ .delivered) :
    spatialDeliveredRegion (cells.map (fun c => by
      classical
      exact if c.region = Q ∧ c.status = .held then ⟨c.region, .delivered⟩ else c)) = Q := by
  classical
  ext x
  constructor
  · rintro ⟨c, hc, hs, hx⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    by_cases hdQ : d.region = Q ∧ d.status = .held
    · simpa [hdQ, hdQ.1] using hx
    · exact (h d hd (by simpa [hdQ] using hs)).elim
  · intro hx
    refine ⟨⟨Q, .delivered⟩, List.mem_map.mpr ⟨⟨Q, .held⟩, hheld, by simp⟩, rfl, hx⟩

/-- The transition keeps all earlier delivered cells and adds precisely the
winning region, if a winner is reported. -/
theorem spatialSlotNext_deliveredRegion (μ : Measure α) (A : Set α)
    (cells : List (SpatialGenieCell α)) (rs : List GenieReveal)
    (next : List (SpatialGenieCell α)) (hn : spatialSlotNext μ A cells rs = some next) :
    let labels := (spatialSlotPieces μ A cells).map SpatialGeniePiece.hit
    let winner := (genieDecode ⟨0, none⟩ labels rs).winner
    spatialDeliveredRegion next = spatialDeliveredRegion cells ∪ winner.elim ∅ id := by
  classical
  let ps := spatialSlotPieces μ A cells
  let init : GenieScanOutcome (Set α) := ⟨0, none⟩
  change spatialDeliveredRegion next = spatialDeliveredRegion cells ∪
    (genieDecode init (ps.map SpatialGeniePiece.hit) rs).winner.elim ∅ id
  unfold spatialSlotNext at hn
  change (spatialGenieScanAfter init ps rs).map _ = some next at hn
  cases hs : spatialGenieScanAfter init ps rs with
  | none => simp [hs] at hn
  | some selected =>
    have hsel (c : SpatialGenieCell α) (hc : c ∈ selected) : c.status ≠ .delivered :=
      spatialGenieScanAfter_not_delivered init ps rs hs hc
    cases hw : (genieDecode init (ps.map SpatialGeniePiece.hit) rs).winner with
    | none =>
      have hnone : (genieDecode ⟨0, none⟩
          ((spatialSlotPieces μ A cells).map SpatialGeniePiece.hit) rs).winner = none := hw
      simp only [hs, hnone, Option.map_some, Option.some.injEq] at hn
      rw [← hn, spatialDeliveredRegion_append, spatialDeliveredRegion_untouched,
        spatialDeliveredRegion_empty_of_not_delivered _ hsel]
      simp
    | some Q =>
      have hsome : (genieDecode ⟨0, none⟩
          ((spatialSlotPieces μ A cells).map SpatialGeniePiece.hit) rs).winner = some Q := hw
      simp only [hs, hsome, Option.map_some, Option.some.injEq] at hn
      have hc := genieDecode_winner_counter_one init _ rs (by simp [init]) Q hw
      have hheld : ⟨Q, .held⟩ ∈ selected := by
        rcases spatialGenieScanAfter_winner_held init ps rs hs hw hc with h | h
        · simp [init] at h
        · exact h
      rw [← hn, spatialDeliveredRegion_append, spatialDeliveredRegion_untouched,
        spatialDeliveredRegion_mark_held _ Q hheld hsel] <;> rfl

/-- The winning region of an observed report contains one packet in the
original configuration. -/
theorem spatialSlotCountPlan_winner_count_one (μ : Measure α) (A : Set α)
    (cells : List (SpatialGenieCell α)) (z : PoissonCellConfiguration α)
    (Q : Set α)
    (hw : let plan := spatialSlotCountPlan μ spatialPacketCount A cells
      let report : PacketScanReport (Set α) := ⟨plan.pieces.map GenieCountPiece.label, plan.report z⟩
      report.decode.winner = some Q) :
    spatialPacketCount Q z = 1 := by
  let plan := spatialSlotCountPlan μ spatialPacketCount A cells
  let init : GenieScanOutcome (Set α) := ⟨0, none⟩
  let labels := plan.pieces.map GenieCountPiece.label
  have hw' : (genieDecode init labels (plan.report z)).winner = some Q := hw
  have hc := genieDecode_winner_counter_one init labels (plan.report z) (by simp [init]) Q hw'
  have hd : genieDecode init labels (plan.report z) = genieCountOutcome z init plan.pieces :=
    genieDecode_eq_countOutcome z init plan.pieces
  rw [hd] at hw' hc
  rcases genieCountOutcome_winner z init plan.pieces hc with h | ⟨q, hq, hcount, hlabel⟩
  · simp [init] at h
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
    change spatialPacketCount p.hit z = 1 at hcount
    have he : p.hit = Q := Option.some.inj (hlabel.symm.trans hw')
    exact he ▸ hcount

/-- Resolving the winning region to its unique packet preserves the delivered
ID invariant across a concrete scan transition. -/
theorem spatialSlotNext_packet_delivered (μ : Measure α) (A : Set α)
    (cells next : List (SpatialGenieCell α)) (z : PoissonCellConfiguration α)
    (delivered : Finset (Fin z.1))
    (hn : let plan := spatialSlotCountPlan μ spatialPacketCount A cells
      spatialSlotNext μ A cells (plan.report z) = some next)
    (hdel : ∀ k, k ∈ delivered ↔ z.2 k ∈ spatialDeliveredRegion cells) :
    let plan := spatialSlotCountPlan μ spatialPacketCount A cells
    let report : PacketScanReport (Set α) := ⟨plan.pieces.map GenieCountPiece.label, plan.report z⟩
    let winner := if report.feedback = 1 then report.decode.winner.bind (fun l =>
      collisionPacketWinner (packetIDsIn Finset.univ z.2 l)) else none
    ∀ k, k ∈ winner.elim delivered (fun p => insert p delivered) ↔
      z.2 k ∈ spatialDeliveredRegion next := by
  classical
  let plan := spatialSlotCountPlan μ spatialPacketCount A cells
  let report : PacketScanReport (Set α) := ⟨plan.pieces.map GenieCountPiece.label, plan.report z⟩
  have hlabels : plan.pieces.map GenieCountPiece.label =
      (spatialSlotPieces μ A cells).map SpatialGeniePiece.hit := by
    simp [plan, spatialSlotCountPlan, List.map_map, Function.comp_def, SpatialGeniePiece.toCount]
  have hregion : spatialDeliveredRegion next =
      spatialDeliveredRegion cells ∪ report.decode.winner.elim ∅ id := by
    rw [show report.decode = genieDecode ⟨0, none⟩
      ((spatialSlotPieces μ A cells).map SpatialGeniePiece.hit) (plan.report z) by
        change genieDecode _ (plan.pieces.map GenieCountPiece.label) _ = _
        rw [hlabels]]
    exact spatialSlotNext_deliveredRegion μ A cells (plan.report z) next hn
  change ∀ k, k ∈ (if report.feedback = 1 then report.decode.winner.bind (fun l =>
      collisionPacketWinner (packetIDsIn Finset.univ z.2 l)) else none).elim delivered
        (fun p => insert p delivered) ↔ z.2 k ∈ spatialDeliveredRegion next
  intro k
  cases hw : report.decode.winner with
  | none =>
    rw [hregion]
    simpa [hw] using hdel k
  | some Q =>
    have hfeedback : report.feedback = 1 :=
      genieDecode_winner_counter_one ⟨0, none⟩ _ _ (by simp) Q hw
    have hcount : (packetIDsIn Finset.univ z.2 Q).card = 1 :=
      (poissonConfigurationSplitCount_fst_eq_packetIDsIn z Q).symm.trans
        (spatialSlotCountPlan_winner_count_one μ A cells z Q hw)
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcount
    have hwin := (collisionPacketWinner_eq_some _ _).mpr hp
    have hpoint : z.2 k ∈ Q ↔ k = p := by
      have hm := mem_packetIDsIn Finset.univ z.2 Q k
      simpa [hp] using hm.symm
    simp [hfeedback, hw, hwin, hregion, hpoint, hdel, or_comm]

open Lean Elab Command in
run_cmd do
  for n in [``spatialSlotPieces_pairwise, ``spatialSlotCountPlan_pairwise,
      ``spatialSlotPieces_mem_iff, ``spatialPacketCount_zero_no_packet,
      ``spatialSlotCountPlan_packet_cover, ``markedPacketPolicy_spatialSlotCountPlan, ``spatialSlotNext_deliveredRegion,
      ``spatialSlotCountPlan_winner_count_one, ``spatialSlotNext_packet_delivered] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
