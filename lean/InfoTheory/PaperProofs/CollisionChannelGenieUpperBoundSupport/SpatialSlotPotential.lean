import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SlotAccounting
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialScanPlan

/-! The potential of the geometric state reconstructed from a slot report. -/

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

open MeasureTheory Set
open scoped NNReal

noncomputable section

variable {α Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

/-- A spatial cell gives its contribution to the manuscript potential state. -/
def SpatialGenieCell.toPotentialState (mass : Set α → ℝ≥0) (cell : SpatialGenieCell α) :
    PotentialState :=
  match cell.status with
  | .held => .singletonCell
  | .nonempty => .oneCell (mass cell.region) (mass cell.region).property
  | .multiple => .twoCell (mass cell.region) (mass cell.region).property
  | .empty | .delivered => .empty

/-- Project the geometric state to the existing potential state. -/
def spatialGeniePotentialState (mass : Set α → ℝ≥0) : List (SpatialGenieCell α) → PotentialState
  | [] => .empty
  | cell :: cells => (cell.toPotentialState mass).append (spatialGeniePotentialState mass cells)

theorem spatialGeniePotentialState_append (mass : Set α → ℝ≥0)
    (xs ys : List (SpatialGenieCell α)) (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) :
    (spatialGeniePotentialState mass (xs ++ ys)).potential c ψ₁ ψ₂ =
      (spatialGeniePotentialState mass xs).potential c ψ₁ ψ₂ +
        (spatialGeniePotentialState mass ys).potential c ψ₁ ψ₂ := by
  induction xs with
  | nil => simp [spatialGeniePotentialState]
  | cons x xs ih =>
    simp [spatialGeniePotentialState, PotentialState.potential_append, ih, add_assoc]

/-- An old spatial split, with its actual region count and additive mass.
For a measure, the mass equation is supplied by a disjoint finite split. -/
structure SpatialAccountingPiece (mass : Set α → ℝ≥0) (count : Set α → Ω → ℕ) (ν : Measure Ω) where
  geometry : SpatialGeniePiece α
  old : geometry.kind ≠ .fresh
  observation : OperationalCountObservation ν
  count_eq : observation.count = count geometry.hit
  mass_eq : mass (geometry.hit ∪ geometry.rest) = mass geometry.hit + mass geometry.rest

/-- The cell accounting associated with the geometric old-cell split. -/
def SpatialAccountingPiece.accounting {mass : Set α → ℝ≥0} {count : Set α → Ω → ℕ}
    (p : SpatialAccountingPiece mass count ν) : SlotAccountingPiece ν :=
  ⟨p.observation, match h : p.geometry.kind with
    | .knownSingle => .singleton
    | .atLeastOne => .atLeastOne (mass p.geometry.hit) (mass p.geometry.rest)
    | .atLeastTwo => .atLeastTwo (mass p.geometry.hit) (mass p.geometry.rest)
    | .fresh => (p.old h).elim⟩

private theorem SpatialAccountingPiece.before_potential {mass : Set α → ℝ≥0}
    {count : Set α → Ω → ℕ} (p : SpatialAccountingPiece mass count ν)
    (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) :
    (spatialGeniePotentialState mass p.geometry.before).potential c ψ₁ ψ₂ =
      p.accounting.cell.before.potential c ψ₁ ψ₂ := by
  rcases p with ⟨⟨hit, rest, kind⟩, hold, observation, observe_eq, hmass⟩
  change kind ≠ .fresh at hold
  change mass (hit ∪ rest) = mass hit + mass rest at hmass
  cases kind <;>
    simp_all [SpatialGeniePiece.before, SpatialGenieCell.toPotentialState, spatialGeniePotentialState,
      PotentialState.potential_append, SpatialAccountingPiece.accounting, SlotAccountingCell.before,
      NNReal.coe_add]
  exact (hold rfl).elim

/-- The old geometric state has exactly the old-cell accounting potential. -/
theorem spatial_old_slot_potential_before {mass : Set α → ℝ≥0} {count : Set α → Ω → ℕ}
    (ps : List (SpatialAccountingPiece mass count ν)) (untouched : List (SpatialGenieCell α))
    (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) :
    (spatialGeniePotentialState mass (untouched ++
      (ps.map SpatialAccountingPiece.geometry).flatMap SpatialGeniePiece.before)).potential c ψ₁ ψ₂ =
      (slotPotentialBefore (spatialGeniePotentialState mass untouched)
        (ps.map SpatialAccountingPiece.accounting)).potential c ψ₁ ψ₂ := by
  rw [spatialGeniePotentialState_append, slotPotentialBefore, PotentialState.potential_append]
  congr 1
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.flatMap_cons, spatialGeniePotentialState_append,
      slotOldPotential, PotentialState.potential_append, p.before_potential c ψ₁ ψ₂, ih]

private theorem SpatialAccountingPiece.after_potential {mass : Set α → ℝ≥0}
    {count : Set α → Ω → ℕ} (p : SpatialAccountingPiece mass count ν) (ω : Ω)
    (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (k : ℕ) (hk : k < 2)
    (hknown : p.geometry.kind = .knownSingle → p.observation.count ω ≤ 1) :
    ∃ cells, p.geometry.after k (genieReveal p.geometry.kind k (count p.geometry.hit ω)) = some cells ∧
      (spatialGeniePotentialState mass cells).potential c ψ₁ ψ₂ =
        (p.accounting.cell.replacement k (p.observation.count ω)).potential c ψ₁ ψ₂ := by
  rcases p with ⟨⟨hit, rest, kind⟩, hold, observation, observe_eq, hmass⟩
  change kind ≠ .fresh at hold
  change observation.count = count hit at observe_eq
  change (kind = .knownSingle → observation.count ω ≤ 1) at hknown
  have hcases : count hit ω = 0 ∨ count hit ω = 1 ∨
      (2 ≤ count hit ω ∧ count hit ω ≠ 0 ∧ count hit ω ≠ 1) := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ hk) with rfl | rfl <;>
    rcases hcases with h0 | h1 | ⟨hn, hn0, hn1⟩ <;>
    cases kind <;>
    simp_all [SpatialGeniePiece.after, SpatialGeniePiece.reportValid, SpatialGeniePiece.hitStatus,
      SpatialGeniePiece.restCells, SpatialGenieCell.toPotentialState, spatialGeniePotentialState,
      SpatialAccountingPiece.accounting, SlotAccountingCell.replacement, genieReveal,
      gOnePotentialReplacement, gTwoPotentialReplacement, PotentialState.potential_append] <;>
    first | exact (hold rfl).elim | omega

/-- The actual stopped transcript on the old pieces reconstructs a spatial
state with the potential of the old-slot replay. -/
theorem spatial_old_slot_potential_replay {mass : Set α → ℝ≥0} {count : Set α → Ω → ℕ}
    (ps : List (SpatialAccountingPiece mass count ν)) (ω : Ω) (s : GenieScanOutcome (Set α))
    (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (hs : s.counter ≤ 2)
    (hknown : ∀ p ∈ ps, p.geometry.kind = .knownSingle → p.observation.count ω ≤ 1) :
    let geo := ps.map SpatialAccountingPiece.geometry
    let trace := genieCountTrace ω s (geo.map (fun p => p.toCount count))
    ∃ cells, spatialGenieScanAfter s geo trace = some cells ∧
      (spatialGeniePotentialState mass cells).potential c ψ₁ ψ₂ =
        (slotPotentialReplay ω (ps.map SpatialAccountingPiece.accounting) s.counter).2.potential c ψ₁ ψ₂ := by
  induction ps generalizing s with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons p ps ih =>
    by_cases hstop : 2 ≤ s.counter
    · refine ⟨((p :: ps).map SpatialAccountingPiece.geometry).flatMap SpatialGeniePiece.before, ?_, ?_⟩
      · simp [genieCountTrace, spatialGenieScanAfter, hstop]
      · simpa only [spatialGeniePotentialState_append, slotPotentialBefore, PotentialState.potential_append,
          List.nil_append, spatialGeniePotentialState, PotentialState.potential_empty, zero_add,
          List.map_cons, slotPotentialReplay, ite_eq_left hstop] using
          spatial_old_slot_potential_before (p :: ps) [] c ψ₁ ψ₂
    · let r := genieReveal p.geometry.kind s.counter (count p.geometry.hit ω)
      let next := s.addCount p.geometry.hit (p.observation.count ω)
      have hnext : s.addCount p.geometry.hit r.lowerBound = next := by
        dsimp only [r, next]
        rw [genieReveal_addCount, p.count_eq]
      obtain ⟨head, hhead, hheadPot⟩ := p.after_potential ω c ψ₁ ψ₂ s.counter
        (lt_of_not_ge hstop) (hknown p List.mem_cons_self)
      obtain ⟨tail, htail, htailPot⟩ := ih next (min_le_right _ _)
        (fun q hq => hknown q (List.mem_cons_of_mem _ hq))
      refine ⟨head ++ tail, ?_, ?_⟩
      · simp only [List.map_cons, genieCountTrace, spatialGenieScanAfter, ite_eq_right hstop]
        change (do
          let headCells ← p.geometry.after s.counter r
          let tailCells ← spatialGenieScanAfter (s.addCount p.geometry.hit r.lowerBound)
            (ps.map SpatialAccountingPiece.geometry)
            (genieCountTrace ω (s.addCount p.geometry.hit r.lowerBound)
              ((ps.map SpatialAccountingPiece.geometry).map (fun q => q.toCount count)))
          pure (headCells ++ tailCells)) = some (head ++ tail)
        rw [hnext, hhead, htail]
        rfl
      · simp only [List.map_cons, slotPotentialReplay, ite_eq_right hstop, spatialGeniePotentialState_append,
          PotentialState.potential_append, hheadPot, htailPot]
        rfl

/-- A raw spatial report replay before marking a winning cell delivered. -/
def spatialGenieReplay (count : Set α → Ω → ℕ) (ω : Ω) (s : GenieScanOutcome (Set α))
    (ps : List (SpatialGeniePiece α)) : Option (List (SpatialGenieCell α)) :=
  spatialGenieScanAfter s ps (genieCountTrace ω s (ps.map (fun p => p.toCount count)))

omit [MeasurableSpace Ω] in
private theorem spatialGenieReplay_collision (count : Set α → Ω → ℕ) (ω : Ω)
    (s : GenieScanOutcome (Set α)) (ps : List (SpatialGeniePiece α)) (hs : 2 ≤ s.counter) :
    spatialGenieReplay count ω s ps = some (ps.flatMap SpatialGeniePiece.before) := by
  cases ps <;> simp [spatialGenieReplay, spatialGenieScanAfter, genieCountTrace, hs]

omit [MeasurableSpace Ω] in
/-- The old and fresh geometric replay outputs concatenate in scan order.
The trailing replay starts at the count and winner reached by the prefix. -/
theorem spatialGenieReplay_append (count : Set α → Ω → ℕ) (ω : Ω)
    (s : GenieScanOutcome (Set α)) (ps qs : List (SpatialGeniePiece α)) :
    spatialGenieReplay count ω s (ps ++ qs) = (do
      let prefixCells ← spatialGenieReplay count ω s ps
      let trailingCells ← spatialGenieReplay count ω
        (genieCountOutcome ω s (ps.map fun p => p.toCount count)) qs
      pure (prefixCells ++ trailingCells)) := by
  induction ps generalizing s with
  | nil => simp [spatialGenieReplay, spatialGenieScanAfter, genieCountTrace, genieCountOutcome]
  | cons p ps ih =>
    by_cases hs : 2 ≤ s.counter
    · rw [spatialGenieReplay_collision count ω s (p :: ps ++ qs) hs,
        spatialGenieReplay_collision count ω s (p :: ps) hs]
      simp [genieCountOutcome, hs, spatialGenieReplay_collision count ω s qs hs]
    · let r := genieReveal p.kind s.counter (count p.hit ω)
      let next := s.addCount p.hit (count p.hit ω)
      have hnext : s.addCount p.hit r.lowerBound = next := genieReveal_addCount s p.hit p.kind _
      simp only [spatialGenieReplay, List.cons_append, List.map_cons, genieCountTrace,
        spatialGenieScanAfter, genieCountOutcome, ite_eq_right hs, SpatialGeniePiece.toCount]
      change (do
        let current ← p.after s.counter r
        let remaining ← spatialGenieReplay count ω (s.addCount p.hit r.lowerBound) (ps ++ qs)
        pure (current ++ remaining)) = (do
          let prefixCells ← (do
            let current ← p.after s.counter r
            let remaining ← spatialGenieReplay count ω (s.addCount p.hit r.lowerBound) ps
            pure (current ++ remaining))
          let trailingCells ← spatialGenieReplay count ω
            (genieCountOutcome ω next (ps.map fun q => q.toCount count)) qs
          pure (prefixCells ++ trailingCells))
      rw [hnext, ih next]
      cases hhead : p.after s.counter r <;>
        cases htail : spatialGenieReplay count ω next ps <;>
        cases hfresh : spatialGenieReplay count ω (genieCountOutcome ω next (ps.map fun q => q.toCount count)) qs <;>
        simp [List.append_assoc]

omit [MeasurableSpace Ω] in
/-- A count-one replay has a winner whenever the initial counter and
initial winner agree. -/
theorem genieCountOutcome_hasWinner {ι : Type*} (ω : Ω) (s : GenieScanOutcome ι)
    (ps : List (GenieCountPiece Ω ι)) (hs : s.counter = 1 ↔ s.winner.isSome = true) :
    let out := genieCountOutcome ω s ps
    out.counter = 1 ↔ out.winner.isSome = true := by
  induction ps generalizing s with
  | nil => exact hs
  | cons p ps ih =>
    by_cases hstop : 2 ≤ s.counter
    · simpa only [genieCountOutcome, ite_eq_left hstop] using hs
    · simp only [genieCountOutcome, ite_eq_right hstop]
      apply ih
      by_cases hnext : min (s.counter + p.count ω) 2 = 1
      · by_cases hz : s.counter = 0
        · simp [GenieScanOutcome.addCount, hz]
        · have h : s.counter = 1 := by omega
          simp [GenieScanOutcome.addCount, hnext, hz, hs.mp h]
      · simp [GenieScanOutcome.addCount, hnext]

omit [MeasurableSpace Ω] in
/-- A successful raw spatial replay reconstructs the held region of its
winner, unless the winner was already tracked at its starting counter. -/
theorem spatialGenieReplay_held_winner (count : Set α → Ω → ℕ) (ω : Ω)
    (s : GenieScanOutcome (Set α)) (ps : List (SpatialGeniePiece α))
    (cells : List (SpatialGenieCell α)) (winner : Set α)
    (hreplay : spatialGenieReplay count ω s ps = some cells)
    (hc : (genieCountOutcome ω s (ps.map (fun p => p.toCount count))).counter = 1)
    (hw : (genieCountOutcome ω s (ps.map (fun p => p.toCount count))).winner = some winner) :
    (s.counter = 1 ∧ s.winner = some winner) ∨
      ∃ cell ∈ cells, cell.region = winner ∧ cell.status = .held := by
  induction ps generalizing s cells with
  | nil => exact Or.inl ⟨hc, hw⟩
  | cons p ps ih =>
    by_cases hstop : 2 ≤ s.counter
    · simp only [List.map_cons, genieCountOutcome, ite_eq_left hstop] at hc
      omega
    · let r := genieReveal p.kind s.counter (count p.hit ω)
      let next := s.addCount p.hit (count p.hit ω)
      have hnext : s.addCount p.hit r.lowerBound = next := genieReveal_addCount s p.hit p.kind _
      have hresult : (do
          let head ← p.after s.counter r
          let tail ← spatialGenieReplay count ω next ps
          pure (head ++ tail)) = some cells := by
        simp only [spatialGenieReplay, List.map_cons, genieCountTrace, spatialGenieScanAfter,
          ite_eq_right hstop] at hreplay
        change (do
          let head ← p.after s.counter r
          let tail ← spatialGenieReplay count ω (s.addCount p.hit r.lowerBound) ps
          pure (head ++ tail)) = some cells at hreplay
        simpa only [hnext] using hreplay
      simp only [List.map_cons, genieCountOutcome, ite_eq_right hstop, SpatialGeniePiece.toCount] at hc hw
      cases hhead : p.after s.counter r with
      | none => simp [hhead] at hresult
      | some head =>
        cases htail : spatialGenieReplay count ω next ps with
        | none => simp [hhead, htail] at hresult
        | some tail =>
          have he : head ++ tail = cells := by simpa [hhead, htail] using hresult
          subst cells
          obtain ⟨hnc, hnw⟩ | ⟨cell, hmem, hregion, hstatus⟩ := ih next tail htail hc hw
          · have hc' : min (s.counter + count p.hit ω) 2 = 1 := hnc
            by_cases hs0 : s.counter = 0
            · have hm : count p.hit ω = 1 := by omega
              have hr : r = .one := by simp [r, hs0, hm, genieReveal]
              have hlabel : p.hit = winner := by
                simpa [next, GenieScanOutcome.addCount, hs0, hm] using hnw
              have hlisted : (⟨p.hit, .held⟩ : SpatialGenieCell α) ∈ head := by
                have he' : (⟨p.hit, .held⟩ : SpatialGenieCell α) :: p.restCells .one = head := by
                  simpa [hr, hs0, SpatialGeniePiece.after, SpatialGeniePiece.reportValid,
                    SpatialGeniePiece.hitStatus] using hhead
                rw [← he']
                exact List.mem_cons_self
              exact Or.inr ⟨⟨p.hit, .held⟩, List.mem_append_left _ hlisted, hlabel, rfl⟩
            · have hs1 : s.counter = 1 := by omega
              exact Or.inl ⟨hs1, by simpa [next, GenieScanOutcome.addCount, hc', hs0] using hnw⟩
          · exact Or.inr ⟨cell, List.mem_append_right _ hmem, hregion, hstatus⟩

/-- The fresh piece's raw potential contribution, before the winner
is relabelled delivered. -/
def spatialFreshRawPotential (x : ℝ≥0) (k n : ℕ) : PotentialState :=
  if k = 0 ∧ n = 1 then .singletonCell
  else if k = 0 ∧ 2 ≤ n then .twoCell x x.property
  else if k = 1 ∧ n ≠ 0 then .oneCell x x.property
  else .empty

private theorem spatial_nat_count_cases (n : ℕ) :
    n = 0 ∨ n = 1 ∨ (2 ≤ n ∧ n ≠ 0 ∧ n ≠ 1) := by omega

omit [MeasurableSpace Ω] in
/-- The fresh geometric report gives the raw fresh potential; collision
before the fresh slice leaves it out of the spatial state. -/
theorem spatial_fresh_replay_potential (mass : Set α → ℝ≥0) (count : Set α → Ω → ℕ)
    (ω : Ω) (s : GenieScanOutcome (Set α)) (fresh : SpatialGeniePiece α)
    (hfresh : fresh.kind = .fresh) (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) :
    ∃ cells, spatialGenieReplay count ω s [fresh] = some cells ∧
      (spatialGeniePotentialState mass cells).potential c ψ₁ ψ₂ =
        (spatialFreshRawPotential (mass fresh.hit) s.counter (count fresh.hit ω)).potential c ψ₁ ψ₂ := by
  rcases spatial_nat_count_cases s.counter with hk | hk | ⟨hk, hk0, hk1⟩
  · rcases spatial_nat_count_cases (count fresh.hit ω) with hn | hn | ⟨hn, hn0, hn1⟩ <;>
      simp [spatialGenieReplay, spatialGenieScanAfter, genieCountTrace, SpatialGeniePiece.toCount,
        SpatialGeniePiece.after, SpatialGeniePiece.reportValid, SpatialGeniePiece.hitStatus,
        SpatialGeniePiece.restCells, genieReveal, SpatialGenieCell.toPotentialState,
        spatialGeniePotentialState, PotentialState.potential_append, spatialFreshRawPotential,
        *]
  · rcases spatial_nat_count_cases (count fresh.hit ω) with hn | hn | ⟨hn, hn0, hn1⟩ <;>
      simp [spatialGenieReplay, spatialGenieScanAfter, genieCountTrace, SpatialGeniePiece.toCount,
        SpatialGeniePiece.after, SpatialGeniePiece.reportValid, SpatialGeniePiece.hitStatus,
        SpatialGeniePiece.restCells, genieReveal, SpatialGenieCell.toPotentialState,
        spatialGeniePotentialState, PotentialState.potential_append, spatialFreshRawPotential,
        *]
  · simp [spatialGenieReplay_collision count ω s [fresh] hk, SpatialGeniePiece.before, hfresh,
      spatialGeniePotentialState, spatialFreshRawPotential, hk0, hk1]

/-- The held cells in the winning region are exactly the cells relabelled
delivered by the geometric finalization. -/
noncomputable def SpatialGenieCell.heldIn (winner : Set α) (cell : SpatialGenieCell α) : Bool := by
  classical
  exact decide (cell.region = winner ∧ cell.status = .held)

def spatialRelabelDelivered (winner : Set α) (cells : List (SpatialGenieCell α)) :
    List (SpatialGenieCell α) :=
  cells.map fun cell => if cell.heldIn winner then ⟨cell.region, .delivered⟩ else cell

/-- A selected-cell list is relabelled only when the slot has a winner. -/
def spatialRelabelSelected (winner : Option (Set α)) (cells : List (SpatialGenieCell α)) :
    List (SpatialGenieCell α) :=
  match winner with
  | none => cells
  | some region => spatialRelabelDelivered region cells

theorem spatialRelabelDelivered_potential (mass : Set α → ℝ≥0) (cells : List (SpatialGenieCell α))
    (winner : Set α) (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) :
    (spatialGeniePotentialState mass (spatialRelabelDelivered winner cells)).potential c ψ₁ ψ₂ =
      (spatialGeniePotentialState mass cells).potential c ψ₁ ψ₂ -
        ((cells.filter (SpatialGenieCell.heldIn winner)).length : ℝ) * (1 - c) := by
  classical
  induction cells with
  | nil => simp [spatialRelabelDelivered, spatialGeniePotentialState]
  | cons cell cells ih =>
    change (spatialGeniePotentialState mass
      ((if cell.heldIn winner then ⟨cell.region, .delivered⟩ else cell) ::
        spatialRelabelDelivered winner cells)).potential c ψ₁ ψ₂ = _
    by_cases h : cell.region = winner ∧ cell.status = .held
    · have hb : cell.heldIn winner = true := by simp [SpatialGenieCell.heldIn, h]
      simp only [List.filter_cons, hb, ite_true, List.length_cons, Nat.cast_succ,
        spatialGeniePotentialState, PotentialState.potential_append, ih]
      simp only [SpatialGenieCell.toPotentialState, h.2, PotentialState.potential_empty,
        PotentialState.potential_singletonCell]
      ring
    · have hb : cell.heldIn winner = false := by simp [SpatialGenieCell.heldIn, h]
      simp only [List.filter_cons, hb, Bool.false_eq_true, ite_false,
        spatialGeniePotentialState, PotentialState.potential_append, ih]
      ring

/-- A listed held winner in a state with distinct cell regions is relabelled
exactly once. -/
theorem spatialRelabelDelivered_filter_length (cells : List (SpatialGenieCell α))
    (winner : Set α)
    (hregions : ((cells.filter (fun cell => decide (cell.status = .held))).map SpatialGenieCell.region).Nodup)
    (hheld : ∃ cell ∈ cells, cell.region = winner ∧ cell.status = .held) :
    (cells.filter (SpatialGenieCell.heldIn winner)).length = 1 := by
  classical
  induction cells with
  | nil => simp at hheld
  | cons cell cells ih =>
    have htailRegions :
        ((cells.filter (fun other : SpatialGenieCell α => decide (other.status = .held))).map
          SpatialGenieCell.region).Nodup := by
      by_cases hc : cell.status = .held <;> simp [hc, List.nodup_cons] at hregions
      · exact hregions.2
      · exact hregions
    by_cases h : cell.region = winner ∧ cell.status = .held
    · have hEmpty : cells.filter (SpatialGenieCell.heldIn winner) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro other hother
        have hfull : (cell.region ::
            (cells.filter (fun cell => decide (cell.status = .held))).map SpatialGenieCell.region).Nodup := by
          simpa [h.2] using hregions
        have hn := (List.nodup_cons.mp hfull).1
        have hnot : ¬ (other.region = winner ∧ other.status = .held) := by
          intro he
          exact hn (List.mem_map.mpr ⟨other, by simp [hother, he.2], he.1.trans h.1.symm⟩)
        simp [SpatialGenieCell.heldIn, hnot]
      have hb : cell.heldIn winner = true := by simp [SpatialGenieCell.heldIn, h]
      simp [hb, hEmpty]
    · have htail : ∃ other ∈ cells, other.region = winner ∧ other.status = .held := by
        obtain ⟨other, hmem, ho⟩ := hheld
        rcases List.mem_cons.mp hmem with rfl | hm
        · exact (h ho).elim
        · exact ⟨other, hm, ho⟩
      simpa only [List.filter_cons, SpatialGenieCell.heldIn, decide_eq_false h, Bool.false_eq_true, ite_false]
        using ih htailRegions htail

omit [MeasurableSpace Ω] in
/-- Pairwise disjoint regions can repeat when empty, but a held cell in the
actual state event has one packet and hence has a nonempty region. -/
theorem spatialHeld_regions_nodup (count : Set α → Ω → ℕ) (ω : Ω)
    (cells : List (SpatialGenieCell α)) (hzero : count ∅ ω = 0)
    (hstate : ω ∈ spatialGenieStateEvent count cells)
    (hdisj : cells.Pairwise (fun a b => Disjoint a.region b.region)) :
    ((cells.filter (fun cell => decide (cell.status = .held))).map SpatialGenieCell.region).Nodup := by
  induction cells with
  | nil => simp
  | cons cell cells ih =>
    obtain ⟨hsep, htail⟩ := List.pairwise_cons.mp hdisj
    have ht := ih (fun q hq => hstate q (List.mem_cons_of_mem _ hq)) htail
    by_cases hs : cell.status = .held
    · simp only [List.filter_cons, hs, decide_true, ite_true, List.map_cons, List.nodup_cons]
      refine ⟨?_, ht⟩
      intro hm
      obtain ⟨other, ho, he⟩ := List.mem_map.mp hm
      have hd := hsep other (List.mem_of_mem_filter ho)
      rw [he] at hd
      have hEmpty : cell.region = ∅ := disjoint_self.mp hd
      have hOne := hstate cell List.mem_cons_self
      change cell.status.allowed (count cell.region ω) at hOne
      rw [hs, hEmpty, hzero] at hOne
      exact Nat.zero_ne_one hOne
    · simpa [hs] using ht

theorem spatialRelabelDelivered_eq_map (winner : Set α) (cells : List (SpatialGenieCell α)) :
    spatialRelabelDelivered winner cells = cells.map (fun cell => by
      classical
      exact if cell.region = winner ∧ cell.status = .held then ⟨cell.region, .delivered⟩ else cell) := by
  classical
  simp [spatialRelabelDelivered, SpatialGenieCell.heldIn]

private theorem slotPotentialAfter_raw (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ)
    (untouched : PotentialState) (ps : List (SlotAccountingPiece ν)) (x : ℝ≥0)
    (freshCount : Ω → ℕ) (ω : Ω) :
    let state := slotPotentialReplay ω ps 0
    (slotPotentialAfter untouched ps x freshCount ω).potential c ψ₁ ψ₂ =
      untouched.potential c ψ₁ ψ₂ + state.2.potential c ψ₁ ψ₂ +
        (spatialFreshRawPotential x state.1 (freshCount ω)).potential c ψ₁ ψ₂ -
          slotAccountingSuccesses ps freshCount ω * (1 - c) := by
  let state := slotPotentialReplay ω ps 0
  change ((untouched.append (slotUntrackedPotential state.2 state.1)).append
    (freshPotentialAfter x state.1 (freshCount ω))).potential c ψ₁ ψ₂ = _
  simp only [PotentialState.potential_append]
  change _ = untouched.potential c ψ₁ ψ₂ + state.2.potential c ψ₁ ψ₂ +
    (spatialFreshRawPotential x state.1 (freshCount ω)).potential c ψ₁ ψ₂ -
      freshSuccesses state.1 (freshCount ω) * (1 - c)
  rcases spatial_nat_count_cases state.1 with h0 | h1 | ⟨_, h0, h1⟩
  · rcases spatial_nat_count_cases (freshCount ω) with hn | hn | ⟨hn, hn0, hn1⟩ <;>
      simp [slotUntrackedPotential, freshPotentialAfter, spatialFreshRawPotential, freshSuccesses, *]
  · have hheld : 1 ≤ state.2.knownSingletons := slotPotentialReplay_has_singleton ω ps h1
    have hdrop : (slotUntrackedPotential state.2 state.1).potential c ψ₁ ψ₂ =
        state.2.potential c ψ₁ ψ₂ - (1 - c) := by
      simp only [slotUntrackedPotential, ite_eq_left h1, PotentialState.potential, Nat.cast_sub hheld, Nat.cast_one]
      ring
    rw [hdrop]
    by_cases hn : freshCount ω = 0 <;>
      simp [freshPotentialAfter, spatialFreshRawPotential, freshSuccesses, h1, hn,
        PotentialState.potential_append] <;> ring
  · simp [slotUntrackedPotential, freshPotentialAfter, spatialFreshRawPotential, freshSuccesses, h0, h1]

/-- The reconstructed spatial state and the stopped count accounting agree
on the post-slot potential. A successful report relabels one held region,
while every other region retains its reconstructed status. -/
theorem spatial_slot_potential_after {mass : Set α → ℝ≥0} {count : Set α → Ω → ℕ}
    (ps : List (SpatialAccountingPiece mass count ν)) (untouched : List (SpatialGenieCell α))
    (fresh : SpatialGeniePiece α) (hfresh : fresh.kind = .fresh)
    (ω : Ω) (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (winner : Option (Set α))
    (hknown : ∀ p ∈ ps, p.geometry.kind = .knownSingle → p.observation.count ω ≤ 1)
    (hwin : slotAccountingSuccesses (ps.map SpatialAccountingPiece.accounting) (count fresh.hit) ω =
      if winner.isSome then 1 else 0)
    (hheld : let geo := ps.map SpatialAccountingPiece.geometry ++ [fresh]
      ∀ selected, spatialGenieReplay count ω ⟨0, none⟩ geo = some selected →
        ∀ region, winner = some region →
          ((selected.filter (fun cell => decide (cell.status = .held))).map SpatialGenieCell.region).Nodup ∧
            ∃ cell ∈ selected, cell.region = region ∧ cell.status = .held) :
    let geo := ps.map SpatialAccountingPiece.geometry ++ [fresh]
    ∃ selected, spatialGenieReplay count ω ⟨0, none⟩ geo = some selected ∧
      (spatialGeniePotentialState mass (untouched ++
        spatialRelabelSelected winner selected)).potential c ψ₁ ψ₂ =
        (slotPotentialAfter (spatialGeniePotentialState mass untouched)
          (ps.map SpatialAccountingPiece.accounting) (mass fresh.hit) (count fresh.hit) ω).potential c ψ₁ ψ₂ := by
  let geo := ps.map SpatialAccountingPiece.geometry
  let account := ps.map SpatialAccountingPiece.accounting
  let state := slotPotentialReplay ω account 0
  let out := genieCountOutcome ω ⟨0, none⟩ (geo.map (fun p => p.toCount count))
  have hc : out.counter = state.1 := by
    change (genieCountOutcome ω ⟨0, none⟩ (geo.map (fun p => p.toCount count))).counter =
      (slotPotentialReplay ω account 0).1
    rw [genieCountOutcome_counter ω _ _ (Nat.zero_le _), slotPotentialReplay_counter_eq ω account 0 (by decide)]
    simp [geo, account, List.map_map, Function.comp_def, SpatialGeniePiece.toCount,
      SpatialAccountingPiece.accounting, SpatialAccountingPiece.count_eq]
  obtain ⟨oldCells, ho, hoPot⟩ := spatial_old_slot_potential_replay ps ω ⟨0, none⟩ c ψ₁ ψ₂
    (Nat.zero_le _) hknown
  obtain ⟨freshCells, hf, hfPot⟩ := spatial_fresh_replay_potential mass count ω out fresh hfresh c ψ₁ ψ₂
  have hselected : spatialGenieReplay count ω ⟨0, none⟩ (geo ++ [fresh]) = some (oldCells ++ freshCells) := by
    have ho' : spatialGenieReplay count ω ⟨0, none⟩ geo = some oldCells := ho
    rw [spatialGenieReplay_append, ho', hf]
    rfl
  refine ⟨oldCells ++ freshCells, hselected, ?_⟩
  have hraw := slotPotentialAfter_raw c ψ₁ ψ₂ (spatialGeniePotentialState mass untouched) account
    (mass fresh.hit) (count fresh.hit) ω
  rw [hc] at hfPot
  rw [hraw, spatialGeniePotentialState_append]
  cases hw : winner with
  | none =>
    rw [spatialRelabelSelected, spatialGeniePotentialState_append, hoPot, hfPot]
    have hn : slotAccountingSuccesses account (count fresh.hit) ω = 0 := by simpa [hw] using hwin
    rw [hn, zero_mul, sub_zero]
    ring
  | some region =>
    obtain ⟨hn, hm⟩ := hheld _ hselected region hw
    rw [spatialRelabelSelected, spatialRelabelDelivered_potential, spatialRelabelDelivered_filter_length _ _ hn hm,
      spatialGeniePotentialState_append, hoPot, hfPot]
    have hs : slotAccountingSuccesses account (count fresh.hit) ω = 1 := by simpa [hw] using hwin
    rw [hs]
    ring

variable [MeasurableSpace α]

/-- Regrouping the original spatial state into untouched and old scanned
cells preserves its potential. -/
theorem spatialSlot_potential_regroup (μ : Measure α) (A : Set α) (cells : List (SpatialGenieCell α))
    (mass : Set α → ℝ≥0) (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) :
    (spatialGeniePotentialState mass cells).potential c ψ₁ ψ₂ =
      (spatialGeniePotentialState mass (spatialUntouchedCells μ A cells ++
        (spatialOldPieces μ A cells).flatMap SpatialGeniePiece.before)).potential c ψ₁ ψ₂ := by
  classical
  induction cells with
  | nil => rfl
  | cons cell cells ih =>
    cases h : cell.planPiece μ A with
    | none =>
      simp only [spatialUntouchedCells, List.filter_cons, h, Option.isNone_none, ite_true,
        spatialOldPieces, List.filterMap_cons, List.cons_append,
        spatialGeniePotentialState, PotentialState.potential_append] at ih ⊢
      rw [ih]
    | some p =>
      simp only [spatialUntouchedCells, List.filter_cons, h, Option.isNone_some, Bool.false_eq_true,
        ite_false, spatialOldPieces, List.filterMap_cons,
        List.flatMap_cons, SpatialGenieCell.planPiece_before h, List.cons_append, List.nil_append] at ih ⊢
      rw [spatialGeniePotentialState_append] at ih ⊢
      simp only [spatialGeniePotentialState, PotentialState.potential_append]
      linarith only [ih]

/-- The original geometric state's potential is the starting potential of
its corresponding slot accounting. -/
theorem spatialSlot_potential_before (μ : Measure α) (A : Set α) (cells : List (SpatialGenieCell α))
    {count : Set α → Ω → ℕ}
    (ps : List (SpatialAccountingPiece (fun C => (μ C).toNNReal) count ν))
    (hcells : ps.map SpatialAccountingPiece.geometry = spatialOldPieces μ A cells)
    (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) :
    (spatialGeniePotentialState (fun C => (μ C).toNNReal) cells).potential c ψ₁ ψ₂ =
      (slotPotentialBefore
        (spatialGeniePotentialState (fun C => (μ C).toNNReal) (spatialUntouchedCells μ A cells))
        (ps.map SpatialAccountingPiece.accounting)).potential c ψ₁ ψ₂ := by
  rw [spatialSlot_potential_regroup μ A cells _ c ψ₁ ψ₂, ← hcells]
  exact spatial_old_slot_potential_before ps (spatialUntouchedCells μ A cells) c ψ₁ ψ₂

/-- On its actual report, the geometric slot update has the accounting
potential. Distinct held regions guarantee that the winning cell is
relabeled exactly once. -/
theorem spatialSlotNext_potential (μ : Measure α) (A : Set α) (cells : List (SpatialGenieCell α))
    {count : Set α → Ω → ℕ}
    (ps : List (SpatialAccountingPiece (fun C => (μ C).toNNReal) count ν))
    (hcells : ps.map SpatialAccountingPiece.geometry = spatialOldPieces μ A cells)
    (ω : Ω) (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ)
    (hknown : ∀ p ∈ ps, p.geometry.kind = .knownSingle → p.observation.count ω ≤ 1)
    (hregions : ∀ selected,
      spatialGenieReplay count ω ⟨0, none⟩ (spatialSlotPieces μ A cells) = some selected →
        ((selected.filter (fun cell => decide (cell.status = .held))).map SpatialGenieCell.region).Nodup) :
    let rs := genieCountTrace ω ⟨0, none⟩ ((spatialSlotPieces μ A cells).map (fun p => p.toCount count))
    ∃ next, spatialSlotNext μ A cells rs = some next ∧
      (spatialGeniePotentialState (fun C => (μ C).toNNReal) next).potential c ψ₁ ψ₂ =
        (slotPotentialAfter
          (spatialGeniePotentialState (fun C => (μ C).toNNReal) (spatialUntouchedCells μ A cells))
          (ps.map SpatialAccountingPiece.accounting) (μ (spatialFreshRegion A cells)).toNNReal
          (count (spatialFreshRegion A cells)) ω).potential c ψ₁ ψ₂ := by
  let s : GenieScanOutcome (Set α) := ⟨0, none⟩
  let geo := spatialSlotPieces μ A cells
  let fresh : SpatialGeniePiece α := ⟨spatialFreshRegion A cells, ∅, .fresh⟩
  let account := ps.map SpatialAccountingPiece.accounting
  let rs := genieCountTrace ω s (geo.map (fun p => p.toCount count))
  let out := genieCountOutcome ω s (geo.map (fun p => p.toCount count))
  let winner := (genieDecode s (geo.map SpatialGeniePiece.hit) rs).winner
  have hgeo : geo = ps.map SpatialAccountingPiece.geometry ++ [fresh] := by
    simp [geo, spatialSlotPieces, hcells, fresh]
  have hw : winner = out.winner := by
    have hlabels : ((geo.map fun p => p.toCount count).map GenieCountPiece.label) =
        geo.map SpatialGeniePiece.hit := by
      rw [List.map_map]
      rfl
    have hdecode := genieDecode_eq_countOutcome ω s (geo.map fun p => p.toCount count)
    rw [hlabels] at hdecode
    exact congrArg GenieScanOutcome.winner hdecode
  have hcounter : out.counter =
      min ((account.map (fun p => p.observation.count ω)).sum + count fresh.hit ω) 2 := by
    change (genieCountOutcome ω s (geo.map (fun p => p.toCount count))).counter = _
    rw [genieCountOutcome_counter ω s _ (Nat.zero_le _), hgeo]
    simp [s, account, List.map_map, Function.comp_def, SpatialGeniePiece.toCount,
      SpatialAccountingPiece.accounting, SpatialAccountingPiece.count_eq]
  have hisSome : out.counter = 1 ↔ winner.isSome = true := by
    rw [hw]
    exact genieCountOutcome_hasWinner ω s (geo.map fun p => p.toCount count) (by simp [s])
  have hsum : out.counter = 1 ↔
      (account.map (fun p => p.observation.count ω)).sum + count fresh.hit ω = 1 := by
    rw [hcounter]
    omega
  have hwin : slotAccountingSuccesses account (count fresh.hit) ω = if winner.isSome then 1 else 0 := by
    by_cases hs : winner.isSome = true
    · simp [slot_accounting_successes_eq_total, hs, hsum.mp (hisSome.mpr hs)]
    · have hn : ¬ (account.map fun p => p.observation.count ω).sum + count fresh.hit ω = 1 :=
        fun h => hs (hisSome.mp (hsum.mpr h))
      simp [slot_accounting_successes_eq_total, hs, hn]
  have hheld (selected : List (SpatialGenieCell α))
      (hreplay : spatialGenieReplay count ω s (ps.map SpatialAccountingPiece.geometry ++ [fresh]) = some selected)
      (region : Set α) (hregion : winner = some region) :
      ((selected.filter (fun cell => decide (cell.status = .held))).map SpatialGenieCell.region).Nodup ∧
        ∃ cell ∈ selected, cell.region = region ∧ cell.status = .held := by
    rw [← hgeo] at hreplay
    have hc : out.counter = 1 := hisSome.mpr (by simp [hregion])
    have hwin' : out.winner = some region := hw.symm.trans hregion
    refine ⟨hregions selected hreplay, ?_⟩
    rcases spatialGenieReplay_held_winner count ω s geo selected region hreplay hc hwin' with hs | hm
    · simp [s] at hs
    · exact hm
  obtain ⟨selected, hselected, hpot⟩ := spatial_slot_potential_after ps
    (spatialUntouchedCells μ A cells) fresh rfl ω c ψ₁ ψ₂ winner hknown hwin hheld
  have hselected' : spatialGenieScanAfter s geo rs = some selected := by
    change spatialGenieReplay count ω s geo = some selected
    rwa [hgeo]
  refine ⟨spatialUntouchedCells μ A cells ++ spatialRelabelSelected winner selected, ?_, hpot⟩
  unfold spatialSlotNext
  change (spatialGenieScanAfter s geo rs).map (fun selected =>
    spatialUntouchedCells μ A cells ++ (match winner with
      | none => selected
      | some region => selected.map (fun cell => by
        classical
        exact if cell.region = region ∧ cell.status = .held then ⟨cell.region, .delivered⟩ else cell))) = _
  rw [hselected']
  have hmap (w : Option (Set α)) :
      (match w with
        | none => selected
        | some region => selected.map (fun cell => by
          classical
          exact if cell.region = region ∧ cell.status = .held then ⟨cell.region, .delivered⟩ else cell)) =
        spatialRelabelSelected w selected := by
    cases w <;> simp [spatialRelabelSelected, spatialRelabelDelivered_eq_map]
  simp [hmap winner]

open Lean Elab Command in
run_cmd do
  for name in [``spatialGeniePotentialState_append, ``spatial_old_slot_potential_before,
      ``spatial_old_slot_potential_replay, ``spatialGenieReplay_append,
      ``genieCountOutcome_hasWinner, ``spatialGenieReplay_held_winner,
      ``spatial_fresh_replay_potential, ``spatialRelabelDelivered_potential,
      ``spatialRelabelDelivered_filter_length, ``spatialRelabelDelivered_eq_map, ``spatialHeld_regions_nodup,
      ``spatial_slot_potential_after, ``spatialSlot_potential_regroup, ``spatialSlot_potential_before,
      ``spatialSlotNext_potential] do
    let extra := (← Lean.collectAxioms name).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{name} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
