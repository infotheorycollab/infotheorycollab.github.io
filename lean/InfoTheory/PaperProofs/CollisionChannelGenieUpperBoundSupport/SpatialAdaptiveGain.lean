import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialAdaptiveGeometry
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialSlotPotential
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialPacketRun

/-! The geometric slot gain on a conditioned adaptive history atom. -/

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]

/-- Evaluate the manuscript potential on the state reconstructed from the
observed spatial history. -/
def spatialAdaptivePotential (μ : Measure α) (count : Set α → Ω → ℕ)
    (policy : List (List GenieReveal) → Set α) (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ)
    (t : ℕ) (ω : Ω) : ℝ :=
  (spatialGeniePotentialState (fun C => (μ C).toNNReal)
    (spatialAdaptiveState μ policy (adaptiveCountScanHistory (spatialAdaptivePlan μ count policy) t ω))).potential c ψ₁ ψ₂

private theorem spatialSlot_known_observed_count {ν : Measure Ω}
    (μ : Measure α) (count : Set α → Ω → ℕ) (A : Set α)
    (cells : List (SpatialGenieCell α))
    (ps : List (SpatialAccountingPiece (fun C => (μ C).toNNReal) count ν))
    (hcells : ps.map SpatialAccountingPiece.geometry = spatialOldPieces μ A cells)
    (ω : Ω) (hstate : ω ∈ spatialGenieStateEvent count cells)
    (hadd : ∀ S T, Disjoint S T → count (S ∪ T) ω = count S ω + count T ω)
    (p : SpatialAccountingPiece (fun C => (μ C).toNNReal) count ν) (hp : p ∈ ps)
    (hkind : p.geometry.kind = .knownSingle) : p.observation.count ω ≤ 1 := by
  have hgeom : p.geometry ∈ spatialOldPieces μ A cells := by
    rw [← hcells]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  obtain ⟨cell, hcell, hpiece⟩ := List.mem_filterMap.mp hgeom
  have hbefore := SpatialGenieCell.planPiece_before hpiece
  have hc : (⟨p.geometry.hit ∪ p.geometry.rest, .held⟩ : SpatialGenieCell α) = cell := by
    simpa [SpatialGeniePiece.before, hkind] using hbefore
  have htotal : count (p.geometry.hit ∪ p.geometry.rest) ω = 1 := by
    have h := hstate cell hcell
    rw [← hc] at h
    exact h
  have hsplit := spatialSlotPieces_split_disjoint μ A cells p.geometry (List.mem_append_left _ hgeom)
  rw [hadd _ _ hsplit] at htotal
  rw [p.count_eq]
  omega

omit [MeasurableSpace Ω] in
private theorem spatialSlot_held_regions (μ : Measure α) (count : Set α → Ω → ℕ)
    (A : Set α) (cells : List (SpatialGenieCell α)) (ω : Ω)
    (hstate : ω ∈ spatialGenieStateEvent count cells)
    (hpair : cells.Pairwise (fun a b => Disjoint a.region b.region))
    (hadd : ∀ S T, Disjoint S T → count (S ∪ T) ω = count S ω + count T ω)
    (hzero : count ∅ ω = 0) (selected : List (SpatialGenieCell α))
    (hreplay : spatialGenieReplay count ω ⟨0, none⟩ (spatialSlotPieces μ A cells) = some selected) :
    ((selected.filter (fun cell => decide (cell.status = .held))).map SpatialGenieCell.region).Nodup := by
  let pieces := spatialSlotPieces μ A cells
  let scan := pieces.map (fun p => p.toCount count)
  let start : GenieScanOutcome (Set α) := ⟨0, none⟩
  let r := genieCountTrace ω start scan
  have hsplit (p : SpatialGeniePiece α) (hp : p ∈ pieces) : Disjoint p.hit p.rest :=
    spatialSlotPieces_split_disjoint μ A cells p hp
  have hsum (p : SpatialGeniePiece α) (hp : p ∈ pieces) :
      count (p.hit ∪ p.rest) ω = count p.hit ω + count p.rest ω :=
    hadd _ _ (hsplit p hp)
  have hstate' : ω ∈ spatialGenieStateEvent count
      (spatialUntouchedCells μ A cells ++ pieces.flatMap SpatialGeniePiece.before) := by
    rw [spatialSlotStateEvent_before μ count A cells]
    exact hstate
  have hold : genieScanStateBefore ω scan :=
    (spatialGenieScan_before count ω pieces hsum).mp
      (fun cell hc => hstate' cell (List.mem_append_right _ hc))
  have hafter := (genieCountTrace_state_update ω start scan r).mp ⟨hold, rfl⟩
  obtain ⟨out, hraw, hout⟩ := (spatialGenieScan_after count ω pieces start r hsum).mpr hafter
  have he : out = selected :=
    Option.some.inj (hraw.symm.trans (show spatialGenieScanAfter start pieces r = some selected from hreplay))
  subst out
  have hd := (spatialGenieScanAfter_disjoint pieces
    (spatialSlotPieces_footprints_pairwise μ A cells hpair) hsplit start r selected hreplay).1
  exact spatialHeld_regions_nodup count ω selected hzero hout hd

private theorem spatialSlotCountPlan_counter {ν : Measure Ω} (μ : Measure α) (count : Set α → Ω → ℕ)
    (A : Set α) (cells : List (SpatialGenieCell α))
    (ps : List (SpatialAccountingPiece (fun C => (μ C).toNNReal) count ν))
    (hcells : ps.map SpatialAccountingPiece.geometry = spatialOldPieces μ A cells) (ω : Ω) :
    let p := spatialSlotCountPlan μ count A cells
    (genieDecode ⟨0, none⟩ (p.pieces.map GenieCountPiece.label) (p.report ω)).counter =
      min (((ps.map SpatialAccountingPiece.accounting).map (fun q => q.observation.count ω)).sum +
        count (spatialFreshRegion A cells) ω) 2 := by
  dsimp only [CountScanPlan.report, spatialSlotCountPlan]
  rw [genieDecode_eq_countOutcome, genieCountOutcome_counter ω _ _ (Nat.zero_le _)]
  simp [spatialSlotPieces, ← hcells, List.map_map, Function.comp_def, SpatialGeniePiece.toCount,
    SpatialAccountingPiece.accounting, SpatialAccountingPiece.count_eq]

private theorem spatialAdaptive_potential_endpoints {ν : Measure Ω}
    (μ : Measure α) (count : Set α → Ω → ℕ) (policy : List (List GenieReveal) → Set α)
    (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (t : ℕ) (h : List (List GenieReveal)) (ω : Ω)
    (hHist : adaptiveCountScanHistory (spatialAdaptivePlan μ count policy) t ω = h)
    (hstate : ω ∈ spatialGenieStateEvent count (spatialAdaptiveState μ policy h))
    (hadd : ∀ S T, Disjoint S T → count (S ∪ T) ω = count S ω + count T ω)
    (hzero : count ∅ ω = 0)
    (ps : List (SpatialAccountingPiece (fun C => (μ C).toNNReal) count ν))
    (hpieces : ps.map SpatialAccountingPiece.geometry = spatialOldPieces μ (policy h) (spatialAdaptiveState μ policy h)) :
    let cells := spatialAdaptiveState μ policy h
    let untouched := spatialGeniePotentialState (fun C => (μ C).toNNReal) (spatialUntouchedCells μ (policy h) cells)
    let fresh := spatialFreshRegion (policy h) cells
    let accounting := ps.map SpatialAccountingPiece.accounting
    spatialAdaptivePotential μ count policy c ψ₁ ψ₂ t ω =
      (slotPotentialBefore untouched accounting).potential c ψ₁ ψ₂ ∧
    spatialAdaptivePotential μ count policy c ψ₁ ψ₂ (t + 1) ω =
      (slotPotentialAfter untouched accounting (μ fresh).toNNReal (count fresh) ω).potential c ψ₁ ψ₂ := by
  let cells := spatialAdaptiveState μ policy h
  let pieces := spatialSlotPieces μ (policy h) cells
  let r := genieCountTrace ω ⟨0, none⟩ (pieces.map (fun p => p.toCount count))
  have hknown := spatialSlot_known_observed_count μ count (policy h) cells ps hpieces ω hstate hadd
  have hregions := spatialSlot_held_regions μ count (policy h) cells ω hstate
    (spatialAdaptiveState_pairwise μ policy h) hadd hzero
  obtain ⟨next, hn, ha⟩ := spatialSlotNext_potential μ (policy h) cells ps hpieces ω c ψ₁ ψ₂ hknown hregions
  have hnext : adaptiveCountScanHistory (spatialAdaptivePlan μ count policy) (t + 1) ω = r :: h := by
    change ((spatialAdaptivePlan μ count policy t
      (adaptiveCountScanHistory (spatialAdaptivePlan μ count policy) t ω)).report ω ::
        adaptiveCountScanHistory (spatialAdaptivePlan μ count policy) t ω) = r :: h
    rw [hHist]
    rfl
  constructor
  · unfold spatialAdaptivePotential
    rw [hHist]
    exact spatialSlot_potential_before μ (policy h) cells ps hpieces c ψ₁ ψ₂
  · unfold spatialAdaptivePotential
    rw [hnext]
    change (spatialGeniePotentialState (fun C => (μ C).toNNReal)
      ((spatialSlotNext μ (policy h) cells r).getD [])).potential c ψ₁ ψ₂ = _
    rw [hn]
    exact ha

/-- On a positive history atom, geometric state and actual success increments
give the almost-sure operational gain identity. -/
theorem spatialAdaptive_operationalSlotGain
    (μ : Measure α) (P : Measure Ω) [IsProbabilityMeasure P]
    (count : Set α → Ω → ℕ) (policy : List (List GenieReveal) → Set α)
    (hadd : ∀ ω S T, Disjoint S T → count (S ∪ T) ω = count S ω + count T ω)
    (hzero : ∀ ω, count ∅ ω = 0)
    (hcount : ∀ t h q, q ∈ (spatialAdaptivePlan μ count policy t h).pieces → Measurable q.count)
    (J : ℕ → Ω → ℝ) (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ)
    (t : ℕ) (h : List (List GenieReveal))
    (hpos : P (adaptiveCountScanHistory (spatialAdaptivePlan μ count policy) t ⁻¹' {h}) ≠ 0)
    (hsuccess : let plan := spatialAdaptivePlan μ count policy
      ∀ᵐ ω ∂P,
        let p := plan t (adaptiveCountScanHistory plan t ω)
        J (t + 1) ω - J t ω =
          if (genieDecode ⟨0, none⟩ (p.pieces.map GenieCountPiece.label) (p.report ω)).counter = 1 then 1 else 0)
    (ps : List (SpatialAccountingPiece (fun C => (μ C).toNNReal) count
      (ProbabilityTheory.cond P ((spatialAdaptivePlan μ count policy t h).before))))
    (hpieces : ps.map SpatialAccountingPiece.geometry = spatialOldPieces μ (policy h) (spatialAdaptiveState μ policy h))
    (hbranches : ∀ p ∈ ps, (p.observation.step.atZero, p.observation.step.atOne) =
      p.accounting.cell.countGains c ψ₁ ψ₂) :
    let plan := spatialAdaptivePlan μ count policy
    let cells := spatialAdaptiveState μ policy h
    let fresh := spatialFreshRegion (policy h) cells
    let out := observedCountScan ((ps.map SpatialAccountingPiece.accounting).map SlotAccountingPiece.observation)
      (fun _ => 0) (fun _ => 0)
    operationalSlotGain J (spatialAdaptivePotential μ count policy c ψ₁ ψ₂) t
      =ᵐ[ProbabilityTheory.cond P ((plan t h).before)]
        fun ω => out.2 ω + freshGainAt c ψ₁ ψ₂ (μ fresh).toNNReal (out.1 ω, count fresh ω) := by
  let plan := spatialAdaptivePlan μ count policy
  let cells := spatialAdaptiveState μ policy h
  let fresh := spatialFreshRegion (policy h) cells
  let account := ps.map SpatialAccountingPiece.accounting
  let ν := ProbabilityTheory.cond P ((plan t h).before)
  let atom := adaptiveCountScanHistory plan t ⁻¹' {h}
  have hab : ν ≪ P := cond_absolutelyContinuous
  have hAtomMeas : MeasurableSet atom :=
    (adaptiveCountScanHistory_measurable plan hcount t) MeasurableSpace.measurableSet_top
  have hAtomState : atom =ᵐ[P] spatialGenieStateEvent count cells :=
    spatialAdaptiveHistory_state μ P count policy hadd t h hpos
  have hBefore : (plan t h).before = spatialGenieStateEvent count cells :=
    spatialSlotCountPlan_before μ count (policy h) cells hadd
  have hLaw : ν = ProbabilityTheory.cond P atom := by
    change ProbabilityTheory.cond P ((plan t h).before) = ProbabilityTheory.cond P atom
    rw [hBefore]
    unfold ProbabilityTheory.cond
    rw [measure_congr hAtomState, Measure.restrict_congr_set hAtomState]
  have hHist : ∀ᵐ ω ∂ν, adaptiveCountScanHistory plan t ω = h := by
    rw [hLaw]
    exact ae_cond_mem hAtomMeas
  have hState : ∀ᵐ ω ∂ν, ω ∈ spatialGenieStateEvent count cells := by
    have hState' : atom =ᵐ[ν] spatialGenieStateEvent count cells := hab.ae_le hAtomState
    filter_upwards [hHist, hState'] with ω hh he
    exact he.mp (show ω ∈ atom from hh)
  have hEnds : ∀ᵐ ω ∂ν,
      let untouched := spatialGeniePotentialState (fun C => (μ C).toNNReal)
        (spatialUntouchedCells μ (policy h) cells)
      spatialAdaptivePotential μ count policy c ψ₁ ψ₂ t ω =
        (slotPotentialBefore untouched account).potential c ψ₁ ψ₂ ∧
      spatialAdaptivePotential μ count policy c ψ₁ ψ₂ (t + 1) ω =
        (slotPotentialAfter untouched account (μ fresh).toNNReal (count fresh) ω).potential c ψ₁ ψ₂ := by
    filter_upwards [hHist, hState] with ω hh hz
    exact spatialAdaptive_potential_endpoints μ count policy c ψ₁ ψ₂ t h ω hh hz (hadd ω) (hzero ω) ps hpieces
  have hSuccess : (fun ω => J (t + 1) ω - J t ω) =ᵐ[ν] fun ω =>
      if (account.map fun p => p.observation.count ω).sum + count fresh ω = 1 then 1 else 0 := by
    filter_upwards [hHist, hab.ae_le hsuccess] with ω hh hs
    dsimp only at hs
    rw [hh] at hs
    have he := spatialSlotCountPlan_counter μ count (policy h) cells ps hpieces ω
    change (genieDecode ⟨0, none⟩ ((plan t h).pieces.map GenieCountPiece.label) ((plan t h).report ω)).counter =
      min ((account.map (fun p => p.observation.count ω)).sum + count fresh ω) 2 at he
    rw [he] at hs
    exact hs.trans (if_congr (by omega) rfl rfl)
  refine operationalSlotGain_eq_slot_accounting c ψ₁ ψ₂
    (spatialGeniePotentialState (fun C => (μ C).toNNReal) (spatialUntouchedCells μ (policy h) cells))
    account (μ fresh).toNNReal (count fresh) J _ t ?_ (hEnds.mono fun ω hω => hω.1)
    (hEnds.mono fun ω hω => hω.2) hSuccess
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact hbranches q hq

/-- The actual marked packet run supplies the success increment for the
geometric gain identity on every positive history atom. -/
theorem markedSpatialRun_operationalSlotGain {τ β : Type*} [MeasurableSpace τ] [MeasurableSpace β]
    (μ : Measure (τ × β)) (P : Measure (PoissonCellConfiguration (τ × β))) [IsProbabilityMeasure P]
    (available : ℕ → Set τ) (decision : ℕ → List ℕ → τ × β → Bool)
    (hnull : ∀ t, ∀ᵐ z ∂P, markedSpatialNullCuts μ available decision t z)
    (hcount : ∀ t h q, q ∈ (markedSpatialPlan μ available decision t h).pieces → Measurable q.count)
    (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ)
    (t : ℕ) (h : List (List GenieReveal))
    (hpos : P (adaptiveCountScanHistory (markedSpatialPlan μ available decision) t ⁻¹' {h}) ≠ 0)
    (ps : List (SpatialAccountingPiece (fun C => (μ C).toNNReal) spatialPacketCount
      (ProbabilityTheory.cond P ((markedSpatialPlan μ available decision t h).before))))
    (hpieces : let policy := markedSpatialPolicy available decision
      ps.map SpatialAccountingPiece.geometry = spatialOldPieces μ (policy h) (spatialAdaptiveState μ policy h))
    (hbranches : ∀ p ∈ ps, (p.observation.step.atZero, p.observation.step.atOne) =
      p.accounting.cell.countGains c ψ₁ ψ₂) :
    let plan := markedSpatialPlan μ available decision
    let policy := markedSpatialPolicy available decision
    let cells := spatialAdaptiveState μ policy h
    let fresh := spatialFreshRegion (policy h) cells
    let out := observedCountScan ((ps.map SpatialAccountingPiece.accounting).map SlotAccountingPiece.observation)
      (fun _ => 0) (fun _ => 0)
    operationalSlotGain (fun k z => (markedPacketRunSuccesses available decision k z : ℝ))
      (spatialAdaptivePotential μ spatialPacketCount policy c ψ₁ ψ₂) t
      =ᵐ[ProbabilityTheory.cond P ((plan t h).before)]
        fun z => out.2 z + freshGainAt c ψ₁ ψ₂ (μ fresh).toNNReal (out.1 z, spatialPacketCount fresh z) := by
  let policy := markedSpatialPolicy available decision
  have hzero (z : PoissonCellConfiguration (τ × β)) : spatialPacketCount ∅ z = 0 := by
    have he : spatialPacketCount ∅ z = spatialPacketCount ∅ z + spatialPacketCount ∅ z := by
      simpa only [union_empty] using spatialPacketCount_union z ∅ ∅ disjoint_bot_left
    omega
  refine spatialAdaptive_operationalSlotGain μ P spatialPacketCount policy spatialPacketCount_union hzero
    hcount (fun k z => (markedPacketRunSuccesses available decision k z : ℝ)) c ψ₁ ψ₂ t h
    hpos ?_ ps hpieces hbranches
  filter_upwards [markedSpatialRun_success_increment_ae μ P available decision hnull] with z hz
  have he := hz t
  dsimp only at he ⊢
  rw [CountScanPlan.reportFeedback_eq, PacketScanReport.feedback, PacketScanReport.decode] at he
  exact he

open Lean Elab Command in
run_cmd do
  for n in [``spatialAdaptive_operationalSlotGain, ``markedSpatialRun_operationalSlotGain] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
