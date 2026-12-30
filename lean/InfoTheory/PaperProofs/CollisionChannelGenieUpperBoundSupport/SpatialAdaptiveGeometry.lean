import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialAdaptiveState
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialStateGeometry
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialPacketCover

/-! Disjointness of spatial cells across adaptive reports. -/

open MeasureTheory Set

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {α : Type*} [MeasurableSpace α]

private theorem SpatialGenieCell.planPiece_footprint {μ : Measure α} {A : Set α}
    {c : SpatialGenieCell α} {p : SpatialGeniePiece α} (hp : c.planPiece μ A = some p) :
    p.hit ∪ p.rest = c.region := by
  have he := SpatialGenieCell.planPiece_before hp
  cases p with
  | mk hit rest kind =>
    cases kind <;> simp [SpatialGeniePiece.before] at he
    all_goals exact congrArg SpatialGenieCell.region he

theorem spatialSlotPieces_footprints_pairwise (μ : Measure α) (A : Set α)
    (cells : List (SpatialGenieCell α))
    (hcells : cells.Pairwise (fun c d => Disjoint c.region d.region)) :
    (spatialSlotPieces μ A cells).Pairwise
      (fun p q => Disjoint (p.hit ∪ p.rest) (q.hit ∪ q.rest)) := by
  apply List.pairwise_append.mpr
  refine ⟨hcells.filterMap (SpatialGenieCell.planPiece μ A) ?_, by simp, ?_⟩
  · intro a b hab p hp q hq
    rwa [SpatialGenieCell.planPiece_footprint hp, SpatialGenieCell.planPiece_footprint hq]
  · intro p hp q hq
    obtain ⟨c, hc, he⟩ := List.mem_filterMap.mp hp
    have eq : q = ⟨spatialFreshRegion A cells, ∅, .fresh⟩ := List.mem_singleton.mp hq
    subst q
    simp only [union_empty, SpatialGenieCell.planPiece_footprint he]
    exact Set.disjoint_left.mpr (fun x hx hy => (mem_spatialFreshRegion.mp hy).2 c hc hx)

private theorem spatialUntouched_disjoint_footprint (μ : Measure α) (A : Set α)
    (cells : List (SpatialGenieCell α))
    (hcells : cells.Pairwise (fun c d => Disjoint c.region d.region))
    (c : SpatialGenieCell α) (hc : c ∈ spatialUntouchedCells μ A cells)
    (p : SpatialGeniePiece α) (hp : p ∈ spatialSlotPieces μ A cells) :
    Disjoint c.region (p.hit ∪ p.rest) := by
  obtain ⟨hcm, hcplan⟩ := List.mem_filter.mp hc
  have hc_none : c.planPiece μ A = none := by simpa using hcplan
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨d, hd, hdp⟩ := List.mem_filterMap.mp hp
    have hne : c ≠ d := by
      rintro rfl
      rw [hc_none] at hdp
      contradiction
    rw [SpatialGenieCell.planPiece_footprint hdp]
    exact spatialGenieCell_disjoint_of_ne hcells hcm hd hne
  · have he : p = ⟨spatialFreshRegion A cells, ∅, .fresh⟩ := List.mem_singleton.mp hp
    subst p
    simp only [union_empty]
    exact Set.disjoint_left.mpr (fun x hx hy => (mem_spatialFreshRegion.mp hy).2 c hcm hx)

/-- Taking a slot and marking its winning cell delivered preserves disjointness
of the spatial state, including the untouched and fresh cells. -/
theorem spatialSlotNext_pairwise (μ : Measure α) (A : Set α)
    (cells next : List (SpatialGenieCell α)) (rs : List GenieReveal)
    (hcells : cells.Pairwise (fun c d => Disjoint c.region d.region))
    (hnext : spatialSlotNext μ A cells rs = some next) :
    next.Pairwise (fun c d => Disjoint c.region d.region) := by
  classical
  let ps := spatialSlotPieces μ A cells
  unfold spatialSlotNext at hnext
  change (spatialGenieScanAfter ⟨0, none⟩ ps rs).map
    (fun out => spatialUntouchedCells μ A cells ++
      match (genieDecode ⟨0, none⟩ (ps.map SpatialGeniePiece.hit) rs).winner with
      | none => out
      | some Q => out.map (fun c =>
          if c.region = Q ∧ c.status = .held then ⟨c.region, .delivered⟩ else c)) = some next at hnext
  cases hs : spatialGenieScanAfter ⟨0, none⟩ ps rs with
  | none => simp [hs] at hnext
  | some out =>
    obtain ⟨ho, hsub⟩ := spatialGenieScanAfter_disjoint ps
      (spatialSlotPieces_footprints_pairwise μ A cells hcells)
      (spatialSlotPieces_split_disjoint μ A cells) _ _ _ hs
    have hu := hcells.filter (fun c => (c.planPiece μ A).isNone)
    have hcross (c : SpatialGenieCell α) (hc : c ∈ spatialUntouchedCells μ A cells)
        (d : SpatialGenieCell α) (hd : d ∈ out) : Disjoint c.region d.region := by
      obtain ⟨p, hp, hdsub⟩ := hsub d hd
      exact (spatialUntouched_disjoint_footprint μ A cells hcells c hc p hp).mono
        Set.Subset.rfl hdsub
    cases hw : (genieDecode ⟨0, none⟩ (ps.map SpatialGeniePiece.hit) rs).winner with
    | none =>
      simp only [hs, hw, Option.map_some, Option.some.injEq] at hnext
      subst next
      exact List.pairwise_append.mpr ⟨hu, ho, hcross⟩
    | some Q =>
      simp only [hs, hw, Option.map_some, Option.some.injEq] at hnext
      subst next
      refine List.pairwise_append.mpr ⟨hu, ?_, ?_⟩
      · refine ho.map _ (fun a b hab => ?_)
        split_ifs <;> exact hab
      · intro c hc d hd
        obtain ⟨a, ha, he⟩ := List.mem_map.mp hd
        rw [← he]
        have hdj := hcross c hc a ha
        split_ifs <;> exact hdj

/-- The spatial cells at every history form a disjoint list, starting from
the empty state. -/
theorem spatialAdaptiveState_pairwise (μ : Measure α)
    (policy : List (List GenieReveal) → Set α) (h : List (List GenieReveal)) :
    (spatialAdaptiveState μ policy h).Pairwise (fun c d => Disjoint c.region d.region) := by
  induction h with
  | nil => simp [spatialAdaptiveState]
  | cons r h ih =>
    unfold spatialAdaptiveState
    cases hs : spatialSlotNext μ (policy h) (spatialAdaptiveState μ policy h) r with
    | none => simp
    | some next => exact spatialSlotNext_pairwise μ (policy h) _ next r ih hs

open Lean Elab Command in
run_cmd do
  for n in [``spatialSlotPieces_footprints_pairwise, ``spatialSlotNext_pairwise,
      ``spatialAdaptiveState_pairwise] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
