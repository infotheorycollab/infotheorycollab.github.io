import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialAdaptiveGeometry

/-! Spatial states remain inside a common window containing all queries. -/

open MeasureTheory Set

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {α : Type*} [MeasurableSpace α]

private theorem spatialSlotFootprint_subset (μ : Measure α) (A D : Set α)
    (cells : List (SpatialGenieCell α)) (hA : A ⊆ D) (hc : ∀ c ∈ cells, c.region ⊆ D)
    (p : SpatialGeniePiece α) (hp : p ∈ spatialSlotPieces μ A cells) :
    p.hit ∪ p.rest ⊆ D := by
  classical
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨c, hcm, hplan⟩ := List.mem_filterMap.mp hp
    have he := SpatialGenieCell.planPiece_before hplan
    cases p with
    | mk hit rest kind =>
      cases kind <;> simp [SpatialGeniePiece.before] at he
      all_goals
        change hit ∪ rest ⊆ D
        have hregion : hit ∪ rest = c.region := congrArg SpatialGenieCell.region he
        rw [hregion]
        exact hc c hcm
  · have he : p = ⟨spatialFreshRegion A cells, ∅, .fresh⟩ := List.mem_singleton.mp hp
    subst p
    exact (union_empty _).symm ▸ Set.Subset.trans sdiff_subset hA

private theorem spatialSlotNext_subset (μ : Measure α) (A D : Set α)
    (cells next : List (SpatialGenieCell α)) (rs : List GenieReveal) (hA : A ⊆ D)
    (hsub : ∀ c ∈ cells, c.region ⊆ D)
    (hd : cells.Pairwise (fun c d => Disjoint c.region d.region))
    (hn : spatialSlotNext μ A cells rs = some next) :
    ∀ c ∈ next, c.region ⊆ D := by
  classical
  let ps := spatialSlotPieces μ A cells
  unfold spatialSlotNext at hn
  change (spatialGenieScanAfter ⟨0, none⟩ ps rs).map
    (fun out => spatialUntouchedCells μ A cells ++
      match (genieDecode ⟨0, none⟩ (ps.map SpatialGeniePiece.hit) rs).winner with
      | none => out
      | some Q => out.map (fun c =>
          if c.region = Q ∧ c.status = .held then ⟨c.region, .delivered⟩ else c)) = some next at hn
  cases hs : spatialGenieScanAfter ⟨0, none⟩ ps rs with
  | none => simp [hs] at hn
  | some out =>
    obtain ⟨_, hout⟩ := spatialGenieScanAfter_disjoint ps
      (spatialSlotPieces_footprints_pairwise μ A cells hd)
      (spatialSlotPieces_split_disjoint μ A cells) _ _ _ hs
    have ho (c : SpatialGenieCell α) (hc : c ∈ out) : c.region ⊆ D := by
      obtain ⟨p, hp, hcp⟩ := hout c hc
      exact hcp.trans (spatialSlotFootprint_subset μ A D cells hA hsub p hp)
    cases hw : (genieDecode ⟨0, none⟩ (ps.map SpatialGeniePiece.hit) rs).winner with
    | none =>
      simp only [hs, hw, Option.map_some, Option.some.injEq] at hn
      subst next
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hsub c (List.mem_filter.mp hc).1
      · exact ho c hc
    | some Q =>
      simp only [hs, hw, Option.map_some, Option.some.injEq] at hn
      subst next
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hsub c (List.mem_filter.mp hc).1
      · obtain ⟨a, ha, he⟩ := List.mem_map.mp hc
        rw [← he]
        have haD := ho a ha
        split_ifs <;> exact haD

/-- All cells reconstructed from a query policy contained in D lie in D.
This leaves any positive padding outside D available as a fresh complement. -/
theorem spatialAdaptiveState_subset (μ : Measure α) (D : Set α)
    (policy : List (List GenieReveal) → Set α) (hpolicy : ∀ h, policy h ⊆ D)
    (h : List (List GenieReveal)) (c : SpatialGenieCell α)
    (hc : c ∈ spatialAdaptiveState μ policy h) : c.region ⊆ D := by
  induction h generalizing c with
  | nil => simp [spatialAdaptiveState] at hc
  | cons r h ih =>
    unfold spatialAdaptiveState at hc
    cases hs : spatialSlotNext μ (policy h) (spatialAdaptiveState μ policy h) r with
    | none => simp [hs] at hc
    | some next =>
      have hm : c ∈ next := by simpa [hs] using hc
      exact spatialSlotNext_subset μ (policy h) D _ _ r (hpolicy h) ih
        (spatialAdaptiveState_pairwise μ policy h) hs c hm

/-- The complement of the current cells contains the entire padded part of
the ambient window. -/
theorem spatialAdaptiveState_fresh_nonzero (μ : Measure α) (C D : Set α)
    (policy : List (List GenieReveal) → Set α) (hpolicy : ∀ h, policy h ⊆ D)
    (hpadding : μ (C \ D) ≠ 0) (h : List (List GenieReveal)) :
    μ (spatialFreshRegion C (spatialAdaptiveState μ policy h)) ≠ 0 := by
  intro hz
  apply hpadding
  apply measure_mono_null _ hz
  intro x hx
  exact mem_spatialFreshRegion.mpr
    ⟨hx.1, fun c hc hxc => hx.2 (spatialAdaptiveState_subset μ D policy hpolicy h c hc hxc)⟩

open Lean Elab Command in
run_cmd do
  for n in [``spatialAdaptiveState_subset, ``spatialAdaptiveState_fresh_nonzero] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
