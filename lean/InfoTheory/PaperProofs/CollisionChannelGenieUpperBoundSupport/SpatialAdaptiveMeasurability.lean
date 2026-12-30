import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialAdaptiveState
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialSlotLaw

/-! Measurability of geometric state cells, count plans, and state events. -/

open MeasureTheory Set

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {α : Type*} [MeasurableSpace α]

private theorem SpatialGeniePiece.before_measurable (p : SpatialGeniePiece α)
    (h₁ : MeasurableSet p.hit) (h₂ : MeasurableSet p.rest) :
    ∀ c ∈ p.before, MeasurableSet c.region := by
  cases p with
  | mk hit rest kind => cases kind <;> simp [SpatialGeniePiece.before, h₁.union h₂]

private theorem SpatialGeniePiece.after_measurable (p : SpatialGeniePiece α) (k : ℕ)
    (r : GenieReveal) (cs : List (SpatialGenieCell α))
    (h₁ : MeasurableSet p.hit) (h₂ : MeasurableSet p.rest) (hc : p.after k r = some cs) :
    ∀ c ∈ cs, MeasurableSet c.region := by
  classical
  unfold SpatialGeniePiece.after at hc
  split at hc
  · injection hc with he
    subst cs
    cases p with
    | mk hit rest kind =>
      cases kind <;> cases r <;> simp [SpatialGeniePiece.restCells, h₁, h₂]
  · contradiction

private theorem spatialGenieScanAfter_measurable (ps : List (SpatialGeniePiece α))
    (hp : ∀ p ∈ ps, MeasurableSet p.hit ∧ MeasurableSet p.rest)
    (s : GenieScanOutcome (Set α)) (rs : List GenieReveal) (out : List (SpatialGenieCell α))
    (ho : spatialGenieScanAfter s ps rs = some out) :
    ∀ c ∈ out, MeasurableSet c.region := by
  induction ps generalizing s rs out with
  | nil =>
    cases rs <;> simp [spatialGenieScanAfter] at ho
    subst out
    simp
  | cons p ps ih =>
    by_cases hs : 2 ≤ s.counter
    · cases rs <;> simp [spatialGenieScanAfter, hs] at ho
      subst out
      intro c hc
      change c ∈ (p :: ps).flatMap SpatialGeniePiece.before at hc
      obtain ⟨q, hq, hqc⟩ := List.mem_flatMap.mp hc
      exact q.before_measurable (hp q hq).1 (hp q hq).2 c hqc
    · cases rs with
      | nil => simp [spatialGenieScanAfter, hs] at ho
      | cons r rs =>
        cases hh : p.after s.counter r with
        | none => simp [spatialGenieScanAfter, hs, hh] at ho
        | some head =>
          cases ht : spatialGenieScanAfter (s.addCount p.hit r.lowerBound) ps rs with
          | none => simp [spatialGenieScanAfter, hs, hh, ht] at ho
          | some tail =>
            simp [spatialGenieScanAfter, hs, hh, ht] at ho
            subst out
            intro c hc
            rcases List.mem_append.mp hc with hc | hc
            · obtain ⟨h₁, h₂⟩ := hp p List.mem_cons_self
              exact p.after_measurable _ _ head h₁ h₂ hh c hc
            · exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) _ _ _ ht c hc

/-- Every hit, remainder and fresh slice is measurable for measurable
old cells and transmission region. -/
theorem spatialSlotPieces_measurable (μ : Measure α) (A : Set α)
    (cells : List (SpatialGenieCell α)) (hA : MeasurableSet A)
    (hcells : ∀ c ∈ cells, MeasurableSet c.region)
    (p : SpatialGeniePiece α) (hp : p ∈ spatialSlotPieces μ A cells) :
    MeasurableSet p.hit ∧ MeasurableSet p.rest := by
  classical
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨c, hc, hplan⟩ := List.mem_filterMap.mp hp
    unfold SpatialGenieCell.planPiece at hplan
    cases hk : c.status.scanKind with
    | none => simp [hk] at hplan
    | some kind =>
      by_cases hz : μ (c.region ∩ A) = 0
      · simp [hk, hz] at hplan
      · simp [hk, hz] at hplan
        subst p
        exact ⟨(hcells c hc).inter hA, (hcells c hc).diff hA⟩
  · have he : p = ⟨spatialFreshRegion A cells, ∅, .fresh⟩ := List.mem_singleton.mp hp
    subst p
    change MeasurableSet (A \ ⋃ c ∈ cells, c.region) ∧ MeasurableSet (∅ : Set α)
    have hfinite : {c : SpatialGenieCell α | c ∈ cells}.Finite := by
      convert cells.toFinset.finite_toSet using 1
      ext c
      simp
    exact ⟨hA.diff (hfinite.measurableSet_biUnion hcells), MeasurableSet.empty⟩

private theorem spatialSlotNext_measurable (μ : Measure α) (A : Set α) (hA : MeasurableSet A)
    (cells next : List (SpatialGenieCell α)) (rs : List GenieReveal)
    (hcells : ∀ c ∈ cells, MeasurableSet c.region)
    (hn : spatialSlotNext μ A cells rs = some next) : ∀ c ∈ next, MeasurableSet c.region := by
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
    have hm := spatialGenieScanAfter_measurable ps (spatialSlotPieces_measurable μ A cells hA hcells)
      _ _ _ hs
    cases hw : (genieDecode ⟨0, none⟩ (ps.map SpatialGeniePiece.hit) rs).winner with
    | none =>
      simp only [hs, hw, Option.map_some, Option.some.injEq] at hn
      subst next
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hcells c (List.mem_filter.mp hc).1
      · exact hm c hc
    | some Q =>
      simp only [hs, hw, Option.map_some, Option.some.injEq] at hn
      subst next
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hcells c (List.mem_filter.mp hc).1
      · obtain ⟨a, ha, he⟩ := List.mem_map.mp hc
        rw [← he]
        have hma := hm a ha
        split_ifs <;> exact hma

/-- Every cell reached by a sequence of measurable queries is measurable. -/
theorem spatialAdaptiveState_measurable (μ : Measure α)
    (policy : List (List GenieReveal) → Set α) (hpolicy : ∀ h, MeasurableSet (policy h))
    (h : List (List GenieReveal)) (c : SpatialGenieCell α)
    (hc : c ∈ spatialAdaptiveState μ policy h) : MeasurableSet c.region := by
  induction h generalizing c with
  | nil => simp [spatialAdaptiveState] at hc
  | cons r h ih =>
    unfold spatialAdaptiveState at hc
    cases hs : spatialSlotNext μ (policy h) (spatialAdaptiveState μ policy h) r with
    | none => simp [hs] at hc
    | some next =>
      have hm : c ∈ next := by simpa [hs] using hc
      exact spatialSlotNext_measurable μ (policy h) (hpolicy h) _ _ r ih hs c hm

/-- The count maps driving the adaptive scan are measurable on the ambient
finite Poisson configuration space. -/
theorem spatialAdaptivePlan_count_measurable (μ : Measure α)
    (policy : List (List GenieReveal) → Set α) (hpolicy : ∀ h, MeasurableSet (policy h))
    (t : ℕ) (h : List (List GenieReveal)) (p : GenieCountPiece (PoissonCellConfiguration α) (Set α))
    (hp : p ∈ (spatialAdaptivePlan μ spatialSlotCount policy t h).pieces) :
    Measurable p.count := by
  obtain ⟨piece, hpiece, rfl⟩ := List.mem_map.mp hp
  have hm := spatialSlotPieces_measurable μ (policy h) (spatialAdaptiveState μ policy h)
    (hpolicy h) (spatialAdaptiveState_measurable μ policy hpolicy h) piece hpiece
  exact spatialSlotCount_measurable hm.1

open Lean Elab Command in
run_cmd do
  for n in [``spatialSlotPieces_measurable, ``spatialAdaptiveState_measurable,
      ``spatialAdaptivePlan_count_measurable] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
