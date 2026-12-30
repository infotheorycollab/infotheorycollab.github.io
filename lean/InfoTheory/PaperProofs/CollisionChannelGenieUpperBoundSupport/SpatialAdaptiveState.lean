import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialScanPlan

/-! Adaptive spatial plans and compatibility of their successive state events. -/

open MeasureTheory Set
open scoped MeasureTheory

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {α Ω : Type*} [MeasurableSpace α]

theorem spatialSlotPieces_split_disjoint (μ : Measure α) (A : Set α)
    (cells : List (SpatialGenieCell α)) (p : SpatialGeniePiece α)
    (hp : p ∈ spatialSlotPieces μ A cells) : Disjoint p.hit p.rest := by
  classical
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨c, _, hc⟩ := List.mem_filterMap.mp hp
    unfold SpatialGenieCell.planPiece at hc
    cases hk : c.status.scanKind with
    | none => simp [hk] at hc
    | some k =>
      by_cases hz : μ (c.region ∩ A) = 0
      · simp [hk, hz] at hc
      · simp [hk, hz] at hc
        subst p
        exact Set.disjoint_left.mpr (fun _ hx hy => hy.2 hx.2)
  · have he : p = ⟨spatialFreshRegion A cells, ∅, .fresh⟩ := List.mem_singleton.mp hp
    subst p
    exact disjoint_bot_right

omit [MeasurableSpace α] in
private theorem spatialStateEvent_append (count : Set α → Ω → ℕ)
    (xs ys : List (SpatialGenieCell α)) :
    spatialGenieStateEvent count (xs ++ ys) =
      spatialGenieStateEvent count xs ∩ spatialGenieStateEvent count ys := by
  ext ω
  simp only [spatialGenieStateEvent, mem_ofPred_eq, List.mem_append, or_imp, forall_and,
    mem_inter_iff]

theorem spatialSlotCountPlan_before (μ : Measure α) (count : Set α → Ω → ℕ)
    (A : Set α) (cells : List (SpatialGenieCell α))
    (hadd : ∀ ω S T, Disjoint S T → count (S ∪ T) ω = count S ω + count T ω) :
    (spatialSlotCountPlan μ count A cells).before = spatialGenieStateEvent count cells := by
  rw [← spatialSlotStateEvent_before μ count A cells, spatialStateEvent_append]
  ext ω
  change (ω ∈ spatialGenieStateEvent count _ ∧
    genieScanStateBefore ω ((spatialSlotPieces μ A cells).map (fun p => p.toCount count))) ↔ _
  rw [mem_inter_iff, and_congr_right]
  intro _
  exact (spatialGenieScan_before count ω _ fun p hp =>
    hadd ω _ _ (spatialSlotPieces_split_disjoint μ A cells p hp)).symm

/-- Recover the spatial cells recursively from the transcript, newest report
first. Empty fallback states are used only after an impossible report. -/
def spatialAdaptiveState (μ : Measure α) (policy : List (List GenieReveal) → Set α) :
    List (List GenieReveal) → List (SpatialGenieCell α)
  | [] => []
  | r :: h => (spatialSlotNext μ (policy h) (spatialAdaptiveState μ policy h) r).getD []

def spatialAdaptivePlan (μ : Measure α) (count : Set α → Ω → ℕ)
    (policy : List (List GenieReveal) → Set α) (_t : ℕ) (h : List (List GenieReveal)) :
    CountScanPlan Ω (Set α) :=
  spatialSlotCountPlan μ count (policy h) (spatialAdaptiveState μ policy h)

theorem spatialAdaptivePlan_init (μ : Measure α) (count : Set α → Ω → ℕ)
    (policy : List (List GenieReveal) → Set α)
    (hadd : ∀ ω S T, Disjoint S T → count (S ∪ T) ω = count S ω + count T ω) :
    (spatialAdaptivePlan μ count policy 0 []).before = univ := by
  unfold spatialAdaptivePlan
  rw [spatialSlotCountPlan_before μ count _ _ hadd]
  simp [spatialAdaptiveState, spatialGenieStateEvent]

/-- Report-driven spatial plans are coherent on all positive state-event
branches as soon as geometric counts add on disjoint sets. -/
theorem spatialAdaptivePlan_coherent [MeasurableSpace Ω] (μ : Measure α) (P : Measure Ω)
    (count : Set α → Ω → ℕ) (policy : List (List GenieReveal) → Set α)
    (hadd : ∀ ω S T, Disjoint S T → count (S ∪ T) ω = count S ω + count T ω)
    (t : ℕ) (h : List (List GenieReveal)) (r : List GenieReveal)
    (hpos : P ((spatialAdaptivePlan μ count policy t h).after r) ≠ 0) :
    (spatialAdaptivePlan μ count policy t h).after r =
      (spatialAdaptivePlan μ count policy (t + 1) (r :: h)).before := by
  let cells := spatialAdaptiveState μ policy h
  have hsplit (ω : Ω) (p : SpatialGeniePiece α)
      (hp : p ∈ spatialSlotPieces μ (policy h) cells) :
      count (p.hit ∪ p.rest) ω = count p.hit ω + count p.rest ω :=
    hadd ω _ _ (spatialSlotPieces_split_disjoint μ (policy h) cells p hp)
  change P ((spatialSlotCountPlan μ count (policy h) cells).after r) ≠ 0 at hpos
  change (spatialSlotCountPlan μ count (policy h) cells).after r = _
  rw [spatialSlotCountPlan_after μ count (policy h) cells r hsplit] at hpos ⊢
  change _ = (spatialSlotCountPlan μ count (policy (r :: h))
    ((spatialSlotNext μ (policy h) cells r).getD [])).before
  rw [spatialSlotCountPlan_before μ count _ _ hadd]
  cases he : spatialSlotNext μ (policy h) cells r with
  | none => simp [he] at hpos
  | some next => simp

/-- Every positive history atom of the adaptive count scan equals the event
of its reconstructed geometric spatial state, up to null sets. -/
theorem spatialAdaptiveHistory_state [MeasurableSpace Ω] (μ : Measure α) (P : Measure Ω)
    (count : Set α → Ω → ℕ) (policy : List (List GenieReveal) → Set α)
    (hadd : ∀ ω S T, Disjoint S T → count (S ∪ T) ω = count S ω + count T ω)
    (t : ℕ) (h : List (List GenieReveal))
    (hpos : P (adaptiveCountScanHistory (spatialAdaptivePlan μ count policy) t ⁻¹' {h}) ≠ 0) :
    (adaptiveCountScanHistory (spatialAdaptivePlan μ count policy) t ⁻¹' {h}) =ᵐ[P]
      spatialGenieStateEvent count (spatialAdaptiveState μ policy h) := by
  have hn := spatialAdaptivePlan_init μ count policy hadd
  have hs := adaptiveCountScan_state_ae (spatialAdaptivePlan μ count policy) P (by rw [hn])
    (fun i g r hp => by rw [spatialAdaptivePlan_coherent μ P count policy hadd i g r hp]) t h hpos
  have hb : (spatialAdaptivePlan μ count policy t h).before =
      spatialGenieStateEvent count (spatialAdaptiveState μ policy h) :=
    spatialSlotCountPlan_before μ count _ _ hadd
  rw [hb] at hs
  exact hs

open Lean Elab Command in
run_cmd do
  for n in [``spatialSlotPieces_split_disjoint, ``spatialSlotCountPlan_before, ``spatialAdaptivePlan_init,
      ``spatialAdaptivePlan_coherent, ``spatialAdaptiveHistory_state] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
