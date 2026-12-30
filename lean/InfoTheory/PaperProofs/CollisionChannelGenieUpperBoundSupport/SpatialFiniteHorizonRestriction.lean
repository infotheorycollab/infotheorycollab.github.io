import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialFiniteHorizonLocalization
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialGenieBound

/-! Pathwise finite-horizon transfer to a restricted count field. -/

open MeasureTheory Set
open scoped ENNReal Function

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {α Ω Ω' : Type*} [MeasurableSpace α]

private theorem spatialSlotPieces_hit_subset (μ : Measure α) (A : Set α)
    (cells : List (SpatialGenieCell α)) (p : SpatialGeniePiece α)
    (hp : p ∈ spatialSlotPieces μ A cells) : p.hit ⊆ A := by
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨c, _, hplan⟩ := List.mem_filterMap.mp hp
    unfold SpatialGenieCell.planPiece at hplan
    cases hk : c.status.scanKind with
    | none => simp [hk] at hplan
    | some kind =>
      by_cases hz : μ (c.region ∩ A) = 0
      · simp [hk, hz] at hplan
      · simp [hk, hz] at hplan
        subst p
        exact inter_subset_right
  · have he : p = ⟨spatialFreshRegion A cells, ∅, .fresh⟩ := List.mem_singleton.mp hp
    subst p
    exact sdiff_subset

omit [MeasurableSpace α] in
private theorem spatialTrace_hit_count_congr
    (count : Set α → Ω → ℕ) (localCount : Set α → Ω' → ℕ) (ω : Ω) (z : Ω')
    (pieces : List (SpatialGeniePiece α)) (s : GenieScanOutcome (Set α))
    (he : ∀ p ∈ pieces, localCount p.hit z = count p.hit ω) :
    genieCountTrace z s (pieces.map fun p => p.toCount localCount) =
      genieCountTrace ω s (pieces.map fun p => p.toCount count) := by
  induction pieces generalizing s with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, genieCountTrace, SpatialGeniePiece.toCount,
      he p List.mem_cons_self]
    split
    · rfl
    · exact congrArg (List.cons _) (ih _ fun q hq => he q (List.mem_cons_of_mem _ hq))

/-- Use the clipped policy on a realization of the counts in the finite
window. The realized histories, geometric states, successes, and potentials
through the horizon are preserved, as are all reports before the horizon. -/
theorem spatialFiniteHorizon_restrict_replay (μ : Measure α)
    (count : Set α → Ω → ℕ) (localCount : Set α → Ω' → ℕ)
    (policy : List (List GenieReveal) → Set α) (T : ℕ) (C : Set α)
    (hDC : spatialFiniteHorizonRegion μ count policy T ⊆ C)
    (hpolicy : ∀ h, MeasurableSet (policy h))
    (ω : Ω) (z : Ω')
    (hcount : ∀ A, MeasurableSet A → A ⊆ C → localCount A z = count A ω)
    (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) :
    let D := spatialFiniteHorizonRegion μ count policy T
    let clipped := fun h => policy h ∩ D
    let plan := spatialAdaptivePlan μ count policy
    let localPlan := spatialAdaptivePlan μ localCount clipped
    let history := adaptiveCountScanHistory plan
    let localHistory := adaptiveCountScanHistory localPlan
    ∀ t ≤ T, localHistory t z = history t ω ∧
      spatialAdaptiveState μ clipped (localHistory t z) =
        spatialAdaptiveState μ policy (history t ω) ∧
      spatialGenieRunSuccesses localPlan t z = spatialGenieRunSuccesses plan t ω ∧
      spatialAdaptivePotential μ localCount clipped c ψ₁ ψ₂ t z =
        spatialAdaptivePotential μ count policy c ψ₁ ψ₂ t ω ∧
      (t < T → (localPlan t (localHistory t z)).report z = (plan t (history t ω)).report ω) := by
  let D := spatialFiniteHorizonRegion μ count policy T
  let clipped := fun h => policy h ∩ D
  let plan := spatialAdaptivePlan μ count policy
  let localPlan := spatialAdaptivePlan μ localCount clipped
  let history := adaptiveCountScanHistory plan
  let localHistory := adaptiveCountScanHistory localPlan
  have hstep (t : ℕ) (ht : t < T) (hh : localHistory t z = history t ω)
      (hs : spatialAdaptiveState μ clipped (localHistory t z) =
        spatialAdaptiveState μ policy (history t ω)) :
      clipped (localHistory t z) = policy (history t ω) ∧
      (localPlan t (localHistory t z)).report z = (plan t (history t ω)).report ω := by
    have hquery : policy (history t ω) ⊆ D :=
      spatialFiniteHorizon_query_subset μ count policy T t ht ω
    have hq : clipped (localHistory t z) = policy (history t ω) := by
      change policy (localHistory t z) ∩ D = policy (history t ω)
      rw [hh]
      exact inter_eq_left.mpr hquery
    refine ⟨hq, ?_⟩
    change (spatialSlotCountPlan μ localCount (clipped (localHistory t z))
      (spatialAdaptiveState μ clipped (localHistory t z))).report z =
      (spatialSlotCountPlan μ count (policy (history t ω))
        (spatialAdaptiveState μ policy (history t ω))).report ω
    rw [hq, hs]
    let cells := spatialAdaptiveState μ policy (history t ω)
    apply spatialTrace_hit_count_congr
    intro p hp
    have hm : MeasurableSet p.hit := (spatialSlotPieces_measurable μ (policy (history t ω))
      cells (hpolicy _) (spatialAdaptiveState_measurable μ policy hpolicy _) p hp).1
    exact hcount p.hit hm
      ((spatialSlotPieces_hit_subset μ (policy (history t ω)) cells p hp).trans (hquery.trans hDC))
  change ∀ t ≤ T, localHistory t z = history t ω ∧
    spatialAdaptiveState μ clipped (localHistory t z) =
      spatialAdaptiveState μ policy (history t ω) ∧
    spatialGenieRunSuccesses localPlan t z = spatialGenieRunSuccesses plan t ω ∧
    spatialAdaptivePotential μ localCount clipped c ψ₁ ψ₂ t z =
      spatialAdaptivePotential μ count policy c ψ₁ ψ₂ t ω ∧
    (t < T → (localPlan t (localHistory t z)).report z = (plan t (history t ω)).report ω)
  intro t ht
  induction t with
  | zero => exact ⟨rfl, rfl, rfl, rfl, fun hlt => (hstep 0 hlt rfl rfl).2⟩
  | succ t ih =>
    have hlt : t < T := Nat.lt_of_succ_le ht
    obtain ⟨hh, hs, hj, _, _⟩ := ih hlt.le
    obtain ⟨hq, hr⟩ := hstep t hlt hh hs
    have hh' : localHistory (t + 1) z = history (t + 1) ω :=
      congrArg₂ List.cons hr hh
    have hs' : spatialAdaptiveState μ clipped (localHistory (t + 1) z) =
        spatialAdaptiveState μ policy (history (t + 1) ω) := by
      change (spatialSlotNext μ (clipped (localHistory t z))
          (spatialAdaptiveState μ clipped (localHistory t z))
          ((localPlan t (localHistory t z)).report z)).getD [] =
        (spatialSlotNext μ (policy (history t ω))
          (spatialAdaptiveState μ policy (history t ω))
          ((plan t (history t ω)).report ω)).getD []
      rw [hq, hs, hr]
    have hj' : spatialGenieRunSuccesses localPlan (t + 1) z =
        spatialGenieRunSuccesses plan (t + 1) ω := by
      rw [spatialGenieRunSuccesses, spatialGenieRunSuccesses, hj, hr]
    have hpot : spatialAdaptivePotential μ localCount clipped c ψ₁ ψ₂ (t + 1) z =
        spatialAdaptivePotential μ count policy c ψ₁ ψ₂ (t + 1) ω :=
      congrArg (fun cells => (spatialGeniePotentialState (fun A => (μ A).toNNReal) cells).potential c ψ₁ ψ₂) hs'
    exact ⟨hh', hs', hj', hpot, fun hlt' => (hstep (t + 1) hlt' hh' hs').2⟩

omit [MeasurableSpace α] in
/-- Ordered restriction of a finite configuration preserves all counts in
subregions of the retained window. -/
theorem spatialPacketCount_orderedRestrict (C : Set α) (z : PoissonCellConfiguration α)
    {A : Set α} (hA : A ⊆ C) :
    spatialPacketCount A (poissonOrderedConfigurationSplit C z).1 = spatialPacketCount A z := by
  let cells : Fin 2 → Set α := Fin.cons C (fun _ => Cᶜ)
  have hd : Pairwise (Disjoint on cells) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact disjoint_compl_right
    · exact disjoint_compl_left
    · exact (hij rfl).elim
  exact poissonFinitePartitionSplit_local_count 1 cells hd 0 z hA

/-- The finite-horizon transfer applies pathwise to the ordered part of a
finite packet configuration retained in any window containing the queries. -/
theorem spatialFiniteHorizon_restrict_ordered (μ : Measure α)
    (policy : List (List GenieReveal) → Set α) (T : ℕ) (C : Set α)
    (hDC : spatialFiniteHorizonRegion μ spatialPacketCount policy T ⊆ C)
    (hpolicy : ∀ h, MeasurableSet (policy h))
    (z : PoissonCellConfiguration α) (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) :
    let D := spatialFiniteHorizonRegion μ spatialPacketCount policy T
    let clipped := fun h => policy h ∩ D
    let plan := spatialAdaptivePlan μ spatialPacketCount policy
    let localPlan := spatialAdaptivePlan μ spatialPacketCount clipped
    let z' := (poissonOrderedConfigurationSplit C z).1
    let history := adaptiveCountScanHistory plan
    let localHistory := adaptiveCountScanHistory localPlan
    ∀ t ≤ T, localHistory t z' = history t z ∧
      spatialAdaptiveState μ clipped (localHistory t z') =
        spatialAdaptiveState μ policy (history t z) ∧
      spatialGenieRunSuccesses localPlan t z' = spatialGenieRunSuccesses plan t z ∧
      spatialAdaptivePotential μ spatialPacketCount clipped c ψ₁ ψ₂ t z' =
        spatialAdaptivePotential μ spatialPacketCount policy c ψ₁ ψ₂ t z ∧
      (t < T → (localPlan t (localHistory t z')).report z' = (plan t (history t z)).report z) :=
  spatialFiniteHorizon_restrict_replay μ spatialPacketCount spatialPacketCount policy T C hDC hpolicy z
    (poissonOrderedConfigurationSplit C z).1 (fun _ _ hA => spatialPacketCount_orderedRestrict C z hA) c ψ₁ ψ₂

open Lean Elab Command in
run_cmd do
  for n in [``spatialFiniteHorizon_restrict_replay, ``spatialPacketCount_orderedRestrict,
      ``spatialFiniteHorizon_restrict_ordered] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
