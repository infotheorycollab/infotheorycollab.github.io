import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialAmbientStatePosterior
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialSlotLawSubregion
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialWindowContainment

/-! Full posterior laws on the original adaptive spatial report history. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Function

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {α : Type*} [MeasurableSpace α]

/-- The original positive report atom agrees almost everywhere with the
state event after removing intensity-null old cells. -/
theorem spatialAdaptiveHistory_positive_state (μ : Measure α) {C : Set α}
    (hmC : MeasurableSet C) (hfC : μ C ≠ ∞)
    (policy : List (List GenieReveal) → Set α)
    (hmPolicy : ∀ h, MeasurableSet (policy h)) (hPolicy : ∀ h, policy h ⊆ C)
    (t : ℕ) (h : List (List GenieReveal))
    (hpos : (spatialPoissonCellLaw μ C)
      (adaptiveCountScanHistory (spatialAdaptivePlan μ spatialSlotCount policy) t ⁻¹' {h}) ≠ 0) :
    let prior := spatialPoissonCellLaw μ C
    let history := adaptiveCountScanHistory (spatialAdaptivePlan μ spatialSlotCount policy) t ⁻¹' {h}
    let old := spatialPositiveOldCells μ (spatialAdaptiveState μ policy h)
    history =ᵐ[prior] spatialGenieStateEvent spatialSlotCount old ∧
      cond prior history = cond prior (spatialGenieStateEvent spatialSlotCount old) := by
  let prior := spatialPoissonCellLaw μ C
  let history := adaptiveCountScanHistory (spatialAdaptivePlan μ spatialSlotCount policy) t ⁻¹' {h}
  let cells := spatialAdaptiveState μ policy h
  let state := spatialGenieStateEvent spatialSlotCount cells
  have hstate : history =ᵐ[prior] state :=
    spatialAdaptiveHistory_state μ prior spatialSlotCount policy spatialPacketCount_union t h hpos
  have hstate₀ : prior state ≠ 0 := by
    rw [← measure_congr hstate]
    exact hpos
  have hreduced := spatialGenieState_remove_null_cells μ cells hmC hfC
    (spatialAdaptiveState_measurable μ policy hmPolicy h)
    (spatialAdaptiveState_subset μ C policy hPolicy h) hstate₀
  have he := hstate.trans hreduced.2.1
  refine ⟨he, ?_⟩
  unfold ProbabilityTheory.cond
  rw [measure_congr he, Measure.restrict_congr_set he]

omit [MeasurableSpace α] in
private theorem spatialSlotCount_restrict_subset {U R : Set α} (hRU : R ⊆ U)
    (z : PoissonCellConfiguration α) :
    spatialSlotCount R (poissonOrderedConfigurationSplit U z).1 = spatialSlotCount R z := by
  let region : Fin 2 → Set α := Fin.cons U (fun _ => ∅)
  have hd : Pairwise (Disjoint on region) := by
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · exact disjoint_bot_right
    · exact disjoint_bot_left
    · exact (hij (congrArg Fin.succ (Subsingleton.elim _ _))).elim
  exact poissonFinitePartitionSplit_local_count 1 region hd 0 z hRU

/-- Under the actual observed history, every finite disjoint family of
positive fresh test windows has the joint independent Poisson law, jointly
independent of the product of the old-cell posteriors. The counts here are
counts in the original ambient configuration. -/
theorem spatialAdaptiveHistory_fresh_windows_posterior {n : ℕ}
    (μ : Measure α) {C D : Set α} (hmC : MeasurableSet C) (hfC : μ C ≠ ∞)
    (hDC : D ⊆ C) (hpadding : μ (C \ D) ≠ 0)
    (policy : List (List GenieReveal) → Set α)
    (hmPolicy : ∀ h, MeasurableSet (policy h)) (hPolicy : ∀ h, policy h ⊆ D)
    (t : ℕ) (h : List (List GenieReveal))
    (hreachable : (spatialPoissonCellLaw μ C)
      (adaptiveCountScanHistory (spatialAdaptivePlan μ spatialSlotCount policy) t ⁻¹' {h}) ≠ 0)
    (fresh : Fin (n + 1) → Set α)
    (hmFresh : ∀ i, MeasurableSet (fresh i)) (hpFresh : ∀ i, μ (fresh i) ≠ 0)
    (hsubFresh : ∀ i, fresh i ⊆ D) (hdFresh : Pairwise (Disjoint on fresh))
    (hfreshOld : ∀ i c, c ∈ spatialAdaptiveState μ policy h → Disjoint (fresh i) c.region) :
    let prior := spatialPoissonCellLaw μ C
    let history := adaptiveCountScanHistory (spatialAdaptivePlan μ spatialSlotCount policy) t ⁻¹' {h}
    let old := spatialPositiveOldCells μ (spatialAdaptiveState μ policy h)
    let W := ⋃ i, fresh i
    let region := spatialSlotRegions old W
    let U := ⋃ i, region i
    let split := fun z => poissonFinitePartitionSplit old.length region (poissonOrderedConfigurationSplit U z).1
    let freshSplit := poissonFinitePartitionSplit n fresh
    HasLaw (fun z => (freshSplit (split z 0), fun i : Fin old.length => split z i.succ))
      ((Measure.pi fun i => spatialPoissonCellLaw μ (fresh i)).prod
        (Measure.pi fun i : Fin old.length => (old.get i).conditionedLaw μ)) (cond prior history) ∧
    HasLaw (fun z i => spatialSlotCount (fresh i) z)
      (Measure.pi fun i => poissonMeasure (μ (fresh i)).toNNReal) (cond prior history) := by
  let prior := spatialPoissonCellLaw μ C
  let history := adaptiveCountScanHistory (spatialAdaptivePlan μ spatialSlotCount policy) t ⁻¹' {h}
  let cells := spatialAdaptiveState μ policy h
  let old := spatialPositiveOldCells μ cells
  let W := ⋃ i, fresh i
  let region := spatialSlotRegions old W
  let U := ⋃ i, region i
  let state := spatialGenieStateEvent spatialSlotCount old
  let restrict := fun z => (poissonOrderedConfigurationSplit U z).1
  have hmem (c : SpatialGenieCell α) (hc : c ∈ old) :
      c ∈ cells ∧ μ c.region ≠ 0 := by
    change c ∈ spatialPositiveOldCells μ cells at hc
    unfold spatialPositiveOldCells at hc
    obtain ⟨hcell, hmass⟩ := List.mem_filter.mp hc
    exact ⟨hcell, of_decide_eq_true hmass⟩
  have hmOld (c : SpatialGenieCell α) (hc : c ∈ old) : MeasurableSet c.region :=
    spatialAdaptiveState_measurable μ policy hmPolicy h c (hmem c hc).1
  have hpOld (c : SpatialGenieCell α) (hc : c ∈ old) : μ c.region ≠ 0 :=
    (hmem c hc).2
  have hsubOld (c : SpatialGenieCell α) (hc : c ∈ old) : c.region ⊆ D :=
    spatialAdaptiveState_subset μ D policy hPolicy h c (hmem c hc).1
  have hfOld (c : SpatialGenieCell α) (hc : c ∈ old) : μ c.region ≠ ∞ :=
    measure_ne_top_of_subset ((hsubOld c hc).trans hDC) hfC
  have hfFresh (i : Fin (n + 1)) : μ (fresh i) ≠ ∞ :=
    measure_ne_top_of_subset ((hsubFresh i).trans hDC) hfC
  have hdOldList : old.Pairwise (fun a b => Disjoint a.region b.region) := by
    unfold old spatialPositiveOldCells
    apply List.Pairwise.filter
    exact spatialAdaptiveState_pairwise μ policy h
  have hdOld : Pairwise (Disjoint on fun i : Fin old.length => (old.get i).region) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact List.pairwise_iff_get.mp hdOldList i j hlt
    · exact (List.pairwise_iff_get.mp hdOldList j i hgt).symm
  have hcross (i : Fin (n + 1)) (j : Fin old.length) :
      Disjoint (fresh i) (old.get j).region :=
    hfreshOld i (old.get j) (hmem _ (List.get_mem old j)).1
  have hmU : MeasurableSet U := by
    apply MeasurableSet.iUnion
    intro i
    cases i using Fin.cases with
    | zero => exact MeasurableSet.iUnion hmFresh
    | succ j => exact hmOld _ (List.get_mem old j)
  have hUD : U ⊆ D := by
    refine iUnion_subset fun i => ?_
    cases i using Fin.cases with
    | zero => exact iUnion_subset hsubFresh
    | succ j => exact hsubOld _ (List.get_mem old j)
  have hU₀ : μ U ≠ 0 := fun hz =>
    hpFresh 0 (measure_mono_null ((subset_iUnion fresh 0).trans (subset_iUnion region 0)) hz)
  have hrest : μ (C \ U) ≠ 0 := fun hz =>
    hpadding (measure_mono_null (sdiff_subset_sdiff_right hUD) hz)
  have hOldIn (c : SpatialGenieCell α) (hc : c ∈ old) : c.region ⊆ U := by
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hc
    exact subset_iUnion region i.succ
  obtain ⟨_, hrestrict⟩ := spatialStatePosterior_restrict_ambient μ hmC hmU (hUD.trans hDC)
    hfC hU₀ hrest old hmOld hOldIn
  obtain ⟨_, hJoint, hCounts⟩ := spatialStatePosterior_fresh_windows μ old fresh hmFresh hpFresh hfFresh
    hdFresh hmOld hpOld hfOld hdOld hcross
  have hcond : cond prior history = cond prior state :=
    (spatialAdaptiveHistory_positive_state μ hmC hfC policy hmPolicy
      (fun g => (hPolicy g).trans hDC) t h hreachable).2
  have hpoint (z : PoissonCellConfiguration α) (i : Fin (n + 1)) :
      spatialSlotCount (fresh i) (restrict z) = spatialSlotCount (fresh i) z :=
    spatialSlotCount_restrict_subset ((subset_iUnion fresh i).trans (subset_iUnion region 0)) z
  dsimp only
  rw [show cond prior history = _ from hcond]
  refine ⟨hJoint.fun_comp hrestrict, (hCounts.fun_comp hrestrict).congr ?_⟩
  exact Filter.Eventually.of_forall fun z => (funext (hpoint z)).symm

/-- A null fresh window remains empty under any positive observed report
history, even when the geometric test set itself is nonempty. -/
theorem spatialAdaptiveHistory_null_window_posterior (μ : Measure α) {C R : Set α}
    (hmC : MeasurableSet C) (hfC : μ C ≠ ∞) (hmR : MeasurableSet R) (hnull : μ R = 0)
    (policy : List (List GenieReveal) → Set α) (t : ℕ) (h : List (List GenieReveal))
    (hreachable : (spatialPoissonCellLaw μ C)
      (adaptiveCountScanHistory (spatialAdaptivePlan μ spatialSlotCount policy) t ⁻¹' {h}) ≠ 0) :
    let prior := spatialPoissonCellLaw μ C
    let history := adaptiveCountScanHistory (spatialAdaptivePlan μ spatialSlotCount policy) t ⁻¹' {h}
    HasLaw (fun z => (poissonOrderedConfigurationSplit R z).1)
      (spatialPoissonCellLaw μ R) (cond prior history) := by
  let prior := spatialPoissonCellLaw μ C
  let history := adaptiveCountScanHistory (spatialAdaptivePlan μ spatialSlotCount policy) t ⁻¹' {h}
  let cells := spatialAdaptiveState μ policy h
  let state := spatialGenieStateEvent spatialSlotCount cells
  have he : history =ᵐ[prior] state :=
    spatialAdaptiveHistory_state μ prior spatialSlotCount policy spatialPacketCount_union t h hreachable
  have hstate : prior state ≠ 0 := by
    rw [← measure_congr he]
    exact hreachable
  have hcond : cond prior history = cond prior state := by
    unfold ProbabilityTheory.cond
    rw [measure_congr he, Measure.restrict_congr_set he]
  dsimp only
  rw [show cond prior history = _ from hcond, spatial_poisson_null_cell μ R hnull]
  exact spatialStatePosterior_null_window μ hmC hfC hmR hnull cells hstate

open Lean Elab Command in
run_cmd do
  for n in [``spatialAdaptiveHistory_positive_state, ``spatialAdaptiveHistory_fresh_windows_posterior,
      ``spatialAdaptiveHistory_null_window_posterior] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
