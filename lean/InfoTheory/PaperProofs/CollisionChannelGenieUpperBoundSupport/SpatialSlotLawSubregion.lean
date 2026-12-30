import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialSlotLaw
import Lean.Util.CollectAxioms

/-! Subregion observations and removal of intensity-null old cells. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Function

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {α : Type*} [MeasurableSpace α]

private theorem subregion_cell_probability (μ : Measure α) (C : Set α) (hfin : μ C ≠ ∞) :
    IsProbabilityMeasure (spatialPoissonCellLaw μ C) := by
  by_cases hz : μ C = 0
  · rw [spatial_poisson_null_cell μ C hz]
    infer_instance
  · letI := cond_isProbabilityMeasure_of_finite hz hfin
    unfold spatialPoissonCellLaw
    infer_instance

/-- The fresh observation can be a proper subregion of the positive-mass
unconstrained partition cell, including a region of mass zero. -/
theorem spatialSlot_conditioned_observations_subFresh (μ : Measure α) (C : Set α)
    (cells : List (SpatialGenieCell α)) (fresh freshHit : Set α) (hit : Fin cells.length → Set α)
    (hC : MeasurableSet C) (hfin : μ C ≠ ∞)
    (hm : ∀ i, MeasurableSet (spatialSlotRegions cells fresh i))
    (hpos : ∀ i, μ (spatialSlotRegions cells fresh i) ≠ 0)
    (hdisj : Pairwise (Disjoint on spatialSlotRegions cells fresh))
    (hcover : C = ⋃ i, spatialSlotRegions cells fresh i)
    (hfreshHit : MeasurableSet freshHit) (hfreshInside : freshHit ⊆ fresh)
    (hhit : ∀ i, MeasurableSet (hit i)) (hinside : ∀ i, hit i ⊆ (cells.get i).region) :
    let M := cond (spatialPoissonCellLaw μ C) (spatialGenieStateEvent spatialSlotCount cells)
    let obs := fun i => spatialSlotCount (spatialSlotInspectionRegions cells freshHit hit i)
    IsProbabilityMeasure M ∧ iIndepFun obs M ∧
      HasLaw (obs 0) (poissonMeasure (μ freshHit).toNNReal) M ∧
      ∀ i : Fin cells.length, HasLaw (obs i.succ)
        (spatialInspectedCountLaw μ (cells.get i).region (hit i) {n | (cells.get i).status.allowed n}) M := by
  let prior := spatialPoissonCellLaw μ C
  let state := spatialGenieStateEvent spatialSlotCount cells
  let M := cond prior state
  let region := spatialSlotRegions cells fresh
  let obsRegion := spatialSlotInspectionRegions cells freshHit hit
  let obs := fun i => spatialSlotCount (obsRegion i)
  let E : Fin (cells.length + 1) → Set ℕ :=
    Fin.cons univ (fun i => {n | (cells.get i).status.allowed n})
  let split := poissonFinitePartitionSplit cells.length region
  let unconditioned := fun i => spatialPoissonCellLaw μ (region i)
  let events := fun i => poissonCellCountEvent α (E i)
  let laws := fun i => cond (unconditioned i) (events i)
  have hsub (i) : region i ⊆ C := by
    rw [hcover]
    exact subset_iUnion region i
  have hfinite (i) : μ (region i) ≠ ∞ := measure_ne_top_of_subset (hsub i) hfin
  letI : IsProbabilityMeasure prior := subregion_cell_probability μ C hfin
  obtain ⟨hpositive, hmap⟩ :=
    spatialSlot_conditioned_configurations μ C cells fresh hC hfin hm hpos hdisj hcover
  letI : IsProbabilityMeasure M :=
    cond_isProbabilityMeasure_of_finite (ne_of_gt hpositive) (measure_ne_top prior state)
  letI (i : Fin (cells.length + 1)) : IsProbabilityMeasure (unconditioned i) :=
    subregion_cell_probability μ (region i) (hfinite i)
  have hEnonempty (i) : (E i).Nonempty := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨0, trivial⟩
    · change {n | (cells.get j).status.allowed n}.Nonempty
      cases (cells.get j).status
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨1, show (1 : ℕ) ≤ 1 from le_rfl⟩
      · exact ⟨2, show (2 : ℕ) ≤ 2 from le_rfl⟩
  have hmass : (∏ i, unconditioned i (events i)) ≠ 0 := by
    rw [← Measure.pi_pi]
    exact (spatial_poisson_cells_given_counts μ region E hpos hfinite hEnonempty).1.ne'
  letI (i : Fin (cells.length + 1)) : IsProbabilityMeasure (laws i) :=
    cond_isProbabilityMeasure ((Finset.prod_ne_zero_iff.mp hmass) i (Finset.mem_univ i))
  have hobsMeas (i) : MeasurableSet (obsRegion i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hfreshHit
    · exact hhit j
  have hobsSub (i) : obsRegion i ⊆ region i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hfreshInside
    · exact hinside j
  have hlaw : HasLaw split (Measure.pi laws) M :=
    ⟨(poissonFinitePartitionSplit_measurable cells.length region hm).aemeasurable, hmap⟩
  obtain ⟨hcount, hindep⟩ := countFamily_of_configuration_product laws split hlaw obs
    (fun i => spatialSlotCount_measurable (hobsMeas i))
  have hrelabel (i) : (fun z => obs i (split z i)) =ᵐ[M] obs i :=
    Filter.Eventually.of_forall fun z =>
      poissonFinitePartitionSplit_local_count cells.length region hdisj i z (hobsSub i)
  have hraw (i) : HasLaw (obs i) ((laws i).map (obs i)) M :=
    (hcount i).congr (hrelabel i).symm
  have hfresh : (laws 0).map (obs 0) = poissonMeasure (μ freshHit).toNNReal := by
    letI := subregion_cell_probability μ fresh (hfinite 0)
    change (cond (spatialPoissonCellLaw μ fresh) (poissonCellCountEvent α univ)).map
      (spatialSlotCount freshHit) = _
    rw [show poissonCellCountEvent α (univ : Set ℕ) = univ from preimage_univ, cond_univ]
    exact (spatialSlot_subregion_count_law μ (hm 0) hfreshHit hfreshInside (hfinite 0)).map_eq
  change IsProbabilityMeasure M ∧ iIndepFun obs M ∧ _ ∧ _
  refine ⟨inferInstance, hindep.congr hrelabel, ?_, fun i => hraw i.succ⟩
  rw [← hfresh]
  exact hraw 0

/-- Keep the old cells of positive intensity, retaining their order. -/
def spatialPositiveOldCells (μ : Measure α) (cells : List (SpatialGenieCell α)) :
    List (SpatialGenieCell α) := by
  classical
  exact cells.filter fun c => decide (μ c.region ≠ 0)

/-- Reachability forces every null old cell to admit zero packets. Deleting
all such cells preserves both the state event almost everywhere and its
conditional ambient configuration law. -/
theorem spatialGenieState_remove_null_cells (μ : Measure α) {C : Set α}
    (cells : List (SpatialGenieCell α)) (hC : MeasurableSet C) (hfin : μ C ≠ ∞)
    (hm : ∀ c ∈ cells, MeasurableSet c.region) (hsub : ∀ c ∈ cells, c.region ⊆ C)
    (hstate : spatialPoissonCellLaw μ C (spatialGenieStateEvent spatialSlotCount cells) ≠ 0) :
    let M := spatialPoissonCellLaw μ C
    let old := spatialGenieStateEvent spatialSlotCount cells
    let reduced := spatialGenieStateEvent spatialSlotCount (spatialPositiveOldCells μ cells)
    (∀ c ∈ cells, μ c.region = 0 → c.status.allowed 0) ∧
      old =ᵐ[M] reduced ∧ cond M old = cond M reduced := by
  let M := spatialPoissonCellLaw μ C
  let old := spatialGenieStateEvent spatialSlotCount cells
  let reduced := spatialGenieStateEvent spatialSlotCount (spatialPositiveOldCells μ cells)
  letI : IsProbabilityMeasure M := subregion_cell_probability μ C hfin
  have hnull (c) (hc : c ∈ cells) (hz : μ c.region = 0) :
      spatialSlotCount c.region =ᵐ[M] (fun _ => 0) := by
    change spatialSlotCount c.region =ᵐ[M] (fun _ => 0)
    have h := spatialSlot_null_count_given_state μ hC (hm c hc) (hsub c hc) hfin hz univ
    change spatialSlotCount c.region =ᵐ[cond M univ] (fun _ => 0) at h
    simpa only [cond_univ] using h
  have hzero (c) (hc : c ∈ cells) (hz : μ c.region = 0) : c.status.allowed 0 := by
    by_contra hbad
    apply hstate
    have hav : ∀ᵐ z ∂M, z ∉ old := by
      filter_upwards [hnull c hc hz] with z hcount
      intro h
      have hgood : c.status.allowed (spatialSlotCount c.region z) :=
        (show ∀ c ∈ cells, c.status.allowed (spatialSlotCount c.region z) from h) c hc
      exact hbad (hcount ▸ hgood)
    simpa [ae_iff, old] using hav
  let I := {c : SpatialGenieCell α // c ∈ cells}
  letI : Countable I := cells.finite_toSet.countable
  have hcounts : ∀ᵐ z ∂M, ∀ c : I, μ c.1.region = 0 → spatialSlotCount c.1.region z = 0 := by
    rw [ae_all_iff]
    intro c
    by_cases hz : μ c.1.region = 0
    · exact (hnull c.1 c.2 hz).mono fun _ h _ => h
    · exact Filter.Eventually.of_forall fun _ h => (hz h).elim
  have heq : old =ᵐ[M] reduced := by
    filter_upwards [hcounts] with z hz
    change (∀ c ∈ cells, c.status.allowed (spatialSlotCount c.region z)) ↔
      ∀ c ∈ spatialPositiveOldCells μ cells, c.status.allowed (spatialSlotCount c.region z)
    constructor
    · intro h c hc
      unfold spatialPositiveOldCells at hc
      exact h c (List.mem_filter.mp hc).1
    · intro h c hc
      by_cases hmass : μ c.region = 0
      · rw [hz ⟨c, hc⟩ hmass]
        exact hzero c hc hmass
      · apply h c
        unfold spatialPositiveOldCells
        exact List.mem_filter.mpr ⟨hc, by simp [hmass]⟩
  refine ⟨hzero, heq, ?_⟩
  change cond M old = cond M reduced
  unfold ProbabilityTheory.cond
  rw [measure_congr heq, Measure.restrict_congr_set heq]

open Lean Elab Command in
run_cmd do
  for n in [``spatialSlot_conditioned_observations_subFresh, ``spatialGenieState_remove_null_cells] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
