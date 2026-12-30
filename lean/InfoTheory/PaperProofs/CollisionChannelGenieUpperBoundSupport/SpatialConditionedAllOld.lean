import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialSlotLawSubregion
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialPacketCover
import Lean.Util.CollectAxioms

/-! Independent spatial slot observations under the original state event. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Function

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {α : Type*} [MeasurableSpace α]

private theorem spatialCellUnion_measurable (cells : List (SpatialGenieCell α))
    (hm : ∀ c ∈ cells, MeasurableSet c.region) :
    MeasurableSet (⋃ c ∈ cells, c.region) :=
  cells.finite_toSet.measurableSet_biUnion hm

/-- On the original reachable state event, the actual fresh count and the
inspected counts of all positive-intensity old cells are independent. The
tested fresh region excludes all original old cells, including null cells. -/
theorem spatialSlot_conditioned_allOld (μ : Measure α) (C A : Set α)
    (cells : List (SpatialGenieCell α)) (hC : MeasurableSet C) (hfin : μ C ≠ ∞)
    (hA : MeasurableSet A) (hAC : A ⊆ C)
    (hm : ∀ c ∈ cells, MeasurableSet c.region) (hsub : ∀ c ∈ cells, c.region ⊆ C)
    (hpair : cells.Pairwise (fun c d => Disjoint c.region d.region))
    (hremain : μ (spatialFreshRegion C cells) ≠ 0)
    (hstate : spatialPoissonCellLaw μ C (spatialGenieStateEvent spatialSlotCount cells) ≠ 0) :
    let old := spatialPositiveOldCells μ cells
    let M := cond (spatialPoissonCellLaw μ C) (spatialGenieStateEvent spatialSlotCount cells)
    let freshHit := spatialFreshRegion A cells
    let hit := fun (i : Fin old.length) => (old.get i).region ∩ A
    let obs := fun i => spatialSlotCount (spatialSlotInspectionRegions old freshHit hit i)
    IsProbabilityMeasure M ∧ iIndepFun obs M ∧
      HasLaw (obs 0) (poissonMeasure (μ freshHit).toNNReal) M ∧
      ∀ i : Fin old.length, HasLaw (obs i.succ)
        (spatialInspectedCountLaw μ (old.get i).region (hit i) {n | (old.get i).status.allowed n}) M := by
  let old := spatialPositiveOldCells μ cells
  let M := cond (spatialPoissonCellLaw μ C) (spatialGenieStateEvent spatialSlotCount cells)
  let fresh := spatialFreshRegion C old
  let freshHit := spatialFreshRegion A cells
  let hit := fun (i : Fin old.length) => (old.get i).region ∩ A
  let obs := fun i => spatialSlotCount (spatialSlotInspectionRegions old freshHit hit i)
  have hretain (c : SpatialGenieCell α) (hc : c ∈ old) : c ∈ cells ∧ μ c.region ≠ 0 := by
    change c ∈ spatialPositiveOldCells μ cells at hc
    unfold spatialPositiveOldCells at hc
    simpa only [List.mem_filter, decide_eq_true_eq] using hc
  have hmOld (c : SpatialGenieCell α) (hc : c ∈ old) : MeasurableSet c.region :=
    hm c (hretain c hc).1
  have hsubOld (c : SpatialGenieCell α) (hc : c ∈ old) : c.region ⊆ C :=
    hsub c (hretain c hc).1
  have hpairOld : old.Pairwise (fun c d => Disjoint c.region d.region) := by
    change (spatialPositiveOldCells μ cells).Pairwise _
    unfold spatialPositiveOldCells
    exact hpair.filter _
  have hfresh : MeasurableSet fresh := hC.diff (spatialCellUnion_measurable old hmOld)
  have hfreshHit : MeasurableSet freshHit := hA.diff (spatialCellUnion_measurable cells hm)
  have hfreshInside : freshHit ⊆ fresh := by
    intro x hx
    obtain ⟨hxA, hxold⟩ := mem_spatialFreshRegion.mp hx
    exact mem_spatialFreshRegion.mpr ⟨hAC hxA, fun c hc => hxold c (hretain c hc).1⟩
  have hremainInside : spatialFreshRegion C cells ⊆ fresh := by
    intro x hx
    obtain ⟨hxC, hxold⟩ := mem_spatialFreshRegion.mp hx
    exact mem_spatialFreshRegion.mpr ⟨hxC, fun c hc => hxold c (hretain c hc).1⟩
  have hposFresh : μ fresh ≠ 0 := fun hz => hremain (measure_mono_null hremainInside hz)
  have hmPart (i : Fin (old.length + 1)) : MeasurableSet (spatialSlotRegions old fresh i) :=
    Fin.cases hfresh (fun j => hmOld (old.get j) (List.get_mem old j)) i
  have hposPart (i : Fin (old.length + 1)) : μ (spatialSlotRegions old fresh i) ≠ 0 :=
    Fin.cases hposFresh (fun j => (hretain (old.get j) (List.get_mem old j)).2) i
  have hdFresh (i : Fin old.length) : Disjoint fresh (old.get i).region := by
    apply Set.disjoint_left.mpr
    intro x hx hi
    exact (mem_spatialFreshRegion.mp hx).2 _ (List.get_mem old i) hi
  have hdOld (i j : Fin old.length) (hne : i ≠ j) :
      Disjoint (old.get i).region (old.get j).region := by
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact List.pairwise_iff_getElem.mp hpairOld i.val j.val i.isLt j.isLt hij
    · exact (List.pairwise_iff_getElem.mp hpairOld j.val i.val j.isLt i.isLt hji).symm
  have hdisj : Pairwise (Disjoint on spatialSlotRegions old fresh) := by
    intro i j hne
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
    · exact (hne rfl).elim
    · exact hdFresh j
    · exact (hdFresh i).symm
    · exact hdOld i j (fun he => hne (congrArg Fin.succ he))
  have hcover : C = ⋃ i, spatialSlotRegions old fresh i := by
    ext x
    constructor
    · intro hx
      by_cases hxold : ∃ c ∈ old, x ∈ c.region
      · obtain ⟨c, hc, hxC⟩ := hxold
        obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hc
        exact mem_iUnion.mpr ⟨j.succ, hxC⟩
      · exact mem_iUnion.mpr ⟨0, mem_spatialFreshRegion.mpr
          ⟨hx, fun c hc hxc => hxold ⟨c, hc, hxc⟩⟩⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact (mem_spatialFreshRegion.mp hi).1
      · exact hsubOld _ (List.get_mem old j) hi
  have hcond : M = cond (spatialPoissonCellLaw μ C) (spatialGenieStateEvent spatialSlotCount old) :=
    (spatialGenieState_remove_null_cells μ cells hC hfin hm hsub hstate).2.2
  change IsProbabilityMeasure M ∧ iIndepFun obs M ∧
    HasLaw (obs 0) (poissonMeasure (μ freshHit).toNNReal) M ∧
    ∀ i : Fin old.length, HasLaw (obs i.succ)
      (spatialInspectedCountLaw μ (old.get i).region (hit i) {n | (old.get i).status.allowed n}) M
  rw [hcond]
  exact spatialSlot_conditioned_observations_subFresh μ C old fresh freshHit hit hC hfin
    hmPart hposPart hdisj hcover hfreshHit hfreshInside
    (fun i => (hmOld _ (List.get_mem old i)).inter hA) (fun _ => inter_subset_left)

open Lean Elab Command in
run_cmd do
  let extra := (← Lean.collectAxioms ``spatialSlot_conditioned_allOld).filter
    (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "spatialSlot_conditioned_allOld depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
