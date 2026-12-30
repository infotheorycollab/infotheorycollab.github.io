import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialStatePosterior

/-! Transport the state posterior from its finite window to a larger ambient sample. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Function

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {α : Type*} [MeasurableSpace α]

private theorem spatialState_count_event_measurable (cells : List (SpatialGenieCell α))
    (hm : ∀ c ∈ cells, MeasurableSet c.region) :
    MeasurableSet (spatialGenieStateEvent spatialSlotCount cells) := by
  have he : spatialGenieStateEvent spatialSlotCount cells =
      ⋂ i : Fin cells.length, spatialSlotCount (cells.get i).region ⁻¹' {n | (cells.get i).status.allowed n} := by
    ext z
    constructor
    · intro hz
      exact mem_iInter.mpr fun i => hz _ (List.get_mem cells i)
    · intro hz c hc
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hc
      exact mem_iInter.mp hz i
  rw [he]
  exact MeasurableSet.iInter fun i => (spatialSlotCount_measurable (hm _ (List.get_mem cells i)))
    MeasurableSet.of_discrete

private theorem spatialState_count_restricted (U C : Set α) (cells : List (SpatialGenieCell α))
    (hinside : ∀ c ∈ cells, c.region ⊆ U) :
    spatialGenieStateEvent spatialSlotCount cells =
      (fun z => (poissonOrderedConfigurationSplit U z).1) ⁻¹' spatialGenieStateEvent spatialSlotCount cells := by
  let partition : Fin 2 → Set α := Fin.cons U (fun _ => C \ U)
  have hsplit : Disjoint U (C \ U) := Set.disjoint_left.mpr fun _ hx hy => hy.2 hx
  have hd : Pairwise (Disjoint on partition) := by
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · exact hsplit
    · exact hsplit.symm
    · exact (hij (congrArg Fin.succ (Subsingleton.elim _ _))).elim
  ext z
  change (∀ c ∈ cells, c.status.allowed (spatialSlotCount c.region z)) ↔
    (∀ c ∈ cells, c.status.allowed (spatialSlotCount c.region (poissonOrderedConfigurationSplit U z).1))
  refine forall₂_congr fun c hc => ?_
  have hcount : spatialSlotCount c.region (poissonOrderedConfigurationSplit U z).1 =
      spatialSlotCount c.region z :=
    poissonFinitePartitionSplit_local_count 1 partition hd 0 z (hinside c hc)
  rw [hcount]

/-- Conditioning and restriction commute for the actual larger ambient
sample when all old state cells are contained in the retained region. -/
theorem spatialStatePosterior_restrict_ambient (μ : Measure α) {C U : Set α}
    (hC : MeasurableSet C) (hU : MeasurableSet U) (hUC : U ⊆ C)
    (hfin : μ C ≠ ∞) (hU₀ : μ U ≠ 0) (hrest : μ (C \ U) ≠ 0)
    (cells : List (SpatialGenieCell α))
    (hm : ∀ c ∈ cells, MeasurableSet c.region)
    (hinside : ∀ c ∈ cells, c.region ⊆ U) :
    let state := spatialGenieStateEvent spatialSlotCount cells
    let restrict := fun z => (poissonOrderedConfigurationSplit U z).1
    (spatialPoissonCellLaw μ C) state = (spatialPoissonCellLaw μ U) state ∧
      HasLaw restrict (cond (spatialPoissonCellLaw μ U) state) (cond (spatialPoissonCellLaw μ C) state) := by
  let state := spatialGenieStateEvent spatialSlotCount cells
  let restrict := fun z => (poissonOrderedConfigurationSplit U z).1
  let priorC := spatialPoissonCellLaw μ C
  let priorU := spatialPoissonCellLaw μ U
  let _ := cond_isProbabilityMeasure_of_finite hrest (measure_ne_top_of_subset sdiff_subset hfin)
  let _ : IsProbabilityMeasure (spatialPoissonCellLaw μ (C \ U)) := by
    unfold spatialPoissonCellLaw
    infer_instance
  have hsplit : HasLaw (poissonOrderedConfigurationSplit U)
      (priorU.prod (spatialPoissonCellLaw μ (C \ U))) priorC :=
    ⟨(poissonOrderedConfigurationSplit_measurable hU).aemeasurable,
      spatial_poisson_ordered_split_map μ hC hU hUC hfin hU₀ hrest⟩
  have hrestrict : HasLaw restrict priorU priorC := measurePreserving_fst.hasLaw.fun_comp hsplit
  have hmeas : Measurable restrict := measurable_fst.comp (poissonOrderedConfigurationSplit_measurable hU)
  have he : state = restrict ⁻¹' state := spatialState_count_restricted U C cells hinside
  have hstate : MeasurableSet state := spatialState_count_event_measurable cells hm
  constructor
  · calc
      priorC state = priorC (restrict ⁻¹' state) := congrArg priorC he
      _ = (priorC.map restrict) state := (Measure.map_apply hmeas hstate).symm
      _ = priorU state := congrArg (fun M : Measure (PoissonCellConfiguration α) => M state) hrestrict.map_eq
  · refine ⟨hmeas.aemeasurable, ?_⟩
    calc
      (cond priorC state).map restrict = (cond priorC (restrict ⁻¹' state)).map restrict :=
        congrArg (fun S => (cond priorC S).map restrict) he
      _ = cond (priorC.map restrict) state := by
        ext B hB
        rw [Measure.map_apply hmeas hB, cond_apply (hstate.preimage hmeas), cond_apply hstate,
          Measure.map_apply hmeas hstate, Measure.map_apply hmeas (hstate.inter hB), preimage_inter]
      _ = _ := by rw [hrestrict.map_eq]

/-- The full joint law of the fresh window and the old-cell configurations
also holds on the actual restriction of a larger finite ambient sample. -/
theorem spatialStatePosterior_window_in_ambient (μ : Measure α) (C : Set α)
    (cells : List (SpatialGenieCell α)) (W : Set α)
    (hmC : MeasurableSet C) (hfinC : μ C ≠ ∞)
    (hmW : MeasurableSet W) (hposW : μ W ≠ 0) (hfinW : μ W ≠ ∞)
    (hm : ∀ c ∈ cells, MeasurableSet c.region)
    (hpos : ∀ c ∈ cells, μ c.region ≠ 0)
    (hfin : ∀ c ∈ cells, μ c.region ≠ ∞)
    (hdisj : Pairwise (Disjoint on spatialSlotRegions cells W))
    (hinside : (⋃ i, spatialSlotRegions cells W i) ⊆ C)
    (hrest : μ (C \ (⋃ i, spatialSlotRegions cells W i)) ≠ 0) :
    let region := spatialSlotRegions cells W
    let U := ⋃ i, region i
    let state := spatialGenieStateEvent spatialSlotCount cells
    let prior := spatialPoissonCellLaw μ C
    let split := fun z => poissonFinitePartitionSplit cells.length region (poissonOrderedConfigurationSplit U z).1
    0 < prior state ∧ HasLaw (fun z => (split z 0, fun i : Fin cells.length => split z i.succ))
      ((spatialPoissonCellLaw μ W).prod (Measure.pi fun i : Fin cells.length => (cells.get i).conditionedLaw μ))
      (cond prior state) := by
  let region := spatialSlotRegions cells W
  let U := ⋃ i, region i
  have hmU : MeasurableSet U := by
    apply MeasurableSet.iUnion
    intro i
    cases i using Fin.cases
    · exact hmW
    · exact hm _ (List.get_mem cells _)
  have hU₀ : μ U ≠ 0 := fun hz => hposW (measure_mono_null (subset_iUnion region 0) hz)
  have hOld (c : SpatialGenieCell α) (hc : c ∈ cells) : c.region ⊆ U := by
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hc
    exact subset_iUnion region i.succ
  obtain ⟨hMass, hrestrict⟩ := spatialStatePosterior_restrict_ambient μ hmC hmU hinside
    hfinC hU₀ hrest cells hm hOld
  obtain ⟨hState, _, hJoint, _, _⟩ := spatialStatePosterior_window μ cells W hmW hposW hfinW hm hpos hfin hdisj
  refine ⟨?_, hJoint.fun_comp hrestrict⟩
  rw [hMass]
  exact hState

open Lean Elab Command in
run_cmd do
  for n in [``spatialStatePosterior_restrict_ambient, ``spatialStatePosterior_window_in_ambient] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
