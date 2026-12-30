import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialScanState
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.FiniteHorizonPoissonPartition
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialPosterior
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.ConditionalDriftTelescoping
import Lean.Util.CollectAxioms

/-! Actual spatial slot observations under the conditioned ambient Poisson law. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Function

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {α : Type*} [MeasurableSpace α]

/-- The count of actual packet positions lying in the given region. -/
abbrev spatialSlotCount (A : Set α) (z : PoissonCellConfiguration α) : ℕ :=
  (poissonConfigurationSplitCount A z).1

theorem spatialSlotCount_measurable {A : Set α} (hA : MeasurableSet A) :
    Measurable (spatialSlotCount A) :=
  measurable_fst.comp (poissonConfigurationSplitCount_measurable hA)

omit [MeasurableSpace α] in
private theorem spatialSlot_count_reindexed {n : ℕ}
    (pattern : Set (Fin n)) (x : Fin n → α) (A : Set α) :
    (poissonPositionMarks A (fun j => x (markedPositionIndex pattern j))).ncard =
      (pattern ∩ poissonPositionMarks A x).ncard := by
  let e : Fin pattern.ncard → Fin n := fun j => (markedPositionIndex pattern j).1
  have he : Function.Injective e := by
    intro i j hij
    exact (markedPositionIndex pattern).injective (Subtype.ext hij)
  have hpre : poissonPositionMarks A (fun j => x (markedPositionIndex pattern j)) =
      e ⁻¹' (pattern ∩ poissonPositionMarks A x) := by
    ext j
    exact ⟨fun h => ⟨(markedPositionIndex pattern j).2, h⟩, fun h => h.2⟩
  rw [hpre, Set.ncard_preimage_of_injective_subset_range he]
  intro i hi
  refine ⟨(markedPositionIndex pattern).symm ⟨i, hi.1⟩, ?_⟩
  simp [e]

omit [MeasurableSpace α] in
private theorem spatialSlot_count_split_left (P A : Set α) (z : PoissonCellConfiguration α) :
    spatialSlotCount A (poissonOrderedConfigurationSplit P z).1 = spatialSlotCount (P ∩ A) z :=
  spatialSlot_count_reindexed (poissonPositionMarks P z.2) z.2 A

omit [MeasurableSpace α] in
private theorem spatialSlot_count_split_right (P A : Set α) (z : PoissonCellConfiguration α) :
    spatialSlotCount A (poissonOrderedConfigurationSplit P z).2 = spatialSlotCount (Pᶜ ∩ A) z :=
  spatialSlot_count_reindexed (poissonPositionMarks P z.2)ᶜ z.2 A

omit [MeasurableSpace α] in
/-- Restriction to a partition coordinate preserves every count in a
subregion of that coordinate, pathwise on the original configurations. -/
theorem poissonFinitePartitionSplit_local_count (n : ℕ) (cell : Fin (n + 1) → Set α)
    (hdisj : Pairwise (Disjoint on cell)) (i : Fin (n + 1)) (z : PoissonCellConfiguration α)
    {A : Set α} (hA : A ⊆ cell i) :
    spatialSlotCount A (poissonFinitePartitionSplit n cell z i) = spatialSlotCount A z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    refine Fin.cases ?_ (fun j hsub => ?_) i hA
    · intro hsub
      change spatialSlotCount A (poissonOrderedConfigurationSplit (cell 0) z).1 = _
      rw [spatialSlot_count_split_left, inter_eq_right.mpr hsub]
    · let tail := fun l : Fin (n + 1) => cell l.succ
      have hd : Pairwise (Disjoint on tail) :=
        fun j k hne => hdisj ((Fin.succ_injective _).ne hne)
      let rest := (poissonOrderedConfigurationSplit (cell 0) z).2
      change spatialSlotCount A (poissonFinitePartitionSplit n tail rest j) = _
      rw [ih tail hd j rest hsub]
      change spatialSlotCount A (poissonOrderedConfigurationSplit (cell 0) z).2 = _
      rw [spatialSlot_count_split_right, inter_eq_right.mpr]
      intro x hx hhead
      exact disjoint_left.mp (hdisj (Fin.succ_ne_zero j)) (hsub hx) hhead

private theorem spatialSlot_poisson_zero : poissonMeasure 0 = Measure.dirac (0 : ℕ) := by
  apply Measure.ext_of_singleton
  intro n
  rw [poissonMeasure_singleton, Measure.dirac_apply' _ (measurableSet_singleton n)]
  by_cases hn : n = 0 <;> simp [hn, zero_pow]

private theorem spatialSlot_cell_probability (μ : Measure α) (C : Set α) (hfin : μ C ≠ ∞) :
    IsProbabilityMeasure (spatialPoissonCellLaw μ C) := by
  by_cases h₀ : μ C = 0
  · rw [spatial_poisson_null_cell μ C h₀]
    infer_instance
  · letI := cond_isProbabilityMeasure_of_finite h₀ hfin
    unfold spatialPoissonCellLaw
    infer_instance

/-- The actual count in a measurable subregion of the ambient cell is
Poisson, including a subregion or ambient cell of zero mass. -/
theorem spatialSlot_subregion_count_law (μ : Measure α) {C P : Set α}
    (hC : MeasurableSet C) (hP : MeasurableSet P) (hPC : P ⊆ C) (hfin : μ C ≠ ∞) :
    HasLaw (spatialSlotCount P) (poissonMeasure (μ P).toNNReal) (spatialPoissonCellLaw μ C) := by
  have hcount := spatialSlotCount_measurable hP
  refine ⟨hcount.aemeasurable, ?_⟩
  by_cases h₀ : μ C = 0
  · rw [spatial_poisson_null_cell μ C h₀, Measure.map_dirac' hcount, measure_mono_null hPC h₀,
      ENNReal.toNNReal_zero, spatialSlot_poisson_zero]
    have he : poissonPositionMarks P (Fin.elim0 : Fin 0 → α) = ∅ := by
      ext i
      exact Fin.elim0 i
    change Measure.dirac ((poissonPositionMarks P (Fin.elim0 : Fin 0 → α)).ncard) = _
    rw [he, Set.ncard_empty]
  · let f := poissonConfigurationSplitCount P
    have hf := poissonConfigurationSplitCount_measurable hP
    change (spatialPoissonCellLaw μ C).map (Prod.fst ∘ f) = _
    rw [← Measure.map_map measurable_fst hf]
    change ((spatialPoissonCellLaw μ C).map (poissonConfigurationSplitCount P)).map Prod.fst = _
    rw [spatial_poisson_configuration_split_count_map μ hC hP hPC h₀ hfin,
      Measure.map_fst_prod, measure_univ, one_smul]

/-- A null region provides an identically zero count under every conditioning
event of its ambient finite configuration law. -/
theorem spatialSlot_null_count_given_state (μ : Measure α) {C P : Set α}
    (hC : MeasurableSet C) (hP : MeasurableSet P) (hPC : P ⊆ C) (hfin : μ C ≠ ∞)
    (hnull : μ P = 0) (state : Set (PoissonCellConfiguration α)) :
    spatialSlotCount P =ᵐ[cond (spatialPoissonCellLaw μ C) state] (fun _ => 0) := by
  have h := spatialSlot_subregion_count_law μ hC hP hPC hfin
  rw [hnull, ENNReal.toNNReal_zero, spatialSlot_poisson_zero] at h
  exact (cond_absolutelyContinuous.ae_le) h.ae_eq_of_dirac

private theorem spatialSlot_total_count_ae (μ : Measure α) {C : Set α} (hC : MeasurableSet C)
    (h₀ : μ C ≠ 0) (hfin : μ C ≠ ∞) :
    spatialSlotCount C =ᵐ[spatialPoissonCellLaw μ C] (fun z => z.1) := by
  let f := poissonConfigurationSplitCount C
  have hf : Measurable f := poissonConfigurationSplitCount_measurable hC
  have hrest : HasLaw (Prod.snd ∘ f) (Measure.dirac 0) (spatialPoissonCellLaw μ C) := by
    refine ⟨(measurable_snd.comp hf).aemeasurable, ?_⟩
    rw [← Measure.map_map measurable_snd hf]
    change ((spatialPoissonCellLaw μ C).map (poissonConfigurationSplitCount C)).map Prod.snd = _
    rw [spatial_poisson_configuration_split_count_map μ hC hC Subset.rfl h₀ hfin, Measure.map_snd_prod,
      measure_univ, one_smul, sdiff_self, measure_empty, ENNReal.toNNReal_zero, spatialSlot_poisson_zero]
  filter_upwards [hrest.ae_eq_of_dirac] with z hz
  have hs := poissonConfigurationSplitCount_sum C z
  change (poissonConfigurationSplitCount C z).2 = 0 at hz
  rw [hz, add_zero] at hs
  exact hs

/-- Put the distinguished fresh slice at index zero and the old cells at
their successor indices. -/
def spatialSlotRegions (cells : List (SpatialGenieCell α)) (fresh : Set α) :
    Fin (cells.length + 1) → Set α :=
  Fin.cons fresh (fun i => (cells.get i).region)

private def spatialSlotConstraints (cells : List (SpatialGenieCell α)) :
    Fin (cells.length + 1) → Set ℕ :=
  Fin.cons univ (fun i => {n | (cells.get i).status.allowed n})

private theorem spatialSlot_constraints_nonempty (cells : List (SpatialGenieCell α)) :
    ∀ i, (spatialSlotConstraints cells i).Nonempty := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ⟨0, trivial⟩
  · change {n | (cells.get j).status.allowed n}.Nonempty
    cases (cells.get j).status
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨1, show (1 : ℕ) ≤ 1 from le_rfl⟩
    · exact ⟨2, show (2 : ℕ) ≤ 2 from le_rfl⟩

private theorem spatialSlot_stateEvent_iff (cells : List (SpatialGenieCell α))
    (z : PoissonCellConfiguration α) :
    z ∈ spatialGenieStateEvent spatialSlotCount cells ↔
      ∀ i : Fin cells.length, (cells.get i).status.allowed (spatialSlotCount (cells.get i).region z) := by
  change (∀ c ∈ cells, c.status.allowed (spatialSlotCount c.region z)) ↔ _
  constructor
  · intro h i
    exact h _ (List.get_mem cells i)
  · intro h c hc
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hc
    exact h i

private theorem spatialSlot_map_cond {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (M : Measure X) {f : X → Y} (hf : Measurable f) {E : Set Y} (hE : MeasurableSet E) :
    (cond M (f ⁻¹' E)).map f = cond (M.map f) E := by
  ext B hB
  rw [Measure.map_apply hf hB, cond_apply (hE.preimage hf), cond_apply hE,
    Measure.map_apply hf hE, Measure.map_apply hf (hE.inter hB), preimage_inter]

/-- The old-state event in the actual ambient sample has positive
probability. Under that event the ordered configuration split has the
product of its state-conditioned laws, with no fresh-cell restriction. -/
theorem spatialSlot_conditioned_configurations (μ : Measure α) (C : Set α)
    (cells : List (SpatialGenieCell α)) (fresh : Set α)
    (hC : MeasurableSet C) (hfin : μ C ≠ ∞)
    (hm : ∀ i, MeasurableSet (spatialSlotRegions cells fresh i))
    (hpos : ∀ i, μ (spatialSlotRegions cells fresh i) ≠ 0)
    (hdisj : Pairwise (Disjoint on spatialSlotRegions cells fresh))
    (hcover : C = ⋃ i, spatialSlotRegions cells fresh i) :
    let M := spatialPoissonCellLaw μ C
    let state := spatialGenieStateEvent spatialSlotCount cells
    let region := spatialSlotRegions cells fresh
    let E := spatialSlotConstraints cells
    let split := poissonFinitePartitionSplit cells.length region
    0 < M state ∧ (cond M state).map split =
      Measure.pi (fun i => cond (spatialPoissonCellLaw μ (region i)) (poissonCellCountEvent α (E i))) := by
  let M := spatialPoissonCellLaw μ C
  let state := spatialGenieStateEvent spatialSlotCount cells
  let region := spatialSlotRegions cells fresh
  let E := spatialSlotConstraints cells
  let split := poissonFinitePartitionSplit cells.length region
  let laws := fun i => spatialPoissonCellLaw μ (region i)
  let events := fun i => poissonCellCountEvent α (E i)
  let R := univ.pi events
  have hsub (i) : region i ⊆ C := by rw [hcover]; exact subset_iUnion region i
  have hfinite (i) : μ (region i) ≠ ∞ := measure_ne_top_of_subset (hsub i) hfin
  letI (i : Fin (cells.length + 1)) : IsProbabilityMeasure (laws i) :=
    spatialSlot_cell_probability μ (region i) (hfinite i)
  have hf : Measurable split := poissonFinitePartitionSplit_measurable cells.length region hm
  have hprior : M.map split = Measure.pi laws :=
    poissonFinitePartitionSplit_map cells.length μ C region hC hfin hm hpos hdisj hcover
  have hsplit : HasLaw split (Measure.pi laws) M := ⟨hf.aemeasurable, hprior⟩
  have htotal (i) : ∀ᵐ z ∂M, spatialSlotCount (region i) z = (split z i).1 := by
    have hproj := (measurePreserving_eval laws i).hasLaw.fun_comp hsplit
    have hA : MeasurableSet {z : PoissonCellConfiguration α | spatialSlotCount (region i) z = z.1} :=
      measurableSet_eq_fun (spatialSlotCount_measurable (hm i)) measurable_configuration_count
    have hlocal : ∀ᵐ z ∂M, spatialSlotCount (region i) (split z i) = (split z i).1 := by
      apply (ae_map_iff hproj.aemeasurable hA).mp
      rw [hproj.map_eq]
      exact spatialSlot_total_count_ae μ (hm i) (hpos i) (hfinite i)
    filter_upwards [hlocal] with z hz
    rw [← poissonFinitePartitionSplit_local_count cells.length region hdisj i z Subset.rfl]
    exact hz
  have hR : MeasurableSet R := MeasurableSet.univ_pi fun i =>
    measurableSet_poissonCellCountEvent (E i)
  have hstate : state =ᵐ[M] split ⁻¹' R := by
    filter_upwards [ae_all_iff.mpr htotal] with z hz
    change z ∈ spatialGenieStateEvent spatialSlotCount cells ↔ split z ∈ univ.pi events
    rw [spatialSlot_stateEvent_iff, mem_univ_pi]
    constructor
    · intro h i
      refine Fin.cases ?_ (fun j => ?_) i
      · trivial
      · change (cells.get j).status.allowed (split z j.succ).1
        rw [← hz j.succ]
        exact h j
    · intro h j
      have hj := h j.succ
      change (cells.get j).status.allowed ((split z j.succ).1) at hj
      rw [← hz j.succ] at hj
      exact hj
  obtain ⟨hpositive, hproduct⟩ := spatial_poisson_cells_given_counts μ region E hpos hfinite
    (spatialSlot_constraints_nonempty cells)
  change 0 < Measure.pi laws R at hpositive
  change cond (Measure.pi laws) R = _ at hproduct
  have hcond : cond M state = cond M (split ⁻¹' R) := by
    unfold ProbabilityTheory.cond
    rw [measure_congr hstate, Measure.restrict_congr_set hstate]
  change 0 < M state ∧ (cond M state).map split = _
  constructor
  · rw [measure_congr hstate, ← Measure.map_apply hf hR, hprior]
    exact hpositive
  · rw [hcond, spatialSlot_map_cond M hf hR, hprior]
    exact hproduct

private theorem spatialSlot_conditioned_probability (μ : Measure α) {C : Set α}
    (h₀ : μ C ≠ 0) (hfin : μ C ≠ ∞) (E : Set ℕ) (hE : E.Nonempty) :
    IsProbabilityMeasure (cond (spatialPoissonCellLaw μ C) (poissonCellCountEvent α E)) := by
  letI := spatialSlot_cell_probability μ C hfin
  letI := cond_isProbabilityMeasure_of_finite h₀ hfin
  apply cond_isProbabilityMeasure
  have hmap := poisson_configuration_count_map (μ C).toNNReal (cond μ C)
  have hmeas : MeasurableSet E := MeasurableSet.of_discrete
  have he : spatialPoissonCellLaw μ C (poissonCellCountEvent α E) = poissonMeasure (μ C).toNNReal E := by
    change spatialPoissonCellLaw μ C ((fun z : PoissonCellConfiguration α => z.1) ⁻¹' E) = _
    rw [← Measure.map_apply measurable_configuration_count hmeas]
    exact congrArg (fun M : Measure ℕ => M E) hmap
  rw [he]
  obtain ⟨n, hn⟩ := hE
  have hp := poissonMeasure_real_singleton_pos n (ENNReal.toNNReal_pos h₀ hfin)
  have hpn : poissonMeasure (μ C).toNNReal {n} ≠ 0 := by
    intro hn₀
    simp [measureReal_def, hn₀] at hp
  exact fun hz => hpn (measure_mono_null (singleton_subset_iff.mpr hn) hz)

/-- Observable regions for a slot: the fresh slice, followed by each old
cell's inspected piece. -/
def spatialSlotInspectionRegions (cells : List (SpatialGenieCell α)) (fresh : Set α)
    (hit : Fin cells.length → Set α) : Fin (cells.length + 1) → Set α :=
  Fin.cons fresh hit

/-- The observed count family from the actual ambient configuration is
independent under a reachable old-state event. The old observations have
the operational spatial count marginals, and the fresh count is Poisson. -/
theorem spatialSlot_conditioned_observations (μ : Measure α) (C : Set α)
    (cells : List (SpatialGenieCell α)) (fresh : Set α) (hit : Fin cells.length → Set α)
    (hC : MeasurableSet C) (hfin : μ C ≠ ∞)
    (hm : ∀ i, MeasurableSet (spatialSlotRegions cells fresh i))
    (hpos : ∀ i, μ (spatialSlotRegions cells fresh i) ≠ 0)
    (hdisj : Pairwise (Disjoint on spatialSlotRegions cells fresh))
    (hcover : C = ⋃ i, spatialSlotRegions cells fresh i)
    (hhit : ∀ i, MeasurableSet (hit i)) (hinside : ∀ i, hit i ⊆ (cells.get i).region) :
    let M := cond (spatialPoissonCellLaw μ C) (spatialGenieStateEvent spatialSlotCount cells)
    let obs := fun i => spatialSlotCount (spatialSlotInspectionRegions cells fresh hit i)
    IsProbabilityMeasure M ∧ iIndepFun obs M ∧
      HasLaw (obs 0) (poissonMeasure (μ fresh).toNNReal) M ∧
      ∀ i : Fin cells.length, HasLaw (obs i.succ)
        (spatialInspectedCountLaw μ (cells.get i).region (hit i) {n | (cells.get i).status.allowed n}) M := by
  let prior := spatialPoissonCellLaw μ C
  let state := spatialGenieStateEvent spatialSlotCount cells
  let M := cond prior state
  let region := spatialSlotRegions cells fresh
  let obsRegion := spatialSlotInspectionRegions cells fresh hit
  let obs := fun i => spatialSlotCount (obsRegion i)
  let E := spatialSlotConstraints cells
  let split := poissonFinitePartitionSplit cells.length region
  let laws := fun i => cond (spatialPoissonCellLaw μ (region i)) (poissonCellCountEvent α (E i))
  have hsub (i) : region i ⊆ C := by rw [hcover]; exact subset_iUnion region i
  have hfinite (i) : μ (region i) ≠ ∞ := measure_ne_top_of_subset (hsub i) hfin
  letI : IsProbabilityMeasure prior := spatialSlot_cell_probability μ C hfin
  obtain ⟨hpositive, hmap⟩ :=
    spatialSlot_conditioned_configurations μ C cells fresh hC hfin hm hpos hdisj hcover
  letI : IsProbabilityMeasure M :=
    cond_isProbabilityMeasure_of_finite (ne_of_gt hpositive) (measure_ne_top prior state)
  letI (i : Fin (cells.length + 1)) : IsProbabilityMeasure (laws i) :=
    spatialSlot_conditioned_probability μ (hpos i) (hfinite i) (E i)
      (spatialSlot_constraints_nonempty cells i)
  have hobsMeas (i) : MeasurableSet (obsRegion i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hm 0
    · exact hhit j
  have hobsSub (i) : obsRegion i ⊆ region i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Subset.rfl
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
  have hfresh : (laws 0).map (obs 0) = poissonMeasure (μ fresh).toNNReal := by
    letI := spatialSlot_cell_probability μ fresh (hfinite 0)
    change (cond (spatialPoissonCellLaw μ fresh) (poissonCellCountEvent α univ)).map
      (spatialSlotCount fresh) = _
    rw [show poissonCellCountEvent α (univ : Set ℕ) = univ from preimage_univ, cond_univ]
    exact (spatialSlot_subregion_count_law μ (hm 0) (hm 0) Subset.rfl (hfinite 0)).map_eq
  change IsProbabilityMeasure M ∧ iIndepFun obs M ∧ _ ∧ _
  refine ⟨inferInstance, hindep.congr hrelabel, ?_, fun i => hraw i.succ⟩
  rw [← hfresh]
  exact hraw 0

open Lean Elab Command in
run_cmd do
  for n in [``spatialSlotCount_measurable, ``poissonFinitePartitionSplit_local_count,
      ``spatialSlot_subregion_count_law, ``spatialSlot_null_count_given_state,
      ``spatialSlot_conditioned_configurations, ``spatialSlot_conditioned_observations] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
