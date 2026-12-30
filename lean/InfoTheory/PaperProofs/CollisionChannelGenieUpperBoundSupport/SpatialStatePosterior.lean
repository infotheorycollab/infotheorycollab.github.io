import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialSlotLaw
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialNullCuts

/-! Full conditional configurations for a state and finite fresh windows. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Function

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {α : Type*} [MeasurableSpace α]

/-- The spatial configuration law of an old state cell at its prescribed
count constraint. -/
def SpatialGenieCell.conditionedLaw (μ : Measure α) (cell : SpatialGenieCell α) :
    Measure (PoissonCellConfiguration α) :=
  cond (spatialPoissonCellLaw μ cell.region) (poissonCellCountEvent α {n | cell.status.allowed n})

private theorem finite_spatial_union_ne_top {ι : Type*} [Fintype ι]
    (μ : Measure α) (region : ι → Set α) (hfin : ∀ i, μ (region i) ≠ ∞) :
    μ (⋃ i, region i) ≠ ∞ := by
  refine ((measure_iUnion_le region).trans_lt ?_).ne
  rw [tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun i _ => (hfin i).lt_top

private theorem spatialWindow_cell_probability (μ : Measure α) {C : Set α}
    (hC₀ : μ C ≠ 0) (hCfin : μ C ≠ ∞) :
    IsProbabilityMeasure (spatialPoissonCellLaw μ C) := by
  let _ := cond_isProbabilityMeasure_of_finite hC₀ hCfin
  unfold spatialPoissonCellLaw
  infer_instance

private theorem spatialConditionedCell_probability (μ : Measure α) (cell : SpatialGenieCell α)
    (hpos : μ cell.region ≠ 0) (hfin : μ cell.region ≠ ∞) :
    IsProbabilityMeasure (cell.conditionedLaw μ) := by
  let region : Fin 1 → Set α := fun _ => cell.region
  let constraints : Fin 1 → Set ℕ := fun _ => {n | cell.status.allowed n}
  have hs : ({n | cell.status.allowed n} : Set ℕ).Nonempty := by
    cases cell.status
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨1, show (1 : ℕ) ≤ 1 from le_rfl⟩
    · exact ⟨2, show (2 : ℕ) ≤ 2 from le_rfl⟩
  have h := (spatial_poisson_cells_given_counts μ region constraints
    (fun _ => hpos) (fun _ => hfin) (fun _ => hs)).1
  let _ := spatialWindow_cell_probability μ hpos hfin
  change 0 < Measure.pi (fun _ : Fin 1 => spatialPoissonCellLaw μ cell.region)
    (univ.pi (fun _ => poissonCellCountEvent α {n | cell.status.allowed n})) at h
  rw [Measure.pi_pi, Fin.prod_univ_one] at h
  exact cond_isProbabilityMeasure h.ne'

/-- Given the old state, the full configuration on a positive finite fresh
window has its unconditioned spatial Poisson law and is independent of the
vector of old configurations. The old vector has the product of its
cell-conditioned laws. -/
theorem spatialStatePosterior_window (μ : Measure α) (cells : List (SpatialGenieCell α)) (W : Set α)
    (hmW : MeasurableSet W) (hposW : μ W ≠ 0) (hfinW : μ W ≠ ∞)
    (hm : ∀ c ∈ cells, MeasurableSet c.region)
    (hpos : ∀ c ∈ cells, μ c.region ≠ 0)
    (hfin : ∀ c ∈ cells, μ c.region ≠ ∞)
    (hdisj : Pairwise (Disjoint on spatialSlotRegions cells W)) :
    let region := spatialSlotRegions cells W
    let U := ⋃ i, region i
    let prior := spatialPoissonCellLaw μ U
    let state := spatialGenieStateEvent spatialSlotCount cells
    let posterior := cond prior state
    let split := poissonFinitePartitionSplit cells.length region
    let oldLaw := fun i : Fin cells.length => (cells.get i).conditionedLaw μ
    0 < prior state ∧ IsProbabilityMeasure posterior ∧
      HasLaw (fun z => (split z 0, fun i : Fin cells.length => split z i.succ))
        ((spatialPoissonCellLaw μ W).prod (Measure.pi oldLaw)) posterior ∧
      HasLaw (fun z => split z 0) (spatialPoissonCellLaw μ W) posterior ∧
      (∀ i : Fin cells.length, HasLaw (fun z => split z i.succ) (oldLaw i) posterior) := by
  let region := spatialSlotRegions cells W
  let U := ⋃ i, region i
  let prior := spatialPoissonCellLaw μ U
  let state := spatialGenieStateEvent spatialSlotCount cells
  let posterior := cond prior state
  let split := poissonFinitePartitionSplit cells.length region
  let oldLaw := fun i : Fin cells.length => (cells.get i).conditionedLaw μ
  let L : Fin (cells.length + 1) → Measure (PoissonCellConfiguration α) :=
    Fin.cons (spatialPoissonCellLaw μ W) oldLaw
  have hm' (i : Fin (cells.length + 1)) : MeasurableSet (region i) := by
    cases i using Fin.cases
    · exact hmW
    · exact hm _ (List.get_mem cells _)
  have hp' (i : Fin (cells.length + 1)) : μ (region i) ≠ 0 := by
    cases i using Fin.cases
    · exact hposW
    · exact hpos _ (List.get_mem cells _)
  have hf' (i : Fin (cells.length + 1)) : μ (region i) ≠ ∞ := by
    cases i using Fin.cases
    · exact hfinW
    · exact hfin _ (List.get_mem cells _)
  have hUfin : μ U ≠ ∞ := finite_spatial_union_ne_top μ region hf'
  have hUpos : μ U ≠ 0 := fun hz => hposW (measure_mono_null (subset_iUnion region 0) hz)
  let _ : IsProbabilityMeasure prior := spatialWindow_cell_probability μ hUpos hUfin
  let _ : IsProbabilityMeasure (spatialPoissonCellLaw μ W) :=
    spatialWindow_cell_probability μ hposW hfinW
  let _ (i : Fin cells.length) : IsProbabilityMeasure (oldLaw i) :=
    spatialConditionedCell_probability μ (cells.get i) (hpos _ (List.get_mem cells i)) (hfin _ (List.get_mem cells i))
  let _ (i : Fin (cells.length + 1)) : IsProbabilityMeasure (L i) := by
    cases i using Fin.cases with
    | zero =>
      change IsProbabilityMeasure (spatialPoissonCellLaw μ W)
      infer_instance
    | succ j =>
      rw [show L j.succ = oldLaw j from Fin.cons_succ _ _ j]
      infer_instance
  obtain ⟨hpositive, hmap⟩ := spatialSlot_conditioned_configurations μ U cells W
    (MeasurableSet.iUnion hm') hUfin hm' hp' hdisj rfl
  let _ : IsProbabilityMeasure posterior := cond_isProbabilityMeasure hpositive.ne'
  have hsplit : HasLaw split (Measure.pi L) posterior := by
    refine ⟨(poissonFinitePartitionSplit_measurable cells.length region hm').aemeasurable, ?_⟩
    refine hmap.trans (congrArg Measure.pi (funext fun i => ?_))
    cases i using Fin.cases
    · change cond (spatialPoissonCellLaw μ W) (poissonCellCountEvent α univ) = spatialPoissonCellLaw μ W
      rw [show poissonCellCountEvent α (univ : Set ℕ) = univ from preimage_univ, cond_univ]
    · rfl
  have hpair : HasLaw (fun z => (split z 0, fun i : Fin cells.length => split z i.succ))
      ((spatialPoissonCellLaw μ W).prod (Measure.pi oldLaw)) posterior := by
    have hp := (measurePreserving_piFinSuccAbove L 0).hasLaw.fun_comp hsplit
    change HasLaw (fun z => (split z 0, fun i : Fin cells.length => split z i.succ))
      ((L 0).prod (Measure.pi fun i => L i.succ)) posterior at hp
    exact hp
  refine ⟨hpositive, inferInstance, hpair, ?_, ?_⟩
  · exact (measurePreserving_eval L 0).hasLaw.fun_comp hsplit
  · intro i
    exact (measurePreserving_eval L i.succ).hasLaw.fun_comp hsplit

/-- On a held cell, the conditioned law is the one-point configuration
whose location has the normalized spatial intensity. -/
theorem SpatialGenieCell.conditionedLaw_held (μ : Measure α) (cell : SpatialGenieCell α)
    (hk : cell.status = .held) (hpos : μ cell.region ≠ 0) (hfin : μ cell.region ≠ ∞) :
    cell.conditionedLaw μ = (cond μ cell.region).map (fun x => ⟨1, fun _ => x⟩) := by
  unfold SpatialGenieCell.conditionedLaw
  rw [hk]
  exact spatial_poisson_singleton_location μ cell.region hpos hfin

/-- On any finite disjoint family of positive fresh windows, the actual
restrictions have independent Poisson configuration laws, jointly
independent of all old-cell restrictions under the state event. -/
theorem spatialStatePosterior_fresh_windows {n : ℕ}
    (μ : Measure α) (cells : List (SpatialGenieCell α)) (fresh : Fin (n + 1) → Set α)
    (hmFresh : ∀ i, MeasurableSet (fresh i))
    (hpFresh : ∀ i, μ (fresh i) ≠ 0)
    (hfFresh : ∀ i, μ (fresh i) ≠ ∞)
    (hdFresh : Pairwise (Disjoint on fresh))
    (hmOld : ∀ c ∈ cells, MeasurableSet c.region)
    (hpOld : ∀ c ∈ cells, μ c.region ≠ 0)
    (hfOld : ∀ c ∈ cells, μ c.region ≠ ∞)
    (hdOld : Pairwise (Disjoint on fun i : Fin cells.length => (cells.get i).region))
    (hcross : ∀ i (j : Fin cells.length), Disjoint (fresh i) (cells.get j).region) :
    let W := ⋃ i, fresh i
    let region := spatialSlotRegions cells W
    let U := ⋃ i, region i
    let prior := spatialPoissonCellLaw μ U
    let state := spatialGenieStateEvent spatialSlotCount cells
    let posterior := cond prior state
    let split := poissonFinitePartitionSplit cells.length region
    let freshSplit := poissonFinitePartitionSplit n fresh
    0 < prior state ∧ HasLaw (fun z => (freshSplit (split z 0), fun i : Fin cells.length => split z i.succ))
      ((Measure.pi fun i => spatialPoissonCellLaw μ (fresh i)).prod
        (Measure.pi fun i : Fin cells.length => (cells.get i).conditionedLaw μ)) posterior ∧
      HasLaw (fun z i => spatialSlotCount (fresh i) z)
        (Measure.pi fun i => poissonMeasure (μ (fresh i)).toNNReal) posterior := by
  let W := ⋃ i, fresh i
  let freshSplit := poissonFinitePartitionSplit n fresh
  let region := spatialSlotRegions cells W
  let U := ⋃ i, region i
  let posterior := cond (spatialPoissonCellLaw μ U) (spatialGenieStateEvent spatialSlotCount cells)
  let split := poissonFinitePartitionSplit cells.length region
  let freshLaws := fun i => spatialPoissonCellLaw μ (fresh i)
  have hmW : MeasurableSet W := MeasurableSet.iUnion hmFresh
  have hfW : μ W ≠ ∞ := finite_spatial_union_ne_top μ fresh hfFresh
  have hpW : μ W ≠ 0 := fun hz => hpFresh 0 (measure_mono_null (subset_iUnion fresh 0) hz)
  have hdisj : Pairwise (Disjoint on spatialSlotRegions cells W) := by
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · exact Set.disjoint_left.mpr fun x hx hy => by
        obtain ⟨k, hk⟩ := mem_iUnion.mp hx
        exact Set.disjoint_left.mp (hcross k _) hk hy
    · exact Set.disjoint_left.mpr fun x hx hy => by
        obtain ⟨k, hk⟩ := mem_iUnion.mp hy
        exact Set.disjoint_left.mp (hcross k _) hk hx
    · apply hdOld
      intro he
      exact hij (congrArg Fin.succ he)
  obtain ⟨hpos, _, hpair, _, _⟩ := spatialStatePosterior_window μ cells W hmW hpW hfW hmOld hpOld hfOld hdisj
  let oldLaws := Measure.pi fun i : Fin cells.length => (cells.get i).conditionedLaw μ
  let _ (i : Fin cells.length) : IsProbabilityMeasure ((cells.get i).conditionedLaw μ) :=
    spatialConditionedCell_probability μ (cells.get i) (hpOld _ (List.get_mem cells i)) (hfOld _ (List.get_mem cells i))
  have hfm : Measurable freshSplit := poissonFinitePartitionSplit_measurable n fresh hmFresh
  have hfl : (spatialPoissonCellLaw μ W).map freshSplit =
      Measure.pi fun i => spatialPoissonCellLaw μ (fresh i) :=
    poissonFinitePartitionSplit_map n μ W fresh hmW hfW hmFresh hpFresh hdFresh rfl
  have hmap : HasLaw (Prod.map freshSplit (id : (Fin cells.length → PoissonCellConfiguration α) → _))
      ((Measure.pi fun i => spatialPoissonCellLaw μ (fresh i)).prod oldLaws)
      ((spatialPoissonCellLaw μ W).prod oldLaws) := by
    refine ⟨(hfm.prodMap measurable_id).aemeasurable, ?_⟩
    rw [← Measure.map_prod_map _ _ hfm measurable_id, Measure.map_id, hfl]
  have hjoint := hmap.fun_comp hpair
  refine ⟨hpos, hjoint, ?_⟩
  let actual := fun z => freshSplit (split z 0)
  have hactual : HasLaw actual (Measure.pi freshLaws) posterior :=
    (measurePreserving_fst (μ := Measure.pi freshLaws) (ν := oldLaws)).hasLaw.fun_comp hjoint
  let _ (i : Fin (n + 1)) : IsProbabilityMeasure (freshLaws i) :=
    spatialWindow_cell_probability μ (hpFresh i) (hfFresh i)
  let coord := fun (x : Fin (n + 1) → PoissonCellConfiguration α) i => (x i).1
  have hc : Measurable coord :=
    measurable_pi_iff.mpr fun i => measurable_configuration_count.comp (measurable_pi_apply i)
  have hmapCount : (Measure.pi freshLaws).map coord = Measure.pi fun i => poissonMeasure (μ (fresh i)).toNNReal := by
    change (Measure.pi freshLaws).map (fun x i => (x i).1) = _
    rw [Measure.pi_map_pi (fun _ => measurable_configuration_count.aemeasurable)]
    congr 1
    funext i
    let _ := cond_isProbabilityMeasure_of_finite (hpFresh i) (hfFresh i)
    exact poisson_configuration_count_map (μ (fresh i)).toNNReal (cond μ (fresh i))
  have hcounts := (show HasLaw coord _ (Measure.pi freshLaws) from ⟨hc.aemeasurable, hmapCount⟩).fun_comp hactual
  have hsame (i : Fin (n + 1)) : ∀ᵐ z ∂posterior, spatialSlotCount (fresh i) z = (actual z i).1 := by
    have hproj := (measurePreserving_eval freshLaws i).hasLaw.fun_comp hactual
    have hmeas : MeasurableSet {z | spatialSlotCount (fresh i) z = z.1} :=
      measurableSet_eq_fun (spatialSlotCount_measurable (hmFresh i)) measurable_configuration_count
    have hlocal : ∀ᵐ z ∂posterior, spatialSlotCount (fresh i) (actual z i) = (actual z i).1 := by
      apply (ae_map_iff hproj.aemeasurable hmeas).mp
      rw [hproj.map_eq]
      filter_upwards [spatialPoissonCell_positions_mem_ae μ (hmFresh i) (hfFresh i)] with z hz
      change (poissonPositionMarks (fresh i) z.2).ncard = z.1
      rw [show poissonPositionMarks (fresh i) z.2 = univ from eq_univ_of_forall hz]
      simp
    filter_upwards [hlocal] with z hz
    change spatialSlotCount (fresh i) (freshSplit (split z 0) i) = (actual z i).1 at hz
    rw [poissonFinitePartitionSplit_local_count n fresh hdFresh i _ Subset.rfl,
      poissonFinitePartitionSplit_local_count cells.length region hdisj 0 z (subset_iUnion fresh i)] at hz
    exact hz
  exact hcounts.congr ((ae_all_iff.mpr hsame).mono fun _ h => funext h)

/-- A null fresh window gives the empty configuration under any
positive-probability state, even if its set is nonempty. -/
theorem spatialStatePosterior_null_window (μ : Measure α) {C R : Set α}
    (hC : MeasurableSet C) (hfin : μ C ≠ ∞) (hR : MeasurableSet R) (hR₀ : μ R = 0)
    (cells : List (SpatialGenieCell α))
    (hstate : spatialPoissonCellLaw μ C (spatialGenieStateEvent spatialSlotCount cells) ≠ 0) :
    HasLaw (fun z => (poissonOrderedConfigurationSplit R z).1)
      (Measure.dirac (⟨0, Fin.elim0⟩ : PoissonCellConfiguration α))
      (cond (spatialPoissonCellLaw μ C) (spatialGenieStateEvent spatialSlotCount cells)) := by
  let prior := spatialPoissonCellLaw μ C
  let posterior := cond prior (spatialGenieStateEvent spatialSlotCount cells)
  let _ : IsProbabilityMeasure prior := by
    by_cases hC₀ : μ C = 0
    · change IsProbabilityMeasure (spatialPoissonCellLaw μ C)
      rw [spatial_poisson_null_cell μ C hC₀]
      infer_instance
    · exact spatialWindow_cell_probability μ hC₀ hfin
  let _ : IsProbabilityMeasure posterior := cond_isProbabilityMeasure hstate
  have hz : spatialSlotCount R =ᵐ[posterior] fun _ => 0 :=
    cond_absolutelyContinuous.ae_eq (spatialPoissonCell_null_region_count_ae μ hC hfin hR hR₀)
  have he : (fun z => (poissonOrderedConfigurationSplit R z).1) =ᵐ[posterior]
      fun _ => (⟨0, Fin.elim0⟩ : PoissonCellConfiguration α) := by
    filter_upwards [hz] with z h
    have hn : (poissonOrderedConfigurationSplit R z).1.1 = 0 :=
      (congrArg Prod.fst (poissonOrderedConfigurationSplit_counts R z)).trans h
    generalize (poissonOrderedConfigurationSplit R z).1 = out at hn ⊢
    obtain ⟨n, x⟩ := out
    change n = 0 at hn
    subst n
    exact congrArg (Sigma.mk 0) (funext fun i => Fin.elim0 i)
  refine ⟨(measurable_fst.comp (poissonOrderedConfigurationSplit_measurable hR)).aemeasurable, ?_⟩
  rw [Measure.map_congr he, Measure.map_const, measure_univ, one_smul]

/-- Conditioning on a positive adaptive report history has the same full
finite-window posterior as conditioning on its reconstructed state. -/
theorem spatialAdaptiveHistory_window_posterior (μ : Measure α)
    (policy : List (List GenieReveal) → Set α) (t : ℕ) (h : List (List GenieReveal))
    (W : Set α) (hmW : MeasurableSet W) (hposW : μ W ≠ 0) (hfinW : μ W ≠ ∞)
    (hm : ∀ c ∈ spatialAdaptiveState μ policy h, MeasurableSet c.region)
    (hpos : ∀ c ∈ spatialAdaptiveState μ policy h, μ c.region ≠ 0)
    (hfin : ∀ c ∈ spatialAdaptiveState μ policy h, μ c.region ≠ ∞)
    (hdisj : Pairwise (Disjoint on spatialSlotRegions (spatialAdaptiveState μ policy h) W))
    (hreachable :
      let region := spatialSlotRegions (spatialAdaptiveState μ policy h) W
      let prior := spatialPoissonCellLaw μ (⋃ i, region i)
      prior (adaptiveCountScanHistory (spatialAdaptivePlan μ spatialSlotCount policy) t ⁻¹' {h}) ≠ 0) :
    let cells := spatialAdaptiveState μ policy h
    let region := spatialSlotRegions cells W
    let prior := spatialPoissonCellLaw μ (⋃ i, region i)
    let history := adaptiveCountScanHistory (spatialAdaptivePlan μ spatialSlotCount policy) t ⁻¹' {h}
    let split := poissonFinitePartitionSplit cells.length region
    HasLaw (fun z => (split z 0, fun i : Fin cells.length => split z i.succ))
      ((spatialPoissonCellLaw μ W).prod (Measure.pi fun i : Fin cells.length => (cells.get i).conditionedLaw μ))
      (cond prior history) := by
  let cells := spatialAdaptiveState μ policy h
  let region := spatialSlotRegions cells W
  let prior := spatialPoissonCellLaw μ (⋃ i, region i)
  let history := adaptiveCountScanHistory (spatialAdaptivePlan μ spatialSlotCount policy) t ⁻¹' {h}
  have hstate : history =ᵐ[prior] spatialGenieStateEvent spatialSlotCount cells :=
    spatialAdaptiveHistory_state μ prior spatialSlotCount policy spatialPacketCount_union t h hreachable
  have he : cond prior history = cond prior (spatialGenieStateEvent spatialSlotCount cells) := by
    unfold ProbabilityTheory.cond
    rw [measure_congr hstate, Measure.restrict_congr_set hstate]
  dsimp only
  rw [show cond prior history = _ from he]
  exact (spatialStatePosterior_window μ cells W hmW hposW hfinW hm hpos hfin hdisj).2.2.1

open Lean Elab Command in
run_cmd do
  for n in [``spatialStatePosterior_window, ``SpatialGenieCell.conditionedLaw_held,
      ``spatialStatePosterior_fresh_windows, ``spatialStatePosterior_null_window,
      ``spatialAdaptiveHistory_window_posterior] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
