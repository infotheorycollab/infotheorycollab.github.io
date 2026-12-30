import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.PointProcessConditioning
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.PoissonCells

/-! Spatial state updates for a split cell when the inspected piece contains one point. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {α : Type*} [MeasurableSpace α]

/-- The two pieces of a finite-measure cell have rates summing to the cell's rate. -/
theorem spatial_poisson_split_rate (μ : Measure α) {C P : Set α} (hP : MeasurableSet P)
    (hPC : P ⊆ C) (hCfin : μ C ≠ ∞) :
    (μ P).toNNReal + (μ (C \ P)).toNNReal = (μ C).toNNReal := by
  rw [← ENNReal.toNNReal_add (measure_ne_top_of_subset hPC hCfin)
    (measure_ne_top_of_subset sdiff_subset hCfin)]
  congr 1
  simpa only [inter_eq_right.mpr hPC] using measure_inter_add_sdiff (μ := μ) C hP

private theorem spatial_split_cell_probability (μ : Measure α) (P : Set α)
    (hP₀ : μ P ≠ 0) (hPfin : μ P ≠ ∞) : IsProbabilityMeasure (spatialPoissonCellLaw μ P) := by
  letI : IsProbabilityMeasure (cond μ P) := cond_isProbabilityMeasure_of_finite hP₀ hPfin
  unfold spatialPoissonCellLaw
  infer_instance

/-- The total count of the independent spatial laws on the two disjoint pieces
has the Poisson distribution of the original cell. -/
theorem spatial_poisson_split_total_count (μ : Measure α) {C P : Set α} (hP : MeasurableSet P)
    (hPC : P ⊆ C) (hCfin : μ C ≠ ∞) (hP₀ : μ P ≠ 0) (hR₀ : μ (C \ P) ≠ 0) :
    ((spatialPoissonCellLaw μ P).prod (spatialPoissonCellLaw μ (C \ P))).map
        (fun z => z.1.1 + z.2.1) = poissonMeasure (μ C).toNNReal := by
  have hPfin := measure_ne_top_of_subset hPC hCfin
  have hRfin := measure_ne_top_of_subset (sdiff_subset : C \ P ⊆ C) hCfin
  letI : IsProbabilityMeasure (cond μ P) := cond_isProbabilityMeasure_of_finite hP₀ hPfin
  letI : IsProbabilityMeasure (cond μ (C \ P)) := cond_isProbabilityMeasure_of_finite hR₀ hRfin
  let νP := spatialPoissonCellLaw μ P
  let νR := spatialPoissonCellLaw μ (C \ P)
  letI : IsProbabilityMeasure νR := spatial_split_cell_probability μ (C \ P) hR₀ hRfin
  let count := fun z : PoissonCellConfiguration α => z.1
  have hc : Measurable count := measurable_configuration_count
  have hsum : Measurable (fun z : ℕ × ℕ => z.1 + z.2) := measurable_fst.add measurable_snd
  change (νP.prod νR).map (fun z => count z.1 + count z.2) = _
  calc
    _ = ((νP.prod νR).map (Prod.map count count)).map (fun z : ℕ × ℕ => z.1 + z.2) :=
      (Measure.map_map hsum (hc.prodMap hc)).symm
    _ = ((poissonMeasure (μ P).toNNReal).prod (poissonMeasure (μ (C \ P)).toNNReal)).map
        (fun z : ℕ × ℕ => z.1 + z.2) := by
      rw [← Measure.map_prod_map νP νR hc hc]
      change (((poissonConfigurationLaw (μ P).toNNReal (cond μ P)).map count).prod
          ((poissonConfigurationLaw (μ (C \ P)).toNNReal (cond μ (C \ P))).map count)).map
            (fun z : ℕ × ℕ => z.1 + z.2) = _
      rw [poisson_configuration_count_map, poisson_configuration_count_map]
    _ = _ := by
      rw [← spatial_poisson_split_rate μ hP hPC hCfin]
      exact poissonMeasure_conv_poissonMeasure (μ P).toNNReal (μ (C \ P)).toNNReal

/-- The event that the original cell has at least `k` points, on the space of
its two spatial configurations. -/
def spatialSplitTotalEvent (α : Type*) (k : ℕ) :
    Set (PoissonCellConfiguration α × PoissonCellConfiguration α) :=
  (fun z => z.1.1 + z.2.1) ⁻¹' Ici k

private theorem measurableSet_spatialSplitTotalEvent (k : ℕ) :
    MeasurableSet (spatialSplitTotalEvent α k) := by
  have hc : Measurable (fun z : PoissonCellConfiguration α => z.1) := measurable_configuration_count
  exact (show MeasurableSet (Ici k) from .of_discrete).preimage
    ((hc.comp measurable_fst).add (hc.comp measurable_snd))

private theorem measurableSet_spatialSplitOne :
    MeasurableSet (poissonCellCountEvent α {1} ×ˢ (univ : Set (PoissonCellConfiguration α))) :=
  (measurableSet_poissonCellCountEvent {1}).prod MeasurableSet.univ

private theorem split_update_in_product (μ : Measure α) {C P : Set α}
    (hPC : P ⊆ C) (hCfin : μ C ≠ ∞) (hP₀ : μ P ≠ 0) (hR₀ : μ (C \ P) ≠ 0) (k : ℕ) :
    cond (cond ((spatialPoissonCellLaw μ P).prod (spatialPoissonCellLaw μ (C \ P)))
        (spatialSplitTotalEvent α k)) (poissonCellCountEvent α {1} ×ˢ univ) =
      ((cond μ P).map (fun x => ⟨1, fun _ => x⟩)).prod
        (cond (spatialPoissonCellLaw μ (C \ P)) (poissonCellCountEvent α (Ici (k - 1)))) := by
  have hPfin := measure_ne_top_of_subset hPC hCfin
  have hRfin := measure_ne_top_of_subset (sdiff_subset : C \ P ⊆ C) hCfin
  letI := spatial_split_cell_probability μ P hP₀ hPfin
  letI := spatial_split_cell_probability μ (C \ P) hR₀ hRfin
  have hinter : spatialSplitTotalEvent α k ∩ (poissonCellCountEvent α {1} ×ˢ univ) =
      poissonCellCountEvent α {1} ×ˢ poissonCellCountEvent α (Ici (k - 1)) := by
    ext z
    change (k ≤ z.1.1 + z.2.1 ∧ (z.1.1 ∈ ({1} : Set ℕ) ∧ z.2 ∈ univ)) ↔
      (z.1.1 ∈ ({1} : Set ℕ) ∧ k - 1 ≤ z.2.1)
    simp only [mem_singleton_iff, mem_univ, and_true]
    omega
  rw [cond_cond_eq_cond_inter (measurableSet_spatialSplitTotalEvent k) measurableSet_spatialSplitOne,
    hinter, conditional_product_rectangle, spatial_poisson_singleton_location μ P hP₀ hPfin]

private theorem map_cond_on_preimage {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (M : Measure Ω) {X : Ω → β} (hX : Measurable X) {E : Set β} (hE : MeasurableSet E) :
    (cond M (X ⁻¹' E)).map X = cond (M.map X) E := by
  ext B hB
  rw [Measure.map_apply hX hB, cond_apply (hE.preimage hX), cond_apply hE,
    Measure.map_apply hX hE, Measure.map_apply hX (hE.inter hB), preimage_inter]

/-- Spatial update in an ambient model whose split restrictions have independent
Poisson cell laws. An exact-one observation produces a singleton with normalized
spatial law in the inspected piece and decreases the remainder threshold by one.
For a G1 cell (`k = 1`) the remainder is fresh, and for a G2 cell (`k = 2`) it is G1. -/
theorem spatial_poisson_split_one_update {Ω : Type*} [MeasurableSpace Ω]
    (M : Measure Ω) (μ : Measure α) {C P : Set α}
    (X : Ω → PoissonCellConfiguration α × PoissonCellConfiguration α) (hX : Measurable X)
    (hXlaw : M.map X = (spatialPoissonCellLaw μ P).prod (spatialPoissonCellLaw μ (C \ P)))
    (hPC : P ⊆ C) (hCfin : μ C ≠ ∞) (hP₀ : μ P ≠ 0) (hR₀ : μ (C \ P) ≠ 0) (k : ℕ) :
    (cond (cond M (X ⁻¹' spatialSplitTotalEvent α k))
        (X ⁻¹' (poissonCellCountEvent α {1} ×ˢ univ))).map X =
      ((cond μ P).map (fun x => ⟨1, fun _ => x⟩)).prod
        (cond (spatialPoissonCellLaw μ (C \ P)) (poissonCellCountEvent α (Ici (k - 1)))) := by
  rw [map_cond_on_preimage _ hX measurableSet_spatialSplitOne,
    map_cond_on_preimage M hX (measurableSet_spatialSplitTotalEvent k), hXlaw]
  exact split_update_in_product μ hPC hCfin hP₀ hR₀ k

open Lean Elab Command in
run_cmd do
  for n in [``spatial_poisson_split_rate, ``spatial_poisson_split_total_count,
      ``spatial_poisson_split_one_update] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
