import Mathlib.MeasureTheory.Measure.Portmanteau

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open MeasureTheory Filter Topology Set Metric TopologicalSpace
open scoped ENNReal
variable {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem continuity_cells (Q : ProbabilityMeasure E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : ℕ → Set E, (∀ i, MeasurableSet (s i)) ∧
      (∀ i, (Q : Measure E) (frontier (s i)) = 0) ∧
      (∀ i, ∀ x ∈ s i, ∀ y ∈ s i, dist x y ≤ δ) ∧
      (⋃ i, s i) = univ ∧ Pairwise (fun i j => Disjoint (s i) (s j)) := by
  haveI : Nonempty E := nonempty_of_isProbabilityMeasure (Q : Measure E)
  obtain ⟨x, hx⟩ := exists_dense_seq E
  choose r hr hb using fun i =>
    exists_null_frontier_thickening (Q : Measure E) {x i} (show δ/4 < δ/2 by linarith)
  let B := fun i => ball (x i) (r i)
  have hn : ∀ i, (Q : Measure E) (frontier (B i)) = 0 := by
    simpa only [B, thickening_singleton] using hb
  refine ⟨disjointed B, MeasurableSet.disjointed (fun i => measurableSet_ball),
    ?_, ?_, ?_, disjoint_disjointed B⟩
  · intro i
    have he : disjointed B i = B i ∩ (⋃ j ∈ Iio i, B j)ᶜ := by
      simp [disjointed_eq_inter_compl]
    rw [he]
    apply measure_mono_null (frontier_inter_subset _ _)
    refine measure_union_null (measure_mono_null inter_subset_left (hn i))
      (measure_mono_null inter_subset_right ?_)
    rw [frontier_compl]
    exact measure_mono_null ((finite_Iio i).frontier_biUnion_subset B)
      ((measure_biUnion_null_iff ((finite_Iio i).countable)).mpr (fun j _ => hn j))
  · intro i a ha b hb'
    have h1 := mem_ball.mp (show a ∈ ball (x i) (r i) from disjointed_subset B i ha)
    have h2 := mem_ball.mp (show b ∈ ball (x i) (r i) from disjointed_subset B i hb')
    linarith [dist_triangle_right a b (x i), (hr i).2]
  · rw [iUnion_disjointed]
    apply eq_univ_of_univ_subset
    have hu := hx.iUnion_uniformity_ball (dist_mem_uniformity (show 0 < δ/4 by positivity))
    rw [← hu]
    exact iUnion_mono (fun i => ball_subset_ball (hr i).1.le)

theorem matched_cells {P : ℕ → ProbabilityMeasure E} {Q : ProbabilityMeasure E}
    (h : Tendsto P atTop (𝓝 Q)) {δ : ℝ} (hδ : 0 < δ) {a : ℝ≥0∞} (ha : a < 1) :
    ∃ (s : ℕ → Set E) (I : Finset ℕ), (∀ i, MeasurableSet (s i)) ∧
      Pairwise (fun i j => Disjoint (s i) (s j)) ∧
      (∀ i, ∀ x ∈ s i, ∀ y ∈ s i, dist x y ≤ δ) ∧
      ∀ᶠ j in atTop, a < ∑ i ∈ I, min ((P j : Measure E) (s i)) ((Q : Measure E) (s i)) := by
  obtain ⟨s, hs, hn, hd, hu, hp⟩ := continuity_cells Q hδ
  have ht : HasSum (fun i => (Q : Measure E) (s i)) 1 := by
    rw [← show (Q : Measure E) univ = 1 by simp, ← hu, measure_iUnion hp hs]
    exact ENNReal.summable.hasSum
  obtain ⟨I, hI⟩ := (ht.eventually (lt_mem_nhds ha)).exists
  refine ⟨s, I, hs, hp, hd, ?_⟩
  have hl : Tendsto (fun j => ∑ i ∈ I, min ((P j : Measure E) (s i)) ((Q : Measure E) (s i)))
      atTop (𝓝 (∑ i ∈ I, (Q : Measure E) (s i))) := by
    apply tendsto_finsetSum
    intro i _
    simpa using (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h (hn i)).min
      (tendsto_const_nhds (x := (Q : Measure E) (s i)))
  exact hl.eventually (lt_mem_nhds hI)

run_cmd do
  for result in #[``continuity_cells, ``matched_cells] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
