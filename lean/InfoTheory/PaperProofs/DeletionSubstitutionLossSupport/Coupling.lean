import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Matching
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Cells
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal
variable {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem complete_matching (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (M : Measure (E × E)) (hP : M.fst ≤ P) (hQ : M.snd ≤ Q)
    {s : Set (E × E)} (hs : M s = 0) :
    ∃ C : Measure (E × E), C.fst = P ∧ C.snd = Q ∧ C s ≤ 1 - M univ := by
  haveI : IsFiniteMeasure M :=
    ⟨by rw [← Measure.fst_univ]; exact (hP univ).trans_lt (measure_lt_top _ _)⟩
  have he : (P - M.fst) univ = (Q - M.snd) univ := by
    rw [Measure.sub_apply MeasurableSet.univ hP, Measure.sub_apply MeasurableSet.univ hQ,
      Measure.fst_univ, Measure.snd_univ, measure_univ (μ := P), measure_univ (μ := Q)]
  obtain ⟨hf,hg⟩ := matchPart_eq _ _ he
  refine ⟨matchPart (P - M.fst) (Q - M.snd) + M, ?_, ?_, ?_⟩
  · rw [Measure.fst_add, hf, Measure.sub_add_cancel_of_le hP]
  · rw [Measure.snd_add, hg, Measure.sub_add_cancel_of_le hQ]
  · rw [add_apply, hs, add_zero]
    apply (measure_mono (subset_univ s)).trans
    rw [← Measure.fst_univ, hf, Measure.sub_apply MeasurableSet.univ hP,
      Measure.fst_univ, measure_univ]

theorem coupling_cells (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (s : ℕ → Set E) (I : Finset ℕ) (hs : ∀ i, MeasurableSet (s i))
    (hp : Pairwise (fun i j => Disjoint (s i) (s j)))
    {δ : ℝ} (hd : ∀ i, ∀ x ∈ s i, ∀ y ∈ s i, dist x y ≤ δ) :
    ∃ C : Measure (E × E), C.fst = P ∧ C.snd = Q ∧
      C {z | δ < dist z.1 z.2} ≤ 1 - ∑ i ∈ I, min (P (s i)) (Q (s i)) := by
  let m : I → Measure (E × E) := fun i => matchPart (P.restrict (s i)) (Q.restrict (s i))
  let M := Measure.sum m
  have sub : ∀ (R : Measure E) (f : I → Measure E),
      (∀ i : I, f i ≤ R.restrict (s i)) → Measure.sum f ≤ R := by
    intro R f hf
    apply le_trans _ (Measure.restrict_le_self (μ := R) (s := ⋃ i ∈ I, s i))
    rw [Measure.restrict_biUnion_finset (fun i _ j _ h => hp h) hs]
    intro u
    rw [Measure.sum_apply_of_countable, Measure.sum_apply_of_countable]
    exact ENNReal.tsum_le_tsum (fun i => hf i u)
  have hP : M.fst ≤ P := by
    rw [show M = Measure.sum m from rfl, Measure.fst_sum]
    exact sub P _ (fun i => (matchPart_le _ _).1)
  have hQ : M.snd ≤ Q := by
    rw [show M = Measure.sum m from rfl, Measure.snd_sum]
    exact sub Q _ (fun i => (matchPart_le _ _).2)
  have hu : M univ = ∑ i ∈ I, min (P (s i)) (Q (s i)) := by
    unfold M
    rw [Measure.sum_apply_of_countable, tsum_fintype, ← I.sum_attach, Finset.attach_eq_univ]
    simp [m, matchPart_mass]
  rw [← hu]
  apply complete_matching P Q M hP hQ
  apply Measure.sum_apply_eq_zero.mpr
  intro i
  have he : {z : E × E | δ < dist z.1 z.2} ∩ (s i ×ˢ s i) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    exact (not_lt.mpr (hd i z.1 hz.2.1 z.2 hz.2.2)) hz.1
  have ht : MeasurableSet {z : E × E | δ < dist z.1 z.2} :=
    measurableSet_lt measurable_const (measurable_fst.dist measurable_snd)
  simp [m, matchPart, Measure.prod_restrict, Measure.restrict_apply ht, he]

theorem couple_weak {P : ℕ → ProbabilityMeasure E} {Q : ProbabilityMeasure E}
    (h : Tendsto P atTop (𝓝 Q)) {δ : ℝ} (hδ : 0 < δ) {b : ℝ≥0∞} (hb : 0 < b) :
    ∀ᶠ j in atTop, ∃ C : Measure (E × E), C.fst = (P j : Measure E) ∧
      C.snd = (Q : Measure E) ∧ C {z | δ < dist z.1 z.2} ≤ b := by
  obtain ⟨s,I,hs,hp,hd,hI⟩ := matched_cells h hδ (a := 1 - b)
    (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hb.ne')
  filter_upwards [hI] with j hj
  obtain ⟨C,h1,h2,h3⟩ := coupling_cells (P j : Measure E) (Q : Measure E) s I hs hp hd
  exact ⟨C,h1,h2,h3.trans (tsub_le_iff_right.mpr
    (by rw [add_comm]; exact tsub_le_iff_right.mp hj.le))⟩

run_cmd do
  for result in #[``complete_matching, ``coupling_cells, ``couple_weak] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
