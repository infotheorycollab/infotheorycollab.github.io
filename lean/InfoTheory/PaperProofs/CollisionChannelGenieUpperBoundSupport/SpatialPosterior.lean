import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.MarkedConfigurationSplit
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.PoissonCells
import Lean.Util.CollectAxioms

/-! One-slot spatial count conditioning for an actual restriction of a Poisson cell. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {α : Type*} [MeasurableSpace α]

private theorem spatialPosterior_cell_probability (μ : Measure α) (C : Set α)
    (hC₀ : μ C ≠ 0) (hCfin : μ C ≠ ∞) : IsProbabilityMeasure (spatialPoissonCellLaw μ C) := by
  letI : IsProbabilityMeasure (ProbabilityTheory.cond μ C) :=
    cond_isProbabilityMeasure_of_finite hC₀ hCfin
  unfold spatialPoissonCellLaw
  infer_instance

private theorem spatialPosterior_map_cond {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (M : Measure Ω) {f : Ω → β} (hf : Measurable f) {E : Set β} (hE : MeasurableSet E) :
    (ProbabilityTheory.cond M (f ⁻¹' E)).map f = ProbabilityTheory.cond (M.map f) E := by
  ext B hB
  rw [Measure.map_apply hf hB, cond_apply (hE.preimage hf), cond_apply hE,
    Measure.map_apply hf hE, Measure.map_apply hf (hE.inter hB), preimage_inter]

/-- The posterior split law of the ordered locations, first conditioning on
the old cell's admissible total counts and then on the inspected-piece report. -/
def spatialCellPosterior (μ : Measure α) (C P : Set α) (total report : Set ℕ) :
    Measure (PoissonCellConfiguration α × PoissonCellConfiguration α) :=
  let f := poissonOrderedConfigurationSplit P
  let prior := ProbabilityTheory.cond (spatialPoissonCellLaw μ C) (poissonCellCountEvent α total)
  (ProbabilityTheory.cond prior (f ⁻¹' (poissonCellCountEvent α report ×ˢ univ))).map f

/-- Whenever the total-count condition and report reduce to a rectangle in the
two counts, the actual spatial posterior splits into the two conditioned laws. -/
theorem spatialCellPosterior_eq_product (μ : Measure α) {C P : Set α}
    (hC : MeasurableSet C) (hP : MeasurableSet P) (hPC : P ⊆ C)
    (hCfin : μ C ≠ ∞) (hP₀ : μ P ≠ 0) (hR₀ : μ (C \ P) ≠ 0)
    (total report remaining : Set ℕ)
    (hrect : ∀ m n : ℕ, (m + n ∈ total ∧ m ∈ report) ↔ (m ∈ report ∧ n ∈ remaining)) :
    spatialCellPosterior μ C P total report =
      (ProbabilityTheory.cond (spatialPoissonCellLaw μ P) (poissonCellCountEvent α report)).prod
        (ProbabilityTheory.cond (spatialPoissonCellLaw μ (C \ P)) (poissonCellCountEvent α remaining)) := by
  let f := poissonOrderedConfigurationSplit P
  let hF : Measurable f := poissonOrderedConfigurationSplit_measurable hP
  let sumCount := fun z : PoissonCellConfiguration α × PoissonCellConfiguration α => z.1.1 + z.2.1
  let A := sumCount ⁻¹' total
  let B := poissonCellCountEvent α report ×ˢ (univ : Set (PoissonCellConfiguration α))
  have hcount : Measurable (fun z : PoissonCellConfiguration α => z.1) :=
    measurable_configuration_count
  have hA : MeasurableSet A :=
    ((hcount.comp measurable_fst).add (hcount.comp measurable_snd)) MeasurableSet.of_discrete
  have hB : MeasurableSet B := (measurableSet_poissonCellCountEvent report).prod MeasurableSet.univ
  have hprior : poissonCellCountEvent α total = f ⁻¹' A := by
    ext z
    have he := congrArg (fun q : ℕ × ℕ => q.1 + q.2) (poissonOrderedConfigurationSplit_counts P z)
    have hs : sumCount (f z) = z.1 := he.trans (poissonConfigurationSplitCount_sum P z)
    change z.1 ∈ total ↔ sumCount (f z) ∈ total
    rw [hs]
  have hEvent : A ∩ B = poissonCellCountEvent α report ×ˢ poissonCellCountEvent α remaining := by
    ext z
    change (z.1.1 + z.2.1 ∈ total ∧ (z.1.1 ∈ report ∧ z.2 ∈ univ)) ↔
      (z.1.1 ∈ report ∧ z.2.1 ∈ remaining)
    simpa only [mem_univ, and_true] using hrect z.1.1 z.2.1
  letI : IsProbabilityMeasure (spatialPoissonCellLaw μ P) :=
    spatialPosterior_cell_probability μ P hP₀ (measure_ne_top_of_subset hPC hCfin)
  letI : IsProbabilityMeasure (spatialPoissonCellLaw μ (C \ P)) :=
    spatialPosterior_cell_probability μ (C \ P) hR₀ (measure_ne_top_of_subset sdiff_subset hCfin)
  change (ProbabilityTheory.cond (ProbabilityTheory.cond (spatialPoissonCellLaw μ C)
    (poissonCellCountEvent α total)) (f ⁻¹' B)).map f = _
  rw [hprior, spatialPosterior_map_cond _ hF hB, spatialPosterior_map_cond _ hF hA]
  have hf := spatial_poisson_ordered_split_map μ hC hP hPC hCfin hP₀ hR₀
  change (ProbabilityTheory.cond (ProbabilityTheory.cond
    ((spatialPoissonCellLaw μ C).map (poissonOrderedConfigurationSplit P)) A) B) = _
  rw [hf, cond_cond_eq_cond_inter hA hB, hEvent, conditional_product_rectangle]

private theorem spatialPosterior_conditioned_probability (μ : Measure α) (C : Set α)
    (h₀ : μ C ≠ 0) (hfin : μ C ≠ ∞) (E : Set ℕ) (hE : E.Nonempty) :
    IsProbabilityMeasure
      (ProbabilityTheory.cond (spatialPoissonCellLaw μ C) (poissonCellCountEvent α E)) := by
  let ν := ProbabilityTheory.cond μ C
  letI : IsProbabilityMeasure ν := cond_isProbabilityMeasure_of_finite h₀ hfin
  letI : IsProbabilityMeasure (spatialPoissonCellLaw μ C) :=
    spatialPosterior_cell_probability μ C h₀ hfin
  apply cond_isProbabilityMeasure
  obtain ⟨n, hn⟩ := hE
  have hm := poisson_configuration_count_map (μ C).toNNReal ν
  have he : spatialPoissonCellLaw μ C (poissonCellCountEvent α E) =
      poissonMeasure (μ C).toNNReal E := by
    change poissonConfigurationLaw (μ C).toNNReal ν (poissonCellCountEvent α E) = _
    rw [← hm, Measure.map_apply measurable_configuration_count MeasurableSet.of_discrete] <;> rfl
  rw [he]
  have hnpos := poissonMeasure_real_singleton_pos n (ENNReal.toNNReal_pos h₀ hfin)
  have hpos : poissonMeasure (μ C).toNNReal {n} ≠ 0 := by
    intro hnzero
    simp only [measureReal_def, hnzero, ENNReal.toReal_zero, lt_self_iff_false] at hnpos
  exact fun hz => hpos (measure_mono_null (singleton_subset_iff.mpr hn) hz)

/-- A rectangle whose two count constraints are nonempty gives a normalized
posterior. This applies to all admissible split-report branches below. -/
theorem spatialCellPosterior_isProbability (μ : Measure α) {C P : Set α}
    (hC : MeasurableSet C) (hP : MeasurableSet P) (hPC : P ⊆ C)
    (hCfin : μ C ≠ ∞) (hP₀ : μ P ≠ 0) (hR₀ : μ (C \ P) ≠ 0)
    (total report remaining : Set ℕ) (he : report.Nonempty) (hr : remaining.Nonempty)
    (hrect : ∀ m n : ℕ, (m + n ∈ total ∧ m ∈ report) ↔ (m ∈ report ∧ n ∈ remaining)) :
    IsProbabilityMeasure (spatialCellPosterior μ C P total report) := by
  rw [spatialCellPosterior_eq_product μ hC hP hPC hCfin hP₀ hR₀ total report remaining hrect]
  letI := spatialPosterior_conditioned_probability μ P hP₀ (measure_ne_top_of_subset hPC hCfin)
    report he
  letI := spatialPosterior_conditioned_probability μ (C \ P) hR₀
    (measure_ne_top_of_subset sdiff_subset hCfin) remaining hr
  infer_instance

/-- A finite cell conditioned to be empty has the deterministic empty configuration. -/
theorem spatial_poisson_no_points_given_zero (μ : Measure α) (C : Set α)
    (hC₀ : μ C ≠ 0) (hCfin : μ C ≠ ∞) :
    ProbabilityTheory.cond (spatialPoissonCellLaw μ C) (poissonCellCountEvent α {0}) =
      Measure.dirac (⟨0, Fin.elim0⟩ : PoissonCellConfiguration α) := by
  let ν := ProbabilityTheory.cond μ C
  letI : IsProbabilityMeasure ν := cond_isProbabilityMeasure_of_finite hC₀ hCfin
  change ProbabilityTheory.cond (poissonConfigurationLaw (μ C).toNNReal ν)
    (poissonCellCountEvent α {0}) = _
  have hmk : Measurable (Sigma.mk (β := fun j : ℕ => Fin j → α) 0) := by
    intro B hB
    exact (MeasurableSpace.measurableSet_iInf.mp hB) 0
  rw [poisson_configuration_given_count _ ν (ENNReal.toNNReal_pos hC₀ hCfin),
    Measure.pi_of_empty _ Fin.elim0, Measure.map_dirac' hmk]

/-- A zero-mass spatial cell has a deterministic empty configuration. Such a
cell can be discarded before applying the positive-mass split formulas. -/
theorem spatial_poisson_null_cell (μ : Measure α) (C : Set α) (hC : μ C = 0) :
    spatialPoissonCellLaw μ C = Measure.dirac (⟨0, Fin.elim0⟩ : PoissonCellConfiguration α) := by
  unfold spatialPoissonCellLaw poissonConfigurationLaw
  rw [hC, ENNReal.toNNReal_zero]
  ext B hB
  rw [Measure.sum_apply _ hB, tsum_eq_single 0]
  · have hmk : Measurable (Sigma.mk (β := fun j : ℕ => Fin j → α) 0) := by
      intro E hE
      exact (MeasurableSpace.measurableSet_iInf.mp hE) 0
    rw [smul_apply, smul_eq_mul, Measure.pi_of_empty _ Fin.elim0, Measure.map_dirac' hmk,
      poissonMeasure_singleton]
    simp
  · intro n hn
    rw [smul_apply, smul_eq_mul, poissonMeasure_singleton]
    simp [zero_pow hn]

/-- A zero report from a G1 or G2 piece leaves the remainder at the old
threshold and makes the inspected piece empty. -/
theorem spatialCellPosterior_zero (μ : Measure α) {C P : Set α}
    (hC : MeasurableSet C) (hP : MeasurableSet P) (hPC : P ⊆ C)
    (hCfin : μ C ≠ ∞) (hP₀ : μ P ≠ 0) (hR₀ : μ (C \ P) ≠ 0) (k : ℕ) :
    spatialCellPosterior μ C P (Ici k) {0} =
      (Measure.dirac (⟨0, Fin.elim0⟩ : PoissonCellConfiguration α)).prod
        (ProbabilityTheory.cond (spatialPoissonCellLaw μ (C \ P)) (poissonCellCountEvent α (Ici k))) := by
  have hrect (m n : ℕ) : (m + n ∈ Ici k ∧ m ∈ ({0} : Set ℕ)) ↔
      (m ∈ ({0} : Set ℕ) ∧ n ∈ Ici k) := by
    simp only [mem_Ici, mem_singleton_iff]
    omega
  rw [spatialCellPosterior_eq_product μ hC hP hPC hCfin hP₀ hR₀ _ _ _ hrect,
    spatial_poisson_no_points_given_zero μ P hP₀ (measure_ne_top_of_subset hPC hCfin)]

/-- An exact-one report gives a singleton with normalized intensity in the
piece. The remainder is fresh for G1 and conditioned positive for G2. -/
theorem spatialCellPosterior_one (μ : Measure α) {C P : Set α}
    (hC : MeasurableSet C) (hP : MeasurableSet P) (hPC : P ⊆ C)
    (hCfin : μ C ≠ ∞) (hP₀ : μ P ≠ 0) (hR₀ : μ (C \ P) ≠ 0) (k : ℕ) :
    spatialCellPosterior μ C P (Ici k) {1} =
      ((ProbabilityTheory.cond μ P).map (fun x => ⟨1, fun _ => x⟩)).prod
        (ProbabilityTheory.cond (spatialPoissonCellLaw μ (C \ P))
          (poissonCellCountEvent α (Ici (k - 1)))) := by
  have hrect (m n : ℕ) : (m + n ∈ Ici k ∧ m ∈ ({1} : Set ℕ)) ↔
      (m ∈ ({1} : Set ℕ) ∧ n ∈ Ici (k - 1)) := by
    simp only [mem_Ici, mem_singleton_iff]
    omega
  rw [spatialCellPosterior_eq_product μ hC hP hPC hCfin hP₀ hR₀ _ _ _ hrect,
    spatial_poisson_singleton_location μ P hP₀ (measure_ne_top_of_subset hPC hCfin)]

/-- If the piece report alone meets the old threshold, the remainder has its
unconditioned spatial Poisson law. Use `j = 2` for the G1/G2 at-least-two
report and `j = k = 1` for the coarse G1 nonempty report. -/
theorem spatialCellPosterior_atLeast (μ : Measure α) {C P : Set α}
    (hC : MeasurableSet C) (hP : MeasurableSet P) (hPC : P ⊆ C)
    (hCfin : μ C ≠ ∞) (hP₀ : μ P ≠ 0) (hR₀ : μ (C \ P) ≠ 0)
    {k j : ℕ} (hkj : k ≤ j) :
    spatialCellPosterior μ C P (Ici k) (Ici j) =
      (ProbabilityTheory.cond (spatialPoissonCellLaw μ P) (poissonCellCountEvent α (Ici j))).prod
        (spatialPoissonCellLaw μ (C \ P)) := by
  have hrect (m n : ℕ) : (m + n ∈ Ici k ∧ m ∈ Ici j) ↔
      (m ∈ Ici j ∧ n ∈ (univ : Set ℕ)) := by
    simp only [mem_Ici, mem_univ, and_true]
    omega
  letI : IsProbabilityMeasure (spatialPoissonCellLaw μ (C \ P)) :=
    spatialPosterior_cell_probability μ (C \ P) hR₀ (measure_ne_top_of_subset sdiff_subset hCfin)
  rw [spatialCellPosterior_eq_product μ hC hP hPC hCfin hP₀ hR₀ _ _ _ hrect]
  simp [poissonCellCountEvent]

open Lean Elab Command in
run_cmd do
  for n in [``spatialCellPosterior_eq_product, ``spatialCellPosterior_isProbability,
      ``spatial_poisson_no_points_given_zero, ``spatial_poisson_null_cell,
      ``spatialCellPosterior_zero, ``spatialCellPosterior_one, ``spatialCellPosterior_atLeast] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
