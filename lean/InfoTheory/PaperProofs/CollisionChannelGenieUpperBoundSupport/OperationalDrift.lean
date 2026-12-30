import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.AmbientPoissonSplit
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.CellSplitting
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.Composition
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Lean.Util.CollectAxioms

/-! The real count-law and gain-integral recursion for one independent spatial scan. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

/-- The potential change for observed counts zero, one, and at least two. -/
structure CountBranchGain where
  zero : ℝ
  one : ℝ
  many : ℝ

def CountBranchGain.expect (g : CountBranchGain) (ν : Measure ℕ) : ℝ :=
  ν.real {0} * g.zero + ν.real {1} * g.one + ν.real (Ici 2) * g.many

/-- A contribution is made only when the prefix counter is the given active
value, with the change determined by the next piece's count. -/
def CountBranchGain.active (g : CountBranchGain) (k : ℕ) (z : ℕ × ℕ) : ℝ :=
  (({k} ×ˢ {0}) : Set (ℕ × ℕ)).indicator (fun _ => g.zero) z +
    (({k} ×ˢ {1}) : Set (ℕ × ℕ)).indicator (fun _ => g.one) z +
    ({k} ×ˢ Ici 2).indicator (fun _ => g.many) z

private theorem countBranchGain_integrable (g : CountBranchGain) (k : ℕ)
    (M : Measure (ℕ × ℕ)) [IsFiniteMeasure M] : Integrable (g.active k) M := by
  have hi (E : Set (ℕ × ℕ)) (a : ℝ) : Integrable (E.indicator fun _ => a) M :=
    (integrable_const a).indicator MeasurableSet.of_discrete
  exact ((hi _ _).add (hi _ _)).add (hi _ _)

/-- The expected gain on each active branch is the actual integral over
the product of the prefix law and the next independent count law. -/
theorem countBranchGain_integral (g : CountBranchGain) (k : ℕ) (μ ν : Measure ℕ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (∫ z, g.active k z ∂(μ.prod ν)) = μ.real {k} * g.expect ν := by
  have hi (E : Set (ℕ × ℕ)) (a : ℝ) :
      Integrable (E.indicator fun _ => a) (μ.prod ν) :=
    (integrable_const a).indicator MeasurableSet.of_discrete
  have he (E : Set (ℕ × ℕ)) (a : ℝ) :
      (∫ z, E.indicator (fun _ => a) z ∂(μ.prod ν)) = (μ.prod ν).real E * a :=
    integral_indicator_const a MeasurableSet.of_discrete
  unfold CountBranchGain.active CountBranchGain.expect
  have h₀ := hi ({k} ×ˢ {0}) g.zero
  have h₁ := hi ({k} ×ˢ {1}) g.one
  have h₂ := hi ({k} ×ˢ Ici 2) g.many
  have h₀₁ : Integrable (fun z => ({k} ×ˢ {0}).indicator (fun _ => g.zero) z +
      ({k} ×ˢ {1}).indicator (fun _ => g.one) z) (μ.prod ν) := h₀.add h₁
  rw [integral_add h₀₁ h₂, integral_add h₀ h₁, he, he, he,
    measureReal_prod_prod, measureReal_prod_prod, measureReal_prod_prod]
  ring

/-- Push the actual independent pair of counts through the stopped scan
counter, keeping collision at its absorbing value two. -/
def scanCountLaw (μ ν : Measure ℕ) : Measure ℕ :=
  (μ.prod ν).map (fun z => min (z.1 + z.2) 2)

/-- Actual zero and one masses after the next independently inspected piece. -/
theorem scanCountLaw_masses (μ ν : Measure ℕ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (scanCountLaw μ ν).real {0} = ν.real {0} * μ.real {0} ∧
    (scanCountLaw μ ν).real {1} = ν.real {1} * μ.real {0} + ν.real {0} * μ.real {1} := by
  have hz : (fun z : ℕ × ℕ => min (z.1 + z.2) 2) ⁻¹' {0} = {0} ×ˢ {0} := by
    ext z
    change min (z.1 + z.2) 2 = 0 ↔ z.1 = 0 ∧ z.2 = 0
    omega
  have ho : (fun z : ℕ × ℕ => min (z.1 + z.2) 2) ⁻¹' {1} =
      ({0} ×ˢ {1}) ∪ ({1} ×ˢ {0}) := by
    ext z
    change min (z.1 + z.2) 2 = 1 ↔ (z.1 = 0 ∧ z.2 = 1) ∨ (z.1 = 1 ∧ z.2 = 0)
    omega
  have hd : Disjoint (({0} ×ˢ {1}) : Set (ℕ × ℕ)) ({1} ×ˢ {0}) := by
    apply disjoint_left.2
    intro z hz' ho'
    have h₀ : z.1 = 0 := hz'.1
    have h₁ : z.1 = 1 := ho'.1
    omega
  constructor
  · rw [scanCountLaw, map_measureReal_apply Measurable.of_discrete (measurableSet_singleton _),
      hz, measureReal_prod_prod, mul_comm]
  · rw [scanCountLaw, map_measureReal_apply Measurable.of_discrete (measurableSet_singleton _),
      ho, measureReal_union hd MeasurableSet.of_discrete, measureReal_prod_prod, measureReal_prod_prod]
    ring

/-- The actual count law of an inspected piece of a spatial cell under a
condition on the old total count. -/
def spatialInspectedCountLaw {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (C P : Set α) (total : Set ℕ) : Measure ℕ :=
  (ProbabilityTheory.cond (spatialPoissonCellLaw μ C) (poissonCellCountEvent α total)).map
    (fun z => (poissonConfigurationSplitCount P z).1)

private theorem spatialInspectedCountLaw_probability {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (C P : Set α) (hC₀ : μ C ≠ 0) (hCfin : μ C ≠ ∞)
    {total : Set ℕ} (htotal : total.Nonempty) :
    IsProbabilityMeasure (spatialInspectedCountLaw μ C P total) := by
  letI : IsProbabilityMeasure (ProbabilityTheory.cond μ C) :=
    cond_isProbabilityMeasure_of_finite hC₀ hCfin
  letI : IsProbabilityMeasure (spatialPoissonCellLaw μ C) := by
    unfold spatialPoissonCellLaw
    infer_instance
  have hm := poisson_configuration_count_map (μ C).toNNReal (ProbabilityTheory.cond μ C)
  obtain ⟨n, hn⟩ := htotal
  have hpos : spatialPoissonCellLaw μ C (poissonCellCountEvent α total) ≠ 0 := by
    change poissonConfigurationLaw (μ C).toNNReal (ProbabilityTheory.cond μ C)
      ((fun z : PoissonCellConfiguration α => z.1) ⁻¹' total) ≠ 0
    rw [← Measure.map_apply measurable_configuration_count (show MeasurableSet total from .of_discrete), hm]
    have hr := poissonMeasure_real_singleton_pos n (ENNReal.toNNReal_pos hC₀ hCfin)
    have hnonzero : poissonMeasure (μ C).toNNReal {n} ≠ 0 := by
      intro hz
      simp only [measureReal_def, hz, ENNReal.toReal_zero, lt_self_iff_false] at hr
    exact fun hz => hnonzero (measure_mono_null (singleton_subset_iff.mpr hn) hz)
  letI := cond_isProbabilityMeasure hpos
  unfold spatialInspectedCountLaw
  infer_instance

/-- Spatial restriction gives precisely the count probabilities appearing in
the analytic G1 and G2 step laws. -/
theorem spatialInspectedCountLaw_apply {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {C P : Set α} (hC : MeasurableSet C) (hP : MeasurableSet P)
    (hPC : P ⊆ C) (hC₀ : μ C ≠ 0) (hCfin : μ C ≠ ∞)
    (total E : Set ℕ) :
    (spatialInspectedCountLaw μ C P total).real E =
      poissonCellConditioned (μ P).toNNReal (μ (C \ P)).toNNReal total (E ×ˢ univ) := by
  let f := poissonConfigurationSplitCount P
  let S := (fun z : ℕ × ℕ => z.1 + z.2) ⁻¹' total
  have hf : Measurable f := poissonConfigurationSplitCount_measurable hP
  have hS : MeasurableSet S := MeasurableSet.of_discrete
  have hprior : poissonCellCountEvent α total = f ⁻¹' S := by
    ext z
    change z.1 ∈ total ↔ (poissonConfigurationSplitCount P z).1 +
      (poissonConfigurationSplitCount P z).2 ∈ total
    rw [poissonConfigurationSplitCount_sum]
  have hmap : (ProbabilityTheory.cond (spatialPoissonCellLaw μ C) (f ⁻¹' S)).map f =
      ProbabilityTheory.cond ((spatialPoissonCellLaw μ C).map f) S := by
    ext B hB
    rw [Measure.map_apply hf hB, cond_apply (hS.preimage hf), cond_apply hS,
      Measure.map_apply hf hS, Measure.map_apply hf (hS.inter hB), preimage_inter]
  change ((ProbabilityTheory.cond (spatialPoissonCellLaw μ C) (poissonCellCountEvent α total)).map
     (Prod.fst ∘ f)).real E = _
  rw [hprior, ← Measure.map_map measurable_fst hf, hmap,
    map_measureReal_apply measurable_fst (show MeasurableSet E from .of_discrete)]
  have he : (Prod.fst : ℕ × ℕ → ℕ) ⁻¹' E = E ×ˢ univ := by ext z; simp
  rw [he]
  change (ProbabilityTheory.cond ((spatialPoissonCellLaw μ C).map (poissonConfigurationSplitCount P))
    S).real (E ×ˢ univ) = _
  rw [spatial_poisson_configuration_split_count_map μ hC hP hPC hC₀ hCfin,
    poissonCellConditioned_eq_cond]
  rfl

/-- A realized independent count step with the gains prescribed by the cell
update at both active prefix values. -/
structure OperationalCountStep where
  law : Measure ℕ
  probability : IsProbabilityMeasure law
  atZero : CountBranchGain
  atOne : CountBranchGain

instance (s : OperationalCountStep) : IsProbabilityMeasure s.law := s.probability

def OperationalCountStep.summary (s : OperationalCountStep) : ScanStep :=
  ⟨s.law.real {0}, s.law.real {1}, s.atZero.expect s.law, s.atOne.expect s.law⟩

private theorem count_one_or_many (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    ν.real {1} + ν.real (Ici 2) = 1 - ν.real {0} := by
  have hdisj : Disjoint ({1} : Set ℕ) (Ici 2) := by
    apply disjoint_left.2
    intro n hn h
    change n = 1 at hn
    change 2 ≤ n at h
    omega
  have he : ({1} : Set ℕ) ∪ Ici 2 = ({0} : Set ℕ)ᶜ := by
    ext n
    change (n = 1 ∨ 2 ≤ n) ↔ n ≠ 0
    omega
  rw [← measureReal_union hdisj MeasurableSet.of_discrete, he,
    probReal_compl_eq_one_sub MeasurableSet.of_discrete]

/-- The actual inspected count of a known-singleton spatial cell, with zero
potential change at each active prefix. -/
def spatialSingletonOperationalStep {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (C P : Set α) (hC₀ : μ C ≠ 0) (hCfin : μ C ≠ ∞) : OperationalCountStep :=
  ⟨spatialInspectedCountLaw μ C P {1},
    spatialInspectedCountLaw_probability μ C P hC₀ hCfin ⟨1, rfl⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩

/-- A known singleton has the exact spatial fraction as its transmission
probability, and its step satisfies the first admissibility alternative. -/
theorem spatial_singleton_count_step {α : Type*} [MeasurableSpace α] (μ : Measure α) {C P : Set α}
    (hC : MeasurableSet C) (hP : MeasurableSet P) (hPC : P ⊆ C)
    (hC₀ : μ C ≠ 0) (hCfin : μ C ≠ ∞) (c β : ℝ) :
    let s := spatialSingletonOperationalStep μ C P hC₀ hCfin
    let a := (μ P).toNNReal
    let b := (μ (C \ P)).toNNReal
    s.summary = ⟨1 - ((a : ℝ) / ((a : ℝ) + b)), (a : ℝ) / ((a : ℝ) + b), 0, 0⟩ ∧
      s.summary.Admissible c β := by
  intro s a b
  have hab : 0 < a + b := by
    change 0 < (μ P).toNNReal + (μ (C \ P)).toNNReal
    rw [spatial_poisson_split_rate μ hP hPC hCfin]
    exact ENNReal.toNNReal_pos hC₀ hCfin
  have hlaw : s.law = spatialInspectedCountLaw μ C P {1} := rfl
  have h₁ : s.law.real {1} = (a : ℝ) / ((a : ℝ) + b) := by
    rw [hlaw, spatialInspectedCountLaw_apply μ hC hP hPC hC₀ hCfin {1} {1}]
    exact poissonCell_singleton_probability a b hab
  have h₂ : s.law.real (Ici 2) = 0 := by
    rw [hlaw, spatialInspectedCountLaw_apply μ hC hP hPC hC₀ hCfin {1} (Ici 2)]
    have hEmpty : ((Ici 2 ×ˢ univ) : Set (ℕ × ℕ)) ∩ ((fun z : ℕ × ℕ => z.1 + z.2) ⁻¹' {1}) = ∅ := by
      ext z
      change ((2 ≤ z.1 ∧ z.2 ∈ (univ : Set ℕ)) ∧ z.1 + z.2 = 1) ↔ False
      constructor
      · rintro ⟨⟨hn, _⟩, hsum⟩
        omega
      · exact False.elim
    rw [poissonCellConditioned, hEmpty, measureReal_empty, zero_div]
  have hsum := count_one_or_many s.law
  rw [h₂, add_zero] at hsum
  have h₀ : s.law.real {0} = 1 - s.law.real {1} := by linarith only [hsum]
  have hnonneg₀ : 0 ≤ s.law.real {0} := ENNReal.toReal_nonneg
  have hnonneg₁ : 0 ≤ s.law.real {1} := ENNReal.toReal_nonneg
  have hsummary : s.summary = ⟨1 - s.law.real {1}, s.law.real {1}, 0, 0⟩ := by
    change ScanStep.mk (s.law.real {0}) (s.law.real {1})
      ((⟨0, 0, 0⟩ : CountBranchGain).expect s.law) ((⟨0, 0, 0⟩ : CountBranchGain).expect s.law) = _
    simp only [h₀, CountBranchGain.expect, mul_zero, zero_add]
  refine ⟨?_, ?_⟩
  · rw [hsummary, h₁]
  · rw [hsummary]
    exact Or.inl ⟨⟨hnonneg₁, by linarith only [hsum, hnonneg₀]⟩, rfl, rfl, rfl⟩

/-- Potential changes for a G1 piece. On a count-one prefix, every positive
piece count receives the coarser G1 report. -/
def gOneCountGains (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (a b : ℝ) : CountBranchGain × CountBranchGain :=
  let old := ψ₁ (a + b)
  (⟨ψ₁ b - old, 1 - c - old, ψ₂ a - old⟩, ⟨ψ₁ b - old, ψ₁ a - old, ψ₁ a - old⟩)

/-- A G2 piece uses the finer report at both active counts. -/
def gTwoCountGain (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (a b : ℝ) : CountBranchGain :=
  let old := ψ₂ (a + b)
  ⟨ψ₂ b - old, 1 - c + ψ₁ b - old, ψ₂ a - old⟩

/-- The actual conditional G1 count law and its potential changes produce
the exact analytic G1 step. -/
theorem spatial_gOne_count_step {α : Type*} [MeasurableSpace α] (μ : Measure α) {C P : Set α}
    (hC : MeasurableSet C) (hP : MeasurableSet P) (hPC : P ⊆ C)
    (hC₀ : μ C ≠ 0) (hCfin : μ C ≠ ∞) (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) :
    let a := (μ P).toNNReal
    let b := (μ (C \ P)).toNNReal
    let ν := spatialInspectedCountLaw μ C P (Ici 1)
    let g := gOneCountGains c ψ₁ ψ₂ a b
    ScanStep.mk (ν.real {0}) (ν.real {1}) (g.1.expect ν) (g.2.expect ν) = gOneStep c ψ₁ ψ₂ a b := by
  let a := (μ P).toNNReal
  let b := (μ (C \ P)).toNNReal
  let ν := spatialInspectedCountLaw μ C P (Ici 1)
  letI : IsProbabilityMeasure ν := spatialInspectedCountLaw_probability μ C P hC₀ hCfin ⟨1, show (1 : ℕ) ≤ 1 from le_rfl⟩
  obtain ⟨hq₀, hq₁, hq₂⟩ := gOneLaw_is_conditional a b
  have h₀ : ν.real {0} = (gOneLaw a b).q₀ :=
    (spatialInspectedCountLaw_apply μ hC hP hPC hC₀ hCfin (Ici 1) {0}).trans hq₀.symm
  have h₁ : ν.real {1} = (gOneLaw a b).q₁ :=
    (spatialInspectedCountLaw_apply μ hC hP hPC hC₀ hCfin (Ici 1) {1}).trans hq₁.symm
  have h₂ : ν.real (Ici 2) = (gOneLaw a b).q₂ :=
    (spatialInspectedCountLaw_apply μ hC hP hPC hC₀ hCfin (Ici 1) (Ici 2)).trans hq₂.symm
  have hsum := count_one_or_many ν
  rw [h₀, h₁, h₂] at hsum
  change ScanStep.mk (ν.real {0}) (ν.real {1}) ((gOneCountGains c ψ₁ ψ₂ a b).1.expect ν)
    ((gOneCountGains c ψ₁ ψ₂ a b).2.expect ν) = gOneStep c ψ₁ ψ₂ a b
  simp only [gOneCountGains, CountBranchGain.expect, gOneStep, gOneChanges, h₀, h₁, h₂]
  congr 1
  rw [add_assoc, ← add_mul, hsum]

/-- The actual conditional G2 count law and potential changes produce the
exact analytic G2 step. -/
theorem spatial_gTwo_count_step {α : Type*} [MeasurableSpace α] (μ : Measure α) {C P : Set α}
    (hC : MeasurableSet C) (hP : MeasurableSet P) (hPC : P ⊆ C)
    (hC₀ : μ C ≠ 0) (hCfin : μ C ≠ ∞) (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) :
    let a := (μ P).toNNReal
    let b := (μ (C \ P)).toNNReal
    let ν := spatialInspectedCountLaw μ C P (Ici 2)
    let g := gTwoCountGain c ψ₁ ψ₂ a b
    ScanStep.mk (ν.real {0}) (ν.real {1}) (g.expect ν) (g.expect ν) = gTwoStep c ψ₁ ψ₂ a b := by
  let a := (μ P).toNNReal
  let b := (μ (C \ P)).toNNReal
  let ν := spatialInspectedCountLaw μ C P (Ici 2)
  obtain ⟨hq₀, hq₁, hq₂⟩ := gTwoLaw_is_conditional a b
  have h₀ : ν.real {0} = (gTwoLaw a b).q₀ :=
    (spatialInspectedCountLaw_apply μ hC hP hPC hC₀ hCfin (Ici 2) {0}).trans hq₀.symm
  have h₁ : ν.real {1} = (gTwoLaw a b).q₁ :=
    (spatialInspectedCountLaw_apply μ hC hP hPC hC₀ hCfin (Ici 2) {1}).trans hq₁.symm
  have h₂ : ν.real (Ici 2) = (gTwoLaw a b).q₂ :=
    (spatialInspectedCountLaw_apply μ hC hP hPC hC₀ hCfin (Ici 2) (Ici 2)).trans hq₂.symm
  change ScanStep.mk (ν.real {0}) (ν.real {1}) ((gTwoCountGain c ψ₁ ψ₂ a b).expect ν)
    ((gTwoCountGain c ψ₁ ψ₂ a b).expect ν) = gTwoStep c ψ₁ ψ₂ a b
  simp only [gTwoCountGain, CountBranchGain.expect, gTwoStep, gTwoChange, h₀, h₁, h₂]

/-- Keep the actual current counter distribution and accumulated expected
potential change. -/
structure OperationalScanState where
  law : Measure ℕ
  probability : IsProbabilityMeasure law
  reward : ℝ

instance (s : OperationalScanState) : IsProbabilityMeasure s.law := s.probability

def OperationalScanState.initial : OperationalScanState :=
  ⟨Measure.dirac 0, inferInstance, 0⟩

def OperationalScanState.summary (s : OperationalScanState) : ScanMass :=
  ⟨s.law.real {0}, s.law.real {1}, s.reward⟩

def OperationalCountStep.run (piece : OperationalCountStep) (state : OperationalScanState) :
    OperationalScanState :=
  ⟨scanCountLaw state.law piece.law, inferInstanceAs
    (IsProbabilityMeasure ((state.law.prod piece.law).map (fun z => min (z.1 + z.2) 2))),
    state.reward + (∫ z, piece.atZero.active 0 z + piece.atOne.active 1 z
      ∂(state.law.prod piece.law))⟩

/-- The recurrence used for the analytic drift bound is the projection of
the actual independent count-law update and the actual gain integral. -/
theorem OperationalCountStep.run_summary (piece : OperationalCountStep) (state : OperationalScanState) :
    (piece.run state).summary = piece.summary.update state.summary := by
  obtain ⟨h₀, h₁⟩ := scanCountLaw_masses state.law piece.law
  have hgain :
      (∫ z, piece.atZero.active 0 z + piece.atOne.active 1 z ∂(state.law.prod piece.law)) =
        state.law.real {0} * piece.atZero.expect piece.law +
        state.law.real {1} * piece.atOne.expect piece.law := by
    rw [integral_add (countBranchGain_integrable _ _ _) (countBranchGain_integrable _ _ _),
      countBranchGain_integral, countBranchGain_integral]
  simp only [OperationalCountStep.run, OperationalCountStep.summary, OperationalScanState.summary,
    ScanStep.update, h₀, h₁, hgain, add_assoc]

theorem operationalScan_run_summary (pieces : List OperationalCountStep) (state : OperationalScanState) :
    (pieces.foldl (fun st p => p.run st) state).summary =
      (pieces.map OperationalCountStep.summary).foldl (fun st p => p.update st) state.summary := by
  induction pieces generalizing state with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [ih, OperationalCountStep.run_summary]

/-- The fresh piece's actual branch gains, including removal of the previously
known singleton of weight `1-c` when a count-one scan succeeds. -/
def freshCountGains (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (x : ℝ) : CountBranchGain × CountBranchGain :=
  (⟨0, 1, ψ₂ x⟩, ⟨c, ψ₁ x, ψ₁ x⟩)

theorem freshCountGains_expect (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (x : ℝ≥0) :
    let g := freshCountGains c ψ₁ ψ₂ x
    g.1.expect (poissonMeasure x) = freshT₀ ψ₂ x ∧
      g.2.expect (poissonMeasure x) = freshT₁ c ψ₁ x := by
  dsimp only [freshCountGains, CountBranchGain.expect, freshT₀, freshT₁]
  rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton, poisson_real_Ici_two]
  simp only [pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one, div_one,
    mul_zero, zero_add]
  constructor
  · ring
  · unfold poissonAtLeastOne poissonAtLeastTwo
    ring

/-- The real finite-scan drift bound for a fixed state with independent pieces.
The state law is iterated by pushforward, and the fresh gain is integrated
against its actual independent Poisson count law. -/
theorem operational_count_scan_drift {c β : ℝ} (hc : 0 ≤ c) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (pieces : List OperationalCountStep) (hgood : ∀ p ∈ pieces, p.summary.Admissible c β)
    (ψ₁ ψ₂ : ℝ → ℝ) (x : ℝ≥0) (hψ : ψ₁ x ≤ c)
    (hF : 0 < (x : ℝ) → shadowSup β (freshT₀ ψ₂ x) (freshB c ψ₁ x) c ≤ 0) :
    let state := pieces.foldl (fun st p => p.run st) OperationalScanState.initial
    let g := freshCountGains c ψ₁ ψ₂ x
    state.reward + (∫ z, g.1.active 0 z + g.2.active 1 z ∂(state.law.prod (poissonMeasure x))) ≤ c := by
  intro state g
  have hinit : OperationalScanState.initial.summary = ⟨1, 0, 0⟩ := by
    simp [OperationalScanState.initial, OperationalScanState.summary, measureReal_def,
      Measure.dirac_apply' _ (measurableSet_singleton _)]
  have hsum : state.summary =
      (pieces.map OperationalCountStep.summary).foldl (fun st p => p.update st) ⟨1, 0, 0⟩ :=
    (operationalScan_run_summary pieces OperationalScanState.initial).trans (by rw [hinit])
  have hactual :
      (∫ z, g.1.active 0 z + g.2.active 1 z ∂(state.law.prod (poissonMeasure x))) =
        state.law.real {0} * freshT₀ ψ₂ x + state.law.real {1} * freshT₁ c ψ₁ x := by
    have hf := freshCountGains_expect c ψ₁ ψ₂ x
    rw [integral_add (countBranchGain_integrable _ _ _) (countBranchGain_integrable _ _ _),
      countBranchGain_integral, countBranchGain_integral, hf.1, hf.2]
  rw [hactual]
  change state.summary.reward + (state.summary.zero * freshT₀ ψ₂ x +
    state.summary.one * freshT₁ c ψ₁ x) ≤ c
  rw [hsum]
  exact finite_scan_drift_le hc hβ _ (by
    intro s hs
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
    exact hgood p hp) ψ₁ ψ₂ (NNReal.coe_nonneg x) hψ hF

open Lean Elab Command in
run_cmd do
  for n in [``countBranchGain_integral, ``scanCountLaw_masses, ``spatialInspectedCountLaw_apply,
      ``spatial_singleton_count_step, ``spatial_gOne_count_step, ``spatial_gTwo_count_step, ``OperationalCountStep.run_summary,
      ``operationalScan_run_summary, ``freshCountGains_expect,
      ``operational_count_scan_drift] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
