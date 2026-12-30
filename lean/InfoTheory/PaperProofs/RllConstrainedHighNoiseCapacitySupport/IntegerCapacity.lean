import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.IntegerRealization

/-! Match the finite-window and two-sided stationary capacity formulations.
Stationarity here means invariance of all consecutive finite-dimensional
laws under each integer translation. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory InfoTheory.Bridge Filter
open scoped Topology
noncomputable section

def windowLaw (μ : ProbabilityMeasure Paths) (n : ℕ) : ProbDist (Words n) where
  pmf x := ((μ : Measure Paths).map (readWindow 0 n) {x}).toReal
  nonneg _ := ENNReal.toReal_nonneg
  sum_one := by
    rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
    simp

lemma windowLaw_measure (μ : ProbabilityMeasure Paths) (n : ℕ) :
    toMeasure (windowLaw μ n) = (μ : Measure Paths).map (readWindow 0 n) := by
  apply Measure.ext_of_singleton
  intro x
  rw [toMeasure_singleton]
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

def ShiftStationary (μ : ProbabilityMeasure Paths) : Prop :=
  ∀ a n, (μ : Measure Paths).map (readWindow a n) = (μ : Measure Paths).map (readWindow 0 n)

def LegalPaths (μ : ProbabilityMeasure Paths) : Prop :=
  ∀ᵐ x ∂(μ : Measure Paths), ∀ a : ℤ, x a = true → x (a+1) = false

def fromPaths (μ : ProbabilityMeasure Paths) (hs : ShiftStationary μ) : StationaryInput where
  law := windowLaw μ
  window := by
    intro n i m him
    apply (toMeasure_eq_iff _ _).mp
    rw [toMeasure_map, windowLaw_measure, windowLaw_measure, Measure.map_map
      (measurable_of_countable _) (continuous_readWindow _ _).measurable]
    have e : (fun x : Words n => fun j : Fin m => bitAt (i+j.val) x) ∘ readWindow 0 n =
        readWindow i m := by
      funext x j
      simp [bitAt,readWindow,show i+j.val < n by omega]
    rw [e, hs]

lemma fromPaths_legal (μ : ProbabilityMeasure Paths) (hs : ShiftStationary μ)
    (hl : LegalPaths μ) : (fromPaths μ hs).Legal := by
  intro n x hx i hi hx1
  have hp : (μ : Measure Paths) (readWindow 0 n ⁻¹' {x}) ≠ 0 := by
    rw [← Measure.map_apply (continuous_readWindow _ _).measurable (measurableSet_singleton _),
      ← windowLaw_measure, toMeasure_singleton]
    exact (ENNReal.ofReal_pos.mpr hx).ne'
  obtain ⟨y,hy,hh⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp
    (ae_restrict_of_ae (s := readWindow 0 n ⁻¹' {x}) hl)
  change readWindow 0 n y = x at hy
  subst x
  simp [bitAt, readWindow, show i < n by omega] at hx1
  simpa [bitAt, readWindow, hi] using hh i hx1

variable {B : Type} [Fintype B] (W : DMC Bool B)

def integerRates : Set ℝ :=
  {R | ∃ μ : ProbabilityMeasure Paths, ShiftStationary μ ∧ LegalPaths μ ∧
    Tendsto (fun n : ℕ => blockNats W (windowLaw μ n) / n) atTop (𝓝 R)}

theorem integerRates_eq : integerRates W = stationaryRates W := by
  ext R
  constructor
  · rintro ⟨μ,hs,hl,hr⟩
    exact ⟨_,fromPaths_legal μ hs hl,hr⟩
  · rintro ⟨S,hs,hr⟩
    obtain ⟨μ,hμ⟩ := stationary_realization S
    refine ⟨μ,fun a n => (hμ a n).trans (hμ 0 n).symm,realized_legal S hs μ hμ,?_⟩
    have h : windowLaw μ = S.law := by
      funext n
      exact (toMeasure_eq_iff _ _).mp ((windowLaw_measure μ n).trans (hμ 0 n))
    rw [h]
    exact hr

theorem integer_capacity (h : StationaryReduction W) :
    IsLUB (integerRates W) (constrainedCapacity W) ∧
    ∀ μ : ProbabilityMeasure Paths, ShiftStationary μ → LegalPaths μ →
      ∃ R, Tendsto (fun n : ℕ => blockNats W (windowLaw μ n) / n) atTop (𝓝 R) ∧
      R ≤ constrainedCapacity W := by
  rw [integerRates_eq]
  refine ⟨h.2.2.2, ?_⟩
  intro μ hs hl
  obtain ⟨R,hr,hc⟩ := h.2.2.1 (fromPaths μ hs) (fromPaths_legal μ hs hl)
  refine ⟨R,?_,hc⟩
  unfold RateLimit at hr
  exact hr

end
run_cmd do
  for result in #[``windowLaw_measure, ``fromPaths_legal, ``integerRates_eq, ``integer_capacity] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
