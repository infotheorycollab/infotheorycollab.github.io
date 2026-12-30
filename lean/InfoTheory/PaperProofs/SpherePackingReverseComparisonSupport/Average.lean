import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Packing

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Metric MeasureTheory

variable {n : ℕ} {U W : Set (E n)}

open scoped Classical in
def hits (S : Finset (E n)) (U : Set (E n)) (x : E n) :=
  S.filter fun y => y-x ∈ U

def countAt (S : Finset (E n)) (U : Set (E n)) (x : E n) :=
  ((hits S U x).card : ℝ)

theorem hits_formula (S : Finset (E n)) (U : Set (E n)) :
    countAt S U = fun x => ∑ y ∈ S, ((fun z => y-z) ⁻¹' U).indicator (1 : E n → ℝ) x := by
  classical
  funext x
  simp [countAt, hits, Set.indicator, ← Finset.sum_filter]

theorem hits_integral (S : Finset (E n)) (hu : MeasurableSet U) (hf : volume U ≠ ⊤) :
    Integrable (countAt S U) ∧ (∫ x, countAt S U x) = S.card * volume.real U := by
  let A := fun y : E n => (fun z => y-z) ⁻¹' U
  have hm (y : E n) : MeasurableSet (A y) := hu.preimage (measurable_const.sub measurable_id)
  have he (y : E n) : volume (A y) = volume U :=
    (volume.measurePreserving_sub_left y).measure_preimage hu.nullMeasurableSet
  have hi (y : E n) : Integrable ((A y).indicator (1 : E n → ℝ)) := by
    exact (integrable_indicator_iff (hm y)).2 (integrableOn_const (C:=(1:ℝ)) (μ:=volume) (s:=A y) (by rw [he]; exact hf))
  rw [hits_formula]
  refine ⟨integrable_finsetSum _ (fun y _ => hi y), ?_⟩
  rw [integral_finsetSum _ (fun y _ => hi y)]
  simp only [integral_indicator_one (hm _), Measure.real, he, Finset.sum_const, nsmul_eq_mul]

theorem averaging_lower (S : Finset (E n)) (hu : MeasurableSet U) (hf : volume U ≠ ⊤)
    (hw : MeasurableSet W) (hwf : volume W ≠ ⊤)
    {m : ℝ} (h : ∀ x ∈ W, m ≤ countAt S U x) :
    m * volume.real W ≤ S.card * volume.real U := by
  have hi := (integrable_indicator_iff hw).2 (integrableOn_const (C:=m) hwf)
  obtain ⟨hc,he⟩ := hits_integral S hu hf
  rw [← he, mul_comm, ← smul_eq_mul, ← integral_indicator_const m hw]
  apply integral_mono hi hc
  intro x
  by_cases hx : x ∈ W
  · simpa [hx] using h x hx
  · simp [hx, countAt]

theorem averaging_upper (S : Finset (E n)) (hu : MeasurableSet U) (hf : volume U ≠ ⊤)
    (hw : MeasurableSet W) (hwf : volume W ≠ ⊤)
    (hs : ∀ y ∈ S, ∀ z ∈ U, y-z ∈ W)
    {m : ℝ} (h : ∀ x, countAt S U x ≤ m) :
    S.card * volume.real U ≤ m * volume.real W := by
  classical
  have hi := (integrable_indicator_iff hw).2 (integrableOn_const (C:=m) hwf)
  obtain ⟨hc,he⟩ := hits_integral S hu hf
  rw [← he, mul_comm, ← smul_eq_mul, ← integral_indicator_const m hw]
  apply integral_mono hc hi
  intro x
  by_cases hx : x ∈ W
  · simpa [hx] using h x
  · have hz : hits S U x = ∅ := by
      ext y
      simp only [hits, Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hy,hu'⟩
      exact hx (by simpa using hs y hy (y-x) hu')
    simp [hx, countAt, hz]

open Lean in
run_cmd do
  for result in [``hits_formula, ``hits_integral, ``averaging_lower, ``averaging_upper] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
