import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Direction
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Tactic.Linarith

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open MeasureTheory

/-- A common random choice retains at least the mean number of selected indices. -/
theorem pick_many {X I : Type*} [MeasureSpace X] (S : Finset I) {W : Set X}
    (hp : 0 < volume.real W) (hf : volume W ≠ ⊤) (U : I → Set X) {p : ℝ}
    (hu : ∀ i ∈ S, MeasurableSet (U i) ∧ U i ⊆ W ∧
      p * volume.real W ≤ volume.real (U i)) :
    ∃ x ∈ W, ∃ T : Finset I, T ⊆ S ∧ p * S.card ≤ (T.card:ℝ) ∧ ∀ i ∈ T, x ∈ U i := by
  classical
  let f := fun i : I => (U i).indicator (1 : X → ℝ)
  have hi (i : I) (h : i ∈ S) : Integrable (f i) := by
    obtain ⟨hm,hs,-⟩ := hu i h
    exact (integrable_indicator_iff hm).2 (integrableOn_const (C:=(1:ℝ))
      (measure_ne_top_of_subset hs hf))
  have he (i : I) (h : i ∈ S) : (∫ x in W, f i x) = volume.real (U i) := by
    obtain ⟨hm,hs,-⟩ := hu i h
    unfold f
    rw [integral_indicator_one hm,Measure.real,
      Measure.restrict_apply hm,Set.inter_eq_self_of_subset_left hs]
    rfl
  have hn := (measureReal_ne_zero_iff hf).mp hp.ne'
  obtain ⟨x,hx,h⟩ := exists_setAverage_le hn hf
    (integrable_finsetSum' S hi).integrableOn
  refine ⟨x,hx,S.filter (fun i => x ∈ U i),Finset.filter_subset _ _,?_,
    fun i h => (Finset.mem_filter.mp h).2⟩
  rw [setAverage_eq, smul_eq_mul] at h
  have hsum : (∫ x in W, (∑ i ∈ S, f i) x) = ∑ i ∈ S, volume.real (U i) := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum S (fun i h => (hi i h).integrableOn)]
    exact Finset.sum_congr rfl he
  rw [hsum] at h
  have hh := Finset.sum_le_sum (s:=S) (fun i hi => (hu i hi).2.2)
  rw [Finset.sum_const,nsmul_eq_mul] at hh
  apply le_trans _ (show (∑ i ∈ S, f i) x = _ from by
    simp [f,Set.indicator]).le
  apply le_trans _ h
  rw [le_inv_mul_iff₀ hp]
  linarith

open Lean in
run_cmd do
  for result in [``pick_many] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
