import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Volume
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Real MeasureTheory Metric

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {m : ℕ} [NeZero m]

theorem sublevel {r : ℝ} :
    volume.real {x : E m | ‖x‖^2 < r} = (√r)^m * v m := by
  rw [← volume_ball m 0 (sqrt_nonneg r)]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, mem_ball, dist_zero_right, lt_sqrt (norm_nonneg x)]

theorem sublevel_closed {r : ℝ} :
    volume.real {x : E m | ‖x‖^2 ≤ r} = (√r)^m * v m := by
  rcases le_or_gt 0 r with hr|hr
  · have he : {x : E m | ‖x‖^2 ≤ r} = closedBall 0 (√r) := by
      ext x
      simp only [Set.mem_ofPred_eq, mem_closedBall, dist_zero_right, le_sqrt (norm_nonneg x) hr]
    rw [he, ← volume_ball m 0 (sqrt_nonneg r), Measure.real, Measure.real,
      Measure.addHaar_closedBall_eq_addHaar_ball]
  · have he : {x : E m | ‖x‖^2 ≤ r} = ∅ := by
      exact Set.eq_empty_of_forall_notMem fun x => not_le.mpr (hr.trans_le (sq_nonneg ‖x‖))
    rw [he, measureReal_empty, sqrt_eq_zero_of_nonpos hr.le, zero_pow (NeZero.ne m), zero_mul]

theorem fubini_slice {t : ℝ} (ht : t ≤ 1) {S : Set (ℝ × E m)} (hs : MeasurableSet S)
    (hb : ∀ p ∈ S, p.1 ∈ Set.Ioc t 1 ∧ ‖p.2‖ ≤ 1)
    {f : ℝ → ℝ} (hf : ∀ x ∈ Set.Ioc t 1, volume.real (Prod.mk x ⁻¹' S) = f x) :
    volume.real S = ∫ x in t..1, f x := by
  have hfin : ∀ x : ℝ, volume (Prod.mk x ⁻¹' S) < ⊤ := by
    intro x
    apply lt_of_le_of_lt (measure_mono ?_) (show volume (closedBall (0 : E m) 1) < ⊤ from measure_closedBall_lt_top)
    intro y hy
    rw [mem_closedBall, dist_zero_right]
    exact (hb (x,y) hy).2
  rw [Measure.real, Measure.volume_eq_prod, Measure.prod_apply hs, ← integral_toReal
    (measurable_measure_prodMk_left hs).aemeasurable (Filter.Eventually.of_forall hfin),
    intervalIntegral.integral_of_le ht, ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Set.Ioc t 1
  · rw [Set.indicator_of_mem hx]
    exact hf _ hx
  · have he : Prod.mk x ⁻¹' S = ∅ :=
      Set.eq_empty_of_forall_notMem fun y hy => hx (hb (x,y) hy).1
    simp [he, hx]

open Lean in
run_cmd do
  for result in [``sublevel, ``sublevel_closed, ``fubini_slice] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
