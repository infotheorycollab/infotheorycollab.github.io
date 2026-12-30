import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedTailEntropy
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ScheduleCapacityFlow

/-! Restricting a schedule mixture before normalization removes exactly the
same amount of marginal output mass, uniformly at every slot and tail. -/

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace Continuation

local instance : Nonempty (Continuation 0) := ⟨unitStep 0⟩

/-- Normalize the retained schedule mass. Calculations involving this law
always multiply it by the retained mass. -/
def retainedLaw (μ : ProbabilityMeasure (Continuation 0)) (S : Set (Continuation 0)) :
    ProbabilityMeasure (Continuation 0) :=
  FiniteMeasure.normalize
    (⟨(μ : Measure (Continuation 0)).restrict S, inferInstance⟩ : FiniteMeasure (Continuation 0))

/-- The mass-weighted normalized restriction equals the retained measure on
every event. This identity also holds for zero retained mass. -/
theorem retainedLaw_weighted_apply (μ : ProbabilityMeasure (Continuation 0))
    {S : Set (Continuation 0)} (hS : MeasurableSet S) (E : Set (Continuation 0)) :
    ((μ : Measure (Continuation 0)) S).toReal *
      ((retainedLaw μ S : Measure (Continuation 0)) E).toReal =
        ((μ : Measure (Continuation 0)) (E ∩ S)).toReal := by
  let R : FiniteMeasure (Continuation 0) := ⟨(μ : Measure (Continuation 0)).restrict S, inferInstance⟩
  have h := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) (R.self_eq_mass_mul_normalize E)
  rw [ENNReal.coe_mul, R.ennreal_coeFn_eq_coeFn_toMeasure, R.ennreal_mass,
    R.normalize.ennreal_coeFn_eq_coeFn_toMeasure] at h
  change (μ : Measure (Continuation 0)).restrict S E =
    (μ : Measure (Continuation 0)).restrict S Set.univ * (retainedLaw μ S : Measure (Continuation 0)) E at h
  rw [Measure.restrict_apply' hS, Measure.restrict_apply_univ] at h
  simpa only [ENNReal.toReal_mul] using congrArg ENNReal.toReal h.symm

/-- The unnormalized retained output lies below the original output, and the
amount removed from every coordinate and every tail is bounded by the
removed schedule mass. -/
theorem retainedLaw_output_perturbation {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (μ : ProbabilityMeasure (Continuation 0)) {S : Set (Continuation 0)} (hS : MeasurableSet S) :
    let w := ((μ : Measure (Continuation 0)) S).toReal
    let V := (flowOfMeasure q (μ : Measure (Continuation 0))).toDistN hq0 hq1
    let P := (flowOfMeasure q (retainedLaw μ S : Measure (Continuation 0))).toDistN hq0 hq1
    (∀ t : ℕ, 0 ≤ V.p t - w * P.p t ∧ V.p t - w * P.p t ≤ 1 - w) ∧
      (∀ N : ℕ, 0 ≤ V.surv N - w * P.surv N ∧ V.surv N - w * P.surv N ≤ 1 - w) := by
  intro w V P
  let F := flowOfMeasure q (μ : Measure (Continuation 0))
  let R := flowOfMeasure q (retainedLaw μ S : Measure (Continuation 0))
  have hEdges (i j : ℕ) : w * R.pi i j ≤ F.pi i j := by
    change w * ((retainedLaw μ S : Measure (Continuation 0)) (traverses i j)).toReal ≤
      ((μ : Measure (Continuation 0)) (traverses i j)).toReal
    rw [retainedLaw_weighted_apply μ hS]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
  have hP0 (t : ℕ) : w * P.p t ≤ V.p t := by
    change w * (∑ i ∈ Finset.range t, R.pi i t * edgeWeight q i t) ≤
      ∑ i ∈ Finset.range t, F.pi i t * edgeWeight q i t
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hEdges i t) (edgeWeight_pos hq0 hq1 (Finset.mem_range.mp hi)).le)
  let d (t : ℕ) := V.p t - w * P.p t
  have hd0 (t : ℕ) : 0 ≤ d t := sub_nonneg.mpr (hP0 t)
  have hd : HasSum d (1 - w) := by
    simpa only [mul_one, d] using V.hasSum_one.sub (P.hasSum_one.mul_left w)
  refine ⟨fun t => ⟨hd0 t, ?_⟩, fun N => ?_⟩
  · rw [← hd.tsum_eq]
    exact hd.summable.le_tsum t (fun k _ => hd0 k)
  · have hTail : HasSum (fun k => d (k + (N + 1))) (V.surv N - w * P.surv N) :=
      (V.surv_hasSum N).sub ((P.surv_hasSum N).mul_left w)
    have hSub := (hasSum_nat_add_iff' (N + 1)).mpr hd
    rw [hTail.unique hSub]
    have hPrefix : 0 ≤ ∑ k ∈ Finset.range (N + 1), d k := Finset.sum_nonneg (fun k _ => hd0 k)
    refine ⟨?_, sub_le_self _ hPrefix⟩
    rw [← hSub.tsum_eq]
    exact tsum_nonneg (fun k => hd0 (k + (N + 1)))

end Continuation

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``Continuation.retainedLaw_weighted_apply, ``Continuation.retainedLaw_output_perturbation] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
