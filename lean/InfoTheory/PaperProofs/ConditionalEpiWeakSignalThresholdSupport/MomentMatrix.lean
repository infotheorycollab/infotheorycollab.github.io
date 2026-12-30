import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.WeakMatrix
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.EntropyPower
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.MatrixCR
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory Real Filter
open scoped ENNReal Topology

namespace Reverse
open scoped RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

open scoped ContDiff
open CR
variable [MeasurableSpace E] [BorelSpace E] {Q : Measure E} [IsProbabilityMeasure Q]
  {b F : E → E}

open Weak

theorem moment_pair {P : Measure E} [IsProbabilityMeasure P] {C : E →L[ℝ] E}
    (h : Moments P C) (v w : E) :
    (∫ x, ⟪v,x⟫ * ⟪w,x⟫ ∂P) = ⟪v,C w⟫ := by
  let L := innerSL ℝ v
  have ht : C.toLinearMap.comp (L.smulRight w).toLinearMap =
      L.toLinearMap.smulRight (C w) := by
    ext x
    simp
  have hi := h (L.smulRight w)
  rw [ht,LinearMap.trace_smulRight] at hi
  refine Eq.trans (integral_congr_ae ?_) hi
  filter_upwards with x
  change ⟪v,x⟫ * ⟪w,x⟫ = ⟪⟪v,x⟫ • w,x⟫
  rw [real_inner_smul_left]

theorem moment_pos {P : Measure E} [IsProbabilityMeasure P] {C : E →L[ℝ] E}
    (h : Moments P C) : C.toLinearMap.IsPositive := by
  constructor
  · intro x y
    change ⟪C x,y⟫ = ⟪x,C y⟫
    rw [real_inner_comm,← moment_pair h,← moment_pair h]
    simp_rw [mul_comm (⟪y,_⟫)]
  intro x
  change 0 ≤ ⟪C x,x⟫
  rw [real_inner_comm,← h.project]
  exact integral_nonneg fun _ => sq_nonneg _

theorem info_pos (h : Score Q b) (hq : finiteLaw Q) {v : E} (hv : v ≠ 0) :
    0 < info Q b v := by
  by_contra! hh
  let t := (second Q v 0 + 1) / (2 * ⟪v,v⟫)
  have ht : info Q b (t • v) = t^2 * info Q b v := by
    unfold info
    simp_rw [real_inner_smul_left,mul_pow,integral_const_mul]
  have hp := real_inner_self_pos.mpr hv
  have he : 2 * (t * ⟪v,v⟫) = second Q v 0 + 1 := by
    unfold t
    field_simp
  have hl := score_bound h hq.2 0 (t • v) v
  rw [real_inner_smul_right,he,ht] at hl
  linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hh]

theorem fisherMatrix.positive {J : E →ₗ[ℝ] E} (hj : fisherMatrix Q J)
    (hq : finiteLaw Q) : J.IsPositive ∧ ∀ v : E, v ≠ 0 → 0 < ⟪v,J v⟫ := by
  obtain ⟨b,h,hb⟩ := hj
  have : IsProbabilityMeasure (Q.map b) :=
    (Measure.isProbabilityMeasure_map_iff h.measurable.aemeasurable).mpr inferInstance
  refine ⟨moment_pos hb,fun v hv => ?_⟩
  have he := hb.project v
  have hf : Continuous (fun w : E => ⟪v,w⟫ ^ 2) := (innerSL ℝ v).continuous.pow 2
  rw [integral_map h.measurable.aemeasurable hf.aestronglyMeasurable] at he
  exact (info_pos h hq hv).trans_eq he

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.moment_pair, ``Reverse.moment_pos, ``Reverse.info_pos, ``Reverse.fisherMatrix.positive] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
