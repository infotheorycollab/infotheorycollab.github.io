import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.VariableSignal
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.EntropyContinuity
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open scoped RealInnerProductSpace
namespace Weak
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable (P : Measure E) [IsProbabilityMeasure P] {R : ℝ}
open scoped InnerProductSpace
open ContinuousLinearMap

theorem mapped_second (h : Integrable (fun x => ‖x‖^2) P) (T : E →L[ℝ] E) :
    Integrable (fun x => ‖x‖^2) (P.map T) := by
  have hm : Measurable (fun x : E => ‖x‖^2) := measurable_id.norm.pow_const 2
  apply (integrable_map_measure hm.aestronglyMeasurable T.continuous.measurable.aemeasurable).mpr
  refine (h.const_mul (‖T‖^2)).mono' (hm.comp T.continuous.measurable).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Function.comp_apply,Real.norm_of_nonneg (sq_nonneg _),← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm x) 2

theorem center_map (h : Integrable (fun x => ‖x‖^2) P) (T : E →L[ℝ] E) :
    center (P.map T) = (center P).map T := by
  have ht := T.continuous.measurable
  have hm : (∫ x, x ∂P.map T) = T (∫ x, x ∂P) := by
    have hid : AEStronglyMeasurable (fun x : E => x) (P.map T) := aestronglyMeasurable_id
    rw [integral_map ht.aemeasurable hid]
    exact T.integral_comp_comm (first_moment h)
  let a := ∫ x, x ∂P
  have hf (b : E) : Measurable (fun x => x-b) := measurable_id.sub measurable_const
  simp only [center,hm]
  change (P.map T).map (fun x => x - T a) = (P.map (fun x => x-a)).map T
  rw [Measure.map_map (hf (T a)) ht, Measure.map_map ht (hf a)]
  congr 1
  ext x
  simp [Function.comp_def,map_sub]

def pushedCov (T C : E →L[ℝ] E) := T.comp (C.comp T.adjoint)

theorem mapped_covariance {C : E →L[ℝ] E} (hc : Moments P C) (T : E →L[ℝ] E) :
    Moments (P.map T) (pushedCov T C) := by
  intro A
  let g : E → ℝ := fun x => ⟪A x,x⟫
  have hg : Continuous g := A.continuous.inner continuous_id
  change (∫ x, g x ∂P.map T) = _
  rw [integral_map T.continuous.measurable.aemeasurable hg.aestronglyMeasurable]
  have he (x : E) : g (T x) = ⟪(T.adjoint.comp (A.comp T)) x,x⟫ :=
    (T.adjoint_inner_left x (A (T x))).symm
  simp_rw [he]
  rw [hc (T.adjoint.comp (A.comp T))]
  change LinearMap.trace ℝ E (C.toLinearMap * (T.adjoint.toLinearMap *
    (A.toLinearMap * T.toLinearMap))) =
      LinearMap.trace ℝ E ((T.toLinearMap * (C.toLinearMap * T.adjoint.toLinearMap)) * A.toLinearMap)
  calc
    _ = LinearMap.trace ℝ E (((C.toLinearMap * T.adjoint.toLinearMap) *
        A.toLinearMap) * T.toLinearMap) := by simp only [mul_assoc]
    _ = LinearMap.trace ℝ E (T.toLinearMap * ((C.toLinearMap * T.adjoint.toLinearMap) *
        A.toLinearMap)) := LinearMap.trace_mul_comm ℝ _ _
    _ = _ := by simp only [mul_assoc]

theorem mapped_tail (h : Integrable (fun x => ‖x‖^2) P) {T : E →L[ℝ] E} (ht : ‖T‖ ≤ 1)
    (r : ℝ) : tail (P.map T) r ≤ tail P r := by
  unfold tail
  have hf : Measurable (lost r : E → ℝ) :=
    Measurable.ite (measurableSet_le measurable_id.norm measurable_const) measurable_const
      (measurable_id.norm.pow_const 2)
  rw [integral_map T.continuous.measurable.aemeasurable hf.aestronglyMeasurable]
  refine integral_mono ((integrable_map_measure hf.aestronglyMeasurable
    T.continuous.measurable.aemeasurable).mp (lost_int (mapped_second P h T) r)) (lost_int h r) ?_
  intro x
  have hn := (T.le_opNorm x).trans (by simpa using mul_le_mul_of_nonneg_right ht (norm_nonneg x))
  unfold lost
  by_cases hx : ‖x‖ ≤ r
  · simp [hx,hn.trans hx]
  rw [if_neg hx]
  dsimp only
  split
  · exact sq_nonneg _
  · exact pow_le_pow_left₀ (norm_nonneg _) hn 2

end Weak

open Lean in
run_cmd do
  for n in #[``Weak.mapped_second, ``Weak.center_map, ``Weak.mapped_covariance, ``Weak.mapped_tail] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
