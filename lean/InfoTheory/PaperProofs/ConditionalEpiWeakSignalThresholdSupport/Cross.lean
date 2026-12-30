import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Moments
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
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

def lost (R : ℝ) (w : E) : ℝ := if ‖w‖ ≤ R then 0 else ‖w‖^2

def tail (R : ℝ) := ∫ w, lost R w ∂P

variable {P} {C : E →L[ℝ] E} {D : ℝ}

theorem lost_int (h : Integrable (fun w => ‖w‖^2) P) (R : ℝ) : Integrable (lost R) P := by
  have hm : Measurable (lost R : E → ℝ) :=
    Measurable.ite (measurableSet_le measurable_id.norm measurable_const) measurable_const
      (measurable_id.norm.pow_const 2)
  refine h.mono' hm.aestronglyMeasurable ?_
  filter_upwards with w
  unfold lost
  split <;> simp [Real.norm_of_nonneg (sq_nonneg _),sq_nonneg]

theorem bilinear_bound (A : E →L[ℝ] E) (hA : ‖A‖ ≤ D) (w : E) :
    ‖⟪A w,w⟫‖ ≤ D * ‖w‖^2 := by
  calc
    _ ≤ ‖A w‖ * ‖w‖ := norm_inner_le_norm _ _
    _ ≤ (D * ‖w‖) * ‖w‖ := mul_le_mul_of_nonneg_right
      ((A.le_opNorm w).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

theorem full_int (h : Integrable (fun w => ‖w‖^2) P) (A : E →L[ℝ] E) :
    Integrable (fun w => ⟪A w,w⟫) P :=
  (h.const_mul ‖A‖).mono' (A.continuous.inner continuous_id).aestronglyMeasurable
    (Eventually.of_forall (bilinear_bound A le_rfl))

theorem cross_int (h : Integrable (fun w => ‖w‖^2) P) (hr : 0 ≤ R) (A : E →L[ℝ] E) :
    Integrable (fun w => ⟪A w,psi P R w⟫) P := by
  refine ((A.integrable_comp (first_moment h)).norm.mul_const (2*R)).mono'
    (A.continuous.measurable.inner (measurable_psi P)).aestronglyMeasurable ?_
  exact Eventually.of_forall fun w => proj_bound P hr (A w) w

theorem cross_lower (h : Integrable (fun w => ‖w‖^2) P) (hc : Moments P C)
    (hz : (∫ w, w ∂P) = 0) (hr : 0 ≤ R) (A : E →L[ℝ] E) (hA : ‖A‖ ≤ D) :
    LinearMap.trace ℝ E (C.toLinearMap.comp A.toLinearMap) - D * tail P R ≤
    ∫ w, ⟪A w,psi P R w⟫ ∂P := by
  let v := ∫ w, clip R w ∂P
  have hi : Integrable (fun w => ⟪v,A w⟫) P := (A.integrable_comp (first_moment h)).const_inner v
  have hh := (lost_int h R).const_mul D
  have hl : (fun w => ⟪A w,w⟫ - D * lost R w - ⟪v,A w⟫) ≤
      (fun w => ⟪A w,psi P R w⟫) := by
    intro w
    dsimp only
    rw [psi,inner_sub_right,real_inner_comm v]
    apply sub_le_sub_right
    unfold lost clip
    split
    · simp
    rw [inner_zero_right,sub_nonpos]
    exact (le_abs_self _).trans (bilinear_bound A hA w)
  have hg : Integrable (fun w => ⟪A w,w⟫ - D * lost R w) P := (full_int h A).sub hh
  have hm := integral_mono (hg.sub hi) (cross_int h hr A) hl
  simp only [Pi.sub_apply] at hm
  rw [integral_sub hg hi,integral_sub (full_int h A) hh,
    integral_const_mul,hc A,integral_inner (A.integrable_comp (first_moment h)),
    A.integral_comp_comm (first_moment h),hz,map_zero,inner_zero_right,sub_zero] at hm
  exact hm

end Weak

open Lean in
run_cmd do
  for n in #[``Weak.lost_int, ``Weak.bilinear_bound, ``Weak.full_int, ``Weak.cross_int, ``Weak.cross_lower] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
