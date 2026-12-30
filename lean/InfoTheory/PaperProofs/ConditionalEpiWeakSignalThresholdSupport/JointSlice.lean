import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Cross
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.TaylorField
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.ProductTest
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
variable {P} {C : E →L[ℝ] E} {φ : E → E} {B D H ε : ℝ}

theorem slice_estimate (h : Integrable (fun w => ‖w‖^2) P) (hc : Moments P C)
    (hz : (∫ w, w ∂P) = 0) (hr : 0 ≤ R) (he : 0 ≤ ε) (u : E)
    (hf : Differentiable ℝ φ) (hb : ∀ z, ‖φ z‖ ≤ B) (hd : ∀ z, ‖fderiv ℝ φ z‖ ≤ D)
    {e : E → ℝ} (hi : Integrable e P)
    (herr : ∀ w, ‖⟪rem φ u (ε • w),psi P R w⟫‖ ≤ e w) :
    ε^2 * (CR.traceTerm C φ u - D * tail P R) - ε * (∫ w, e w ∂P) ≤
    ∫ w, probe P R ε φ (w,u + ε • w) ∂P := by
  have ht : Integrable (fun w => probe P R ε φ (w,u + ε • w)) P := by
    have hm : Continuous (fun w : E => (w,u + ε • w)) := by fun_prop
    exact (integrable_const (2*ε*R*B)).mono'
      (((probe_meas P hf.continuous.measurable).comp hm.measurable).aestronglyMeasurable)
      (Eventually.of_forall fun w => probe_bound P hr he hb _)
  let A := fderiv ℝ φ u
  have h₀ : Integrable (fun w => ⟪φ u,psi P R w⟫) P :=
    (psi_integrable P hr).const_inner _
  have h₁ := (cross_int h hr A).const_mul (ε^2)
  have h₂ : Integrable (fun w => ε*⟪φ u,psi P R w⟫ + ε^2*⟪A w,psi P R w⟫) P :=
    (h₀.const_mul ε).add h₁
  have hl : (fun w => ε*⟪φ u,psi P R w⟫ + ε^2*⟪A w,psi P R w⟫ - ε*e w) ≤
      fun w => probe P R ε φ (w,u + ε • w) := by
    intro w
    have hw := (abs_le.mp (show |⟪rem φ u (ε • w),psi P R w⟫| ≤ e w from herr w)).1
    rw [rem,inner_sub_left,inner_sub_left,map_smul,real_inner_smul_left] at hw
    dsimp [probe,A]
    linarith only [mul_le_mul_of_nonneg_left hw he]
  have hm := integral_mono (h₂.sub (hi.const_mul ε)) ht hl
  simp only [Pi.sub_apply] at hm
  rw [integral_sub h₂ (hi.const_mul ε),integral_add (h₀.const_mul ε) h₁,
    integral_const_mul,integral_const_mul,integral_const_mul,projected P hr,mul_zero,zero_add] at hm
  exact le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left
    (cross_lower h hc hz hr A (hd u)) (sq_nonneg ε)) _) hm

end Weak

open Lean in
run_cmd do
  for n in #[``Weak.slice_estimate] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
