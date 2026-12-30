import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Signal
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open Set
namespace Rare
variable {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

def kernel (z : ℂ) (t : ℝ) := Complex.exp (-(z-t)^2/2)

theorem kernel_deriv (z : ℂ) (t : ℝ) :
    HasDerivAt (fun w => kernel w t) (-(z-t) * kernel z t) z := by
  have h := ((((hasDerivAt_id' z).sub_const (t:ℂ)).pow 2).neg.div_const 2).cexp
  convert h using 1
  · rfl
  simp [kernel]
  <;> ring

theorem kernel_norm {z : ℂ} {B : ℝ} (h : ‖z‖ ≤ B) (t : ℝ) :
    ‖kernel z t‖ ≤ exp (B^2) := by
  rw [kernel,Complex.norm_exp,Real.exp_le_exp]
  have hu : |z.im| ≤ B := (Complex.abs_im_le_norm z).trans h
  have hp := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hp
  rw [sq (z-(t:ℂ)), div_eq_mul_inv]
  simp [Complex.mul_re]
  <;> nlinarith [sq_nonneg (z.re-t),sq_nonneg B]

theorem kernel_diff (hi : Integrable (fun t => ‖t‖) P) :
    Differentiable ℂ (fun z => ∫ t, kernel z t ∂P) := by
  intro z
  let B := ‖z‖ + 1
  have hz : ‖z‖ ≤ B := le_add_of_nonneg_right zero_le_one
  have hb : Integrable (fun t => (B + ‖t‖) * exp (B^2)) P :=
    ((integrable_const B).add hi).mul_const _
  have hm (w : ℂ) : AEStronglyMeasurable (kernel w) P :=
    (show Continuous (kernel w) by unfold kernel;fun_prop).aestronglyMeasurable
  have hi' := (integrable_const (exp (B^2))).mono' (hm z)
    (Eventually.of_forall (kernel_norm hz))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := kernel) (F' := fun w t => -(w-t) * kernel w t)
    (s := {w : ℂ | ‖w‖ < B}) (continuous_norm.continuousAt.preimage_mem_nhds
      (gt_mem_nhds (by unfold B;linarith : ‖z‖ < B)))
    (Eventually.of_forall hm) hi' (by unfold kernel;fun_prop) ?_ hb
    (Eventually.of_forall fun t w _ => kernel_deriv w t)).2.differentiableAt
  filter_upwards with t w hw
  have hl : ‖w‖ ≤ B := le_of_lt hw
  rw [norm_mul,norm_neg]
  exact mul_le_mul ((norm_sub_le _ _).trans (by rw [Complex.norm_real];gcongr))
    (kernel_norm hl t) (norm_nonneg _) (by unfold B;positivity)

end Rare

open Lean in
run_cmd do
  for n in #[``Rare.kernel_deriv, ``Rare.kernel_norm, ``Rare.kernel_diff] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
