import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Integrated
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.TraceTest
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

variable (Q : Measure E) [IsProbabilityMeasure Q]

theorem remainder_control (hr : 0 ≤ R) (he : 0 ≤ ε)
    (hf : Differentiable ℝ φ) (hg : Differentiable ℝ (fderiv ℝ φ))
    (hh : ∀ x, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ H) (u w : E) :
    ‖⟪rem φ u (ε • w),psi P R w⟫‖ ≤ (ε^2 * R * H) * ‖w‖^2 := by
  refine (proj_bound P hr _ w).trans ?_
  have ht := quadratic_rem hf hg hh u (ε • w)
  rw [norm_smul,Real.norm_of_nonneg he] at ht
  exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 2*R)).trans_eq (by ring)

def penalty (P : Measure E) (C : E →L[ℝ] E) (B D H R ε : ℝ) :=
  2*D*tail P R + ε * (2*R*H*LinearMap.trace ℝ E C.toLinearMap +
    2*B*D*‖C‖*√(LinearMap.trace ℝ E C.toLinearMap)) +
    2*exp (2*ε*R*B)/3 * ε * R * B^3 * ‖C‖

/-- The finite estimate expressed without division, so that it also
applies to a zero signal and to infinite mutual information. -/
theorem finite_signal (h : Integrable (fun w => ‖w‖^2) P) (hc : Moments P C)
    (hz : (∫ w, w ∂P) = 0) (hr : 0 ≤ R) (he : 0 ≤ ε)
    (hf : Differentiable ℝ φ) (hg : Differentiable ℝ (fderiv ℝ φ))
    (hb : ∀ z, ‖φ z‖ ≤ B) (hd : ∀ z, ‖fderiv ℝ φ z‖ ≤ D)
    (hh : ∀ x, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ H) :
    ENNReal.ofReal (ε^2 / 2 * (CR.objective Q C φ - penalty P C B D H R ε)) ≤
      pairInfo (signal P Q ε) := by
  have hj := joint_lower Q h hc hz hr he hf hb hd (trace_integrable Q C hg hd)
    (h.const_mul (ε^2 * R * H)) (remainder_control hr he hf hg hh)
  rw [integral_const_mul,hc.total] at hj
  have ho := output_upper Q h hc he hf hb hd
  refine (ENNReal.ofReal_le_ofReal ?_).trans (information_cost P (signal P Q ε)
    (signal_fst P Q) hr he hf.continuous.measurable hb h C hc.project)
  rw [objective_eq Q C hf hg hb hd]
  unfold energy at ho
  unfold penalty energy
  linarith only [hj,mul_le_mul_of_nonneg_left ho (sq_nonneg ε)]

end Weak

open Lean in
run_cmd do
  for n in #[``Weak.remainder_control, ``Weak.finite_signal] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
