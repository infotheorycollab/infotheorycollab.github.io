import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Integrated
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.TraceTest
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.ScaledSignal
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.PowerProduct
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Interpolate
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.PowerTail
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

variable (Q : Measure E) [IsProbabilityMeasure Q] {p : ℝ}

def rateK (p B D H : ℝ) :=
  2*D*(2*B)^(p-2) + 4 * coeff p D H + (2:ℝ)^p * exp 1 / 3 * B^p

theorem rate_joint (hp : 2 < p) (hp' : p ≤ 3) (he : 0 < ε) (hb' : 0 < B)
    (h : Integrable (fun w => ‖w‖^2) P) (hm : Integrable (fun w => ‖w‖^p) P)
    (hc : Moments P C) (hz : (∫ w, w ∂P) = 0)
    (hf : Differentiable ℝ φ) (hg : Differentiable ℝ (fderiv ℝ φ))
    (hb : ∀ z, ‖φ z‖ ≤ B) (hd : ∀ z, ‖fderiv ℝ φ z‖ ≤ D)
    (hh : ∀ z, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ H) :
    ε^2 * ((∫ u, CR.traceTerm C φ u ∂Q) -
      (D*(2*B)^(p-2) + 2 * coeff p D H) * ε^(p-2) * moment P p) ≤
    ∫ x, probe P (2*ε*B)⁻¹ ε φ x ∂signal P Q ε := by
  have hD := (norm_nonneg _).trans (hd 0)
  have hH := (norm_nonneg (fderiv ℝ (fderiv ℝ φ) 0)).trans (hh 0)
  have hj := joint_lower Q h hc hz (by positivity : 0 ≤ (2*ε*B)⁻¹) he.le hf hb hd
    (trace_integrable Q C hg hd) ((mixed_int hm).const_mul (coeff p D H * ε^(p-1)))
    (fractional_error hp hp' he.le hf hg hd hh h)
  rw [integral_const_mul,← mul_assoc ε,mul_left_comm ε, (rate_scale he hb' p).1] at hj
  have ht := mul_le_mul_of_nonneg_left (tail_estimate hp he hb' h hm)
    (by positivity : 0 ≤ ε^2 * D)
  have hi := mul_le_mul_of_nonneg_left (mixed_average (by linarith : 1 ≤ p) h hm)
    (by unfold coeff; positivity : 0 ≤ coeff p D H * ε^2 * ε^(p-2))
  linarith only [hj,ht,hi]

theorem rate_centered (hp : 2 < p) (hp' : p ≤ 3) (he : 0 < ε) (hb' : 0 < B)
    (h : Integrable (fun w => ‖w‖^2) P) (hm : Integrable (fun w => ‖w‖^p) P)
    (hc : Moments P C) (hz : (∫ w, w ∂P) = 0)
    (hf : Differentiable ℝ φ) (hg : Differentiable ℝ (fderiv ℝ φ))
    (hb : ∀ z, ‖φ z‖ ≤ B) (hd : ∀ z, ‖fderiv ℝ φ z‖ ≤ D)
    (hh : ∀ z, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ H) :
    ENNReal.ofReal (ε^2/2 * (CR.objective Q C φ - rateK p B D H * moment P p * ε^(p-2)
      - 2*B*D*‖C‖*√(LinearMap.trace ℝ E C.toLinearMap)*ε)) ≤ pairInfo (signal P Q ε) := by
  have hj := rate_joint Q hp hp' he hb' h hm hc hz hf hg hb hd hh
  have ho := output_upper Q h hc he.le hf hb hd
  refine (ENNReal.ofReal_le_ofReal ?_).trans (power_information (signal P Q ε)
    (signal_fst P Q) (by linarith : 1 ≤ p) hp' (by positivity) he.le
    (unit_probe he hb') hf.continuous.measurable hb h hm hc)
  rw [objective_eq Q C hf hg hb hd,(rate_scale he hb' p).2]
  unfold rateK
  linarith only [hj,mul_le_mul_of_nonneg_left ho (sq_nonneg ε)]

theorem explicit_rate (hp : 2 < p) (hp' : p ≤ 3) (he : 0 < ε) (hb' : 0 < B)
    (h : Integrable (fun w => ‖w‖^2) P) (hm : Integrable (fun w => ‖w‖^p) (center P))
    (hc : Moments (center P) C)
    (hf : Differentiable ℝ φ) (hg : Differentiable ℝ (fderiv ℝ φ))
    (hb : ∀ z, ‖φ z‖ ≤ B) (hd : ∀ z, ‖fderiv ℝ φ z‖ ≤ D)
    (hh : ∀ z, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ H) :
    ENNReal.ofReal (CR.objective Q C φ - rateK p B D H * moment (center P) p * ε^(p-2)
      - 2*B*D*‖C‖*√(LinearMap.trace ℝ E C.toLinearMap)*ε) ≤ scaled P Q ε :=
  scale_up Q he ((rate_centered Q hp hp' he hb' (center_second P h) hm hc
    (mean_zero P h) hf hg hb hd hh).trans (center_signal P Q ε))

end Weak

open Lean in
run_cmd do
  for n in #[``Weak.rate_joint, ``Weak.rate_centered, ``Weak.explicit_rate] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
