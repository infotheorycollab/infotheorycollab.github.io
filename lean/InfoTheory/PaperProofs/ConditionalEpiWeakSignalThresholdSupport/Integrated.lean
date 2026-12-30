import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.JointSlice
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Perturb
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Signal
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

theorem joint_lower (h : Integrable (fun w => ‖w‖^2) P) (hc : Moments P C)
    (hz : (∫ w, w ∂P) = 0) (hr : 0 ≤ R) (he : 0 ≤ ε)
    (hf : Differentiable ℝ φ) (hb : ∀ z, ‖φ z‖ ≤ B) (hd : ∀ z, ‖fderiv ℝ φ z‖ ≤ D)
    (ht : Integrable (CR.traceTerm C φ) Q)
    {e : E → ℝ} (hi : Integrable e P)
    (herr : ∀ u w, ‖⟪rem φ u (ε • w),psi P R w⟫‖ ≤ e w) :
    ε^2 * ((∫ u, CR.traceTerm C φ u ∂Q) - D * tail P R) - ε * (∫ w, e w ∂P) ≤
    ∫ x, probe P R ε φ x ∂signal P Q ε := by
  have hp := hf.continuous.measurable
  obtain ⟨hj,ha⟩ := average P Q (probe_meas P hp)
    (probe_int P (signal P Q ε) hr he hp hb)
  have hs : Integrable (fun u => CR.traceTerm C φ u - D * tail P R) Q :=
    ht.sub (integrable_const _)
  have hm := integral_mono ((hs.const_mul (ε^2)).sub (integrable_const (ε * (∫ w, e w ∂P)))) hj
    (fun u => slice_estimate h hc hz hr he u hf hb hd hi (herr u))
  rw [ha]
  simp only [Pi.sub_apply] at hm
  rw [integral_sub (hs.const_mul (ε^2)) (integrable_const _),integral_const_mul,
    integral_sub ht (integrable_const _)] at hm
  simpa using hm

theorem output_upper (h : Integrable (fun w => ‖w‖^2) P) (hc : Moments P C)
    (he : 0 ≤ ε) (hf : Differentiable ℝ φ)
    (hb : ∀ z, ‖φ z‖ ≤ B) (hd : ∀ z, ‖fderiv ℝ φ z‖ ≤ D) :
    (∫ z, energy C φ z ∂(signal P Q ε).snd) ≤ (∫ u, energy C φ u ∂Q) +
      2 * ε * B * D * ‖C‖ * √(LinearMap.trace ℝ E C.toLinearMap) := by
  have hp := hf.continuous.measurable
  obtain ⟨hj,ha⟩ := output_average P Q (energy_meas C hp)
    (energy_int (signal P Q ε).snd C hp hb)
  have hi := energy_int Q C hp hb
  let k := 2 * ε * B * D * ‖C‖ * √(LinearMap.trace ℝ E C.toLinearMap)
  have hm := integral_mono hj (hi.add (integrable_const k)) (energy_avg hc h hf hb hd he)
  rw [ha]
  simp only [Pi.add_apply] at hm
  rw [integral_add hi (integrable_const _)] at hm
  simpa [k] using hm

end Weak

open Lean in
run_cmd do
  for n in #[``Weak.joint_lower, ``Weak.output_upper] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
