import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.WeakTrace
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.TraceTest
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Arithmetic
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

theorem energy_L2 {C : E →L[ℝ] E} (hf : Measurable F)
    (hi : Integrable (fun x => ‖F x‖^2) Q) : Integrable (energy C F) Q := by
  exact (hi.mul_const ‖C‖).mono' (energy_meas C hf).aestronglyMeasurable
    (Eventually.of_forall fun x => quadratic_bound C (le_refl ‖F x‖))

theorem test_loss (h : Score Q b) {C : E →L[ℝ] E} (hp : C.IsPositive)
    (hf : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    0 ≤ (∫ x, energy C b x ∂Q) - objective Q C F ∧
    (∫ x, energy C b x ∂Q) - objective Q C F ≤
      (∫ x, ‖b x - F x‖^2 ∂Q) * ‖C‖ := by
  have hb : MemLp b 2 Q :=
    (memLp_two_iff_integrable_sq_norm h.measurable.aestronglyMeasurable).mpr h.finite
  have hm := hb.sub (hf.continuous.memLp_of_hasCompactSupport hc)
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  obtain ⟨ht,hu,he⟩ := weak_trace h C hf hc
  obtain ⟨B,hB⟩ := hf.continuous.bounded_above_of_compact_support hc
  have hd := energy_int Q C hf.continuous.measurable hB
  have ha : (∫ x, energy C b x ∂Q) - objective Q C F = ∫ x, energy C (b-F) x ∂Q := by
    change (∫ x, energy C b x ∂Q) - (∫ x, 2 * traceTerm C F x - energy C F x ∂Q) = _
    have hj : Integrable (fun x => 2 * ⟪C (F x), b x⟫ - energy C F x) Q := (hu.const_mul 2).sub hd
    rw [integral_sub (ht.const_mul 2) hd,integral_const_mul,he,← integral_const_mul,
      ← integral_sub (hu.const_mul 2) hd,
      ← integral_sub (energy_L2 (C := C) h.measurable h.finite) hj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [energy,Pi.sub_apply,map_sub,inner_sub_left,inner_sub_right]
    rw [← hp.inner_left_eq_inner_right (F x) (b x),real_inner_comm (b x) (C (F x))]
    ring
  rw [ha,← integral_mul_const]
  refine ⟨integral_nonneg (fun x => by rw [energy,real_inner_comm];exact hp.2 ((b-F) x)),integral_mono
    (energy_L2 (h.measurable.sub hf.continuous.measurable) hi) (hi.mul_const _) ?_⟩
  intro x
  exact (le_abs_self _).trans (quadratic_bound C (le_refl ‖(b-F) x‖))

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.energy_L2, ``Reverse.test_loss] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
