import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.EntropyMap
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.InverseRoot
import Mathlib.MeasureTheory.Group.Convolution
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

variable [MeasurableSpace E] [BorelSpace E] {P Q : Measure E}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
open Weak Ent

def finiteLaw (Q : Measure E) := Regular volume Q ∧ Integrable (fun x => ‖x‖^2) Q

def power (Q : Measure E) := 1/(2*π*exp 1) * exp (2/(finrank ℝ E : ℝ) * diffEntropy volume Q)

theorem power_pos (Q : Measure E) : 0 < power Q := by unfold power; positivity

theorem snd_one (P Q : Measure E) : (signal P Q 1).snd = Q ∗ P := by
  rw [signal,Measure.snd,Measure.map_map measurable_snd channel_meas,Measure.conv]
  simp [Function.comp_def,channel]

theorem finiteLaw.conv (hq : finiteLaw Q) (hp : finiteLaw P) : finiteLaw (Q ∗ P) := by
  rw [← snd_one]
  exact ⟨(noise_identity hq.1 hq.2 hp.2 1).1,(output_moment hq.2 hp.2 1).1⟩

theorem finiteLaw.linear (hq : finiteLaw Q) (A : E ≃ₗ[ℝ] E) : finiteLaw (Q.map A) := by
  let L := A.toContinuousLinearEquiv.toContinuousLinearMap
  have hm : Measurable A := L.continuous.measurable
  refine ⟨(linear_entropy hq.1 A).1,(integrable_map_measure
    (measurable_id.norm.pow_const 2).aestronglyMeasurable hm.aemeasurable).mpr ?_⟩
  refine (hq.2.const_mul (‖L‖^2)).mono' (hm.norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with x
  change ‖‖L x‖^2‖ ≤ ‖L‖^2 * ‖x‖^2
  rw [Real.norm_of_nonneg (sq_nonneg _),← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm x) _

theorem map_sum (A : E ≃ₗ[ℝ] E) (Q P : Measure E) [SFinite P] :
    (Q ∗ P).map A = Q.map A ∗ P.map A :=
  Measure.map_conv_addMonoidHom A.toLinearMap.toAddMonoidHom
    A.toContinuousLinearEquiv.continuous.measurable

theorem power_linear (hq : finiteLaw Q) (A : E ≃ₗ[ℝ] E) :
    power (Q.map A) = power Q * |A.toLinearMap.det| ^ (2 / (finrank ℝ E : ℝ)) := by
  have hd : A.toLinearMap.det ≠ 0 := A.isUnit_det'.ne_zero
  unfold power
  rw [(linear_entropy hq.1 A).2,mul_add,exp_add,Real.rpow_def_of_pos (abs_pos.mpr hd)]
  ring_nf

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.power_pos, ``Reverse.snd_one, ``Reverse.finiteLaw.conv, ``Reverse.finiteLaw.linear, ``Reverse.map_sum, ``Reverse.power_linear] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
