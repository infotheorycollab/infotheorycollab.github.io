import Mathlib.MeasureTheory.Group.Integral
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.ShiftL1
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open scoped RealInnerProductSpace
namespace Ent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {V P Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

variable [V.IsAddHaarMeasure] {F : E → ℝ} {B : ℝ}

theorem shift_integrable {f : E → ℝ} (hf : Integrable f V) (a : E) :
    Integrable (fun z => f (z-a)) V := by
  have hm : MeasurePreserving (fun z => z-a) V V := by
    simpa [sub_eq_add_neg] using measurePreserving_add_right V (-a)
  exact memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hf).comp_measurePreserving hm)

theorem shift_pairing {f : E → ℝ} (hf : Integrable f V)
    (hm : Measurable F) (hb : ∀ z, |F z| ≤ B) (a : E) :
    ‖(∫ z, f z * F (z+a) ∂V) - ∫ z, f z * F z ∂V‖ ≤
      (∫ z, ‖f (z-a)-f z‖ ∂V) * B := by
  have he : (∫ z, f z * F (z+a) ∂V) = ∫ z, f (z-a) * F z ∂V := by
    simpa using (integral_sub_right_eq_self (μ := V) (fun z => f z * F (z+a)) a).symm
  have hb' : ∀ᵐ z ∂V, ‖F z‖ ≤ B := Eventually.of_forall hb
  have hi := shift_integrable hf a
  rw [he,← integral_sub (hi.mul_bdd hm.aestronglyMeasurable hb')
    (hf.mul_bdd hm.aestronglyMeasurable hb'),← integral_mul_const]
  refine norm_integral_le_of_norm_le ((hi.sub hf).norm.mul_const B) ?_
  filter_upwards with z
  rw [← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (hb z) (norm_nonneg _)

theorem shift_test (ha : P ≪ V) (hm : Measurable F) (hb : ∀ z, |F z| ≤ B) :
    Tendsto (fun a => ∫ z, F (z+a) ∂P) (𝓝 0) (𝓝 (∫ z, F z ∂P)) := by
  have hi : Integrable (fun z => (P.rnDeriv V z).toReal) V := Measure.integrable_toReal_rnDeriv
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun a => ?_)
    (show Tendsto (fun a => (∫ z, ‖(P.rnDeriv V (z-a)).toReal -
      (P.rnDeriv V z).toReal‖ ∂V) * B) (𝓝 0) (𝓝 0) by
        simpa using (shift_l1 hi).mul_const B)
  rw [← integral_toReal_rnDeriv_mul ha,← integral_toReal_rnDeriv_mul ha]
  exact shift_pairing hi hm hb a

end Ent

open Lean in
run_cmd do
  for n in #[``Ent.shift_integrable, ``Ent.shift_pairing, ``Ent.shift_test] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
