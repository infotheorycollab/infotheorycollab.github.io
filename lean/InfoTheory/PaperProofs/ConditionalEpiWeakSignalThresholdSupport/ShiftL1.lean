import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Signal
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Group.Prod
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

variable [V.IsAddHaarMeasure]

theorem shift_l1 {f : E → ℝ} (hf : Integrable f V) :
    Tendsto (fun a : E => ∫ z, ‖f (z-a) - f z‖ ∂V) (𝓝 0) (𝓝 0) := by
  let g (a : E) : C(E,E) := ⟨fun z => z-a,continuous_id.sub continuous_const⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous (fun x : E × E => x.2 - x.1)
    fun_prop)
  have hm (a : E) : MeasurePreserving (g a) V V := by
    simpa [g,sub_eq_add_neg] using measurePreserving_add_right V (-a)
  let v := hf.toL1 f
  have hc : Continuous (fun a => Lp.compMeasurePreserving (g a) (hm a) v) :=
    (continuous_const (y := v)).compMeasurePreservingLp hg hm (by simp)
  have he (a : E) : (∫ z, ‖f (z-a) - f z‖ ∂V) =
      ‖Lp.compMeasurePreserving (g a) (hm a) v - v‖ := by
    have hi : Integrable (fun z => f (z-a)) V :=
      memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hf).comp_measurePreserving (hm a))
    have hj : Integrable (fun z => f (z-a) - f z) V := hi.sub hf
    rw [integral_norm_eq_lintegral_eNorm hj.aestronglyMeasurable]
    exact (Integrable.norm_toL1_eq_lintegral_eNorm _ (hi.sub hf)).symm
  have hz : Lp.compMeasurePreserving (g 0) (hm 0) v = v := by
    have h0 := he 0
    rw [show (∫ z, ‖f (z-(0:E)) - f z‖ ∂V) = 0 by simp] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp h0.symm)
  simp_rw [he]
  simpa [hz] using ((hc.sub (continuous_const (y := v))).norm.tendsto 0)

end Ent

open Lean in
run_cmd do
  for n in #[``Ent.shift_l1] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
