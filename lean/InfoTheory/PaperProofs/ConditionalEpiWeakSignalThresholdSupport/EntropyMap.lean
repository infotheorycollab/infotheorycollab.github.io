import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.NoiseIdentity
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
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
theorem entropy_map (h : Regular volume Q) {f : E → E} (hf : MeasurableEmbedding f)
    {c : ℝ} (hc : 0 < c) (hv : Measure.map f volume = ENNReal.ofReal c • volume) :
    Regular volume (Q.map f) ∧ diffEntropy volume (Q.map f) = diffEntropy volume Q - log c := by
  have : IsProbabilityMeasure (Q.map f) := (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).mpr inferInstance
  have ha : Q.map f ≪ volume := by
    have hh := h.1.map hf.measurable
    rw [hv] at hh
    exact hh.trans (Measure.AbsolutelyContinuous.rfl.smul_left _)
  have hr := hf.rnDeriv_map Q volume
  have hs := llr_smul_right ha (ENNReal.ofReal c) (by positivity) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hc.le,← hv] at hs
  have he : (fun x => llr (Q.map f) volume (f x)) =ᵐ[Q] fun x => llr Q volume x + log c := by
    filter_upwards [h.1.ae_le hr,ae_of_ae_map hf.measurable.aemeasurable hs] with x hx hy
    apply sub_eq_iff_eq_add.mp
    rw [← hy]
    simp only [llr_def,hx]
  have hm := (measurable_llr (Q.map f) volume).aestronglyMeasurable (μ := Q.map f)
  refine ⟨⟨ha,(integrable_map_measure hm hf.measurable.aemeasurable).mpr
    ((h.2.add (integrable_const _)).congr he.symm)⟩,?_⟩
  rw [diffEntropy,diffEntropy,integral_map hf.measurable.aemeasurable hm,
    integral_congr_ae he,integral_add h.2 (integrable_const _),integral_const]
  simp
  <;> ring

theorem linear_entropy (h : Regular volume Q) (A : E ≃ₗ[ℝ] E) :
    Regular volume (Q.map A) ∧ diffEntropy volume (Q.map A) =
      diffEntropy volume Q + log |A.toLinearMap.det| := by
  have hd : A.toLinearMap.det ≠ 0 := A.isUnit_det'.ne_zero
  have hf : MeasurableEmbedding A :=
    A.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hh := entropy_map h hf (abs_pos.mpr (inv_ne_zero hd))
    (Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd)
  simpa [abs_inv,log_inv,sub_neg_eq_add] using hh

end Ent

open Lean in
run_cmd do
  for n in #[``Ent.entropy_map, ``Ent.linear_entropy] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
