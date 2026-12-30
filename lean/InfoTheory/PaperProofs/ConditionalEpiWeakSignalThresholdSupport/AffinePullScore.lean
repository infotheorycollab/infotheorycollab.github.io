import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.WeakScore
import Mathlib.Analysis.InnerProductSpace.Adjoint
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


open scoped ContDiff
open ContinuousLinearMap

theorem pull_score_affine (R : E ≃L[ℝ] E) (a : E) {b : E → E}
    (h : CR.Score (Q.map (fun x => R (x-a))) b) :
    CR.Score Q (fun x => R.toContinuousLinearMap.adjoint (b (R (x-a)))) := by
  let F := (Homeomorph.addRight (-a)).trans R.toHomeomorph
  let L := R.toContinuousLinearMap
  let K := R.symm.toContinuousLinearMap
  have hF : (F : E → E) = fun x => R (x-a) := by
    funext x
    change R (x + -a) = R (x-a)
    rw [sub_eq_add_neg]
  have hF' : (F.symm : E → E) = fun z => K z+a := by
    funext z
    change R.symm z + -(-a) = R.symm z+a
    rw [neg_neg]
  have hm : Measurable (fun x => R (x-a)) :=
    R.continuous.measurable.comp (measurable_id.sub measurable_const)
  have hme : MeasurableEmbedding (fun x => R (x-a)) :=
    hF ▸ F.toMeasurableEquiv.measurableEmbedding
  have hb := h.measurable
  have hZ : Integrable (fun x => ‖b (R (x-a))‖^2) Q :=
    (integrable_map_measure (hb.norm.pow_const 2).aestronglyMeasurable hm.aemeasurable).mp h.finite
  refine ⟨L.adjoint.continuous.measurable.comp (hb.comp hm),?_,?_⟩
  · refine (hZ.const_mul (‖L.adjoint‖^2)).mono'
      ((L.adjoint.continuous.measurable.comp (hb.comp hm)).norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _),← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (L.adjoint.le_opNorm _) 2
  intro g hg hs v
  let G := g ∘ F.symm
  have hG : ContDiff ℝ ∞ G := by
    unfold G
    rw [hF']
    exact hg.comp (K.contDiff.add contDiff_const)
  have hS : HasCompactSupport G := hs.comp_homeomorph F.symm
  have hI := h.parts G hG hS (R v)
  rw [hme.integral_map,hme.integral_map] at hI
  have hGF (x : E) : G (R (x-a)) = g x := by
    unfold G
    rw [← congrFun hF x,Function.comp_apply,F.symm_apply_apply]
  have hGd (x : E) : fderiv ℝ G (R (x-a)) (R v) = fderiv ℝ g x v := by
    have hK : HasFDerivAt (F.symm : E → E) K (R (x-a)) := by
      rw [hF']
      exact K.hasFDerivAt.add_const a
    have hd := ((hg.differentiable (by simp) (F.symm (R (x-a)))).hasFDerivAt.comp _ hK).fderiv
    change fderiv ℝ G (R (x-a)) = _ at hd
    rw [hd,ContinuousLinearMap.comp_apply]
    change fderiv ℝ g (F.symm (R (x-a))) (R.symm (R v)) = _
    rw [← congrFun hF x,F.symm_apply_apply,R.symm_apply_apply]
  calc
    _ = ∫ x, fderiv ℝ G (R (x-a)) (R v) ∂Q :=
      integral_congr_ae (Eventually.of_forall fun x => (hGd x).symm)
    _ = _ := hI
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun x => by
      show G (R (x-a)) * ⟪R v,b (R (x-a))⟫ =
        g x * ⟪v,ContinuousLinearMap.adjoint (R : E →L[ℝ] E) (b (R (x-a)))⟫
      rw [hGF,ContinuousLinearMap.adjoint_inner_right]
      try rfl)

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.pull_score_affine] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
