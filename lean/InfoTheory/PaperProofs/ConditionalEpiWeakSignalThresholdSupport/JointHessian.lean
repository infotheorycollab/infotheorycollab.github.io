import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.JointScore
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open scoped ContDiff RealInnerProductSpace
namespace Potential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Q : Measure E} [IsProbabilityMeasure Q]
  {V : E → ℝ} {v : E}

def hess (V : E → ℝ) (z : E × E) := slope (slope V z.2) z.2 z.1

theorem Law.hess_cont (h : Law V Q) : Continuous (hess V) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ V) := h.smooth.fderiv_right (by norm_num)
  have he : hess V = fun z => fderiv ℝ (fderiv ℝ V) z.1 z.2 z.2 := by
    ext z
    have hf := (ContinuousLinearMap.apply ℝ ℝ z.2).hasFDerivAt.comp z.1
      ((hd.differentiable (by simp)) z.1).hasFDerivAt
    exact (congrArg (fun A : E →L[ℝ] ℝ => A z.2) hf.fderiv).trans rfl
  rw [he]
  exact (((hd.continuous_fderiv (by simp)).comp continuous_fst).clm_apply
    continuous_snd).clm_apply continuous_snd

variable {P : Measure E} [IsProbabilityMeasure P] {A C : E →L[ℝ] E}

theorem Law.hess_int (h : Law V Q) (ha : Upper V A)
    (hi : Integrable (fun w => ‖w‖^2) P) :
    Integrable (hess V) (Q.prod P) ∧
    (∫ z, hess V z ∂Q.prod P) = ∫ z, lin V z ^ 2 ∂Q.prod P := by
  have hs := (h.lin_int ha hi).2.2
  have hu := (quad_int A hi).comp_snd Q
  have hd := fun w => h.directional (ha w).1 (ha w).2
  let D := fun z : E × E => quad A z.2 - hess V z
  have hm : Integrable D (Q.prod P) := by
    apply (integrable_prod_iff' (hu.1.sub h.hess_cont.aestronglyMeasurable)).mpr
    refine ⟨Eventually.of_forall fun w => (integrable_const (quad A w)).sub (hd w).2.2.1,?_⟩
    refine ((quad_int A hi).sub hs.integral_prod_right).congr (Eventually.of_forall fun w => ?_)
    have he (x : E) : ‖D (x,w)‖ = quad A w - hess V (x,w) :=
      Real.norm_of_nonneg (sub_nonneg.mpr ((ha w).2 x))
    change quad A w - (∫ x, lin V (x,w)^2 ∂Q) = ∫ x, ‖D (x,w)‖ ∂Q
    simp_rw [he]
    change _ = ∫ x, quad A w - slope (slope V w) w x ∂Q
    rw [integral_sub (integrable_const (quad A w)) (hd w).2.2.1,integral_const,probReal_univ,one_smul]
    exact congrArg (quad A w - ·) (hd w).2.2.2.2.1.symm
  have ht : Integrable (hess V) (Q.prod P) :=
    (hu.sub hm).congr (Eventually.of_forall fun z => sub_sub_cancel _ _)
  refine ⟨ht,?_⟩
  rw [integral_prod_symm _ ht,integral_prod_symm _ hs]
  exact integral_congr_ae (Eventually.of_forall fun w => (hd w).2.2.2.2.1)

theorem Law.hess_mean (h : Law V Q) (ha : Upper V A)
    (hi : Integrable (fun w => ‖w‖^2) P) (hc : Weak.Moments P C) :
    (∫ z, hess V z ∂Q.prod P) = ∫ x, ⟪C (gradV V x),gradV V x⟫ ∂Q := by
  rw [(h.hess_int ha hi).2,integral_prod _ (h.lin_int ha hi).2.2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change (∫ y, lin V (x,y) ^ 2 ∂P) = ⟪C (gradV V x),gradV V x⟫
  rw [real_inner_comm (gradV V x),← hc.project]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  change slope V w x ^ 2 = ⟪gradV V x,w⟫ ^ 2
  rw [real_inner_comm w,project]

end Potential

open Lean in
run_cmd do
  for n in #[``Potential.Law.hess_cont, ``Potential.Law.hess_int, ``Potential.Law.hess_mean] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
