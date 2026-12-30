import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.CenterSignal
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.JointScore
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
open Weak


open Potential

theorem mean_conv (hq : Integrable (fun x : E => ‖x‖^2) Q)
    (hp : Integrable (fun x : E => ‖x‖^2) P) :
    (∫ x, x ∂(Q ∗ P)) = (∫ x, x ∂Q) + ∫ y, y ∂P := by
  have hmeas : Measurable (fun x : E × E => x.1+x.2) :=
    measurable_fst.add measurable_snd
  have h₁ := integral_map (μ := Q.prod P) hmeas.aemeasurable
    (aestronglyMeasurable_id (μ := (Q.prod P).map (fun x : E × E => x.1+x.2)))
  simp only [id] at h₁
  rw [Measure.conv,h₁,
    integral_add ((first_moment hq).comp_fst P) ((first_moment hp).comp_snd Q),
    integral_fun_fst (μ := Q) (ν := P) (fun x : E => x),
    integral_fun_snd (μ := Q) (ν := P) (fun y : E => y)]
  simp

theorem center_conv (hq : Integrable (fun x : E => ‖x‖^2) Q)
    (hp : Integrable (fun x : E => ‖x‖^2) P) :
    center (Q ∗ P) = center Q ∗ center P := by
  let a := ∫ x, x ∂Q
  let b := ∫ x, x ∂P
  have hf : Measurable (fun x : E => x-a) := measurable_id.sub measurable_const
  have hg : Measurable (fun x : E => x-b) := measurable_id.sub measurable_const
  have hm : Measurable (fun z : E × E => z.1+z.2) := measurable_fst.add measurable_snd
  have he : (center Q).prod (center P) =
      (Q.prod P).map (Prod.map (fun x => x-a) (fun x => x-b)) :=
    Measure.map_prod_map Q P hf hg
  rw [center,mean_conv hq hp,Measure.conv,Measure.conv,he,
    Measure.map_map (show Measurable (fun w : E => w - ((∫ x, x ∂Q) + ∫ y, y ∂P)) from
      measurable_id.sub measurable_const) hm,
    Measure.map_map hm (hf.prodMap hg)]
  congr 1
  funext z
  change z.1+z.2-(a+b) = (z.1-a)+(z.2-b)
  abel

theorem moments_conv_centered (hq : Integrable (fun x : E => ‖x‖^2) Q)
    (hp : Integrable (fun x : E => ‖x‖^2) P) (hQ : ∫ x, x ∂Q = 0)
    (hP : ∫ x, x ∂P = 0) {C D : E →L[ℝ] E}
    (hc : Moments Q C) (hd : Moments P D) :
    Moments (Q ∗ P) (C+D) := by
  intro A
  let B : E →L[ℝ] E →L[ℝ] ℝ := (innerSL ℝ).comp A
  let f (x : E) := B x x
  have hB (x y : E) : B x y = ⟪A x,y⟫ := rfl
  have hf : Continuous f := B.continuous.clm_apply continuous_id
  have hi₁ : Integrable (fun z : E × E => f z.1) (Q.prod P) := (quad_int A hq).comp_fst P
  have hi₂ : Integrable (fun z : E × E => f z.2) (Q.prod P) := (quad_int A hp).comp_snd Q
  have hi₃ : Integrable (fun z : E × E => B z.1 z.2) (Q.prod P) :=
    (first_moment hq).op_fst_snd (by fun_prop) ⟨‖B‖,B.le_opNorm₂⟩ (first_moment hp)
  have hi₄ : Integrable (fun z : E × E => B.flip z.1 z.2) (Q.prod P) :=
    (first_moment hq).op_fst_snd (by fun_prop) ⟨‖B.flip‖,B.flip.le_opNorm₂⟩ (first_moment hp)
  have hm : Measurable (fun z : E × E => z.1+z.2) := measurable_fst.add measurable_snd
  change (∫ x, f x ∂(Q ∗ P)) = _
  rw [Measure.conv,integral_map hm.aemeasurable hf.aestronglyMeasurable]
  have hexpand (z : E × E) : f (z.1+z.2) = f z.1 + f z.2 + B z.1 z.2 + B.flip z.1 z.2 := by
    simp only [f,map_add,ContinuousLinearMap.add_apply,ContinuousLinearMap.flip_apply]
    ring
  simp_rw [hexpand]
  have hi₁₂ : Integrable (fun z : E × E => f z.1 + f z.2) (Q.prod P) := hi₁.add hi₂
  have hi₁₂₃ : Integrable (fun z : E × E => f z.1 + f z.2 + B z.1 z.2) (Q.prod P) := hi₁₂.add hi₃
  rw [integral_add hi₁₂₃ hi₄,integral_add hi₁₂ hi₃,integral_add hi₁ hi₂,
    integral_fun_fst (μ := Q) (ν := P) f,integral_fun_snd (μ := Q) (ν := P) f,integral_prod_bilin B (first_moment hq) (first_moment hp),
    integral_prod_bilin B.flip (first_moment hq) (first_moment hp),hQ,hP]
  simp only [probReal_univ,one_smul,map_zero,ContinuousLinearMap.zero_apply,add_zero]
  rw [show (∫ x, f x ∂Q) = _ from hc A,show (∫ x, f x ∂P) = _ from hd A]
  change _ = LinearMap.trace ℝ E ((C.toLinearMap+D.toLinearMap)*A.toLinearMap)
  rw [add_mul,map_add]
  try rfl

theorem centered_covariance_conv (hq : Integrable (fun x : E => ‖x‖^2) Q)
    (hp : Integrable (fun x : E => ‖x‖^2) P) {C D : E →L[ℝ] E}
    (hc : Moments (center Q) C) (hd : Moments (center P) D) :
    Moments (center (Q ∗ P)) (C+D) := by
  rw [center_conv hq hp]
  exact moments_conv_centered (center_second Q hq) (center_second P hp)
    (mean_zero Q hq) (mean_zero P hp) hc hd

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.mean_conv, ``Reverse.center_conv, ``Reverse.moments_conv_centered, ``Reverse.centered_covariance_conv] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
