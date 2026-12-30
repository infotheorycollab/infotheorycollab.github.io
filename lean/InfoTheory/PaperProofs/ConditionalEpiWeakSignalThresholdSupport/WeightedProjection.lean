import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.ScoreConvolution
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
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


open scoped ContDiff
open ContinuousLinearMap
open CR

theorem traceTerm_add_operator (A B : E →L[ℝ] E) (F : E → E) (x : E) :
    traceTerm (A+B) F x = traceTerm A F x + traceTerm B F x := by
  change LinearMap.trace ℝ E ((A.toLinearMap+B.toLinearMap)*(fderiv ℝ F x).toLinearMap) =
    LinearMap.trace ℝ E (A.toLinearMap*(fderiv ℝ F x).toLinearMap) +
      LinearMap.trace ℝ E (B.toLinearMap*(fderiv ℝ F x).toLinearMap)
  rw [add_mul,map_add]

theorem weighted_projection_tests {a b g : E → E}
    (ha : Score Q a) (hb : Score P b) (hg : Score (Q ∗ P) g)
    (A B : E →L[ℝ] E) (hAB : A.adjoint+B.adjoint = ContinuousLinearMap.id ℝ E)
    {F : E → E} (hf : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) :
    (∫ z : E × E, ⟪F (z.1+z.2),A (a z.1)+B (b z.2)-g (z.1+z.2)⟫ ∂Q.prod P) = 0 := by
  have hU : Measurable (fun z : E × E => z.1+z.2) := measurable_fst.add measurable_snd
  have hpull (f : E → ℝ) (hi : Integrable f (Q ∗ P)) :
      Integrable (fun z : E × E => f (z.1+z.2)) (Q.prod P) ∧
        (∫ z : E × E, f (z.1+z.2) ∂Q.prod P) = ∫ x, f x ∂(Q ∗ P) := by
    have hconv : Q ∗ P = (Q.prod P).map (fun z : E × E => z.1+z.2) := rfl
    rw [hconv] at hi ⊢
    exact ⟨(integrable_map_measure hi.aestronglyMeasurable hU.aemeasurable).mp hi,
      (integral_map hU.aemeasurable hi.aestronglyMeasurable).symm⟩
  obtain ⟨h₁,he₁⟩ := projected_trace_left ha hg A.adjoint hf hs
  obtain ⟨h₂,he₂⟩ := projected_trace_right hb hg B.adjoint hf hs
  obtain ⟨h₃,he₃⟩ := hpull (fun x => ⟪(ContinuousLinearMap.id ℝ E) (F x),g x⟫)
    (weak_trace hg (ContinuousLinearMap.id ℝ E) hf hs).2.1
  obtain ⟨_,he₄⟩ := hpull (traceTerm (ContinuousLinearMap.id ℝ E) F)
    (weak_trace hg (ContinuousLinearMap.id ℝ E) hf hs).1
  have ht₁ := (hpull (traceTerm A.adjoint F) (weak_trace hg A.adjoint hf hs).1).1
  have ht₂ := (hpull (traceTerm B.adjoint F) (weak_trace hg B.adjoint hf hs).1).1
  have hS := (weak_trace hg (ContinuousLinearMap.id ℝ E) hf hs).2.2
  have he (z : E × E) : ⟪F (z.1+z.2),A (a z.1)+B (b z.2)-g (z.1+z.2)⟫ =
      (⟪A.adjoint (F (z.1+z.2)),a z.1⟫ + ⟪B.adjoint (F (z.1+z.2)),b z.2⟫) -
        ⟪(ContinuousLinearMap.id ℝ E) (F (z.1+z.2)),g (z.1+z.2)⟫ := by
    rw [inner_sub_right,inner_add_right,A.adjoint_inner_left,B.adjoint_inner_left,
      ContinuousLinearMap.id_apply]
  have hcongr : (∫ z : E × E, ⟪F (z.1+z.2),A (a z.1)+B (b z.2)-g (z.1+z.2)⟫ ∂Q.prod P) =
      ∫ z : E × E, ((⟪A.adjoint (F (z.1+z.2)),a z.1⟫ + ⟪B.adjoint (F (z.1+z.2)),b z.2⟫) -
        ⟪(ContinuousLinearMap.id ℝ E) (F (z.1+z.2)),g (z.1+z.2)⟫) ∂Q.prod P :=
    integral_congr_ae (Filter.Eventually.of_forall he)
  have h₁₂ : Integrable (fun z : E × E => ⟪A.adjoint (F (z.1+z.2)),a z.1⟫ +
      ⟪B.adjoint (F (z.1+z.2)),b z.2⟫) (Q.prod P) := h₁.add h₂
  rw [hcongr,integral_sub h₁₂ h₃,integral_add h₁ h₂,he₁,he₂,he₃,← hS,← he₄,
    ← integral_add ht₁ ht₂]
  apply sub_eq_zero.mpr
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  change traceTerm A.adjoint F (z.1+z.2) + traceTerm B.adjoint F (z.1+z.2) =
    traceTerm (ContinuousLinearMap.id ℝ E) F (z.1+z.2)
  rw [← hAB,traceTerm_add_operator]

theorem weighted_score_rigidity {a b g : E → E}
    (ha : Score Q a) (hb : Score P b) (hg : Score (Q ∗ P) g)
    (A B : E →L[ℝ] E) (hAB : A.adjoint+B.adjoint = ContinuousLinearMap.id ℝ E)
    (henergy : (∫ z : E × E, ‖A (a z.1)+B (b z.2)‖^2 ∂Q.prod P) =
      ∫ z : E × E, ‖g (z.1+z.2)‖^2 ∂Q.prod P) :
    ∀ᵐ z : E × E ∂Q.prod P, A (a z.1)+B (b z.2) = g (z.1+z.2) := by
  let U (z : E × E) := z.1+z.2
  have hU : Measurable U := measurable_fst.add measurable_snd
  haveI : IsProbabilityMeasure ((Q.prod P).map U) :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
  have ⟨ha₂,hb₂⟩ : MemLp a 2 Q ∧ MemLp b 2 P := by
    exact ⟨(memLp_two_iff_integrable_sq_norm ha.measurable.aestronglyMeasurable).mpr ha.finite,
      (memLp_two_iff_integrable_sq_norm hb.measurable.aestronglyMeasurable).mpr hb.finite⟩
  have hv := ((ha₂.continuousLinearMap_comp A).comp_fst P).add
    ((hb₂.continuousLinearMap_comp B).comp_snd Q)
  exact projection_rigidity (μ := Q.prod P) hU (show Score ((Q.prod P).map U) g from hg)
    hv (fun F hf hs => weighted_projection_tests ha hb hg A B hAB hf hs) henergy

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.traceTerm_add_operator, ``Reverse.weighted_projection_tests, ``Reverse.weighted_score_rigidity] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
