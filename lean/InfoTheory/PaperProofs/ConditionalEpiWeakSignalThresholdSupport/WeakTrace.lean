import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.DenseTests
import Mathlib.Analysis.InnerProductSpace.Trace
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

theorem component_test (h : Score Q b) {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : HasCompactSupport g) (v : E) :
    Integrable (fun x => fderiv ℝ g x v) Q ∧ Integrable (fun x => g x * ⟪v,b x⟫) Q := by
  have hd := hg.continuous_fderiv (by simp)
  have hi : Integrable (fun x => g x ^ 2) Q :=
    (show Continuous (fun x => g x ^ 2) by fun_prop).integrable_of_hasCompactSupport (hs.comp_left (g := fun x : ℝ => x^2)
      (by simp))
  refine ⟨(hd.clm_apply continuous_const).integrable_of_hasCompactSupport
    ((hs.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ => L v) rfl),?_⟩
  refine (hi.add (projected_int h v)).mono' ?_ (Eventually.of_forall fun x => young _ _)
  exact (hg.continuous.measurable.mul
    ((innerSL ℝ v).continuous.measurable.comp h.measurable)).aestronglyMeasurable

theorem weak_trace (h : Score Q b) (C : E →L[ℝ] E)
    (hf : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    Integrable (traceTerm C F) Q ∧ Integrable (fun x => ⟪C (F x),b x⟫) Q ∧
    (∫ x, traceTerm C F x ∂Q) = ∫ x, ⟪C (F x),b x⟫ ∂Q := by
  let e := stdOrthonormalBasis ℝ E
  let L := fun i => (innerSL ℝ (e i)).comp C
  let g := fun i => (L i) ∘ F
  have hg (i) : ContDiff ℝ ∞ (g i) := (L i).contDiff.comp hf
  have hs (i) : HasCompactSupport (g i) := hc.comp_left (map_zero (L i))
  have hp := fun i => component_test h (hg i) (hs i) (e i)
  have ht : traceTerm C F = fun x => ∑ i, fderiv ℝ (g i) x (e i) := by
    ext x
    rw [traceTerm,LinearMap.trace_eq_sum_inner _ e]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hd := (L i).hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt
    rw [show fderiv ℝ (g i) x = _ from hd.fderiv]
    rfl
  have he (x : E) : ⟪C (F x),b x⟫ = ∑ i, g i x * ⟪e i,b x⟫ := by
    rw [← e.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm (e i) (C (F x))]
    rfl
  rw [ht]
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => (hp i).1),
    integrable_finsetSum _ (fun i _ => (hp i).2),?_⟩
  rw [integral_finsetSum _ (fun i _ => (hp i).1),
      integral_finsetSum _ (fun i _ => (hp i).2)]
  exact Finset.sum_congr rfl (fun i _ => h.parts (g i) (hg i) (hs i) (e i))

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.component_test, ``Reverse.weak_trace] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
