import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.PotentialScore
import Mathlib.Analysis.InnerProductSpace.Trace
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

theorem Law.trace_parts (h : Law V Q) (C : E →L[ℝ] E)
    {F : E → E} (hf : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    Integrable (CR.traceTerm C F) Q ∧
    (∫ x, CR.traceTerm C F x ∂Q) = ∫ x, ⟪C (F x),gradV V x⟫ ∂Q := by
  let b := stdOrthonormalBasis ℝ E
  let L := fun i => (innerSL ℝ (b i)).comp C
  let g := fun i => (L i) ∘ F
  have hp := fun i => h.compact_parts (g := g i)
    (((L i).contDiff.comp hf).of_le (by simp)) (hc.comp_left (map_zero (L i))) (b i)
  have ht : CR.traceTerm C F = fun x => ∑ i, slope (g i) (b i) x := by
    ext x
    rw [CR.traceTerm,LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hd := (L i).hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt
    rw [slope,show fderiv ℝ (g i) x = _ from hd.fderiv]
    rfl
  have hs (x : E) : ⟪C (F x),gradV V x⟫ = ∑ i, g i x * slope V (b i) x := by
    rw [← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [project,real_inner_comm (b i) (C (F x))]
    rfl
  rw [ht]
  refine ⟨integrable_finsetSum _ (fun i _ => (hp i).1),?_⟩
  simp_rw [hs]
  rw [integral_finsetSum _ (fun i _ => (hp i).1),
      integral_finsetSum _ (fun i _ => (hp i).2.1)]
  exact Finset.sum_congr rfl (fun i _ => (hp i).2.2)

end Potential

open Lean in
run_cmd do
  for n in #[``Potential.Law.trace_parts] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
