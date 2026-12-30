import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.DensityTest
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

variable {ι : Type*} [Fintype ι] (a : ι → ℝ) {f : ι → E → ℝ} {A : E →L[ℝ] E}

theorem slope_sum (hd : ∀ i, Differentiable ℝ (f i)) (v : E) :
    slope (fun y => ∑ i, a i * f i y) v = fun x => ∑ i, a i * slope (f i) v x := by
  funext x
  rw [slope,fderiv_fun_sum (fun i _ => (hd i x).const_mul (a i)),
    ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_const_mul (hd i x)]
  rfl

theorem mixture (hf : ∀ i, Admissible A (f i)) (ha : ∀ i, 0 ≤ a i)
    (hp : ∃ i, 0 < a i) : Admissible A (fun x => ∑ i, a i * f i x) := by
  refine ⟨ContDiff.sum (fun i _ => contDiff_const.mul (hf i).1),?_,?_⟩
  · intro x
    obtain ⟨j,hj⟩ := hp
    exact Finset.sum_pos' (fun i _ => mul_nonneg (ha i) ((hf i).2.1 x).le)
      ⟨j,Finset.mem_univ _,mul_pos hj ((hf j).2.1 x)⟩
  intro x v b
  have hd := fun i => (hf i).1.differentiable (by norm_num)
  have hs (i : ι) : Differentiable ℝ (slope (f i) v) :=
    ((show ContDiff ℝ 1 (fderiv ℝ (f i)) from (hf i).1.fderiv_right (by norm_num)).clm_apply
      (contDiff_const (c := v))).differentiable (by simp)
  refine (Finset.sum_nonneg (s := Finset.univ)
    (fun i _ => mul_nonneg (ha i) ((hf i).2.2 x v b))).trans ?_
  rw [testCurvature,slope_sum a hd v,slope_sum a (f := fun i => slope (f i) v) hs v,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => by unfold testCurvature;ring)

end Potential

open Lean in
run_cmd do
  for n in #[``Potential.slope_sum, ``Potential.mixture] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
