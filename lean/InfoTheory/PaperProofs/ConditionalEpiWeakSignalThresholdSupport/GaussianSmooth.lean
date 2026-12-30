import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.GaussianDecay
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.TranslateMixture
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

variable {A : E →L[ℝ] E} {m : ℝ} (c : ℝ)

theorem gauss_second (hm : 0 < m) (ha : ∀ x, m * ‖x‖^2 ≤ quad A x)
    (hs : ∀ v w, form A v w = form A w v) :
    Bounded (fderiv ℝ (fderiv ℝ (dens (gaussV A c)))) := by
  have hd := (gauss_admissible c hs fun v =>
    (mul_nonneg hm.le (sq_nonneg _)).trans (ha v)).1
  have ht : ContDiff ℝ 1 (fderiv ℝ (dens (gaussV A c))) := hd.fderiv_right (by norm_num)
  refine ⟨ht.continuous_fderiv (by simp),exp (-c) * ‖form A‖ +
    (2 * exp (-c) / m) * ‖form A‖^2,fun x => ?_⟩
  have hg := (((hd.differentiable (by norm_num)) x).hasFDerivAt.neg).smul
    ((form A).hasFDerivAt (x := x))
  rw [gauss_grad c hs]
  erw [hg.fderiv]
  refine (norm_add_le ((-dens (gaussV A c)) x • form A) _).trans (add_le_add ?_ ?_)
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [ContinuousLinearMap.smul_apply,norm_smul,Pi.neg_apply,norm_neg,
      Real.norm_of_nonneg (show 0 ≤ dens (gaussV A c) x from (exp_pos _).le),mul_assoc]
    exact mul_le_mul (gauss_decay c hm ha x).1 ((form A).le_opNorm v) (norm_nonneg _) (exp_pos _).le
  rw [ContinuousLinearMap.norm_smulRight_apply,norm_neg,gauss_grad c hs,norm_smul,norm_neg,
    Real.norm_of_nonneg (show 0 ≤ dens (gaussV A c) x from (exp_pos _).le),mul_assoc,← sq]
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) ((form A).le_opNorm x) 2) (show 0 ≤ dens (gaussV A c) x from (exp_pos _).le)).trans ?_
  rw [mul_pow,mul_comm (‖form A‖^2),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (gauss_decay c hm ha x).2 (sq_nonneg _)

theorem gaussian_conv (P : Measure E) [IsProbabilityMeasure P]
    (hm : 0 < m) (ha : ∀ x, m * ‖x‖^2 ≤ quad A x)
    (hs : ∀ v w, form A v w = form A w v) :
    Admissible A (conv P (dens (gaussV A c))) := by
  obtain ⟨hf,hd⟩ := gauss_bounded c hm ha hs
  exact admissible_conv P (gauss_admissible c hs fun v =>
    (mul_nonneg hm.le (sq_nonneg _)).trans (ha v)) hf hd (gauss_second c hm ha hs)

end Potential

open Lean in
run_cmd do
  for n in #[``Potential.gauss_second, ``Potential.gaussian_conv] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
