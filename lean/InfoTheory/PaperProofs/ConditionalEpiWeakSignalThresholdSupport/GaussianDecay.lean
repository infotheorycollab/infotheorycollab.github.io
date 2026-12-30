import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.QuadraticPotential
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.TranslateBounds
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

theorem gauss_decay (hm : 0 < m) (ha : ∀ x, m * ‖x‖^2 ≤ quad A x) (x : E) :
    dens (gaussV A c) x ≤ exp (-c) ∧
    dens (gaussV A c) x * ‖x‖^2 ≤ 2 * exp (-c) / m := by
  let y := (1/2:ℝ) * form A x x
  have he : m * ‖x‖^2 ≤ 2*y := by unfold y; change _ ≤ 2 * (1/2 * quad A x); linarith [ha x]
  have hy : 0 ≤ y := by nlinarith [mul_nonneg hm.le (sq_nonneg ‖x‖)]
  have hd : dens (gaussV A c) x = exp (-c) * exp (-y) := by
    rw [← exp_add]
    unfold dens gaussV y
    congr 1
    ring
  rw [hd]
  refine ⟨mul_le_of_le_one_right (exp_pos _).le (exp_le_one_iff.mpr (neg_nonpos.mpr hy)),?_⟩
  rw [le_div_iff₀ hm]
  have hh := (mul_exp_neg_le_exp_neg_one y).trans (exp_le_one_iff.mpr (by norm_num))
  calc
    _ = exp (-c) * exp (-y) * (m * ‖x‖^2) := by ring
    _ ≤ exp (-c) * exp (-y) * (2*y) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = 2 * exp (-c) * (y * exp (-y)) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hh

theorem gauss_bounded (hm : 0 < m) (ha : ∀ x, m * ‖x‖^2 ≤ quad A x)
    (hs : ∀ v w, form A v w = form A w v) :
    Bounded (dens (gaussV A c)) ∧ Bounded (fderiv ℝ (dens (gaussV A c))) := by
  have hd := (gauss_admissible c hs fun v =>
    (mul_nonneg hm.le (sq_nonneg _)).trans (ha v)).1
  refine ⟨⟨hd.continuous,exp (-c),fun x => ?_⟩,hd.continuous_fderiv (by norm_num),
    (2*exp (-c)/m + exp (-c))*‖form A‖,fun x => ?_⟩
  · rw [Real.norm_of_nonneg (show 0 ≤ dens (gaussV A c) x from (exp_pos _).le)]
    exact (gauss_decay c hm ha x).1
  rw [gauss_grad c hs,norm_smul,norm_neg,Real.norm_of_nonneg (show 0 ≤ dens (gaussV A c) x from (exp_pos _).le)]
  have hp : 0 ≤ dens (gaussV A c) x := (exp_pos _).le
  obtain ⟨hu,hv⟩ := gauss_decay c hm ha x
  have hx : ‖x‖ ≤ ‖x‖^2+1 := by nlinarith [sq_nonneg (‖x‖-1)]
  refine (mul_le_mul_of_nonneg_left ((form A).le_opNorm x) hp).trans ?_
  rw [mul_comm ‖form A‖,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg (form A))
  nlinarith [mul_le_mul_of_nonneg_left hx hp]

end Potential

open Lean in
run_cmd do
  for n in #[``Potential.gauss_decay, ``Potential.gauss_bounded] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
