import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.RareScale
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open Set
namespace Rare
variable {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem step_pos (α : ℝ) (j : ℕ) : 0 < step α j := by
  unfold step cutoff radius
  positivity

theorem step_eq (α : ℝ) (j : ℕ) : step α j * radius j = 8 * cutoff α j :=
  div_mul_cancel₀ _ (exp_pos _).ne'

theorem log_grows : Tendsto (fun j => log (radius j)) atTop atTop := by
  simp only [radius,log_exp]
  exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

theorem step_limit {α : ℝ} (ha : 2 < α) : Tendsto (step α) atTop (𝓝[>] 0) := by
  have hl := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  have ht := hl.const_mul 16
  rw [mul_zero] at ht
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (step_pos α)⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun j => (step_pos α j).le) (fun j => ?_)
  have hu : cutoff α j ≤ (2:ℝ)^(j+1) := by
    have hb : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    exact (rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) hb).trans_eq
      (Real.rpow_one _)
  change step α j ≤ 16 * (((2:ℝ)^j)^1 * exp (-((2:ℝ)^j)))
  rw [step,radius,exp_neg,pow_one,div_eq_mul_inv]
  rw [pow_succ] at hu
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 8))
    (inv_nonneg.mpr (exp_pos _).le)).trans (le_of_eq (by ring))

end Rare

open Lean in
run_cmd do
  for n in #[``Rare.step_pos, ``Rare.step_eq, ``Rare.log_grows, ``Rare.step_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
