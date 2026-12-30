import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Signal
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open Set
namespace Rare
variable {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

def radius (j : ℕ) := exp ((2:ℝ)^j)
def cutoff (α : ℝ) (j : ℕ) := ((2:ℝ)^(j+1))^α⁻¹
def step (α : ℝ) (j : ℕ) := 8 * cutoff α j / radius j

theorem cutoff_power {α : ℝ} (ha : 2 < α) (j : ℕ) :
    (cutoff α j)^α/2 = log (radius j) := by
  rw [cutoff,rpow_inv_rpow (by positivity) (by linarith),radius,log_exp,pow_succ]
  ring

theorem scale_decay {α : ℝ} (ha : 2 < α) :
    Tendsto (fun j : ℕ => (j:ℝ)^2 * cutoff α j ^ 2 / log (radius j)) atTop (𝓝 0) := by
  let b := (2:ℝ)^α⁻¹
  have hb : b^2 < 2 := by
    have h : 0 < α := by linarith
    unfold b
    rw [← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    nth_rw 2 [← Real.rpow_one 2]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by push_cast;field_simp;linarith)
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one 2 (by positivity : 0 ≤ b^2/2)
    (by linarith)
  have hl := ht.mul_const (b^2)
  rw [zero_mul] at hl
  refine hl.congr' (Eventually.of_forall fun j => ?_)
  have he : cutoff α j = b^(j+1) := by
    rw [cutoff,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm,
      Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  change (j:ℝ)^2 * (b^2/2)^j * b^2 = (j:ℝ)^2 * cutoff α j ^ 2 / log (radius j)
  rw [radius,log_exp,he,pow_succ b j,div_pow,← pow_mul b 2 j, Nat.mul_comm 2 j,pow_mul b j 2]
  ring

end Rare

open Lean in
run_cmd do
  for n in #[``Rare.cutoff_power, ``Rare.scale_decay] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
