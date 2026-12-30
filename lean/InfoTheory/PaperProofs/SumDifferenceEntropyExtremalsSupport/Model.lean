import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.BaseRange
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real


def approxSlope (q L : ℝ) := 2*log 2/(L+1) - 2*q + (2*log 2+1)*q/L

theorem model_bounds {q L : ℝ} (hq : 0 < q) (hl : 100 ≤ L) (hk : q*L^2 ≤ 1) :
    |approxSlope q L * L - 2*log 2| ≤ 6/L ∧ |approxSlope q L| ≤ 2/L := by
  have hp : 0 < L := by linarith
  have h₁ : 0 ≤ q*L := by positivity
  have h₂ : q*L ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left (show L ≤ L^2 by nlinarith) hq.le]
  have h₃ : 0 ≤ 2*log 2/(L+1)*L := by
    have : 0 < log 2 := by linarith [log_two_gt_d9]
    positivity
  have h₄ : 2*log 2/(L+1)*L ≤ 2*log 2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
    linarith [log_two_gt_d9]
  have he : (approxSlope q L * L - 2*log 2)*L =
      -(2*log 2/(L+1)*L) - 2*(q*L^2) + (2*log 2+1)*(q*L) := by
    unfold approxSlope
    field_simp
    ring
  have hu : |approxSlope q L * L - 2*log 2| ≤ 6/L := by
    rw [le_div_iff₀ hp,← abs_of_pos hp,← abs_mul,abs_of_pos hp,he,abs_le]
    have hc := mul_le_mul_of_nonneg_right (show 2*log 2+1 ≤ 3 by linarith [log_two_lt_d9]) h₁
    have hd := mul_nonneg (show 0 ≤ 2*log 2+1 by linarith [log_two_gt_d9]) h₁
    constructor <;> linarith [show 0 ≤ q*L^2 by positivity,log_two_lt_d9]
  refine ⟨hu,?_⟩
  have hh : 6/L ≤ 1/10 := (div_le_iff₀ hp).mpr (by linarith)
  rw [le_div_iff₀ hp,← abs_of_pos hp,← abs_mul,abs_of_pos hp,abs_le]
  constructor <;> linarith [(abs_le.mp (hu.trans hh)).1,(abs_le.mp (hu.trans hh)).2,
    log_two_gt_d9,log_two_lt_d9]

open Lean in
run_cmd do
  for n in #[``approxSlope, ``model_bounds] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
