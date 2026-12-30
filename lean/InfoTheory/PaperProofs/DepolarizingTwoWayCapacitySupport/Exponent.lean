import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Optimize
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
variable {p a Δ : ℝ}

def exponent (Δ C : ℝ) := min 1 ((Δ/C)^3)

theorem constant_bound (hp : 0 < p) : 1+3*constant p ≤ 3+1/p := by
  have h := overlapCost_lower hp zero_le_one zero_lt_one
  have hl : log 2/(2*1) ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have he : √(log 2/(2*1)) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hl
  rw [optimum,overlapCost,one_mul] at h
  unfold constant
  linarith only [h,div_le_div_of_nonneg_right he hp.le]

theorem exponent_comparison (hp : 0 < p) (hd : 0 < Δ) :
    exponent Δ (3+1/p) ≤ exponent Δ (1+3*constant p) := by
  have hc : 0 < 1+3*constant p := by unfold constant cubeRoot;positivity
  exact min_le_min le_rfl (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left hd.le hc (constant_bound hp)) _)

theorem exponent_bound (ha : 0 ≤ a) (hd : 0 < Δ) (h : Δ ≤ a + optimum p a) :
    exponent Δ (1+3*constant p) ≤ a := by
  unfold exponent
  rcases le_total 1 a with hh|hh
  · exact (min_le_left _ _).trans hh
  have ha' : a ≤ cubeRoot a := by
    have hc : 0 ≤ cubeRoot a := by unfold cubeRoot;positivity
    by_contra! h'
    have hu := pow_lt_pow_left₀ h' hc (by decide : (3:ℕ) ≠ 0)
    rw [cubeRoot_pow ha] at hu
    nlinarith [mul_le_of_le_one_right (pow_nonneg ha 2) hh,
      mul_le_of_le_one_right ha hh]
  have hc : 0 < 1+3*constant p := by unfold constant cubeRoot;positivity
  rw [optimum_scale p ha] at h
  have hb : Δ/(1+3*constant p) ≤ cubeRoot a := by
    rw [div_le_iff₀ hc]
    linarith only [h,ha']
  exact (min_le_right _ _).trans ((pow_le_pow_left₀ (by positivity) hb 3).trans (cubeRoot_pow ha).le)

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.constant_bound, ``PPT.exponent_comparison, ``PPT.exponent_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
