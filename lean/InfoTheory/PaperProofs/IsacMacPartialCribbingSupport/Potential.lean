import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.FieldSimp
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set Filter
open scoped Topology

/-- Potential in bits, with the larger parameter in the first slot. -/
def branch (p q : ℝ) := ((1-q)*binEntropy p - q*log p - q*(1-p))/log 2

def F (p q : ℝ) := branch (max p q) (min p q)

theorem ordered {q p : ℝ} (h : q ≤ p) : F p q = branch p q := by
  simp [F,max_eq_left h,min_eq_right h]

theorem symm (p q : ℝ) : F p q = F q p := by
  rw [F,F,max_comm,min_comm]

theorem axis {p : ℝ} (h : 0 ≤ p) : F p 0 = binEntropy p / log 2 := by
  simp [ordered h,branch]

theorem upper_edge {q : ℝ} (h : q ≤ 1) : F 1 q = 0 := by
  simp [ordered h,branch]

def starRate : ℝ := 1-1/(4*log 2)

theorem start : F (1/2) (1/2) = starRate := by
  rw [ordered le_rfl,branch,show binEntropy (1/2) = log 2 from binEntropy_eq_log_two.mpr (by norm_num),
    Real.log_div (by norm_num) (by norm_num),log_one,starRate]
  have hl : 0 < log 2 := log_pos (by norm_num)
  field_simp
  <;> ring

theorem denominator {u : ℝ} (hu : 0 < u) :
    u^2*(1-u) ≤ 4/27 := by
  have h := mul_nonneg (sq_nonneg (u-2/3)) (show 0 ≤ u+1/3 by linarith)
  linarith only [h]

open Lean in
run_cmd do
  for n in #[``ordered, ``symm, ``axis, ``upper_edge, ``start, ``denominator] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
