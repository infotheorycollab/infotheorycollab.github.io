import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.FractionSplit
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Filter Topology
namespace Strategy

theorem split_count {a t x y : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ᶠ n in atTop, fits (t*(a*x+(1-a)*y)) n
      (count x (part a n) * count y (rest a n)) := by
  have hb := sub_pos.mpr ha.2
  rcases hx.eq_or_lt with h|h <;> rcases hy.eq_or_lt with k|k
  · exact Eventually.of_forall fun n => by simp [fits,← h,← k,count]
  all_goals
    have hp : 0 < a*x+(1-a)*y := by have := ha.1; positivity
    have hlt := mul_lt_of_lt_one_left hp ht.2
    filter_upwards [(share_limit ha x y).eventually (lt_mem_nhds hlt),
      eventually_gt_atTop 0] with n hn hpos
    refine ⟨?_,fun he => False.elim ((mul_pos ht.1 hp).ne' he)⟩
    apply Nat.ceil_le.mpr
    rw [Nat.cast_mul]
    have h₁ : (2:ℝ)^(part a n*x) ≤ count x (part a n) := Nat.le_ceil _
    have h₂ : (2:ℝ)^(rest a n*y) ≤ count y (rest a n) := Nat.le_ceil _
    apply le_trans _ (mul_le_mul h₁ h₂ (by positivity) (Nat.cast_nonneg _))
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [mul_comm]
    exact ((lt_div_iff₀ (by positivity : (0:ℝ) < n)).mp hn).le
end Strategy
open Lean in
run_cmd do
  for n in #[``Strategy.split_count] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
