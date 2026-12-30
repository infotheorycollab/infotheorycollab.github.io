import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.RateSlack
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Filter Topology
namespace Strategy

def part (a : ℝ) (n : ℕ) := ⌊a*n⌋₊
def rest (a : ℝ) (n : ℕ) := n - part a n

variable {a : ℝ}

theorem part_upper (ha : a ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) :
    (part a n : ℝ) ≤ a*n :=
  Nat.floor_le (mul_nonneg ha.1.le (Nat.cast_nonneg _))

theorem part_add (ha : a ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) :
    part a n + rest a n = n := by
  have h := (part_upper ha n).trans (mul_le_of_le_one_left (Nat.cast_nonneg _) ha.2.le)
  have hu : part a n ≤ n := by exact_mod_cast h
  exact Nat.add_sub_of_le hu

theorem part_big (ha : 0 < a) : Tendsto (part a) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ha)

theorem rest_big (ha : a ∈ Set.Ioo (0:ℝ) 1) : Tendsto (rest a) atTop atTop := by
  apply tendsto_atTop_mono _ (part_big (sub_pos.mpr ha.2))
  intro n
  have hu : (part (1-a) n : ℝ) ≤ (1-a)*n :=
    Nat.floor_le (mul_nonneg (sub_nonneg.mpr ha.2.le) (Nat.cast_nonneg _))
  have he : (part a n:ℝ) + rest a n = n := by exact_mod_cast part_add ha n
  exact_mod_cast (show (part (1-a) n:ℝ) ≤ rest a n by linarith [part_upper ha n])

theorem share_limit (ha : a ∈ Set.Ioo (0:ℝ) 1) (x y : ℝ) :
    Tendsto (fun n : ℕ => (part a n*x + rest a n*y)/(n:ℝ)) atTop (𝓝 (a*x+(1-a)*y)) := by
  have ht : Tendsto (fun n : ℕ => (part a n:ℝ)/(n:ℝ)) atTop (𝓝 a) := by
    have hlo := tendsto_const_nhds (x:=a) |>.sub
      ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at hlo
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hp : (0:ℝ) < n := by positivity
      rw [le_div_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne']
      exact (sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one (a*n))).le
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact (div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr (part_upper ha n)
  apply ((ht.mul_const x).add ((ht.const_sub 1).mul_const y)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he : (part a n:ℝ) + rest a n = n := by exact_mod_cast part_add ha n
  rw [show (rest a n:ℝ) = n - part a n by linarith]
  field_simp
  <;> ring
end Strategy
open Lean in
run_cmd do
  for n in #[``Strategy.part, ``Strategy.rest, ``Strategy.part_upper, ``Strategy.part_add, ``Strategy.part_big, ``Strategy.rest_big, ``Strategy.share_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
