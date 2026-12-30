import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Sampling
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Finset

def elevated (n : ℕ) (c : ℕ → ℝ) (x h : ℝ) :=
  (∑ i ∈ range (n+1), ((n.choose i:ℝ)*c i)*fall x h i*fall (1-x) h (n-i)) /
    fall 1 h n

variable {n r j i : ℕ}

theorem fall_pair (hn : 0 < r+n) (hj : j ≤ r+n) (hi : i ≤ n) :
    (↑((r+n).choose j):ℝ)*fall (j/(r+n)) (1/(r+n)) i*
      fall (1-j/(r+n)) (1/(r+n)) (n-i) =
    (if i ≤ j then (r.choose (j-i):ℝ) else 0) * fall 1 (1/(r+n)) n := by
  have hp : (0:ℝ) < ↑(r+n) := by exact_mod_cast hn
  simp only [← Nat.cast_add]
  have he : (1:ℝ) - j/↑(r+n) = ↑(r+n-j)/↑(r+n) := by
    rw [Nat.cast_sub hj,sub_div,div_self hp.ne']
  rw [he,fall_nat _ _ _ hn,fall_nat _ _ _ hn,
    show fall 1 (1/↑(r+n)) n = (↑((r+n).descFactorial n):ℝ)/(↑(r+n):ℝ)^n by
      simpa only [div_self hp.ne'] using fall_nat (r+n) (r+n) n hn]
  split_ifs with h
  · rw [mul_assoc,div_mul_div_comm,← pow_add,Nat.add_sub_of_le hi,← mul_div_assoc,← mul_div_assoc,← mul_assoc]
    congr 1
    exact_mod_cast (desc_split hj hi h).trans (Nat.mul_comm _ _)
  rw [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge h)]
  simp

theorem split_inner (r n i j : ℕ) (c : ℕ → ℝ) :
    (∑ k ∈ range (r+1), if k+i=j then ((r.choose k:ℝ)*(n.choose i:ℝ))*(1*c i) else 0) =
      ((n.choose i:ℝ)*c i)*(if i ≤ j then (r.choose (j-i):ℝ) else 0) := by
  by_cases h : i ≤ j
  · rw [if_pos h]
    have he (k : ℕ) : k+i=j ↔ k=j-i := by omega
    simp only [he]
    by_cases hh : j-i ≤ r
    · simp [mem_range_succ_iff,hh]; ring
    simp [mem_range_succ_iff,hh,Nat.choose_eq_zero_of_lt (lt_of_not_ge hh)]
  have he (k : ℕ) : k+i ≠ j := by omega
  simp [he,h]

theorem mix_elevated (c : ℕ → ℝ) (hn : 0 < r+n) (hj : j ≤ r+n) :
    mix r n (fun _ => 1) c j = elevated n c (j/(r+n)) (1/(r+n)) := by
  have hp : (0:ℝ) < ↑(r+n) := by exact_mod_cast hn
  have hh : fall 1 (1/(r+n)) n ≠ 0 := by
    have ht := fall_nat (r+n) (r+n) n hn
    rw [div_self hp.ne',Nat.cast_add] at ht
    rw [ht]
    exact div_ne_zero (by exact_mod_cast (show (r+n).descFactorial n ≠ 0 by
      rw [ne_eq,Nat.descFactorial_eq_zero_iff_lt]; omega)) (by rw [← Nat.cast_add]; positivity)
  unfold elevated
  apply mul_left_cancel₀ (by exact_mod_cast (Nat.choose_pos hj).ne' :
    (↑((r+n).choose j):ℝ) ≠ 0)
  rw [mix_rectangle _ _ hj,sum_comm,← mul_div_assoc,eq_div_iff hh,sum_mul,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [split_inner]
  have he := fall_pair hn hj (mem_range_succ_iff.mp hi)
  linear_combination -((n.choose i:ℝ)*c i)*he

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.fall_pair, ``PPT.split_inner, ``PPT.mix_elevated] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
