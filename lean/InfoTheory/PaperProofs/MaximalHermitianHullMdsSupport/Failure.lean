module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.AvoidCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds.Relative
open Finset
variable {n c r d : ℕ}

theorem step_term (hn : 3*c+1 ≤ n) (r : ℕ) :
    ((r:ℚ)+1)*term n c (r+1) ≤ 3*term n c r := by
  let m := n-2*c+1+r
  have h1 : ((n-1).choose (r+1):ℚ) * ((r:ℚ)+1) =
      ((n-1).choose r:ℚ)*((n-1-r:ℕ):ℚ) := by exact_mod_cast Nat.choose_succ_right_eq (n-1) r
  have h2 : ((n-1-r:ℕ):ℚ) ≤ 3*((m:ℚ)+1) := by
    exact_mod_cast (show n-1-r ≤ 3*(m+1) by unfold m;omega)
  have he : term n c r = (n:ℚ)*((n-1).choose r:ℚ) / (Nat.factorial m:ℚ) := rfl
  rw [he,term,show n-2*c+1+(r+1) = m+1 by unfold m;omega,Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,← mul_div_assoc,← mul_div_assoc]
  have hp : (0:ℚ) < Nat.factorial m := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_div_iff₀ (by positivity) hp]
  have h3 := mul_le_mul_of_nonneg_left h2
    (show 0 ≤ (n:ℚ)*((n-1).choose r:ℚ)*(Nat.factorial m:ℚ) by positivity)
  have h4 := congrArg (fun z : ℚ => (n:ℚ)*(Nat.factorial m:ℚ)*z) h1
  linarith only [h3,h4]

theorem term_bound (hn : 3*c+1 ≤ n) (r : ℕ) :
    2*term n c r ≤ 9*term n c 0 := by
  have h0 : 0 ≤ term n c 0 := by unfold term; positivity
  have h1 := step_term hn 0
  have h2 := step_term hn 1
  norm_num at h1 h2
  induction r with
  | zero => linarith
  | succ r ih =>
    rcases show r = 0 ∨ r = 1 ∨ 2 ≤ r by omega with rfl|rfl|hr
    · norm_num;linarith
    · norm_num;linarith
    have hs := step_term hn r
    have ht : 0 ≤ term n c (r+1) := by unfold term;positivity
    have h3 := mul_le_mul_of_nonneg_right
      (show (3:ℚ) ≤ (r:ℚ)+1 by exact_mod_cast (show 3 ≤ r+1 by omega)) ht
    linarith

theorem factorial_threshold (hd : 5 ≤ d) :
    9*(d-3)*(3*d-5) < 2*Nat.factorial d := by
  induction d,hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    calc
      _ ≤ 9*(2*(d-3))*(2*(3*d-5)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 9 (by omega)) (by omega)
      _ = 4*(9*(d-3)*(3*d-5)) := by ring
      _ < 4*(2*Nat.factorial d) := by omega
      _ ≤ (d+1)*(2*Nat.factorial d) := Nat.mul_le_mul_right _ (by omega)
      _ = 2*Nat.factorial (d+1) := by rw [Nat.factorial_succ];ring

theorem nine_three : failure 9 3 = 39/40 := by
  norm_num [failure,term,sum_range_succ,Nat.factorial,Nat.choose]

theorem small_failure (hc : 2 ≤ c) (hn : 3*c+1 ≤ n) : failure n c < 1 := by
  by_cases hd : n-2*c+1 < 5
  · have he : c = 2 := by omega
    have he' : n = 7 := by omega
    rw [he,he']
    norm_num [failure,term,sum_range_succ,Nat.factorial,Nat.choose]
  have ht := sum_le_sum (s := range (c-1)) (fun i _ => term_bound hn i)
  rw [← mul_sum,sum_const,card_range,nsmul_eq_mul] at ht
  have h1 : 9*(c-1)*n < 2*Nat.factorial (n-2*c+1) :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left 9 (by omega)) (by omega))
      (factorial_threshold (by omega : 5 ≤ n-2*c+1))
  have h2 : ((c-1:ℕ):ℚ)*(9*term n c 0) < 2 := by
    simp only [term,Nat.choose_zero_right,Nat.cast_one,mul_one,Nat.add_zero]
    have hh : (0:ℚ) < Nat.factorial (n-2*c+1) := by exact_mod_cast Nat.factorial_pos _
    rw [← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ hh]
    have h3 : 9*((c-1:ℕ):ℚ)*(n:ℚ) < 2*(Nat.factorial (n-2*c+1):ℚ) := by exact_mod_cast h1
    linarith
  unfold failure
  linarith

end InfoTheory.PaperProofs.MaximalHermitianHullMds.Relative
