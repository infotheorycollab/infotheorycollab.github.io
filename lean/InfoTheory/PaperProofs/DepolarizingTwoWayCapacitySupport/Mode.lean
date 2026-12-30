import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Circle
import Mathlib.Data.Nat.Choose.Sum
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Boundary
open Finset
def radius (n k : ℕ) := (k:ℝ) / ((n:ℝ)+1-k)
def term (n : ℕ) (r : ℝ) (i : ℕ) := (n.choose i:ℝ) * r^i

variable {n k i : ℕ} {r : ℝ}

theorem radius_nn (hk : k ≤ n) : 0 ≤ radius n k := by
  unfold radius
  have h : (k:ℝ) ≤ n := by exact_mod_cast hk
  exact div_nonneg (by positivity) (by linarith)

theorem radius_power (hk : k ≤ n) : 0 < (radius n k)^k := by
  rcases k.eq_zero_or_pos with h|h
  · simp [h]
  have h' : (k:ℝ) ≤ n := by exact_mod_cast hk
  exact pow_pos (div_pos (by positivity) (by linarith)) _

theorem step_term (hi : i < n) (r : ℝ) :
    term n r (i+1)*(i+1:ℝ) = term n r i*((n:ℝ)-i)*r := by
  have h := congrArg Nat.cast (Nat.choose_succ_right_eq n i) (α := ℕ) (β := ℝ)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hi.le] at h
  unfold term
  rw [pow_succ]
  linear_combination (r^i*r)*h

theorem compare (hi : i < n) (hk : k ≤ n) :
    ((n:ℝ)+1-k) * (i+1:ℝ) * (term n (radius n k) (i+1) - term n (radius n k) i) =
      term n (radius n k) i * ((n:ℝ)+1) * ((k:ℝ)-i-1) := by
  have h : (k:ℝ) ≤ n := by exact_mod_cast hk
  have hr : radius n k * ((n:ℝ)+1-k) = k :=
    div_mul_cancel₀ _ (by linarith)
  linear_combination ((n:ℝ)+1-k) * step_term hi (radius n k) +
    (term n (radius n k) i * ((n:ℝ)-i)) * hr

theorem mode (hk : k ≤ n) (hi : i ≤ n) :
    term n (radius n k) i ≤ term n (radius n k) k := by
  have h : (k:ℝ) ≤ n := by exact_mod_cast hk
  have hr := radius_nn hk
  have ht (j : ℕ) : 0 ≤ term n (radius n k) j := by unfold term; positivity
  have hp (j : ℕ) : 0 < ((n:ℝ)+1-k) * (j+1:ℝ) := mul_pos (by linarith) (by positivity)
  rcases le_total i k with h'|h'
  · clear hi; induction h' using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj ih =>
      apply le_trans _ ih
      apply sub_nonneg.mp
      apply nonneg_of_mul_nonneg_right _ (hp j)
      rw [compare (by omega : j < n) hk]
      exact mul_nonneg (mul_nonneg (ht j) (by positivity)) (by
        have he : (j:ℝ)+1 ≤ k := by exact_mod_cast hj
        linarith)
  induction i, h' using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    apply le_trans _ (ih (by omega))
    apply sub_nonpos.mp
    apply nonpos_of_mul_nonpos_right _ (hp j)
    rw [compare (by omega : j < n) hk]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (ht j) (by positivity)) (by
      have he : (k:ℝ) ≤ j := by exact_mod_cast hj
      linarith)

theorem mode_bound (hk : k ≤ n) :
    (1+radius n k)^n ≤ ((n:ℝ)+1)*term n (radius n k) k := by
  rw [add_comm,add_pow]
  apply le_trans (b := ∑ _j ∈ range (n+1),term n (radius n k) k)
  · apply sum_le_sum
    intro j hj
    simpa [term,mul_comm] using mode hk (Nat.le_of_lt_succ (mem_range.mp hj))
  simp

end Boundary

open Lean in
run_cmd do
  for n in #[``Boundary.radius_nn, ``Boundary.radius_power, ``Boundary.step_term, ``Boundary.compare, ``Boundary.mode, ``Boundary.mode_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
