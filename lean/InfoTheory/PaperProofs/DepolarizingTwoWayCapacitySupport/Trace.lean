import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Sectors
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Finset

variable {n : ℕ} {c v : ℕ → ℝ} {M x : ℝ}

theorem trace_bound (h : ∀ j ≤ n, |v j| ≤ M) (x : ℝ) :
    |expect n v x| ≤ M*(|x|+|1-x|)^n := by
  unfold expect
  rw [add_pow,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  have hh := h j (Nat.le_of_lt_succ (mem_range.mp hj))
  simp only [abs_mul,abs_pow,Nat.abs_cast]
  calc
    _ = |v j| * (|x| ^ j * |1-x| ^ (n-j) * ↑(n.choose j)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)

theorem shifted_bound (h : Paired n c v) (hm : ∀ j ≤ n, |v j| ≤ M)
    (hl : 1/2 ≤ x) (hu : x ≤ 3/2) :
    |expect n c x| ≤ M := by
  rw [shift_real h]
  have hh := trace_bound hm (x-1/2)
  rwa [abs_of_nonneg (show 0 ≤ x-1/2 by linarith),
    abs_of_nonneg (show 0 ≤ 1-(x-1/2) by linarith),show x-1/2+(1-(x-1/2)) = 1 by ring,one_pow,mul_one] at hh

theorem fidelity_bound (h : Paired n c v) (hm : ∀ j ≤ n, |v j| ≤ M)
    (hl : 0 ≤ x) (hu : x ≤ 1) :
    |expect n c x| ≤ M*2^n := by
  have hp := (abs_nonneg _).trans (hm 0 (Nat.zero_le _))
  rw [shift_real h]
  refine (trace_bound hm _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ n) hp)
  rw [abs_of_nonneg (show 0 ≤ 1-(x-1/2) by linarith)]
  rcases le_total (1/2) x with hx|hx
  · rw [abs_of_nonneg (by linarith : 0 ≤ x-1/2)]
    linarith
  rw [abs_of_nonpos (by linarith : x-1/2 ≤ 0)]
  linarith

theorem identity_expect (n : ℕ) (x : ℝ) : expect n (fun _ => 1) x = 1 := by
  have h := add_pow x (1-x) n
  rw [show x+(1-x) = 1 by ring,one_pow] at h
  apply Eq.trans _ h.symm
  unfold expect
  exact sum_congr rfl fun _ _ => by ring


theorem identity_paired (n : ℕ) : Paired n (fun _ => 1) (fun _ => 1) := by
  have h (x y : ℂ) : sector n (fun _ => 1) x y = (x+y)^n := by
    rw [add_pow]
    unfold sector
    refine sum_congr rfl (fun _ _ => ?_)
    push_cast
    ring
  intro x y
  rw [h,h,show (x-y)/2+(x+3*y)/2 = x+y by ring]

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.trace_bound, ``PPT.shifted_bound, ``PPT.fidelity_bound, ``PPT.identity_expect, ``PPT.identity_paired] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
