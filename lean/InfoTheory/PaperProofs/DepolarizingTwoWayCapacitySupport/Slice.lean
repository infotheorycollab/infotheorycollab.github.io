import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Trace
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Finset
def slice (p : ℝ) (c : ℕ → ℝ) (j : ℕ) := p*c (j+1)+(1-p)*c j

theorem slice_commute (p q : ℝ) (c : ℕ → ℝ) : slice p (slice q c) = slice q (slice p c) := by
  funext i
  simp only [slice]
  ring

theorem slice_expect (n : ℕ) (c : ℕ → ℝ) (p : ℝ) :
    expect n (slice p c) p = expect (n+1) c p := by
  let h (j : ℕ) := (n.choose j : ℝ)*p*c (j+1)*p^j*(1-p)^(n-j)
  let g (j : ℕ) := (n.choose j : ℝ)*(1-p)*c j*p^j*(1-p)^(n-j)
  have he : expect n (slice p c) p = ∑ j ∈ range (n+1), (g j+h j) := by
    refine sum_congr rfl (fun j hj => ?_)
    simp only [g,h,slice]
    ring
  have hz : g (n+1) = 0 := by simp [g]
  rw [he,sum_add_distrib]
  have hg : (∑ j ∈ range (n+1), g j) = ∑ j ∈ range (n+2), g j := by
    rw [sum_range_succ g (n+1),hz,add_zero]
  rw [hg,sum_range_succ']
  unfold expect
  conv_rhs => rw [sum_range_succ']
  have hg0 : g 0 = ((n+1).choose 0:ℝ)*c 0*p^0*(1-p)^(n+1-0) := by
    simp [g,pow_succ]; ring
  rw [add_right_comm,hg0,← sum_add_distrib]
  congr 1
  refine sum_congr rfl (fun j hj => ?_)
  simp only [g,h,Nat.choose_succ_succ,Nat.cast_add,Nat.succ_sub_succ,pow_succ]
  by_cases he : j = n
  · subst j
    simp
    ring
  have hj' : j < n := by simp only [mem_range] at hj; omega
  rw [show n-j = n-(j+1)+1 by omega,pow_succ]
  ring

theorem mixture (n : ℕ) (c : ℕ → ℝ) (p q r : ℝ) :
    expect (n+1) c ((1-r)*p+r*q) =
      (1-r)*expect n (slice p c) ((1-r)*p+r*q) + r*expect n (slice q c) ((1-r)*p+r*q) := by
  rw [← slice_expect]
  unfold expect
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl (fun j hj => ?_)
  simp only [slice]
  ring

theorem slice_iterate (e : ℕ) (p q : ℝ) (c : ℕ → ℝ) :
    (slice q)^[e] (slice p c) = slice p ((slice q)^[e] c) := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply',slice_commute]

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.slice_commute, ``PPT.slice_expect, ``PPT.mixture, ``PPT.slice_iterate] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
