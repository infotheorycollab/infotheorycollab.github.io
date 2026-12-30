import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.ShapeBound
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Carleman.Design
open Finset
variable {C ε p : ℝ} (d : Design C ε)

def rounding := ∑ i ∈ range (d.n+1), expense (node d.n i)

theorem cost_round (m : ℕ) :
    ∑ i ∈ range (d.n+1), (d.count m i:ℝ)*expense (node d.n i) ≤
      m*(C*log 2)+d.rounding := by
  apply le_trans _ (add_le_add
    (mul_le_mul_of_nonneg_left d.cost (Nat.cast_nonneg (α := ℝ) m)) (le_refl d.rounding))
  rw [mul_sum,rounding,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have hc := node_mem d.hn (mem_range_succ_iff.mp hi)
  have hx := expense_nonneg (show node d.n i ∈ Set.Ico (0:ℝ) 4 from
    ⟨zero_le_one.trans hc.1,by linarith [hc.2]⟩)
  have hh : (d.count m i:ℝ) ≤ d.coeff i*m+1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (d.pos i) (Nat.cast_nonneg m))).le
  linarith only [mul_le_mul_of_nonneg_right hh hx]

theorem poly_log (hp : 0 < p) (hu : p < 1) (m r : ℕ) :
    m*log (2*p) + ((r:ℝ)+d.total m)*log (2*(1-p))
      - (m*(C*log 2)+d.rounding) ≤ log (d.poly m r p) := by
  have hx : 0 < 1-p := sub_pos.mpr hu
  have hi (i : ℕ) (h : i ∈ range (d.n+1)) :
      0 < factor (node d.n i) p ^ d.count m i := pow_pos (d.node_pos hp hu h) _
  have hg : ∑ i ∈ range (d.n+1), (d.count m i:ℝ)*log (2*(1-p)) -
      ∑ i ∈ range (d.n+1), (d.count m i:ℝ)*expense (node d.n i) ≤
      ∑ i ∈ range (d.n+1), log (factor (node d.n i) p ^ d.count m i) := by
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro i h
    have hc := node_mem d.hn (mem_range_succ_iff.mp h)
    rw [Real.log_pow,← mul_sub]
    exact mul_le_mul_of_nonneg_left (factor_low hp hu ⟨zero_le_one.trans hc.1,hc.2⟩)
      (Nat.cast_nonneg _)
  rw [← sum_mul,← Nat.cast_sum] at hg
  unfold poly
  rw [factor_four,factor_zero,Real.log_mul (by positivity) (prod_pos hi).ne',
    Real.log_mul (x := (2*p)^m) (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    Real.log_prod (fun i h => (hi i h).ne')]
  unfold total
  linarith only [hg,d.cost_round m]

end Carleman.Design

open Lean in
run_cmd do
  for n in #[``Carleman.Design.cost_round, ``Carleman.Design.poly_log] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
