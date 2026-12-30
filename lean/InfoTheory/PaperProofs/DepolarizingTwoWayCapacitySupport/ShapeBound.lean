import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Design
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.FactorEstimates
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Carleman.Design
open Finset
variable {C ε p x : ℝ} (d : Design C ε) {m r : ℕ}

theorem node_pos (hp : 0 < p) (hu : p < 1) {i : ℕ} (hi : i ∈ range (d.n+1)) :
    0 < factor (node d.n i) p := by
  have hc := node_mem d.hn (mem_range_succ_iff.mp hi)
  exact factor_pos hp hu ⟨zero_le_one.trans hc.1,hc.2⟩

theorem poly_pos (hp : 0 < p) (hu : p < 1) (m r : ℕ) :
    0 < d.poly m r p := by
  unfold poly
  rw [factor_four,factor_zero]
  have hh : 0 < 1-p := sub_pos.mpr hu
  exact mul_pos (by positivity) (Finset.prod_pos fun i hi => pow_pos (d.node_pos hp hu hi) _)

theorem nodes_bound (hp : 0 < p) (hu : p < 1) (hx : 0 < x) (hl : x ≤ p) (m : ℕ) :
    ∏ i ∈ range (d.n+1), factor (node d.n i) x ^ d.count m i ≤
      (∏ i ∈ range (d.n+1), factor (node d.n i) p ^ d.count m i) *
        exp (d.total m*((p-x)/(1-p))) := by
  unfold total
  rw [Nat.cast_sum,sum_mul,Real.exp_sum,← prod_mul_distrib]
  refine prod_le_prod₀ (fun i hi => pow_nonneg (d.node_pos hx (hl.trans_lt hu) hi).le _) ?_
  intro i hi
  have hc := node_mem d.hn (mem_range_succ_iff.mp hi)
  exact power_comparison (d.node_pos hx (hl.trans_lt hu) hi).le (d.node_pos hp hu hi).le
    (factor_comparison hp hu hx hl ⟨zero_le_one.trans hc.1,hc.2⟩) _

theorem poly_compare (hp : 0 < p) (hu : p < 1) (hx : 0 ≤ x) (hl : x ≤ p)
    (hm : 0 < m) (hn : p*↑(m+r+d.total m : ℕ) ≤ m) :
    d.poly m r x ≤ d.poly m r p := by
  rcases hx.eq_or_lt with he|he
  · rw [← he,poly,factor_four,mul_zero,zero_pow hm.ne',zero_mul,zero_mul]
    exact (d.poly_pos hp hu m r).le
  have hx' := hl.trans_lt hu
  have hz : (0:ℝ) ∈ Set.Icc (0:ℝ) 2 := by constructor <;> norm_num
  have h₁ := power_comparison (by rw [factor_four]; positivity : 0 ≤ factor 4 x)
    (by rw [factor_four]; positivity : 0 ≤ factor 4 p) (positive_comparison hp x) m
  have h₂ := power_comparison (factor_pos he hx' hz).le (factor_pos hp hu hz).le
    (factor_comparison hp hu he hl hz) r
  have h₃ := d.nodes_bound hp hu he hl m
  have h₄ := mul_le_mul h₁ h₂ (pow_nonneg (factor_pos he hx' hz).le _)
    (by rw [factor_four];positivity)
  have h₅ := mul_le_mul h₄ h₃
    (prod_nonneg fun i hi => pow_nonneg (d.node_pos he hx' hi).le _)
    (by have := factor_pos hp hu hz;rw [factor_four];positivity)
  have hs := exponent_sign (m := m) (r := r+d.total m) hp hu hl
    (by push_cast at hn ⊢;linarith)
  push_cast at hs
  apply le_trans h₅
  have ht := mul_le_of_le_one_right (d.poly_pos hp hu m r).le (Real.exp_le_one_iff.mpr hs)
  rw [add_mul (r:ℝ),Real.exp_add,Real.exp_add] at ht
  unfold poly at ht ⊢
  exact le_trans (le_of_eq (by ring)) ht

end Carleman.Design

open Lean in
run_cmd do
  for n in #[``Carleman.Design.node_pos, ``Carleman.Design.poly_pos, ``Carleman.Design.nodes_bound, ``Carleman.Design.poly_compare] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
