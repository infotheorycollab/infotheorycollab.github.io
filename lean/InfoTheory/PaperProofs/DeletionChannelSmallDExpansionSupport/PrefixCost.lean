import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.PrefixSum
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Entropy

/-! The cost of coding the available prefix by stationary probabilities.
A missing mass δ contributes at most 1 + δ m log 2 to the discrepancy. -/
noncomputable section
open Real Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

theorem deficit_atom {p q : ℝ} (hp : 0 ≤ p) (hq : p ≤ q) (m : ℕ) :
    -(q*log q) ≤ p * (-log q) + ((q-p) * (m*log 2) + 1/2^m) := by
  by_cases h : p = q
  · subst p
    linarith [show (0:ℝ) < 1/2^m by positivity]
  have ht := lt_of_le_of_ne hq h
  have ha : 0 < q-p := by linarith
  have hb : q-p ≤ q := by linarith
  have hh := tilted_atom ha.le (by positivity : (0:ℝ) < 1/2^m) 0
  rw [log_div ha.ne' (by positivity),one_div,log_inv,log_pow,exp_zero] at hh
  rw [one_div]
  linarith [mul_le_mul_of_nonneg_left (log_le_log ha hb) ha.le]

namespace StationaryLaw

variable (X : StationaryLaw) {d : ℝ} (hd : 0 ≤ d) (hu : d < 1)

def prefixCost (Y : StationaryLaw) (d : ℝ) (n m : ℕ) :=
  ∑ z : Word m, X.prefixMass d n (List.ofFn z) * (-log (Y.prob (List.ofFn z)))

include hd hu

theorem prefix_cost_bounds (n m : ℕ) :
    let Y := X.thinned hd hu
    X.prefixCost Y d n m ≤ Y.H m ∧
    Y.H m ≤ X.prefixCost Y d n m + (X.shortMass d n m * (m * log 2) + 1) := by
  let Y := X.thinned hd hu
  have hp (w) : 0 ≤ X.prefixMass d n w := by
    apply sum_nonneg
    intro y _
    apply mul_nonneg (X.trace_nonneg hd hu n y)
    unfold starts
    split <;> norm_num
  have hq (w) : X.prefixMass d n w ≤ Y.prob w := X.trace_prefix hd hu n w
  constructor
  · apply sum_le_sum
    intro z _
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_right (hq _)
      (neg_nonneg.mpr (log_nonpos (Y.nonneg _) (Y.atom_le _)))
  · have hh := sum_le_sum (s := univ) fun (z : Word m) _ =>
      deficit_atom (hp (List.ofFn z)) (hq _) m
    have ht : ∑ _ : Word m, (1:ℝ)/2^m = 1 := by
      simp [Word]
    rw [sum_add_distrib,sum_add_distrib,← sum_mul,sum_sub_distrib,Y.total,ht,
      show 1 - ∑ z : Word m, X.prefixMass d n (List.ofFn z) = X.shortMass d n m by
        linarith [X.prefix_total hd hu m n]] at hh
    exact hh

end StationaryLaw
open Lean in
run_cmd do
  for nm in #[``deficit_atom,``StationaryLaw.prefix_cost_bounds] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
