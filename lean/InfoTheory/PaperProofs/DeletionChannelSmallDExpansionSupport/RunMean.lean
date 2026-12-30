import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunResolve

/-! The sum of the tail probabilities equals the mean, including the converse from a summable tail. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal

variable {n : ℕ}

open Filter
open scoped Topology
namespace RunLaw
variable (p : RunLaw) {μ : ℝ}

def moment (k : ℕ) := (k+1:ℝ) * p.mass k

theorem moment_nonneg (k : ℕ) : 0 ≤ p.moment k := mul_nonneg (by positivity) (p.nonneg k)

theorem tail_partial (n : ℕ) :
    (∑ k ∈ range n, p.tail k) = (∑ k ∈ range n, p.moment k) + n*p.tail n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,ih,p.tail_step n,moment]
    push_cast
    ring

theorem tail_sum (h : HasSum p.moment μ) : HasSum p.tail μ := by
  have ht (n : ℕ) : (∑ k ∈ range n, p.tail k) ≤ μ := by
    let f := fun k : ℕ => p.moment k - n*p.mass k
    have hh : HasSum f (μ - n*1) := h.sub (p.total.mul_left (n:ℝ))
    have hu := hh.summable.sum_le_tsum (range n) (fun k hk => by
      have hx : (n:ℝ) ≤ k := by exact_mod_cast not_lt.mp (mt mem_range.mpr hk)
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (by linarith : (n:ℝ) ≤ k+1) (p.nonneg k)))
    rw [hh.tsum_eq] at hu
    unfold f at hu
    rw [sum_sub_distrib,← mul_sum] at hu
    rw [tail_partial,tail]
    linarith
  have hn := fun k => (p.tail_unit k).1
  have hs := summable_of_sum_range_le hn ht
  have he : μ ≤ ∑' k, p.tail k := by
    apply le_of_tendsto h.tendsto_sum_nat
    filter_upwards with n
    refine le_trans ?_ (hs.sum_le_tsum (range n) (fun i _ => hn i))
    rw [tail_partial]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (hn _))
  rw [← le_antisymm (hs.tsum_le_of_sum_range_le ht) he]
  exact hs.hasSum

theorem mean_of_tail (h : HasSum p.tail μ) : HasSum p.moment μ := by
  have hs := summable_of_sum_range_le p.moment_nonneg (c := μ) (fun n => by
    have ht := h.summable.sum_le_tsum (range n) (fun i _ => (p.tail_unit i).1)
    rw [h.tsum_eq,tail_partial] at ht
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (p.tail_unit n).1)) ht)
  rw [← (p.tail_sum hs.hasSum).unique h]
  exact hs.hasSum

end RunLaw

open Lean in
run_cmd do
  for nm in #[``RunLaw.moment_nonneg,``RunLaw.tail_partial,``RunLaw.tail_sum,``RunLaw.mean_of_tail] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal
end
