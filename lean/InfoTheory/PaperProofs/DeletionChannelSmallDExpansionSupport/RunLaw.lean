import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.FullOutput

/-! Run lengths are indexed from one. The raw thinned length may be zero, and its transform is evaluated before adjacent runs are merged. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal

variable {n : ℕ}

structure RunLaw where
  mass : ℕ → ℝ
  nonneg : ∀ n, 0 ≤ mass n
  total : HasSum mass 1

namespace RunLaw
variable (p : RunLaw) {s t : ℝ}

def pgf (s : ℝ) := ∑' n, p.mass n * s^(n+1)

theorem pgf_sum (hs : 0 ≤ s) (hu : s ≤ 1) :
    HasSum (fun n => p.mass n * s^(n+1)) (p.pgf s) := by
  apply Summable.hasSum
  apply Summable.of_nonneg_of_le
    (fun n => mul_nonneg (p.nonneg n) (pow_nonneg hs _)) _ p.total.summable
  exact fun n => mul_le_of_le_one_right (p.nonneg n) (pow_le_one₀ hs hu)

theorem pgf_mono (hs : 0 ≤ s) (ht : s ≤ t) (hu : t ≤ 1) : p.pgf s ≤ p.pgf t :=
  hasSum_le (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs ht _) (p.nonneg n))
    (p.pgf_sum hs (ht.trans hu)) (p.pgf_sum (hs.trans ht) hu)

theorem pgf_bound (hs : 0 ≤ s) (hu : s ≤ 1) : 0 ≤ p.pgf s ∧ p.pgf s ≤ s := by
  refine ⟨tsum_nonneg fun n => mul_nonneg (p.nonneg n) (pow_nonneg hs _),?_⟩
  have ht := p.total.mul_right s
  rw [one_mul] at ht
  exact hasSum_le (fun n => mul_le_mul_of_nonneg_left
    (by rw [pow_succ]; exact mul_le_of_le_one_left hs (pow_le_one₀ hs hu))
    (p.nonneg n)) (p.pgf_sum hs hu) ht

theorem at_one : p.pgf 1 = 1 := by
  simpa [pgf] using p.total.tsum_eq

theorem binomial_transform (d s : ℝ) :
    (∑' n, p.mass n * ∑ k ∈ range (n+2),
      (1-d)^k * d^(n+1-k) * (n+1).choose k * s^k) = p.pgf (d+(1-d)*s) := by
  apply tsum_congr
  intro n
  rw [add_comm d, add_pow]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [mul_pow]
  ring

end RunLaw

open Lean in
run_cmd do
  for nm in #[``RunLaw.pgf_sum,``RunLaw.pgf_mono,``RunLaw.pgf_bound,``RunLaw.at_one,``RunLaw.binomial_transform] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal
end
