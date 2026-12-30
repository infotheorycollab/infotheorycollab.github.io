import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Forest
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-! Lemma 1(1). A weighted powerset sum avoids any Stirling estimates. -/
noncomputable section
open scoped Classical
open Finset Real
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

theorem mask_bound (L k : ℕ) :
    ((smallMasks L k).card : ℝ) ≤ (33/32 : ℝ)^L * 32^k := by
  calc
    _ = ∑ _s ∈ smallMasks L k, (1 : ℝ) := by simp
    _ ≤ ∑ s ∈ smallMasks L k, (1/32 : ℝ)^s.card * 32^k := by
      refine sum_le_sum fun s hs => ?_
      rw [one_div, inv_pow, le_inv_mul_iff₀ (by positivity), mul_one]
      exact pow_le_pow_right₀ (by norm_num) (mem_filter.mp hs).2
    _ ≤ ∑ s ∈ (univ : Finset (Fin L)).powerset, (1/32 : ℝ)^s.card * 32^k :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
    _ = _ := by
      rw [← sum_mul]
      have h := prod_one_add (f := fun _ : Fin L => (1/32 : ℝ)) univ
      simp only [prod_const, card_univ, Fintype.card_fin] at h
      rw [← h]
      norm_num

theorem bad_count_real (L : ℕ) :
    ((badWords L).card : ℝ) ≤ (6/5 : ℝ)^L := by
  let k := 5 * (L / 1000)
  have hk : 200 * k ≤ L := by unfold k; omega
  have h : (2048 : ℝ)^k ≤ (11/10 : ℝ)^L := by
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 11/10) hk)
    rw [pow_mul (11/10 : ℝ) 200]
    apply pow_le_pow_left₀ <;> norm_num
  calc
    _ ≤ ((smallMasks L k).card : ℝ)^2 * 2^k := by exact_mod_cast bad_count L
    _ ≤ ((33/32 : ℝ)^L * 32^k)^2 * 2^k :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (mask_bound L k) _) (by positivity)
    _ = ((33/32 : ℝ)^2)^L * 2048^k := by
      rw [mul_pow, mul_assoc, ← pow_mul, Nat.mul_comm L, pow_mul, ← pow_mul (32 : ℝ), Nat.mul_comm k,
        pow_mul, ← mul_pow]
      norm_num
    _ ≤ ((33/32 : ℝ)^2)^L * (11/10)^L :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ _ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

/-- Fair probability of the bad event with the paper's explicit c₀ = 1/4.
The estimate also holds below the manuscript's cutoff. -/
theorem bad_probability (L : ℕ) :
    ((badWords L).card : ℝ) / 2^L ≤ exp (-2 * (1/4 : ℝ) * L) := by
  have he : exp (1/2) ≤ 5/3 := by
    have h : exp (1/2)^2 < (5/3 : ℝ)^2 := by
      rw [sq, ← exp_add, show (1/2 : ℝ) + 1/2 = 1 by norm_num]
      linarith [Real.exp_one_lt_d9]
    nlinarith
  rw [mul_comm _ (L : ℝ), exp_nat_mul, show -2 * (1/4 : ℝ) = -(1/2) by norm_num,
    exp_neg, div_le_iff₀ (by positivity), ← mul_pow]
  apply (bad_count_real L).trans
  apply pow_le_pow_left₀ (by norm_num)
  rw [le_inv_mul_iff₀ (by positivity)]
  linarith

open Lean in
run_cmd do
  for nm in #[``mask_bound, ``bad_count_real, ``bad_probability] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
