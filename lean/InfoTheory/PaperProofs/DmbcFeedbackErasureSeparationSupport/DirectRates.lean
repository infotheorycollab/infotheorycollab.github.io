import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.DirectComponent
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.Model
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Rate arithmetic for message splitting, the flush block and arbitrary final padding. -/
open Finset Filter
namespace InfoTheory.PaperProofs.Dmbc.Direct
noncomputable section
open scoped Classical

variable {I : Type} [Fintype I]

lemma count_one (n : ℕ) (r : ℝ) : 1 ≤ count n r := le_max_left _ _

lemma count_le (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : (count n r : ℝ) ≤ (2 : ℝ) ^ (n*r) := by
  rw [count, Nat.cast_max, Nat.cast_one]
  exact max_le (Real.one_le_rpow (by norm_num) (by positivity)) (Nat.floor_le (by positivity))

lemma le_count (n : ℕ) (r : ℝ) : (2 : ℝ) ^ (n*r-1) ≤ count n r := by
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have h₁ : (1 : ℝ) ≤ count n r := by exact_mod_cast count_one n r
  have h₂ : (⌊(2 : ℝ) ^ (n*r)⌋₊ : ℝ) ≤ count n r := by
    exact_mod_cast (le_max_right 1 ⌊(2 : ℝ) ^ (n*r)⌋₊)
  linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ (n*r))]

lemma count_gap {r R : ℝ} (h : r < R) :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (n*r) ≤ count n R := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (1/(R-r)))] with n hn
  have hh : 1 ≤ (n : ℝ)*(R-r) := (div_le_iff₀ (by linarith)).mp hn
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (show (n : ℝ)*r ≤ n*R-1 by linarith)).trans (le_count n R)

lemma combined (n : ℕ) {Rs : I → ℝ} {Rd : ℝ} (hs : ∀ i, 0 ≤ Rs i) (hd : 0 ≤ Rd) :
    ((count n Rd * ∏ i, count n (Rs i) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n*(Rd + ∑ i, Rs i)) := by
  rw [Nat.cast_mul, Nat.cast_prod, mul_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      mul_sum, Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul (count_le _ hd) (Finset.prod_le_prod₀ (fun i _ => by positivity)
    (fun i _ => count_le _ (hs i))) (by positivity) (by positivity)

lemma blocks {R Rs Rp : I → ℝ} (h : ∀ i, R i = 0 ∨ R i < Rs i + Rp i) :
    ∃ L : ℕ, ∀ i, R i = 0 ∨ (L+1 : ℝ)*R i < L*(Rs i+Rp i) := by
  suffices ∀ᶠ L : ℕ in atTop, ∀ i, R i = 0 ∨ ((L : ℝ)+1)*R i < L*(Rs i+Rp i) from this.exists
  apply eventually_all.mpr
  intro i
  rcases h i with hz|hr
  · exact Eventually.of_forall fun _ => Or.inl hz
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (R i/(Rs i+Rp i-R i)))] with L hL
  exact Or.inr (by linarith [(div_lt_iff₀ (by linarith : 0 < Rs i + Rp i - R i)).mp hL])

lemma split_message (L : ℕ) {r s p : ℝ} (hr : 0 ≤ r)
    (h : r = 0 ∨ ((L : ℝ)+1)*r < L*(s+p)) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, N ≤ (L+1)*(n+1) →
      Nonempty (Fin (count N r) ↪ (Fin L → Fin (count n s) × Fin (count n p))) := by
  let gap := (L : ℝ)*(s+p) - (L+1)*r
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (((L+1)*r + 2*L)/gap))] with n hn N hN
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin]
  rcases h with rfl|hh
  · simp only [count, mul_zero, Real.rpow_zero, Nat.floor_one, max_self]
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
  have hgap : 0 < gap := sub_pos.mpr hh
  have hu : (N : ℝ) ≤ ((L : ℝ)+1)*(n+1) := by exact_mod_cast hN
  have he : N*r ≤ (n*s-1 + (n*p-1))*L := by
    have hw := (div_le_iff₀ hgap).mp hn
    unfold gap at hw
    linarith [mul_le_mul_of_nonneg_right hu hr]
  have hle := (count_le N hr).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) he)
  rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hle
  exact_mod_cast hle.trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul (le_count n s) (le_count n p) (by positivity) (by positivity)) L)

end
end InfoTheory.PaperProofs.Dmbc.Direct
