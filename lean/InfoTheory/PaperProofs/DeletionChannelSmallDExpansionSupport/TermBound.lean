import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.WeightedDiff

/-! One geometric majorant controls every block starting at length two, including the short blocks before localization applies. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

open Mask Stretch Spectral

theorem short_difference (hn : 2 ≤ n) (hu : n < 1000) {z : ℂ}
    (hz : ‖z‖ ≤ 1/10000) (x : Word n) : ‖averageDiff z x‖ ≤ 12*n := by
  have hh : ‖z‖ * n ≤ 1/4 := by
    have ht : (n:ℝ) < 1000 := by exact_mod_cast hu
    linarith [mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg (α := ℝ) n)]
  rw [difference_sum hn]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ D : Word n, ‖weightC z D‖ * exp (deletions D : ℝ) * (4*n) := by
      apply sum_le_sum
      intro D _
      rw [norm_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((diff_bound x D).trans ?_) (norm_nonneg _)
      exact le_mul_of_one_le_left (by positivity) (one_le_exp_iff.mpr (Nat.cast_nonneg _))
    _ ≤ _ := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (moment_bound hh) (by positivity :
        (0:ℝ) ≤ 4*n)).trans_eq (by ring)

theorem term_bound {w : List Bool → ℂ} {B : ℝ} (hb : 0 ≤ B)
    (hw : ∀ x, ‖w x‖ ≤ B * exp ((x.length:ℝ)/10000) / 2^x.length)
    {z : ℂ} (hz : ‖z‖ ≤ 1/10000) (hn : 2 ≤ n) :
    ‖term w z n‖ ≤ B * (36*n) * exp (-(n:ℝ)/2000) := by
  rcases le_or_gt 1000 n with hu|hu
  · refine (decay hb hw hz hu).trans ?_
    gcongr
    norm_num
  have hv : B * exp ((n:ℝ)/10000) ≤ B * (3*exp (-(n:ℝ)/2000)) := by
    apply mul_le_mul_of_nonneg_left _ hb
    rw [← div_le_iff₀ (exp_pos _),← exp_sub]
    have ht : (n:ℝ) < 1000 := by exact_mod_cast hu
    exact (exp_le_exp.mpr (by linarith : (n:ℝ)/10000 - -n/2000 ≤ 1)).trans exp_one_lt_three.le
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _x : Word n, (B * exp ((n:ℝ)/10000) / 2^n) * (12*n) := by
      apply sum_le_sum
      intro x _
      rw [norm_mul]
      exact mul_le_mul (by simpa using hw (List.ofFn x)) (short_difference hn hu hz x)
        (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      simp only [Word,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
      field_simp
      rw [neg_div] at hv
      linarith

open Lean in
run_cmd do
  for nm in #[``short_difference,``term_bound] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
end
