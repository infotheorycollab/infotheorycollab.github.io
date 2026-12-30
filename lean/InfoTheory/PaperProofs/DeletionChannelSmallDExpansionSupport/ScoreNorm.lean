import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.ScoreDifference
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.ExpNorm

/-! A quadratic bound for the mixed difference, marked by the number of deletions. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Mask

variable {n : ℕ}

open Spectral

theorem score_bound (x D : Word n) : ‖score x D‖ ≤ n := by
  have hp : (1:ℝ) ≤ subseqCount (List.ofFn x) (read x D) := by
    exact_mod_cast (show 1 ≤ _ from count_pos x D)
  have hu : (subseqCount (List.ofFn x) (read x D) : ℝ) ≤ (2:ℝ)^n := by
    exact_mod_cast (show subseqCount (List.ofFn x) (read x D) ≤ 2^n by
      simpa using count_upper (List.ofFn x) (read x D))
  rw [score,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (log_nonneg hp)]
  refine (log_le_log (by linarith) hu).trans ?_
  rw [log_pow]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])

theorem diff_bound (x D : Word n) : ‖scoreDiff x D‖ ≤ 4*n := by
  have hh (a m : ℕ) (hm : m ≤ n) : ‖restricted x D a m‖ ≤ n :=
    (score_bound _ _).trans (by exact_mod_cast hm)
  unfold scoreDiff
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) (hh 1 (n-1) (by omega))).trans ?_)
  refine (add_le_add (add_le_add (norm_add_le _ _) (hh 0 (n-1) (by omega))) le_rfl).trans ?_
  linarith [score_bound x D,hh 1 (n-2) (by omega : n-2 ≤ n)]

theorem sparse_bound (s : Finset (Word n)) (f : Word n → ℂ) {a : ℝ}
    (ha : 0 ≤ a) (hb : ∀ x, ‖f x‖ ≤ a) (h : ∀ x, x ∉ s → f x = 0) {b : ℝ}
    (hs : (s.card:ℝ) / 2^n ≤ exp (b+b)) :
    rms f ≤ a * exp b := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [rms_sq,← sum_subset (f := fun x => ‖f x‖^2) (subset_univ s) (fun x _ hx => by simp [h x hx])]
  refine (div_le_div_of_nonneg_right (sum_le_sum fun x _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hb x) 2) (by positivity)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_comm,mul_div_assoc,mul_pow,sq (exp b),← exp_add]
  simp only [show Fintype.card (Word n) = 2^n by simp [Word],Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)

theorem score_norm (hn : 1000 ≤ n) (D : Word n) :
    rms (fun x => scoreDiff x D) ≤ 4*n * exp (-(n:ℝ)/1000) * exp (deletions D : ℝ) := by
  rw [mul_assoc,← exp_add]
  by_cases hd : deletions D ≤ n / 1000
  · apply sparse_bound (badWords n) _ (by positivity) (fun x => diff_bound x D)
      (fun x hx => cancel_score x D hn hx hd)
    exact (bad_probability n).trans (exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) (deletions D)]))
  · apply sparse_bound univ _ (by positivity) (fun x => diff_bound x D) (by simp)
    have ht : (n:ℝ) ≤ 1000 * (deletions D : ℝ) := by
      exact_mod_cast (show n ≤ 1000 * deletions D by omega)
    rw [card_univ,show Fintype.card (Word n) = 2^n by simp [Word],Nat.cast_pow,
      Nat.cast_ofNat,div_self (by positivity)]
    exact one_le_exp_iff.mpr (by linarith)

open Lean in
run_cmd do
  for nm in #[``score_bound,``diff_bound,``sparse_bound,``score_norm] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Mask
end
