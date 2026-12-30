import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.UnsafeCost

/-! Stationary average of the unsafe-block bound. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
open Mask Align

variable (X : StationaryLaw) {d : ℝ}

theorem avg_mark (hd : 0 ≤ d) (hu : d ≤ 1/4000) (L i N : ℕ) (hi : i*L+L ≤ N) :
    X.avg d N (fun _ D => excessMark (slice D (i*L) L)) ≤ exp (-(L:ℝ)/2000) := by
  have he := X.avg_separate (fun _ : Word L => 1) excessMark d _ _ _ hi hi
  simp only [one_mul,mul_one,X.total] at he
  rw [he]
  have hx : ∑ D : Word L, weight d D * excessMark D =
      exp (-(L:ℝ)/1000) * (1+d*(exp 1-1))^L := by
    rw [← exp_deletions,mul_sum]
    exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
  rw [hx]
  have hh : 0 ≤ d*(exp 1-1) := mul_nonneg hd (sub_nonneg.mpr (one_le_exp (by norm_num)))
  have ht := pow_le_pow_left₀ (by positivity : 0 ≤ d*(exp 1-1)+1) (add_one_le_exp _) L
  rw [add_comm _ 1,← exp_nat_mul] at ht
  refine le_trans (mul_le_mul_of_nonneg_left ht (exp_pos _).le) ?_
  rw [← exp_add,exp_le_exp]
  have hz : d*(exp 1-1) ≤ 1/2000 := by nlinarith [exp_one_lt_three]
  linarith [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg L)]

theorem avg_bad_mark (d : ℝ) (L i j N : ℕ) (hi : i*L+L ≤ N) (hj : j*L+L ≤ N) :
    X.avg d N (fun x D => badBit (slice x (j*L) L) * (deletions (slice D (i*L) L):ℝ)) =
      X.badMass L * (L*d) := by
  rw [X.avg_separate badBit (fun D => (deletions D:ℝ)) d _ _ _ hj hi,mean_deletions]
  simp only [badBit,mul_ite,mul_one,mul_zero,← sum_filter,badMass,probN]
  simp

theorem avg_flag (hd : 0 ≤ d) (hu : d ≤ 1/4000) (L i N : ℕ) (hi : (i+2)*L ≤ N) :
    X.avg d N (fun x D => if Unsafe (source L x) (observed L x D) L i then 1 else 0) ≤
      exp (-(L:ℝ)/2000) + 3 * X.badMass L * (L*d) := by
  let f (j : ℕ) (x D : Stream) := badBit (slice x (j*L) L) * (deletions (slice D (i*L) L):ℝ)
  let g (_x D : Stream) := excessMark (slice D (i*L) L)
  have ht (j : ℕ) (hj : j ≤ i+1) : j*L + L ≤ N := by
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right _ (by omega)).trans hi
  have he (j) (hj : j ≤ i+1) : X.avg d N (f j) = X.badMass L * (L*d) :=
    X.avg_bad_mark d L i j N (ht i (by omega)) (ht j hj)
  refine le_trans (X.avg_le (g := fun x D => g x D + f (i-1) x D + f i x D + f (i+1) x D)
    hd (by linarith) N (fun x D => flag_point x D L i)) ?_
  rw [X.avg_add d N (fun x D => g x D + f (i-1) x D + f i x D) (f (i+1)),
    X.avg_add d N (fun x D => g x D + f (i-1) x D) (f i),X.avg_add d N g (f (i-1)),
    he (i-1) (by omega),he i (by omega),he (i+1) le_rfl]
  unfold g
  linarith [X.avg_mark hd hu L i N (ht i (by omega))]

open Lean in
run_cmd do
  for nm in #[``avg_mark,``avg_bad_mark,``avg_flag] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
end
