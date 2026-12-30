import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonRow

/-! A nonnegative and lazy walk on the dual degrees of the slice. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Matrix Finset Family
variable {n w i j : ℕ} (hn : 2*w ≤ n) {a : ℝ}

theorem coeff_diagonal (hi : i ≤ w) :
    0 ≤ coeff (tower n w hn) i (moment n w ((tower n w hn).P i)) := by
  let f := tower n w hn
  change 0 ≤ trace (moment n w (f.P i)*f.P i)/multiplicity n i
  refine div_nonneg ?_ (mult_pos (by omega)).le
  rw [Matrix.trace]
  refine Finset.sum_nonneg fun x _ => ?_
  rw [Matrix.diag_apply,Matrix.mul_apply]
  refine Finset.sum_nonneg fun y _ => ?_
  change 0 ≤ ((x.val ∩ y.val).card:ℝ)*f.P i x y*f.P i y x
  have he : f.P i y x = f.P i x y := congrArg (fun A : Mat n w => A x y) (f.symm i hi)
  rw [he,mul_assoc]
  exact mul_nonneg (by positivity) (mul_self_nonneg _)

theorem coeff_down (hi : i+1 ≤ w) :
    0 ≤ coeff (tower n w hn) (i+1) (moment n w ((tower n w hn).P i)) := by
  have he := coeff_neighbor hn hi
  exact nonneg_of_mul_nonneg_left (he.trans_ge (mul_nonneg (by positivity)
    (eigen_top hn hi).le)) (eigen_top hn (by omega))

theorem coeff_nonneg (hi : i ≤ w) (hj : j ≤ w) :
    0 ≤ coeff (tower n w hn) i (moment n w ((tower n w hn).P j)) := by
  rcases lt_trichotomy i j with h|h|h
  · by_cases h' : i+1 < j
    · exact (coeff_far hn hi hj (.inl h')).symm.le
    have : j=i+1 := by omega
    subst j
    have he := coeff_symm hn (tower n w hn) hi hj
    exact nonneg_of_mul_nonneg_left (he.trans_ge (mul_nonneg (coeff_down hn hj)
      (mult_pos (by omega)).le)) (mult_pos (by omega))
  · subst j
    exact coeff_diagonal hn hi
  by_cases h' : j+1 < i
  · exact (coeff_far hn hi hj (.inr h')).symm.le
  have : i=j+1 := by omega
  subst i
  exact coeff_down hn hi

theorem step_lazy (ha : 0 ≤ a) (hw : a*w ≤ 1/2) (hi : i ≤ w) :
    1/2 ≤ step hn a i i := by
  rw [step,ite_eq_left rfl]
  exact le_add_of_le_of_nonneg (by linarith) (mul_nonneg ha (coeff_diagonal hn hi))

theorem step_nonneg (ha : 0 ≤ a) (hw : a*w ≤ 1/2) (hi : i ≤ w) (hj : j ≤ w) :
    0 ≤ step hn a i j := by
  rw [step]
  refine add_nonneg ?_ (mul_nonneg ha (coeff_nonneg hn hi hj))
  split <;> linarith

theorem test_nonneg (ha : 0 ≤ a) (hw : a*w ≤ 1/2) (x y : Slice n w) :
    0 ≤ test a x y := by
  unfold test
  rw [mul_sub]
  have ht : 0 ≤ a*((x.val ∩ y.val).card:ℝ) := by positivity
  linarith

end
open Lean Elab Command in
run_cmd do
  for result in #[``coeff_diagonal,``coeff_down,``coeff_nonneg,``step_lazy,``step_nonneg,``test_nonneg] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
