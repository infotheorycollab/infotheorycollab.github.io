import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonMoment

/-! Finite expansion and symmetry of the intersection statistic. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Matrix Finset Family
variable {n w i j : ℕ}

def recover (f : Family n w) : Mat n w →ₗ[ℝ] Mat n w where
  toFun A := ∑ i ∈ range (w+1), coeff f i A • f.P i
  map_add' A B := by simp only [map_add,add_smul,Finset.sum_add_distrib]
  map_smul' c A := by simp only [map_smul,RingHom.id_apply,Finset.smul_sum,smul_assoc]

theorem recover_gram (hn : 2*w ≤ n) (hj : j ≤ w) :
    recover (tower n w hn) (gram n w j) = gram n w j := by
  let f := tower n w hn
  have he (i) (hi : i ∈ range (w+1)) :
      coeff f i (gram n w j) • f.P i = if i ≤ j then eigen n w j i • f.P i else 0 := by
    rw [coeff_gram hn (Nat.le_of_lt_succ (mem_range.mp hi)) hj]
    split <;> simp
  have hh : (range (w+1)).filter (fun i => i ≤ j) = range (j+1) := by
    ext k
    simp only [mem_filter,mem_range]
    omega
  change (∑ i ∈ range (w+1), coeff f i (gram n w j) • f.P i) = _
  rw [sum_congr rfl he,← Finset.sum_filter,hh]
  exact (gram_decomp hn hj).symm

theorem recover_any (hn : 2*w ≤ n) (j : ℕ) :
    recover (tower n w hn) (gram n w j) = gram n w j := by
  by_cases h : j ≤ w
  · exact recover_gram hn h
  have he : gram n w j = 0 := by
    ext x y
    have hxy : (x.val ∩ y.val).card ≤ w := (card_le_card inter_subset_left).trans_eq (card_word x)
    rw [gram_apply,Nat.choose_eq_zero_of_lt (by omega : (x.val ∩ y.val).card < j)]
    simp
  rw [he,map_zero]

theorem recover_moment (hn : 2*w ≤ n) (hi : i ≤ w) :
    let f := tower n w hn
    recover f (moment n w (f.P i)) = moment n w (f.P i) := by
  intro f
  apply lift_linear hn hi ((recover f).comp (moment n w)) (moment n w)
  intro j hj
  rw [LinearMap.comp_apply,moment_gram,map_add,map_smul,map_smul,
    recover_any hn j,recover_any hn (j+1)]

theorem coeff_symm (hn : 2*w ≤ n) (f : Family n w) (hi : i ≤ w) (hj : j ≤ w) :
    coeff f i (moment n w (f.P j))*multiplicity n i =
      coeff f j (moment n w (f.P i))*multiplicity n j := by
  have he (a : Mat n w) (x y) : moment n w a x y = ((x.val ∩ y.val).card:ℝ)*a x y := rfl
  change trace (_ * _)/multiplicity n i*_ = trace (_*_)/multiplicity n j*_
  rw [div_mul_cancel₀ _ (mult_pos (show 2*i ≤ n by omega)).ne',
    div_mul_cancel₀ _ (mult_pos (show 2*j ≤ n by omega)).ne',Matrix.trace,Matrix.trace]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.diag_apply,Matrix.diag_apply,Matrix.mul_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  have ha : f.P i y x = f.P i x y := congrArg (fun A : Mat n w => A x y) (f.symm i hi)
  have hb : f.P j y x = f.P j x y := congrArg (fun A : Mat n w => A x y) (f.symm j hj)
  rw [he,he,ha,hb]
  ring

theorem coeff_far (hn : 2*w ≤ n) (hi : i ≤ w) (hj : j ≤ w)
    (h : i+1 < j ∨ j+1 < i) :
    coeff (tower n w hn) i (moment n w ((tower n w hn).P j)) = 0 := by
  rcases h with h|h
  · have he := coeff_symm hn (tower n w hn) hi hj
    rw [coeff_zeros hn hj h,zero_mul] at he
    exact (mul_eq_zero.mp he).resolve_right (mult_pos (by omega)).ne'
  exact coeff_zeros hn hi h

end
open Lean Elab Command in
run_cmd do
  for result in #[``recover_gram,``recover_any,``recover_moment,``coeff_symm,``coeff_far] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
