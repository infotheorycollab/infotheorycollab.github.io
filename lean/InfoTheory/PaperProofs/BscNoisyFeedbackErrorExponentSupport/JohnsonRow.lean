import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonCoupling

/-! The normalized kernel and its reversible transition matrix. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Matrix Finset Family
variable {n w i j : ℕ} (hn : 2*w ≤ n)

def kernel (x y : Slice n w) (i : ℕ) : ℝ :=
  (n.choose w:ℝ)*(tower n w hn).P i x y/multiplicity n i

def step (a : ℝ) (i j : ℕ) : ℝ :=
  (if i=j then 1-a*w else 0) +
    a*coeff (tower n w hn) i (moment n w ((tower n w hn).P j))

def test (a : ℝ) (x y : Slice n w) : ℝ :=
  1-a*((w:ℝ)-(x.val ∩ y.val).card)

theorem kernel_zero (x y : Slice n w) : kernel hn x y 0 = 1 := by
  simp [kernel,degree_zero,multiplicity]

theorem kernel_self (hi : i ≤ w) (x : Slice n w) : kernel hn x x i = 1 := by
  rw [kernel,diagonal hn hi,div_self (mult_pos (by omega)).ne']

theorem step_reversible (a : ℝ) (hi : i ≤ w) (hj : j ≤ w) :
    step hn a i j/multiplicity n j = step hn a j i/multiplicity n i := by
  by_cases h : i = j
  · rw [h]
  rw [step,step,ite_eq_right h,ite_eq_right (Ne.symm h),zero_add,zero_add,
    div_eq_div_iff (mult_pos (by omega)).ne' (mult_pos (by omega)).ne',
    mul_assoc,mul_assoc,coeff_symm hn _ hi hj]

theorem step_far (a : ℝ) (hi : i ≤ w) (hj : j ≤ w)
    (h : i+1 < j ∨ j+1 < i) : step hn a i j = 0 := by
  rw [step,ite_eq_right (by omega : i ≠ j),coeff_far hn hi hj h,mul_zero,zero_add]

theorem kernel_step (a : ℝ) (hi : i ≤ w) (x y : Slice n w) :
    test a x y*kernel hn x y i =
    ∑ j ∈ range (w+1), step hn a i j*kernel hn x y j := by
  let f := tower n w hn
  have he := congrArg (fun A : Mat n w => A x y) (recover_moment hn hi)
  change (∑ j ∈ range (w+1), coeff f j (moment n w (f.P i)) • f.P j) x y =
    ((x.val ∩ y.val).card:ℝ)*f.P i x y at he
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at he
  have hh (j) (hj : j ∈ range (w+1)) :
      step hn a i j*kernel hn x y j =
      (if i=j then (1-a*w)*kernel hn x y j else 0) +
      (a*(n.choose w:ℝ)/multiplicity n i)*(coeff f j (moment n w (f.P i))*f.P j x y) := by
    have hj' : j ≤ w := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [step,add_mul,ite_mul,zero_mul]
    congr 1
    unfold kernel
    have hm := coeff_symm hn f hi hj'
    have h₁ := (mult_pos (show 2*i ≤ n by omega)).ne'
    have h₂ := (mult_pos (show 2*j ≤ n by omega)).ne'
    change a*coeff f i (moment n w (f.P j))*(_*f.P j x y/_) = _
    field_simp
    linear_combination a*(n.choose w:ℝ)*f.P j x y * hm
  rw [sum_congr rfl hh,sum_add_distrib,← Finset.mul_sum,he,Finset.sum_ite_eq,
    ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le hi))]
  unfold test kernel f
  ring

theorem step_sum (a : ℝ) (hi : i ≤ w) (x : Slice n w) :
    ∑ j ∈ range (w+1), step hn a i j = 1 := by
  have he := kernel_step hn a hi x x
  have hh (j) (hj : j ∈ range (w+1)) : step hn a i j*kernel hn x x j = step hn a i j := by
    rw [kernel_self hn (Nat.le_of_lt_succ (mem_range.mp hj)),mul_one]
  rw [sum_congr rfl hh,kernel_self hn hi,test,inter_self,card_word] at he
  simpa using he.symm

end
open Lean Elab Command in
run_cmd do
  for result in #[``kernel_zero,``kernel_self,``step_reversible,``step_far,``kernel_step,``step_sum] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
