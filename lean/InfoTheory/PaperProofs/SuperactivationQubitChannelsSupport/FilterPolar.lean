import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.FilterMinor

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels.Filter
open Matrix
open scoped Kronecker Matrix ComplexOrder ComplexConjugate Classical

def diff (X : Joint) (i j : Qb) (t : ℂ) :=
  (block X i i + t • block X i j).det - (block X j j - t • block X i j).det

lemma diff_inv {X Y : Joint} (hxy : X*Y = 1) (hyx : Y*X = 1)
    (i j : Qb) (h : i ≠ j) (t : ℂ) :
    diff X i j t + X.det * diff Y i j t = 0 := by
  have ha := complementary hxy i j h (t • 1)
  have hb := complementary hyx i j h (t • 1)
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul] at ha hb
  have hd : X.det * (block Y i i + t • block Y i j).det =
      (block X j j - t • block X i j).det := by
    rw [hb,← mul_assoc,← det_mul,hxy,det_one,one_mul]
  unfold diff
  rw [mul_sub,ha,hd]
  ring

def R (X : Joint) : Joint := (1 : Single) ⊗ₖ trL X - X

lemma block_R (X : Joint) (i j : Qb) : block (R X) i j = (block X i j).adjugate := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [block,R,trL,Matrix.adjugate_fin_two,Matrix.one_apply,Fin.sum_univ_two]

lemma block_add_smul (X Y : Joint) (d : ℂ) (i j : Qb) :
    block (X + d • Y) i j = block X i j + d • block Y i j := by
  ext a b
  rfl

lemma block_mul (X Y : Joint) (i j k l : Qb) (h : k ≠ l) :
    block (X * Y) i j = block X i k * block Y k j + block X i l * block Y l j := by
  ext a b
  fin_cases k <;> fin_cases l <;>
    simp_all [block, Matrix.mul_apply, Fintype.sum_prod_type,Fin.sum_univ_two] <;> ring

lemma block_one_self (i : Qb) : block 1 i i = 1 := by
  ext a b
  simp [block,Matrix.one_apply]

lemma block_one_cross {i j : Qb} (h : i ≠ j) : block 1 i j = 0 := by
  ext a b
  simp [block,Matrix.one_apply,h]

/-- Polarization of the determinant of an adjugate plus a perturbation. -/
lemma polar (A B C D : Single) (t d : ℂ) :
    (A.adjugate + d • C + t • (B.adjugate + d • D)).det =
      (A + t • B).det + d^2 * (C+t • D).det +
        d * ((A*C).trace + t*((A*D).trace + (B*C).trace) + t^2*(B*D).trace) := by
  simp [Matrix.adjugate_fin_two,Matrix.det_fin_two,Matrix.trace, Matrix.mul_apply,Fin.sum_univ_two]
  ring

lemma diff_expand {X Y : Joint} (hxy : X*Y = 1) (hyx : Y*X = 1)
    (i j : Qb) (h : i ≠ j) (t d : ℂ) :
    diff (R X + d • Y) i j t = diff X i j t + d^2 * diff Y i j t := by
  have a := block_mul X Y i i i j h
  have b := block_mul Y X j j i j h
  have c := block_mul X Y i j i j h
  have e := block_mul Y X i j i j h
  rw [hxy,block_one_self] at a
  rw [hyx,block_one_self] at b
  rw [hxy,block_one_cross h] at c
  rw [hyx,block_one_cross h] at e
  have hab := congrArg Matrix.trace (a.symm.trans b)
  have hc := congrArg Matrix.trace c.symm
  have he := congrArg Matrix.trace e.symm
  rw [trace_add,trace_add,trace_mul_comm (block Y j i),trace_mul_comm (block Y j j)] at hab
  rw [trace_add,trace_zero] at hc
  rw [trace_add,trace_zero,trace_mul_comm (block Y i i),trace_mul_comm (block Y i j)] at he
  unfold diff
  simp only [block_add_smul,block_R,sub_eq_add_neg,← neg_smul,polar]
  linear_combination d * hab + (d*t) * hc + (d*t) * he

theorem diff_zero {X : Joint} (hx : IsUnit X.det) {d : ℂ} (hd : d^2 = X.det)
    (i j : Qb) (h : i ≠ j) (t : ℂ) :
    diff (R X + d • X⁻¹) i j t = 0 := by
  have a := Matrix.mul_nonsing_inv X hx
  have b := Matrix.nonsing_inv_mul X hx
  rw [diff_expand a b i j h,hd,diff_inv a b i j h]

open Lean in
run_cmd do
  for n in #[``diff_inv, ``block_R, ``block_mul, ``polar, ``diff_expand, ``diff_zero] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels.Filter
end
