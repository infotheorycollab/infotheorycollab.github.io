import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonProjection

/-! Eigenvalues of the incidence Gram matrices on the weight slice. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Matrix Finset Family
variable {n w j i : ℕ}

def eigen (n w j i : ℕ) : ℝ := (w-i).choose (j-i) * ((n-j-i).choose (w-j):ℝ)

theorem eigen_step (hn : 2*w < n) (hj : j ≤ w) (hi : i ≤ j) :
    eigen n w j i * factor n w i = ((w:ℝ)+1-j)^2*eigen n (w+1) j i := by
  have ha := Nat.add_one_mul_choose_eq (w-i) (w-j)
  rw [← Nat.choose_symm (show w-j≤w-i by omega),show w-i-(w-j)=j-i by omega,
    ← Nat.choose_symm (show w-j+1≤w-i+1 by omega),show w-i+1-(w-j+1)=j-i by omega,
    show w-i+1=w+1-i by omega] at ha
  have hb := Nat.choose_succ_right_eq (n-j-i) (w-j)
  rw [show n-j-i-(w-j)=n-w-i by omega,show w-j+1=w+1-j by omega] at hb
  have ha' := congrArg (fun x : ℕ => (x:ℝ)) ha
  have hb' := congrArg (fun x : ℕ => (x:ℝ)) hb
  push_cast [Nat.cast_sub (show i ≤ w+1 by omega),Nat.cast_sub hj,
    Nat.cast_sub (show j ≤ w+1 by omega),Nat.cast_sub (show i ≤ n-w by omega),
    Nat.cast_sub (show w ≤ n by omega)] at ha' hb'
  unfold eigen factor
  calc
    _ = (((w:ℝ)+1-i)*(w-i).choose (j-i)) *
        (((n-j-i).choose (w-j):ℝ)*(n-w-i)) := by ring
    _ = _ := by rw [ha',← hb']; ring

theorem eigen_top (hn : 2*w ≤ n) (hi : i ≤ w) :
    0 < eigen n w i i := by
  have he : w-i ≤ n-i-i := by omega
  simpa [eigen] using Nat.choose_pos he

theorem gram_decomp (hn : 2*w ≤ n) (hj : j ≤ w) :
    gram n w j = ∑ i ∈ range (j+1), eigen n w j i • (tower n w hn).P i := by
  induction w, hj using Nat.le_induction with
  | base =>
    rw [gram,inc_diag,Matrix.transpose_one,Matrix.mul_one]
    simpa [eigen] using (tower n j hn).total.symm
  | succ w hj ih =>
    have hw : 2*w < n := by omega
    have ha : 0 < (w:ℝ)+1-j := by
      have hh : (j:ℝ) ≤ w := by exact_mod_cast hj
      linarith
    apply (smul_right_injective _ (pow_ne_zero 2 ha.ne'))
    dsimp only
    rw [← raise_gram n w j hj,ih hw.le,Matrix.mul_sum,Matrix.sum_mul,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
    have hf := factor_pos hw (hi'.trans hj)
    have he : (tower n (w+1) hn).P i = (tower n w hw.le).lift i := by
      simp [tower,Family.extend,show i ≠ w+1 by omega]
    rw [he,Family.lift,Matrix.mul_smul,Matrix.smul_mul,smul_smul,← eigen_step hw hj hi',
      smul_smul,mul_assoc,mul_inv_cancel₀ hf.ne',mul_one]

end
open Lean Elab Command in
run_cmd do
  for result in #[``eigen_step,``eigen_top,``gram_decomp] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
