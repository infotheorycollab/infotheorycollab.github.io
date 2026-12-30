import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonIncidence

/-! Lifting an orthogonal decomposition along one step of the Boolean lattice. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Matrix Finset

abbrev Mat (n w : ℕ) := Matrix (Slice n w) (Slice n w) ℝ

def multiplicity (n i : ℕ) : ℝ := n.choose i - (if i=0 then 0 else (n.choose (i-1):ℝ))
def factor (n w i : ℕ) : ℝ := ((w:ℝ)+1-i)*((n:ℝ)-w-i)

structure Family (n w : ℕ) where
  P : ℕ → Mat n w
  symm : ∀ i ≤ w, (P i)ᵀ = P i
  orth : ∀ i ≤ w, ∀ j ≤ w, P i * P j = if i=j then P i else 0
  total : ∑ i ∈ range (w+1), P i = 1
  size : ∀ i ≤ w, trace (P i) = multiplicity n i
  raised : ∀ i ≤ w, (inc n (w+1) w)ᵀ * inc n (w+1) w * P i = factor n w i • P i

variable {n w i j : ℕ}

theorem factor_pos (hn : 2*w < n) (hi : i ≤ w) : 0 < factor n w i := by
  have ht : (w:ℝ)+i < n := by exact_mod_cast (show w+i<n by omega)
  have hu : (i:ℝ) ≤ w := by exact_mod_cast hi
  exact mul_pos (by linarith) (by linarith)

namespace Family

variable (f : Family n w)

def lift (i : ℕ) : Mat n (w+1) :=
  (factor n w i)⁻¹ • (inc n (w+1) w * f.P i * (inc n (w+1) w)ᵀ)

theorem lift_symm (hi : i ≤ w) : (f.lift i)ᵀ = f.lift i := by
  rw [lift,Matrix.transpose_smul,Matrix.transpose_mul,Matrix.transpose_mul,
    Matrix.transpose_transpose,f.symm i hi,Matrix.mul_assoc]

theorem lift_trace (hn : 2*w < n) (hi : i ≤ w) : trace (f.lift i) = multiplicity n i := by
  rw [lift,trace_smul,trace_mul_cycle,f.raised i hi,trace_smul,f.size i hi,
    smul_smul,inv_mul_cancel₀ (factor_pos hn hi).ne',one_smul]

theorem lift_orth (hn : 2*w < n) (hi : i ≤ w) (hj : j ≤ w) :
    f.lift i * f.lift j = if i=j then f.lift i else 0 := by
  let U := inc n (w+1) w
  have he : (U*f.P i*Uᵀ)*(U*f.P j*Uᵀ) = U*(f.P i*(Uᵀ*U*f.P j))*Uᵀ := by
    simp only [Matrix.mul_assoc]
  unfold lift
  rw [Matrix.smul_mul,Matrix.mul_smul,he]
  have h : Uᵀ*U*f.P j = factor n w j • f.P j := f.raised j hj
  rw [h,Matrix.mul_smul,f.orth i hi j hj,Matrix.mul_smul,Matrix.smul_mul,
    inv_smul_smul₀ (factor_pos hn hj).ne']
  split
  · rfl
  simp

theorem lift_action (hn : 2*w < n) (hi : i ≤ w) :
    inc n (w+1) w * (inc n (w+1) w)ᵀ * f.lift i = factor n w i • f.lift i := by
  let U := inc n (w+1) w
  have he : (U*Uᵀ)*(U*f.P i*Uᵀ) = U*(Uᵀ*U*f.P i)*Uᵀ := by
    simp only [Matrix.mul_assoc]
  have h : Uᵀ*U*f.P i = factor n w i • f.P i := f.raised i hi
  rw [lift,Matrix.mul_smul,he,h,Matrix.mul_smul,Matrix.smul_mul,
    inv_smul_smul₀ (factor_pos hn hi).ne',smul_inv_smul₀ (factor_pos hn hi).ne']

def rem : Mat n (w+1) := 1-∑ i ∈ range (w+1), f.lift i

theorem rem_symm : f.remᵀ = f.rem := by
  rw [rem,Matrix.transpose_sub,Matrix.transpose_one,Matrix.transpose_sum]
  exact congrArg (fun X : Mat n (w+1) => 1-X)
    (Finset.sum_congr rfl fun i hi => f.lift_symm (Nat.le_of_lt_succ (mem_range.mp hi)))

theorem lift_rem (hn : 2*w < n) (hi : i ≤ w) : f.lift i*f.rem = 0 := by
  rw [rem,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_sum]
  have h (j) (hj : j ∈ range (w+1)) := f.lift_orth hn hi (Nat.le_of_lt_succ (mem_range.mp hj))
  rw [Finset.sum_congr rfl h,Finset.sum_ite_eq,ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le hi)),sub_self]

theorem rem_lift (hn : 2*w < n) (hi : i ≤ w) : f.rem*f.lift i = 0 := by
  have h := congrArg Matrix.transpose (f.lift_rem hn hi)
  rwa [Matrix.transpose_mul,f.rem_symm,f.lift_symm hi,Matrix.transpose_zero] at h

theorem rem_sq (hn : 2*w < n) : f.rem*f.rem = f.rem := by
  conv_lhs => lhs; rw [rem]
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.sum_mul,Finset.sum_eq_zero,sub_zero]
  exact fun i hi => f.lift_rem hn (Nat.le_of_lt_succ (mem_range.mp hi))

theorem rem_trace (hn : 2*w < n) : trace f.rem = multiplicity n (w+1) := by
  have he (i) (hi : i ∈ range (w+1)) : trace (f.lift i) = trace (f.P i) := by
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [f.lift_trace hn hi',f.size i hi']
  rw [rem,trace_sub,trace_one,trace_sum,Finset.sum_congr rfl he,← trace_sum,
    f.total,trace_one,card_level,card_level]
  simp [multiplicity]

theorem lower_lift (hn : 2*w < n) (hi : i ≤ w) :
    (inc n (w+1) w)ᵀ * f.lift i = f.P i * (inc n (w+1) w)ᵀ := by
  rw [lift,Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,f.raised i hi,
    Matrix.smul_mul,inv_smul_smul₀ (factor_pos hn hi).ne']

theorem lower_rem (hn : 2*w < n) : (inc n (w+1) w)ᵀ * f.rem = 0 := by
  rw [rem,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_sum]
  have he (i) (hi : i ∈ range (w+1)) := f.lower_lift hn (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [Finset.sum_congr rfl he,← Matrix.sum_mul,f.total,Matrix.one_mul,sub_self]

theorem next_action (hn : 2*w < n) (hi : i ≤ w) :
    (inc n (w+2) (w+1))ᵀ * inc n (w+2) (w+1) * f.lift i =
      factor n (w+1) i • f.lift i := by
  rw [up_down,ite_eq_right (by omega : w+1 ≠ 0),Nat.add_sub_cancel,gram,
    Matrix.add_mul,f.lift_action hn hi,Matrix.smul_mul,Matrix.one_mul,← add_smul]
  congr 1
  unfold factor
  push_cast
  ring

theorem rem_action (hn : 2*w < n) :
    (inc n (w+2) (w+1))ᵀ * inc n (w+2) (w+1) * f.rem =
      factor n (w+1) (w+1) • f.rem := by
  rw [up_down,ite_eq_right (by omega : w+1 ≠ 0),Nat.add_sub_cancel,gram,
    Matrix.add_mul,Matrix.mul_assoc,f.lower_rem hn,Matrix.mul_zero,zero_add,
    Matrix.smul_mul,Matrix.one_mul]
  congr 1
  unfold factor
  push_cast
  ring

def extend (hn : 2*w < n) : Family n (w+1) where
  P i := if i=w+1 then f.rem else f.lift i
  symm i hi := by
    split
    · exact f.rem_symm
    exact f.lift_symm (by omega)
  orth i hi j hj := by
    by_cases h : i=w+1
    · subst i
      by_cases h : j=w+1
      · subst j
        simp [f.rem_sq hn]
      simp [h,Ne.symm h,f.rem_lift hn (show j ≤ w by omega)]
    by_cases g : j=w+1
    · subst j
      simp [h,f.lift_rem hn (show i ≤ w by omega)]
    simp [h,g,f.lift_orth hn (show i ≤ w by omega) (show j ≤ w by omega)]
  total := by
    rw [Finset.sum_range_succ,ite_eq_left rfl]
    have he (i) (hi : i ∈ range (w+1)) :
        (if i=w+1 then f.rem else f.lift i) = f.lift i :=
      ite_eq_right (mem_range.mp hi).ne
    rw [Finset.sum_congr rfl he,rem,add_sub_cancel]
  size i hi := by
    split
    · rename_i h
      subst i
      exact f.rem_trace hn
    exact f.lift_trace hn (by omega)
  raised i hi := by
    split
    · rename_i h
      subst i
      exact f.rem_action hn
    exact f.next_action hn (by omega)

def base (n : ℕ) : Family n 0 where
  P _ := 1
  symm _ _ := Matrix.transpose_one
  orth i hi j hj := by simp [show i=0 by omega,show j=0 by omega]
  total := by simp
  size i hi := by simp [trace_one,card_level,multiplicity,show i=0 by omega]
  raised i hi := by simp [up_down,factor,show i=0 by omega]

def tower (n : ℕ) : (w : ℕ) → 2*w ≤ n → Family n w
  | 0,_ => base n
  | w+1,_ => (tower n w (by omega)).extend (by omega)
end Family
end
open Lean Elab Command Family in
run_cmd do
  for result in #[``factor_pos,``lift_symm,``lift_trace,``lift_orth,``lift_action,``rem_symm,
      ``lift_rem,``rem_lift,``rem_sq,``rem_trace,``lower_lift,``lower_rem,
      ``next_action,``rem_action] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
