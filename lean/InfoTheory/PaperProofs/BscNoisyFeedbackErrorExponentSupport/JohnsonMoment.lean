import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonRadial

/-! The linear statistic given by intersection size acts tridiagonally. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Matrix Finset Family
variable {n w i j : ℕ}

theorem mult_succ (hi : i ≤ n) :
    multiplicity n (i+1)*((i:ℝ)+1) = (n.choose i:ℝ)*(n-2*i-1) := by
  have he := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_succ_right_eq n i)
  push_cast [Nat.cast_sub hi] at he
  simp only [multiplicity,Nat.add_sub_cancel,ne_eq,Nat.succ_ne_zero,↓reduceIte]
  linarith only [he]

theorem mult_pos (hi : 2*i ≤ n) : 0 < multiplicity n i := by
  cases i with
  | zero => simp [multiplicity]
  | succ i =>
    have hi' : i ≤ n := by omega
    have he : (2:ℝ)*(i+1) ≤ n := by exact_mod_cast hi
    have h₀ : (0:ℝ) < n.choose i := by exact_mod_cast Nat.choose_pos hi'
    have h := mult_succ hi'
    have ht : (0:ℝ) < n-2*i-1 := by linarith
    exact pos_of_mul_pos_left (h.trans_gt (mul_pos h₀ ht)) (by positivity)

def moment (n w : ℕ) : Mat n w →ₗ[ℝ] Mat n w where
  toFun A := Matrix.of fun x y => ((x.val ∩ y.val).card:ℝ)*A x y
  map_add' A B := by ext; simp [mul_add]
  map_smul' k A := by ext; simp [mul_left_comm]

theorem choose_step (k j : ℕ) :
    (k:ℝ)*k.choose j = j*(k.choose j:ℝ)+(j+1:ℝ)*k.choose (j+1) := by
  by_cases h : j ≤ k
  · have he := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_succ_right_eq k j)
    push_cast [Nat.cast_sub h] at he
    linarith only [he]
  rw [Nat.choose_eq_zero_of_lt (by omega : k<j),Nat.choose_eq_zero_of_lt (by omega : k<j+1)]
  simp

theorem moment_gram (n w j : ℕ) :
    moment n w (gram n w j) = (j:ℝ) • gram n w j + (j+1:ℝ) • gram n w (j+1) := by
  ext x y
  simp only [moment,LinearMap.coe_mk,AddHom.coe_mk,of_apply,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,gram_apply]
  exact choose_step _ _

def coeff (f : Family n w) (i : ℕ) : Mat n w →ₗ[ℝ] ℝ where
  toFun A := trace (A*f.P i)/multiplicity n i
  map_add' A B := by rw [Matrix.add_mul,trace_add,add_div]
  map_smul' k A := by simp [Matrix.smul_mul,trace_smul,mul_div_assoc]

theorem coeff_proj (hn : 2*w ≤ n) (f : Family n w) (hi : i ≤ w) (hj : j ≤ w) :
    coeff f i (f.P j) = if i=j then 1 else 0 := by
  change trace (f.P j*f.P i)/_ = _
  by_cases h : i=j
  · subst j
    rw [f.orth i hi i hi,ite_eq_left rfl,f.size i hi,div_self (mult_pos (by omega)).ne',
      ite_eq_left rfl]
  rw [f.orth j hj i hi,ite_eq_right (Ne.symm h),trace_zero,zero_div,ite_eq_right h]

theorem coeff_gram (hn : 2*w ≤ n) (hi : i ≤ w) (hj : j ≤ w) :
    coeff (tower n w hn) i (gram n w j) = if i ≤ j then eigen n w j i else 0 := by
  rw [gram_decomp hn hj,map_sum]
  have he (k) (hk : k ∈ range (j+1)) :
      coeff (tower n w hn) i (eigen n w j k • (tower n w hn).P k) =
        if i=k then eigen n w j k else 0 := by
    rw [map_smul,coeff_proj hn _ hi ((Nat.le_of_lt_succ (mem_range.mp hk)).trans hj)]
    split <;> simp
  rw [Finset.sum_congr rfl he,Finset.sum_ite_eq]
  simp only [mem_range,Nat.lt_succ_iff]

theorem coeff_zeros (hn : 2*w ≤ n) (hi : i ≤ w) (hj : j+1 < i) :
    coeff (tower n w hn) i (moment n w ((tower n w hn).P j)) = 0 := by
  let F := (coeff (tower n w hn) i).comp (moment n w)
  apply lift_linear hn (show j ≤ w by omega) F 0
  intro k hk
  change coeff (tower n w hn) i (moment n w (gram n w k)) = 0
  rw [moment_gram,map_add,map_smul,map_smul,coeff_gram hn hi (by omega),
    coeff_gram hn hi (by omega),ite_eq_right (by omega : ¬i≤k),
    ite_eq_right (by omega : ¬i≤k+1),smul_zero,smul_zero,add_zero]

theorem coeff_neighbor (hn : 2*w ≤ n) (hj : j+1 ≤ w) :
    coeff (tower n w hn) (j+1) (moment n w ((tower n w hn).P j))*eigen n w j j =
      ((j:ℝ)+1)*eigen n w (j+1) (j+1) := by
  let F := (coeff (tower n w hn) (j+1)).comp (moment n w)
  have hh : F (gram n w j) = ((j:ℝ)+1)*eigen n w (j+1) (j+1) := by
    rw [LinearMap.comp_apply,moment_gram,map_add,map_smul,map_smul,
      coeff_gram hn hj (by omega),coeff_gram hn hj hj,ite_eq_right (by omega : ¬j+1 ≤ j),
      ite_eq_left le_rfl,smul_zero,zero_add,smul_eq_mul]
  rw [gram_decomp hn (show j ≤ w by omega),sum_range_succ,map_add,map_smul,map_sum] at hh
  have he (i) (hi : i ∈ range j) : F (eigen n w j i • (tower n w hn).P i) = 0 := by
    rw [map_smul,LinearMap.comp_apply,coeff_zeros hn hj (Nat.succ_lt_succ (mem_range.mp hi)),smul_zero]
  rw [Finset.sum_eq_zero he,zero_add,smul_eq_mul,mul_comm] at hh
  exact hh

end
open Lean Elab Command in
run_cmd do
  for result in #[``mult_succ,``mult_pos,``choose_step,``moment_gram,``coeff_proj,
      ``coeff_gram,``coeff_zeros,``coeff_neighbor] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
