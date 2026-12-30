import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonRow

/-! Exact transition rates in terms of the ambient dimension and the degree. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Matrix Finset Family
variable {n w i : ℕ}

theorem choose_ratio (hi : i+1 ≤ w) (hn : 2*w ≤ n) :
    eigen n w (i+1) (i+1)*((n:ℝ)-2*i)*((n:ℝ)-2*i-1) =
    eigen n w i i*((w:ℝ)-i)*((n:ℝ)-w-i) := by
  have ha := Nat.choose_mul_succ_eq (n-(i+1)-(i+1)) (w-(i+1))
  have hb := Nat.add_one_mul_choose_eq (n-(i+1)-i) (w-(i+1))
  rw [show n-(i+1)-(i+1)+1=n-(i+1)-i by omega,
    show n-(i+1)-i-(w-(i+1))=n-w-i by omega] at ha
  rw [show n-(i+1)-i+1=n-i-i by omega,show w-(i+1)+1=w-i by omega] at hb
  have ha' := congrArg (fun x : ℕ => (x:ℝ)) ha
  have hb' := congrArg (fun x : ℕ => (x:ℝ)) hb
  push_cast [Nat.cast_sub (show i≤n-(i+1) by omega),Nat.cast_sub (show i+1≤n by omega),
    Nat.cast_sub (show i≤n-w by omega),Nat.cast_sub (show w≤n by omega),
    Nat.cast_sub (show i≤n-i by omega),Nat.cast_sub (show i≤n by omega),
    Nat.cast_sub (show i≤w by omega)] at ha' hb'
  simp only [eigen,Nat.sub_self,Nat.choose_zero_right,Nat.cast_one,one_mul]
  linear_combination ((n:ℝ)-2*i)*ha'+((n:ℝ)-w-i)*hb'

theorem mult_ratio (hi : i ≤ n) :
    multiplicity n i * ((n:ℝ)-i+1) = (n.choose i:ℝ)*((n:ℝ)-2*i+1) := by
  cases i with
  | zero => simp [multiplicity]
  | succ i =>
    have he := Nat.choose_succ_right_eq n i
    have he' := congrArg (fun x : ℕ => (x:ℝ)) he
    push_cast [Nat.cast_sub (show i ≤ n by omega)] at he'
    simp only [multiplicity,Nat.add_sub_cancel,Nat.succ_ne_zero,↓reduceIte,Nat.cast_add,Nat.cast_one]
    linarith only [he']

theorem down_eq (hn : 2*w ≤ n) (hi : i+1 ≤ w) (a : ℝ) :
    step hn a (i+1) i * ((n:ℝ)-2*i)*((n:ℝ)-2*i-1) =
      a*((i:ℝ)+1)*((w:ℝ)-i)*((n:ℝ)-w-i) := by
  rw [step,ite_eq_right (by omega : i+1 ≠ i),zero_add]
  apply mul_right_cancel₀ (eigen_top hn (show i ≤ w by omega)).ne'
  linear_combination a*((n:ℝ)-2*i)*((n:ℝ)-2*i-1)*(coeff_neighbor hn hi) +
    a*((i:ℝ)+1)*(choose_ratio hi hn)

theorem up_eq (hn : 2*w ≤ n) (hi : i+1 ≤ w) (a : ℝ) :
    step hn a i (i+1) * ((n:ℝ)-2*i)*((n:ℝ)-2*i+1) =
      a*((n:ℝ)-i+1)*((w:ℝ)-i)*((n:ℝ)-w-i) := by
  have hi' : i ≤ n := by omega
  have hm := (mult_pos (show 2*i ≤ n by omega)).ne'
  have hm' := (mult_pos (show 2*(i+1) ≤ n by omega)).ne'
  have h := step_reversible hn a (show i ≤ w by omega) hi
  rw [div_eq_div_iff hm' hm] at h
  have h₁ : (0:ℝ) < n.choose i := by exact_mod_cast Nat.choose_pos hi'
  have h₂ : (0:ℝ)<n-2*i-1 := by
    have he : (2:ℝ)*(i+1) ≤ n := by exact_mod_cast (show 2*(i+1) ≤ n by omega)
    linarith
  apply mul_right_cancel₀ (mul_pos h₁ h₂).ne'
  linear_combination
    - step hn a i (i+1)*((n:ℝ)-2*i)*((n:ℝ)-2*i-1)*(mult_ratio hi') +
    ((n:ℝ)-i+1)*((n:ℝ)-2*i)*((n:ℝ)-2*i-1)*h +
    ((n:ℝ)-i+1)*multiplicity n (i+1)*(down_eq hn hi a) +
    a*((n:ℝ)-i+1)*((w:ℝ)-i)*((n:ℝ)-w-i)*(mult_succ hi')

end
open Lean Elab Command in
run_cmd do
  for result in #[``choose_ratio,``mult_ratio,``down_eq,``up_eq] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
