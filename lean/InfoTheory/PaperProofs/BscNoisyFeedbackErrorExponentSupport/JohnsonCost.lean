import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonCharge
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonAverage
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonCube

/-! The excess over the constant coefficient costs only the number of
degrees of freedom below the cutoff, times a polynomial. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Finset Spectrum
variable {n w t k : ℕ} (hn : 2*w ≤ n) {V z a : ℝ}

theorem mult_sum (n k : ℕ) :
    ∑ i ∈ range (k+1), multiplicity n i = (n.choose k:ℝ) := by
  induction k with
  | zero => simp [multiplicity]
  | succ k ih =>
    rw [sum_range_succ,ih]
    simp [multiplicity]

include hn in
theorem cost_mult (hk : k ≤ w) (t : ℕ) :
    (∑ i ∈ range k, multiplicity n i)+t*multiplicity n k ≤
    (t+1:ℝ)*(n.choose k:ℝ) := by
  have he := mult_sum n k
  rw [sum_range_succ] at he
  have h₁ : 0 ≤ ∑ i ∈ range k, multiplicity n i := by
    exact Finset.sum_nonneg fun i hi => (mult_pos (by have := mem_range.mp hi; omega)).le
  have h₂ := (mult_pos (show 2*k ≤ n by omega)).le
  rw [← he]
  nlinarith [mul_nonneg (Nat.cast_nonneg t) h₁]

theorem diag_upper (x : Slice n w) (ha : 0 ≤ a) (hw : a*w ≤ 1/2)
    (hk : k ≤ w) (hz : 0 ≤ z) (hv : 0 ≤ V)
    (h : ∀ d ≤ n, V*(commonCount n w d:ℝ)*(1-a*d/2)^t ≤ z^d) :
    V*(n.choose w:ℝ)^2*diag hn a k t ≤ ((t:ℝ)+1)*(n.choose k:ℝ)*(1+z)^n := by
  have C := step_chain hn ha hw x
  have he := C.diagonal_charge (Nat.lt_succ_of_le hk) t
  have hi := he.trans (mul_le_mul_of_nonneg_right (cost_mult hn hk t)
    (C.positive t (Nat.zero_lt_succ w)))
  refine (mul_le_mul_of_nonneg_left hi (mul_nonneg hv (sq_nonneg (n.choose w:ℝ)))).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (return_upper hn x hz h) (by positivity)

theorem local_lower {r : ℕ} (hr : r ≤ w) (hv : 0 ≤ V)
    (h : ((w.choose r:ℝ)*(n-w).choose r)/(n.choose w:ℝ)*(1-a*r)^t ≤
      killed (step hn a) k t 0) :
    n.choose (2*r)*(V*(commonCount n w (2*r):ℝ)*(1-a*r)^t) ≤
      V*(n.choose w:ℝ)^2*killed (step hn a) k t 0 := by
  apply le_trans _ (mul_le_mul_of_nonneg_left h (mul_nonneg hv (sq_nonneg (n.choose w:ℝ))))
  have hW : (0:ℝ)<n.choose w := by exact_mod_cast Nat.choose_pos (show w ≤ n by omega)
  have hb := congrArg (fun v : ℕ => (v:ℝ)) (shell_balance hn hr)
  push_cast at hb
  apply le_of_eq
  field_simp
  linear_combination - V*(1-a*r)^t*hb

end
open Lean Elab Command in
run_cmd do
  for result in #[``mult_sum,``cost_mult,``diag_upper,``local_lower] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
