import Mathlib.Tactic

/-! Finite point-mass bounds used to normalize shell weights. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Finset
variable {n j k : ℕ} {p : ℝ}

def trial (n k : ℕ) (p : ℝ) := (n.choose k:ℝ)*p^k*(1-p)^(n-k)

theorem trial_nonneg (hp : 0 < p ∧ p < 1) (n k : ℕ) : 0 ≤ trial n k p := by
  unfold trial
  have := hp.1
  have : 0 < 1-p := sub_pos.mpr hp.2
  positivity

theorem trial_sum (n : ℕ) (p : ℝ) : ∑ k ∈ range (n+1), trial n k p = 1 := by
  have he := add_pow p (1-p) n
  rw [show p+(1-p)=1 by ring,one_pow] at he
  rw [he]
  exact sum_congr rfl fun k _ => by unfold trial; ring

theorem trial_bound (hp : 0 < p ∧ p < 1) (hk : k ≤ n) : trial n k p ≤ 1 := by
  rw [← trial_sum n p]
  exact single_le_sum (f:=fun j => trial n j p)
    (fun i _ => trial_nonneg hp n i) (mem_range.mpr (Nat.lt_succ_of_le hk))

theorem trial_step (hj : j < n) (p : ℝ) :
    trial n (j+1) p * (((j:ℝ)+1)*(1-p)) = trial n j p * (((n:ℝ)-j)*p) := by
  have he := congrArg (fun a : ℕ => (a:ℝ)) (Nat.choose_succ_right_eq n j)
  push_cast [Nat.cast_sub hj.le] at he
  unfold trial
  rw [pow_succ,show n-j=n-(j+1)+1 by omega,pow_succ]
  linear_combination p^j * p * (1-p)^(n-(j+1)) * (1-p)*he

theorem trial_mode (hp : 0 < p ∧ p < 1) (hk : k ≤ n) (hm : n*p = (k:ℝ))
    (hj : j ≤ n) : trial n j p ≤ trial n k p := by
  have h₀ : 0 < 1-p := sub_pos.mpr hp.2
  rcases le_total j k with h|h
  · clear hj; induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hjk ih =>
      have h' : (j:ℝ)+1 ≤ k := by exact_mod_cast hjk
      apply le_trans _ ih
      apply le_of_mul_le_mul_right _ (show 0 < ((j:ℝ)+1)*(1-p) by positivity)
      rw [trial_step (show j<n by omega)]
      exact mul_le_mul_of_nonneg_left (by linarith [hp.1]) (trial_nonneg hp n j)
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j hkj ih =>
    have h' : (k:ℝ) ≤ j := by exact_mod_cast hkj
    apply le_trans _ (ih (by omega))
    apply le_of_mul_le_mul_right _ (show 0 < ((j:ℝ)+1)*(1-p) by positivity)
    rw [trial_step (show j<n by omega)]
    exact mul_le_mul_of_nonneg_left (by linarith [hp.2]) (trial_nonneg hp n j)

theorem trial_lower (hp : 0 < p ∧ p < 1) (hk : k ≤ n) (hm : n*p = (k:ℝ)) :
    1 ≤ ((n:ℝ)+1)*trial n k p := by
  have ht (j) (hj : j ∈ range (n+1)) := trial_mode hp hk hm (Nat.le_of_lt_succ (mem_range.mp hj))
  simpa only [trial_sum,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using sum_le_sum ht

end
open Lean Elab Command in
run_cmd do
  for result in #[``trial_nonneg,``trial_sum,``trial_bound,``trial_step,``trial_mode,``trial_lower] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
