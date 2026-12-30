import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonBinomial
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CouplingMinima
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! Exact finite entropy bounds at the three integer frequencies. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Real
variable {n k : ℕ} {p z : ℝ}

theorem trial_entropy (hp : 0 < p ∧ p < 1) (hk : k ≤ n)
    (hm : n*p = (k:ℝ)) :
    trial n k p = (n.choose k:ℝ) * exp (-(n:ℝ)*binEntropy p) := by
  have h₁ := sub_pos.mpr hp.2
  have h₂ := hp.1
  have he : p^k*(1-p)^(n-k) = exp (-(n:ℝ)*binEntropy p) := by
    apply log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (exp_pos _))
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_exp,
      Nat.cast_sub hk,← hm,binEntropy,log_inv,log_inv]
    ring
  rw [trial,mul_assoc,he]

theorem choose_upper (hp : 0 < p ∧ p < 1) (hk : k ≤ n)
    (hm : n*p = (k:ℝ)) : (n.choose k:ℝ) ≤ exp (n*binEntropy p) := by
  have h := trial_bound hp hk
  rw [trial_entropy hp hk hm,neg_mul,exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (exp_pos _),one_mul] at h
  exact h

theorem choose_lower (hp : 0 < p ∧ p < 1) (hk : k ≤ n)
    (hm : n*p = (k:ℝ)) : exp (n*binEntropy p) ≤ ((n:ℝ)+1)*n.choose k := by
  have h := trial_lower hp hk hm
  rw [trial_entropy hp hk hm,neg_mul,exp_neg,← mul_assoc,← div_eq_mul_inv,
    le_div_iff₀ (exp_pos _),one_mul] at h
  exact h

theorem tilted_choose (hp : 0 < p ∧ p < 1) (hk : k ≤ n)
    (hm : n*p = (k:ℝ)) (hz : 0 < z) :
    (1+z)^n * exp (-(n:ℝ)*bernCost p (z/(1+z))) ≤ ((n:ℝ)+1)*(n.choose k:ℝ)*z^k := by
  have hh := mul_le_mul_of_nonneg_right (choose_lower hp hk hm) (pow_nonneg hz.le k)
  apply le_trans _ hh
  apply le_of_eq
  apply log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_exp,log_exp,bernCost,binEntropy,log_inv,log_inv,
    show 1-z/(1+z)=(1+z)⁻¹ by field_simp; ring,log_inv,log_div hz.ne' (by positivity),← hm]
  ring

end
open Lean Elab Command in
run_cmd do
  for result in #[``trial_entropy,``choose_upper,``choose_lower,``tilted_choose] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
