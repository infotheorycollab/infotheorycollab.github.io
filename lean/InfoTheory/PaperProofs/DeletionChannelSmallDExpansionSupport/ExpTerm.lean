import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.LocalNorm

/-! The linear growth of probability norms controls each exponential series term in the quadratic probability norm. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

open Stretch

theorem norm_power (f : Word n → ℂ) {k : ℕ} (hk : 0 < k) :
    normP 2 (fun x => f x ^ k) = normP (2*k) f ^ k := by
  unfold normP
  have hh (x : Word n) : ‖f x ^ k‖ ^ (2:ℝ) = ‖f x‖ ^ (2*k:ℝ) := by
    rw [norm_pow,← rpow_natCast,mul_comm (2:ℝ) k,rpow_mul (norm_nonneg _)]
  simp only [hh]
  rw [← rpow_mul_natCast (by positivity),show (1/(2*k:ℝ))*k = 1/2 by field_simp]

theorem exp_term_norm (f : Word n → ℂ)
    (h : ∀ p : ℝ, 1 ≤ p → normP p f ≤ p/512) {k : ℕ} (hk : 0 < k) :
    normP 2 (fun x => f x ^ k / (k.factorial:ℂ)) ≤ (1/64:ℝ)^k := by
  rw [normP_div (by norm_num : (1:ℝ) ≤ 2) _ (fun x => f x ^ k),Complex.norm_natCast,
    norm_power f hk]
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hh := h (2*k) (by linarith)
  have ha : 0 ≤ normP (2*k) f := by unfold normP; positivity
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ ha hh k) (by positivity)).trans ?_
  rw [show (2*k:ℝ)/512 = (1/256)*k by ring,mul_pow,mul_div_assoc]
  have he := Real.pow_div_factorial_le_exp k (Nat.cast_nonneg k) k
  rw [← Real.exp_one_pow] at he
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith [exp_one_lt_three]) _

open Lean in
run_cmd do
  for nm in #[``norm_power,``exp_term_norm] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
