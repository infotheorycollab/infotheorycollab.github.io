import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ContinuityBase

/-! A rational upper bound for the capacity continuity modulus at a rational square. -/
noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve
open Continuity InfoTheory.PaperProofs.MutualInformationSharpContinuity

theorem rational_modulus (m : ℕ) {r : ℝ} (hr : 0 < r) (hu : r ≤ 1/2) :
    modulus m (r^2) ≤ 2 * ((m : ℝ) + 3) * r := by
  unfold modulus
  split
  case isFalse => positivity
  rename_i hm
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hr' : r^2 ≤ r := by nlinarith
  have hq : r^2 ≤ 1 - 1/(m : ℝ) := by
    have g : 1/(m : ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hm'
    linarith
  have hlog : (1 : ℝ)/2 ≤ Real.log 2 := by
    have g := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [Real.log_inv] at g
    linarith
  have a := mul_log_sub_le hr.le (show (0:ℝ) < 1 by norm_num)
  have b := mul_log_sub_le (show 0 ≤ 1-r^2 by linarith) (show (0:ℝ) < 1 by norm_num)
  simp only [Real.log_one,mul_zero,zero_add] at a b
  have hh : Real.negMulLog (r^2) ≤ 2*r := by
    unfold Real.negMulLog at a ⊢
    rw [Real.log_pow,Nat.cast_ofNat]
    nlinarith [mul_le_mul_of_nonneg_left a hr.le]
  have hl : r^2 * Real.log ((m:ℝ)-1) ≤ r*m := by
    have g := Real.log_le_sub_one_of_pos (show 0 < (m:ℝ)-1 by linarith)
    exact (mul_le_mul_of_nonneg_left (show Real.log ((m:ℝ)-1) ≤ m by linarith)
      (sq_nonneg r)).trans (mul_le_mul_of_nonneg_right hr' (by positivity))
  rw [phi,ite_eq_left hq,fanoFn,binaryEntropy,Known.negPLogP_eq_negMulLog (sq_nonneg _),
    Known.negPLogP_eq_negMulLog (by linarith), log2,← mul_div_assoc,← add_div,← add_div]
  apply (div_le_iff₀ log2_two_pos).mpr
  have h := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * ((m : ℝ) + 3) * r by positivity)
  linarith

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve
