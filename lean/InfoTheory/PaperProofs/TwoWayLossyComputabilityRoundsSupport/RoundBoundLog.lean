import InfoTheory.Core.Entropy
import Mathlib.Tactic

/-! # Explicit inversion of the logarithmic factors in the round bounds -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open InfoTheory

/-- An explicit inverse scale for the entropy term (s\log_2(e/s)). -/
noncomputable def roundLogInverse (x : ℝ) : ℝ :=
  (x * (1 + Real.log x))⁻¹

lemma half_le_log_two_for_round_bound : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h
  exact h

lemma mul_log2_exp_div_mono_for_round_bound {r s : ℝ}
    (hr : 0 < r) (hrs : r ≤ s) (hs₁ : s ≤ 1) :
    r * log2 (Real.exp 1 / r) ≤ s * log2 (Real.exp 1 / s) := by
  have hs := hr.trans_le hrs
  have hlog := Real.log_le_sub_one_of_pos (div_pos hs hr)
  rw [Real.log_div hs.ne' hr.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hr.le
  have hdiv : r * (s / r - 1) = s - r := by field_simp
  rw [hdiv] at hmul
  have hsign := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hrs)
    (Real.log_nonpos hs.le hs₁)
  simp only [log2, Real.log_div (Real.exp_pos 1).ne' hr.ne',
    Real.log_div (Real.exp_pos 1).ne' hs.ne', Real.log_exp, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  nlinarith

lemma roundLogInverse_spec {x : ℝ} (hx : 4 ≤ x) :
    0 < roundLogInverse x ∧ roundLogInverse x ≤ 1 / 4 ∧
      roundLogInverse x ≤ 1 / x ∧
        roundLogInverse x * log2 (Real.exp 1 / roundLogInverse x) ≤ 4 / x := by
  have hx₀ : 0 < x := by linarith
  set L := 1 + Real.log x
  have hL₁ : 1 ≤ L := by
    dsimp [L]
    linarith [Real.log_nonneg (show 1 ≤ x by linarith)]
  have hL₀ : 0 < L := by linarith
  have hprod₀ : 0 < x * L := mul_pos hx₀ hL₀
  have hprod : x ≤ x * L := by simpa using mul_le_mul_of_nonneg_left hL₁ hx₀.le
  have hs₀ : 0 < roundLogInverse x := inv_pos.mpr hprod₀
  have hsx : roundLogInverse x ≤ 1 / x := by
    unfold roundLogInverse
    rw [← one_div]
    exact one_div_le_one_div_of_le hx₀ hprod
  refine ⟨hs₀, hsx.trans (one_div_le_one_div_of_le (by norm_num) hx), hsx, ?_⟩
  have hlog : log2 (Real.exp 1 / roundLogInverse x) ≤ 4 * L := by
    unfold log2
    rw [div_le_iff₀ (Real.log_pos (by norm_num))]
    rw [Real.log_div (Real.exp_pos 1).ne' hs₀.ne', Real.log_exp]
    change 1 - Real.log ((x * L)⁻¹) ≤ 4 * L * Real.log 2
    rw [Real.log_inv, Real.log_mul hx₀.ne' hL₀.ne']
    have hlogL := Real.log_le_sub_one_of_pos hL₀
    have hdenom := mul_le_mul_of_nonneg_left half_le_log_two_for_round_bound
      (show 0 ≤ 4 * L by positivity)
    have hdef : L = 1 + Real.log x := rfl
    linarith
  calc
    roundLogInverse x * log2 (Real.exp 1 / roundLogInverse x) ≤
        roundLogInverse x * (4 * L) :=
      mul_le_mul_of_nonneg_left hlog hs₀.le
    _ = 4 / x := by
      change (x * L)⁻¹ * (4 * L) = 4 / x
      field_simp

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
