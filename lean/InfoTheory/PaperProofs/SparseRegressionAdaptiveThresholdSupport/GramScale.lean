import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Model
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The scale `δ_s(D) = 100 √(s ln(eD/s)/n)` and its elementary properties. -/

open Real Finset
open scoped Nat

noncomputable section

namespace InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold

/-- `s ln(eD/s)`. -/
def entropyScale (D s : ℕ) : ℝ := (s : ℝ) * log (exp 1 * D / s)

/-- The paper's `δ_s(D)` with `C = 100`. It vanishes at `s = 0`. -/
def gramDelta (n s D : ℕ) : ℝ := 100 * √(entropyScale D s / n)

theorem gramDelta_zero (n D : ℕ) : gramDelta n 0 D = 0 := by simp [gramDelta, entropyScale]

theorem gramDelta_nonneg (n s D : ℕ) : 0 ≤ gramDelta n s D := by unfold gramDelta; positivity

theorem log_e_div {D s : ℕ} (hs : 0 < s) (hD : 0 < D) :
    log (exp 1 * D / s) = 1 + log D - log s := by
  have h1 : (0:ℝ) < s := by exact_mod_cast hs
  have h2 : (0:ℝ) < D := by exact_mod_cast hD
  rw [log_div (by positivity) h1.ne', log_mul (exp_pos 1).ne' h2.ne', log_exp]

theorem entropyScale_mono {D s r : ℕ} (hs : 0 < s) (hsr : s ≤ r) (hr : r ≤ D) :
    entropyScale D s ≤ entropyScale D r := by
  have hr0 : 0 < r := hs.trans_le hsr
  have hsR : (0:ℝ) < s := by exact_mod_cast hs
  have hrR : (0:ℝ) < r := by exact_mod_cast hr0
  have hsr' : (s:ℝ) ≤ r := by exact_mod_cast hsr
  have hDr : log r ≤ log D := log_le_log hrR (by exact_mod_cast hr)
  unfold entropyScale
  rw [log_e_div hs (hr0.trans_le hr), log_e_div hr0 (hr0.trans_le hr)]
  have h1 := log_le_sub_one_of_pos (div_pos hrR hsR)
  rw [log_div hrR.ne' hsR.ne'] at h1
  have h2 : (s:ℝ) * (log r - log s) ≤ r - s := by
    calc (s:ℝ) * (log r - log s) ≤ s * (r/s - 1) := mul_le_mul_of_nonneg_left h1 hsR.le
      _ = r - s := by field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hsr') (sub_nonneg.mpr hDr)]

theorem entropyScale_ge_self {D s : ℕ} (hs : 0 < s) (hsD : s ≤ D) : (s:ℝ) ≤ entropyScale D s := by
  have hsR : (0:ℝ) < s := by exact_mod_cast hs
  have h : log s ≤ log D := log_le_log hsR (by exact_mod_cast hsD)
  unfold entropyScale
  rw [log_e_div hs (hs.trans_le hsD)]
  nlinarith

theorem entropyScale_nonneg {D s : ℕ} (hsD : s ≤ D) : 0 ≤ entropyScale D s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [entropyScale]
  · exact (Nat.cast_nonneg s).trans (entropyScale_ge_self hs hsD)

theorem gramDelta_mono {n D s r : ℕ} (hsr : s ≤ r) (hr : r ≤ D) :
    gramDelta n s D ≤ gramDelta n r D := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [gramDelta_zero]; exact gramDelta_nonneg _ _ _
  · unfold gramDelta
    have := entropyScale_mono hs hsr hr
    gcongr

theorem gramDelta_sq {n D s : ℕ} (hsD : s ≤ D) :
    gramDelta n s D ^ 2 = 10000 * (entropyScale D s / n) := by
  unfold gramDelta
  rw [mul_pow, sq_sqrt (div_nonneg (entropyScale_nonneg hsD) (Nat.cast_nonneg n))]
  norm_num

/-- The binomial coefficient bound `C(D,s) ≤ (eD/s)^s`. -/
theorem choose_le_exp {D s : ℕ} (hs : 0 < s) (hsD : s ≤ D) :
    (D.choose s : ℝ) ≤ exp (entropyScale D s) := by
  have hsR : (0:ℝ) < s := by exact_mod_cast hs
  have hD : (0:ℝ) < D := by exact_mod_cast hs.trans_le hsD
  have h1 : (D.choose s : ℝ) ≤ (D:ℝ)^s / s ! := Nat.choose_le_pow_div s D
  have h2 := pow_div_factorial_le_exp (x := (s:ℝ)) hsR.le s
  have hf : (0:ℝ) < (s ! : ℝ) := by exact_mod_cast s.factorial_pos
  have h3 : exp (entropyScale D s) = exp s * (D/s)^s := by
    unfold entropyScale
    rw [mul_comm, exp_mul, exp_log (by positivity), rpow_natCast, mul_div_assoc, mul_pow, ← exp_nat_mul,
      mul_one]
  rw [h3]
  calc _ ≤ (D:ℝ)^s / s ! := h1
    _ = (s:ℝ)^s / s ! * (D/s)^s := by rw [div_pow]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)

theorem nine_le_exp : (9:ℝ) ≤ exp (9/4) := by
  have h1 : (2.7:ℝ) < exp 1 := lt_trans (by norm_num) exp_one_gt_d9
  have h2 : exp (9/4) ^ 4 = exp 1 ^ 9 := by rw [← exp_nat_mul, ← exp_nat_mul]; norm_num
  have h3 : (9:ℝ)^4 ≤ exp (9/4)^4 := by
    rw [h2]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h1.le 9)
  exact le_of_pow_le_pow_left₀ (by norm_num) (exp_pos _).le h3

/-- The union bound over all `s`-subsets of a `D`-set and all net points. -/
theorem union_exponent {D s : ℕ} (hs : 0 < s) (hsD : s ≤ D) :
    (D.choose s : ℝ) * (9^s * (2 * exp (-(50/8 * entropyScale D s)))) ≤ 2 / (D:ℝ)^3 := by
  have hD : (0:ℝ) < D := by exact_mod_cast hs.trans_le hsD
  have h9 : (9:ℝ)^s ≤ exp (9/4 * entropyScale D s) := by
    calc (9:ℝ)^s ≤ exp (9/4)^s := pow_le_pow_left₀ (by norm_num) nine_le_exp s
      _ = exp (s * (9/4)) := (exp_nat_mul _ _).symm
      _ ≤ _ := exp_le_exp.mpr (by linarith [entropyScale_ge_self hs hsD])
  have h1 : 1 + log D ≤ entropyScale D s := by
    have := entropyScale_mono (D := D) one_pos hs hsD
    unfold entropyScale at this ⊢
    rw [log_e_div one_pos (hs.trans_le hsD)] at this
    simpa using this
  calc _ ≤ exp (entropyScale D s) * (exp (9/4 * entropyScale D s) *
        (2 * exp (-(50/8 * entropyScale D s)))) := by
        gcongr
        exact choose_le_exp hs hsD
    _ = 2 * exp (-(3 * entropyScale D s)) := by
        rw [show exp (entropyScale D s) * (exp (9/4 * entropyScale D s) *
          (2 * exp (-(50/8 * entropyScale D s)))) = 2 * (exp (entropyScale D s) *
          (exp (9/4 * entropyScale D s) * exp (-(50/8 * entropyScale D s)))) by ring,
          ← exp_add, ← exp_add]
        congr 2; ring
    _ ≤ 2 * exp (-(3 * log D)) := by gcongr; linarith
    _ = _ := by
        rw [exp_neg, mul_comm 3, exp_mul, exp_log hD, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, rpow_natCast]
        rfl

end InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold
