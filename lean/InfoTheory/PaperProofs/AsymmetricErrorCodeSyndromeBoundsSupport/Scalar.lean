import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Appendix: explicit scalar inequalities (Lemmas 3 and 4)
-/

open Real

namespace InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds

/-- Auxiliary: the log-difference used in Lemma 3 has the expected derivative. -/
theorem lemma3_hasDeriv (n : ℝ) (hn : 36 ≤ n) (x : ℝ) (hx1 : 1 / 2 ≤ x) (hx2 : x ≤ 1) :
    HasDerivAt (fun y => log ((n * y ^ 2 - 1) / (n - 1)) - n / 4 * log ((1 + y) / 2))
      ((n * (2 * x) / (n - 1)) / ((n * x ^ 2 - 1) / (n - 1)) -
        n / 4 * ((1 / 2) / ((1 + x) / 2))) x := by
  have hg0 : 0 < (n * x ^ 2 - 1) / (n - 1) := by
    apply div_pos _ (by linarith); nlinarith
  have hw0 : 0 < (1 + x) / 2 := by linarith
  have hg : HasDerivAt (fun y => (n * y ^ 2 - 1) / (n - 1)) (n * (2 * x) / (n - 1)) x := by
    have := ((hasDerivAt_pow 2 x).const_mul n).sub_const 1 |>.div_const (n - 1)
    simpa using this
  have hw : HasDerivAt (fun y => (1 + y) / 2) (1 / 2) x := by
    have := ((hasDerivAt_id x).const_add 1).div_const 2
    simpa using this
  exact (hg.log hg0.ne').sub ((hw.log hw0.ne').const_mul (n / 4))

/-- **Lemma 3.** For every integer `n ≥ 36` and `u ∈ [1/2, 1]`,
`((1+u)/2)^{n/4} ≤ (n u^2 - 1)/(n - 1)`. -/
theorem lemma3 (n : ℕ) (hn : 36 ≤ n) (u : ℝ) (hu1 : 1 / 2 ≤ u) (hu2 : u ≤ 1) :
    ((1 + u) / 2) ^ ((n : ℝ) / 4) ≤ ((n : ℝ) * u ^ 2 - 1) / ((n : ℝ) - 1) := by
  have hn' : (36 : ℝ) ≤ n := by exact_mod_cast hn
  set N : ℝ := (n : ℝ) with hNdef
  set h : ℝ → ℝ := fun y => log ((N * y ^ 2 - 1) / (N - 1)) - N / 4 * log ((1 + y) / 2)
  have hanti : AntitoneOn h (Set.Icc (1 / 2) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro x hx
      exact (lemma3_hasDeriv N hn' x hx.1 hx.2).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (lemma3_hasDeriv N hn' x hx.1.le hx.2.le).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(lemma3_hasDeriv N hn' x hx.1.le hx.2.le).deriv]
      have hx1 := hx.1; have hx2 := hx.2
      have hq : 0 < N * x ^ 2 - 1 := by nlinarith
      have hN1 : 0 < N - 1 := by linarith
      have hx0 : 0 < 1 + x := by linarith
      rw [sub_nonpos]
      have e1 : N * (2 * x) / (N - 1) / ((N * x ^ 2 - 1) / (N - 1)) =
          2 * N * x / (N * x ^ 2 - 1) := by field_simp
      have e2 : N / 4 * ((1 / 2) / ((1 + x) / 2)) = N / (4 * (1 + x)) := by field_simp
      rw [e1, e2, div_le_div_iff₀ hq (by positivity)]
      have k1 : 0 ≤ (N - 8) * x ^ 2 - 8 * x - 1 := by
        nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 2 * x - 1) (by linarith : (0:ℝ) ≤ 14 * x + 3),
          mul_nonneg (by linarith : (0:ℝ) ≤ N - 36) (sq_nonneg x)]
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ N) k1]
  have h1 : h 1 = 0 := by simp [h, show N - 1 ≠ 0 by linarith]
  have hu : h 1 ≤ h u := hanti ⟨hu1, hu2⟩ ⟨by norm_num, le_rfl⟩ hu2
  rw [h1] at hu
  have hg0 : 0 < (N * u ^ 2 - 1) / (N - 1) := by
    apply div_pos _ (by linarith); nlinarith
  have hw0 : 0 < (1 + u) / 2 := by linarith
  simp only [h, sub_nonneg] at hu
  rw [rpow_def_of_pos hw0, ← exp_log hg0, exp_le_exp]
  linarith [hu]

/-- Lemma 3 in the squared form used by Theorem 1: `((1+u)/2)^{n/2} ≤ g_n(u)^2`. -/
theorem lemma3_sq (n : ℕ) (hn : 36 ≤ n) (u : ℝ) (hu1 : 1 / 2 ≤ u) (hu2 : u ≤ 1) :
    ((1 + u) / 2) ^ ((n : ℝ) / 2) ≤ (((n : ℝ) * u ^ 2 - 1) / ((n : ℝ) - 1)) ^ 2 := by
  have hw0 : 0 ≤ (1 + u) / 2 := by linarith
  have h := lemma3 n hn u hu1 hu2
  have : ((1 + u) / 2) ^ ((n : ℝ) / 2) = (((1 + u) / 2) ^ ((n : ℝ) / 4)) ^ 2 := by
    rw [← rpow_natCast, ← rpow_mul hw0]; norm_num; ring_nf
  rw [this]
  exact pow_le_pow_left₀ (rpow_nonneg hw0 _) h 2

/-- `log 10 < 2.3105` (from `10^3 < 2^10`). -/
theorem log_ten_lt : log 10 < 2.3105 := by
  have h := log_lt_log (by norm_num : (0 : ℝ) < 10 ^ 3) (by norm_num : (10 : ℝ) ^ 3 < 2 ^ 10)
  rw [log_pow, log_pow] at h; push_cast at h
  linarith [log_two_lt_d9]

/-- `9 < log n` for `n ≥ 10^4` (from `e^9 < 10^4`). -/
theorem nine_lt_log {x : ℝ} (hx : 10 ^ 4 ≤ x) : 9 < log x := by
  have he : exp 9 < 10 ^ 4 := by
    have : exp 9 = exp 1 ^ 9 := by rw [← exp_nat_mul]; norm_num
    rw [this]
    calc exp 1 ^ 9 < 2.7182818286 ^ 9 :=
          pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos 1).le (by norm_num)
      _ < 10 ^ 4 := by norm_num
  rw [lt_log_iff_exp_lt (by linarith)]
  linarith

/-- **Lemma 4(1).** For every integer `n ≥ 10^4`, with `t = 16 ln n`, `x = 32t/(n-1)` and
`β = (1-x)^{-2}`: `x ∈ (0,1/2]` and
`(β/2)(2n(n-1)+4n)/(n^2(n-1)^2) + n^{-4} ≤ (1 + 3100 ln n / n)/n^2`. -/
theorem lemma4_explicit (n : ℕ) (hn : 10 ^ 4 ≤ n) :
    0 < 32 * (16 * log n) / ((n : ℝ) - 1) ∧ 32 * (16 * log n) / ((n : ℝ) - 1) ≤ 1 / 2 ∧
      ((1 - 32 * (16 * log n) / ((n : ℝ) - 1)) ^ 2)⁻¹ / 2 *
          ((2 * n * (n - 1) + 4 * n) / ((n : ℝ) ^ 2 * (n - 1) ^ 2)) + ((n : ℝ) ^ 4)⁻¹ ≤
        (1 + 3100 * log n / n) / (n : ℝ) ^ 2 := by
  have hn' : (10 : ℝ) ^ 4 ≤ n := by exact_mod_cast hn
  set N : ℝ := (n : ℝ) with hNdef
  set L := log N
  have hL9 : 9 < L := nine_lt_log hn'
  have hN1 : 0 < N - 1 := by linarith
  -- `1024 ln n ≤ n - 1`
  have hlog : L ≤ log (10 ^ 4) + (N / 10 ^ 4 - 1) := by
    have h1 : log (N / 10 ^ 4) ≤ N / 10 ^ 4 - 1 := log_le_sub_one_of_pos (by positivity)
    rw [log_div (by positivity) (by norm_num)] at h1
    linarith
  have hlog4 : log ((10 : ℝ) ^ 4) < 4 * 2.3105 := by
    rw [log_pow]; push_cast; linarith [log_ten_lt]
  have hkey : 1024 * L ≤ N - 1 := by nlinarith
  set x := 32 * (16 * L) / (N - 1) with hxdef
  have hx0 : 0 < x := by positivity
  have hx12 : x ≤ 1 / 2 := by
    rw [hxdef, div_le_iff₀ hN1]; linarith
  refine ⟨hx0, hx12, ?_⟩
  have hβ1 : ((1 - x) ^ 2)⁻¹ ≤ 1 + 6 * x := by
    rw [inv_le_iff_one_le_mul₀ (by nlinarith)]
    nlinarith [mul_nonneg hx0.le (by linarith : (0 : ℝ) ≤ 1 - 2 * x)]
  have hβ4 : ((1 - x) ^ 2)⁻¹ ≤ 4 := by linarith
  have hβ0 : 0 ≤ ((1 - x) ^ 2)⁻¹ := by positivity
  set β := ((1 - x) ^ 2)⁻¹
  have hN0 : 0 < N := by linarith
  -- reduce: `β n(n+1)/(n-1)^2 + 1/n^2 ≤ 1 + 3100 L / n`
  have hfrac : N * (N + 1) / (N - 1) ^ 2 ≤ 1 + 4 / (N - 1) := by
    rw [div_le_iff₀ (by positivity)]
    have : (1 + 4 / (N - 1)) * (N - 1) ^ 2 = (N - 1) ^ 2 + 4 * (N - 1) := by
      field_simp
    rw [this]; nlinarith
  have hfrac0 : 0 ≤ N * (N + 1) / (N - 1) ^ 2 := by positivity
  have hstep : β * (N * (N + 1) / (N - 1) ^ 2) ≤ 1 + (3072 * L + 16) / (N - 1) := by
    calc β * (N * (N + 1) / (N - 1) ^ 2) ≤ β * (1 + 4 / (N - 1)) :=
          mul_le_mul_of_nonneg_left hfrac hβ0
      _ = β + β * (4 / (N - 1)) := by ring
      _ ≤ (1 + 6 * x) + 4 * (4 / (N - 1)) := by
          gcongr
      _ = 1 + (3072 * L + 16) / (N - 1) := by rw [hxdef]; field_simp; ring
  have hfin : (3072 * L + 16) / (N - 1) + 1 / N ^ 2 ≤ 3100 * L / N := by
    rw [div_add_div _ _ hN1.ne' (by positivity), div_le_div_iff₀ (by positivity) hN0]
    nlinarith [mul_pos hN0 hN1, mul_le_mul_of_nonneg_left hL9.le hN0.le]
  have lhs_eq : β / 2 * ((2 * N * (N - 1) + 4 * N) / (N ^ 2 * (N - 1) ^ 2)) + (N ^ 4)⁻¹ =
      (β * (N * (N + 1) / (N - 1) ^ 2) + 1 / N ^ 2) / N ^ 2 := by
    field_simp; ring
  rw [lhs_eq, div_le_div_iff_of_pos_right (by positivity)]
  linarith

/-- **Lemma 4(2).** `(7/8)^24 < e^{-3}`. -/
theorem lemma4_seven_eighths : (7 / 8 : ℝ) ^ 24 < exp (-3) := by
  have he : exp 3 < 24 := by
    have : exp 3 = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
    rw [this]
    calc exp 1 ^ 3 < 2.7182818286 ^ 3 :=
          pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos 1).le (by norm_num)
      _ < 24 := by norm_num
  rw [exp_neg, lt_inv_comm₀ (by positivity) (exp_pos 3)]
  calc exp 3 < 24 := he
    _ < ((7 / 8 : ℝ) ^ 24)⁻¹ := by norm_num

end InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds
