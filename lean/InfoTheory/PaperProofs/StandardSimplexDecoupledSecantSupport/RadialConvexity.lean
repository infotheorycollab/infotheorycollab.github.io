import InfoTheory.PaperProofs.StandardSimplexDecoupledSecantSupport.StepKernel
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Proposition 2 (`prop:radial`) & Lemma 5 (`lem:Wconvex`): Taylor Bounds, Strict Convexity of `W_sec`, and Radial Reduction

This module formalizes:
1. Exact numerical bounds on `secantConstant` (`0.085 < C_sec < 0.087`, hence `0 < C_sec` and `2 C_sec < 1/3`).
2. Taylor coefficients `aCoeff k`, `bCoeff k`, `tauCoeff k`, `wCoeff k` of `A_sec`, `B_ex`, `T_sec`, `W_sec`:
   - `|tauCoeff k| ≤ 1` and `|wCoeff k| ≤ 1/2` for all `k : ℕ` (Proposition 2);
   - Monotonicity `tauCoeff k ≤ tauCoeff N` for every even `N ≥ 2` and `k ≥ N`;
   - Exact evaluations `tauCoeff 0 = 1`, `wCoeff 0 = 0`, `tauCoeff 1 = 5 / (4 π²)`, `wCoeff 1 = 11 / (8 π²)`,
     and `tauCoeff 2 < 43 / 100`.
3. **Lemma 5 (`lem:Wconvex`)**: `W_sec 0 = 0`, `W_sec' 0 = 11 / (8 π²)`, `W_sec'' a > 0` for all `a ≥ 0`,
   strict monotonicity of `a ↦ W_sec a / a` and `z ↦ D_tilde z / z` on `(0, ∞)`,
   and linear lower bounds `W_sec a ≥ W_1 a` (`a ≥ 0`) and `D_tilde z ≥ 2 √π W_1 z` (`z ≥ 0`).
4. **Proposition 2 (`prop:radial`)**: radial quadratic reduction from Theorem 1 + Fubini + Taylor expansion
   of `T_sec(2 ρ x y)`.
-/

namespace InfoTheory.PaperProofs.StandardSimplexDecoupledSecant

open Real Set MeasureTheory Filter
open scoped BigOperators Topology

/-! ### Section 1: Elementary Bounds on `π`, `√3`, and `secantConstant` -/

theorem sqrt_three_gt : (1732 / 1000 : ℝ) < sqrt 3 := by
  have h1 : (1732 / 1000 : ℝ) ^ 2 < 3 := by norm_num
  have h2 : 0 ≤ (1732 / 1000 : ℝ) := by norm_num
  nlinarith [sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), sqrt_nonneg 3]

theorem sqrt_three_lt : sqrt 3 < (17321 / 10000 : ℝ) := by
  have h1 : (3 : ℝ) < (17321 / 10000 : ℝ) ^ 2 := by norm_num
  have h2 : 0 ≤ (17321 / 10000 : ℝ) := by norm_num
  nlinarith [sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), sqrt_nonneg 3]

theorem secantConstant_gt : (85 / 1000 : ℝ) < secantConstant := by
  unfold secantConstant
  have hpi_lo : (31415 / 10000 : ℝ) < π := by linarith [pi_gt_d4]
  have hpi_hi : π < (31416 / 10000 : ℝ) := by linarith [pi_lt_d4]
  have hs3_hi := sqrt_three_lt
  have hpi_pos : 0 < π := pi_pos
  have h1 : 3 / (31416 / 10000 : ℝ) ^ 2 < 3 / π ^ 2 := by
    exact div_lt_div_of_pos_left (by norm_num) (sq_pos_of_pos hpi_pos) (sq_lt_sq' (by linarith) hpi_hi)
  have h2 : sqrt 3 / π < (17321 / 10000 : ℝ) / (31415 / 10000 : ℝ) := by
    calc sqrt 3 / π < (17321 / 10000 : ℝ) / π := div_lt_div_of_pos_right hs3_hi hpi_pos
      _ < (17321 / 10000 : ℝ) / (31415 / 10000 : ℝ) :=
          div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_lo
  linarith

theorem secantConstant_lt : secantConstant < (87 / 1000 : ℝ) := by
  unfold secantConstant
  have hpi_lo : (31415 / 10000 : ℝ) < π := by linarith [pi_gt_d4]
  have hpi_hi : π < (31416 / 10000 : ℝ) := by linarith [pi_lt_d4]
  have hs3_lo := sqrt_three_gt
  have hpi_pos : 0 < π := pi_pos
  have h1 : 3 / π ^ 2 < 3 / (31415 / 10000 : ℝ) ^ 2 := by
    exact div_lt_div_of_pos_left (by norm_num) (by norm_num) (sq_lt_sq' (by linarith) hpi_lo)
  have h2 : (1732 / 1000 : ℝ) / (31416 / 10000 : ℝ) < sqrt 3 / π := by
    calc (1732 / 1000 : ℝ) / (31416 / 10000 : ℝ)
        < (1732 / 1000 : ℝ) / π := div_lt_div_of_pos_left (by norm_num) hpi_pos hpi_hi
      _ < sqrt 3 / π := div_lt_div_of_pos_right hs3_lo hpi_pos
  linarith

theorem secantConstant_pos : 0 < secantConstant := by linarith [secantConstant_gt]

theorem one_third_sub_two_secantConstant_pos : 0 < 1 / 3 - 2 * secantConstant := by
  linarith [secantConstant_lt]

/-! ### Section 2: Taylor Coefficients of `A_sec`, `B_ex`, `T_sec`, `W_sec` -/

/-- `k`-th Taylor coefficient of `A_sec(a)`. -/
noncomputable def aCoeff (k : ℕ) : ℝ :=
  3 * (∫ w in (0 : ℝ)..(2 / 3), w * (cosineKernel w) ^ k) +
    (1 / 3 - 2 * secantConstant) * (-1 : ℝ) ^ k +
    2 * secantConstant * (-1 / 2 : ℝ) ^ k

/-- `k`-th Taylor coefficient of `B_ex(a)`. -/
noncomputable def bCoeff (k : ℕ) : ℝ :=
  2 * (∫ w in (0 : ℝ)..(1 : ℝ), (1 - w) * (cosineKernel w) ^ k)

/-- `k`-th Taylor coefficient `τ_k` of `T_sec(a)`. -/
noncomputable def tauCoeff (k : ℕ) : ℝ := (aCoeff k + bCoeff k) / 2

/-- `k`-th Taylor coefficient `W_k` of `W_sec(a)`. -/
noncomputable def wCoeff (k : ℕ) : ℝ := (bCoeff k - aCoeff k) / 4

theorem abs_aCoeff_le_one (k : ℕ) : |aCoeff k| ≤ 1 := by
  unfold aCoeff
  have hc1 : 0 < 1 / 3 - 2 * secantConstant := one_third_sub_two_secantConstant_pos
  have hc2 : 0 < secantConstant := secantConstant_pos
  have hint : |∫ w in (0 : ℝ)..(2 / 3), w * (cosineKernel w) ^ k| ≤ 2 / 9 := by
    have hcont : Continuous (fun w => w * (cosineKernel w) ^ k) := by unfold cosineKernel; fun_prop
    calc |∫ w in (0 : ℝ)..(2 / 3), w * (cosineKernel w) ^ k|
        ≤ ∫ w in (0 : ℝ)..(2 / 3), |w * (cosineKernel w) ^ k| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ w in (0 : ℝ)..(2 / 3), w := by
          apply intervalIntegral.integral_mono_on (by norm_num)
            (hcont.abs.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _)
          intro w hw
          rw [abs_mul, abs_of_nonneg hw.1, abs_pow]
          have hcos : |cosineKernel w| ≤ 1 := by unfold cosineKernel; exact abs_cos_le_one _
          have hpow : |cosineKernel w| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) hcos
          have hmul : w * |cosineKernel w| ^ k ≤ w * 1 := mul_le_mul_of_nonneg_left hpow hw.1
          simpa using hmul
      _ = 2 / 9 := by rw [integral_id]; norm_num
  have h1 : |(-1 : ℝ) ^ k| = 1 := by simp [abs_pow]
  have h2 : |(-1 / 2 : ℝ) ^ k| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (by norm_num)
  have htri1 := abs_add_le
    (3 * (∫ w in (0 : ℝ)..(2 / 3), w * (cosineKernel w) ^ k) + (1 / 3 - 2 * secantConstant) * (-1 : ℝ) ^ k)
    (2 * secantConstant * (-1 / 2 : ℝ) ^ k)
  have htri2 := abs_add_le
    (3 * ∫ w in (0 : ℝ)..(2 / 3), w * (cosineKernel w) ^ k)
    ((1 / 3 - 2 * secantConstant) * (-1 : ℝ) ^ k)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
    abs_mul, abs_of_nonneg hc1.le, h1, mul_one] at htri2
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * secantConstant)] at htri1
  nlinarith

theorem abs_bCoeff_le_one (k : ℕ) : |bCoeff k| ≤ 1 := by
  unfold bCoeff
  have hcont : Continuous (fun w => (1 - w) * (cosineKernel w) ^ k) := by unfold cosineKernel; fun_prop
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hint : |∫ w in (0 : ℝ)..(1 : ℝ), (1 - w) * (cosineKernel w) ^ k| ≤ 1 / 2 := by
    calc |∫ w in (0 : ℝ)..(1 : ℝ), (1 - w) * (cosineKernel w) ^ k|
        ≤ ∫ w in (0 : ℝ)..(1 : ℝ), |(1 - w) * (cosineKernel w) ^ k| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ w in (0 : ℝ)..(1 : ℝ), (1 - w) := by
          apply intervalIntegral.integral_mono_on (by norm_num)
            (hcont.abs.intervalIntegrable _ _) ((continuous_const.sub continuous_id).intervalIntegrable _ _)
          intro w hw
          rw [abs_mul, abs_of_nonneg (by linarith [hw.2]), abs_pow]
          have hcos : |cosineKernel w| ≤ 1 := by unfold cosineKernel; exact abs_cos_le_one _
          have hpow : |cosineKernel w| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) hcos
          have hmul : (1 - w) * |cosineKernel w| ^ k ≤ (1 - w) * 1 :=
            mul_le_mul_of_nonneg_left hpow (by linarith [hw.2])
          simpa using hmul
      _ = 1 / 2 := by
          rw [intervalIntegral.integral_sub (f := fun _ => (1 : ℝ)) (g := fun w => w)
            (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _),
            intervalIntegral.integral_const, integral_id]
          norm_num
  linarith

/-- **Proposition 2 (`prop:radial`), Taylor Bounds:** `|τ_k| ≤ 1` and `|W_k| ≤ 1/2` for all `k`. -/
theorem abs_tauCoeff_le_one (k : ℕ) : |tauCoeff k| ≤ 1 := by
  unfold tauCoeff
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h1 := abs_aCoeff_le_one k
  have h2 := abs_bCoeff_le_one k
  linarith [abs_add_le (aCoeff k) (bCoeff k)]

theorem abs_wCoeff_le_half (k : ℕ) : |wCoeff k| ≤ 1 / 2 := by
  unfold wCoeff
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  have h1 := abs_aCoeff_le_one k
  have h2 := abs_bCoeff_le_one k
  linarith [abs_sub (bCoeff k) (aCoeff k)]

/-- **Monotonicity of `τ_k` above any even index `N`:**
for every even `N` and every `k ≥ N`, `tauCoeff k ≤ tauCoeff N`. -/
theorem tauCoeff_le_of_even {N k : ℕ} (hN : Even N) (hk : N ≤ k) :
    tauCoeff k ≤ tauCoeff N := by
  rcases hN with ⟨m, rfl⟩
  have hpow_le : ∀ x : ℝ, |x| ≤ 1 → x ^ k ≤ x ^ (m + m) := by
    intro x hx
    have h1 : x ^ k ≤ |x| ^ k := by
      calc x ^ k ≤ |x ^ k| := le_abs_self _
        _ = |x| ^ k := abs_pow x k
    have h2 : |x| ^ k ≤ |x| ^ (m + m) := pow_le_pow_of_le_one (abs_nonneg x) hx hk
    have h3 : |x| ^ (m + m) = x ^ (m + m) := by
      rw [← two_mul, pow_mul, sq_abs, ← pow_mul]
    linarith
  have ha : aCoeff k ≤ aCoeff (m + m) := by
    unfold aCoeff
    have hint : ∫ w in (0 : ℝ)..(2 / 3), w * (cosineKernel w) ^ k ≤
        ∫ w in (0 : ℝ)..(2 / 3), w * (cosineKernel w) ^ (m + m) := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        ((by unfold cosineKernel; fun_prop : Continuous _).intervalIntegrable _ _)
        ((by unfold cosineKernel; fun_prop : Continuous _).intervalIntegrable _ _)
      intro w hw
      exact mul_le_mul_of_nonneg_left (hpow_le _ (by unfold cosineKernel; exact abs_cos_le_one _)) hw.1
    have h1 : (-1 : ℝ) ^ k ≤ (-1 : ℝ) ^ (m + m) := hpow_le (-1) (by norm_num)
    have h2 : (-1 / 2 : ℝ) ^ k ≤ (-1 / 2 : ℝ) ^ (m + m) := hpow_le (-1 / 2) (by norm_num)
    have hc1 := one_third_sub_two_secantConstant_pos
    have hc2 := secantConstant_pos
    nlinarith
  have hb : bCoeff k ≤ bCoeff (m + m) := by
    unfold bCoeff
    have hint : ∫ w in (0 : ℝ)..(1 : ℝ), (1 - w) * (cosineKernel w) ^ k ≤
        ∫ w in (0 : ℝ)..(1 : ℝ), (1 - w) * (cosineKernel w) ^ (m + m) := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        ((by unfold cosineKernel; fun_prop : Continuous _).intervalIntegrable _ _)
        ((by unfold cosineKernel; fun_prop : Continuous _).intervalIntegrable _ _)
      intro w hw
      exact mul_le_mul_of_nonneg_left (hpow_le _ (by unfold cosineKernel; exact abs_cos_le_one _))
        (by linarith [hw.2])
    linarith
  unfold tauCoeff; linarith

/-! ### Section 3: Exact Values at `k = 0, 1, 2` and Lemma 5 Integral -/

theorem aCoeff_zero : aCoeff 0 = 1 := by
  unfold aCoeff
  simp only [pow_zero, mul_one, integral_id]
  ring

theorem bCoeff_zero : bCoeff 0 = 1 := by
  unfold bCoeff
  simp only [pow_zero, mul_one]
  rw [intervalIntegral.integral_sub (f := fun _ => (1 : ℝ)) (g := fun w => w)
    (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_id]
  norm_num

theorem tauCoeff_zero : tauCoeff 0 = 1 := by
  unfold tauCoeff; rw [aCoeff_zero, bCoeff_zero]; norm_num

theorem wCoeff_zero : wCoeff 0 = 0 := by
  unfold wCoeff; rw [aCoeff_zero, bCoeff_zero]; norm_num

/-- `2 ∫_0^1 (1 - w) cos(π w) dw = 4 / π²`. -/
theorem bCoeff_one : bCoeff 1 = 4 / π ^ 2 := by
  unfold bCoeff
  simp only [pow_one]
  have hpi : π ≠ 0 := pi_ne_zero
  have hderiv : ∀ w ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => (1 - x) * sin (π * x) / π - cos (π * x) / π ^ 2)
        ((1 - w) * cosineKernel w) w := by
    intro w _
    have h1 : HasDerivAt (fun x : ℝ => (1 - x) * sin (π * x) / π)
        ((-sin (π * w) + (1 - w) * (cos (π * w) * π)) / π) w := by
      have ha : HasDerivAt (fun x : ℝ => 1 - x) (-1) w := (hasDerivAt_id' w).const_sub 1
      have hb : HasDerivAt (fun x : ℝ => sin (π * x)) (cos (π * w) * π) w := by
        have := ((hasDerivAt_id' w).const_mul π).sin
        convert this using 1; ring
      have hm := ha.fun_mul hb
      convert hm.div_const π using 1; ring
    have h2 : HasDerivAt (fun x : ℝ => cos (π * x) / π ^ 2) (-(sin (π * w) / π)) w := by
      have hc : HasDerivAt (fun x : ℝ => cos (π * x)) (-sin (π * w) * π) w := by
        have := ((hasDerivAt_id' w).const_mul π).cos
        convert this using 1; ring
      convert hc.div_const (π ^ 2) using 1; field_simp [hpi]
    have hsub := h1.fun_sub h2
    convert hsub using 1; unfold cosineKernel; field_simp [hpi]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by unfold cosineKernel; fun_prop : Continuous _).intervalIntegrable _ _)]
  simp only [mul_one, mul_zero, sin_pi, sin_zero, cos_pi, cos_zero]
  field_simp [hpi]; ring

theorem aCoeff_one : aCoeff 1 = -(3 / (2 * π ^ 2)) := by
  unfold aCoeff
  simp only [pow_one]
  rw [three_mul_integral_w_cos]
  unfold secantConstant
  ring

theorem tauCoeff_one : tauCoeff 1 = 5 / (4 * π ^ 2) := by
  unfold tauCoeff; rw [aCoeff_one, bCoeff_one]; ring

theorem wCoeff_one : wCoeff 1 = 11 / (8 * π ^ 2) := by
  unfold wCoeff; rw [aCoeff_one, bCoeff_one]; ring

/-- Exact integral `∫_0^{2/3} (2 - 5 w) cos²(π w) dw = 1/9 + √3/(6π) + 15/(16π²)`. -/
theorem integral_two_sub_five_w_cos_sq :
    ∫ w in (0 : ℝ)..(2 / 3), (2 - 5 * w) * (cosineKernel w) ^ 2 =
      1 / 9 + sqrt 3 / (6 * π) + 15 / (16 * π ^ 2) := by
  have hpi : π ≠ 0 := pi_ne_zero
  -- Rewrite `(2 - 5 w) cos²(π w) = (1 - 5/2 w) + (1 - 5/2 w) cos(2 π w)` and use explicit antiderivative:
  have hderiv : ∀ w ∈ uIcc (0 : ℝ) (2 / 3),
      HasDerivAt (fun x : ℝ => (x - (5 / 4) * x ^ 2) +
        (1 - (5 / 2) * x) * sin (2 * π * x) / (2 * π) -
        (5 / 2) * cos (2 * π * x) / (4 * π ^ 2))
        ((2 - 5 * w) * (cosineKernel w) ^ 2) w := by
    intro w _
    have hpoly : HasDerivAt (fun x : ℝ => x - (5 / 4) * x ^ 2) (1 - (5 / 2) * w) w := by
      have h1 := hasDerivAt_id' w
      have h2 := (hasDerivAt_pow 2 w).const_mul (5 / 4 : ℝ)
      convert h1.fun_sub h2 using 1; ring
    have hsin : HasDerivAt (fun x : ℝ => (1 - (5 / 2) * x) * sin (2 * π * x) / (2 * π))
        ((-(5 / 2) * sin (2 * π * w) + (1 - (5 / 2) * w) * (cos (2 * π * w) * (2 * π))) / (2 * π)) w := by
      have ha : HasDerivAt (fun x : ℝ => 1 - (5 / 2) * x) (-(5 / 2)) w := by
        have := ((hasDerivAt_id' w).const_mul (5 / 2 : ℝ)).const_sub 1
        convert this using 1; ring
      have hb : HasDerivAt (fun x : ℝ => sin (2 * π * x)) (cos (2 * π * w) * (2 * π)) w := by
        have := ((hasDerivAt_id' w).const_mul (2 * π)).sin
        convert this using 1; ring
      exact (ha.fun_mul hb).div_const (2 * π)
    have hcos : HasDerivAt (fun x : ℝ => (5 / 2) * cos (2 * π * x) / (4 * π ^ 2))
        (-((5 / 2) * sin (2 * π * w) / (2 * π))) w := by
      have hc : HasDerivAt (fun x : ℝ => cos (2 * π * x)) (-sin (2 * π * w) * (2 * π)) w := by
        have := ((hasDerivAt_id' w).const_mul (2 * π)).cos
        convert this using 1; ring
      have hd := (hc.const_mul (5 / 2 : ℝ)).div_const (4 * π ^ 2)
      have heq : (5 / 2 : ℝ) * (-sin (2 * π * w) * (2 * π)) / (4 * π ^ 2) =
          -((5 / 2) * sin (2 * π * w) / (2 * π)) := by
        field_simp [hpi]; ring
      rwa [heq] at hd
    have hall := (hpoly.fun_add hsin).fun_sub hcos
    convert hall using 1
    unfold cosineKernel
    have hcos2 : cos (2 * π * w) = 2 * cos (π * w) ^ 2 - 1 := by
      rw [show 2 * π * w = 2 * (π * w) by ring, Real.cos_two_mul]
    rw [hcos2]; field_simp [hpi]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by unfold cosineKernel; fun_prop : Continuous _).intervalIntegrable _ _)]
  have hsin43 : sin (2 * π * (2 / 3)) = -(sqrt 3 / 2) := by
    rw [show 2 * π * (2 / 3) = π / 3 + π by ring, Real.sin_add_pi, Real.sin_pi_div_three]
  have hcos43 : cos (2 * π * (2 / 3)) = -1 / 2 := by
    rw [show 2 * π * (2 / 3) = π / 3 + π by ring, Real.cos_add_pi, Real.cos_pi_div_three]; ring
  simp only [mul_zero, sin_zero, cos_zero, hsin43, hcos43]
  field_simp [hpi]; ring

/-- Numerical lower bound `∫_0^{2/3} (2 - 5 w) cos²(π w) dw > 297 / 1000`. -/
theorem integral_two_sub_five_w_cos_sq_gt :
    (297 / 1000 : ℝ) < ∫ w in (0 : ℝ)..(2 / 3), (2 - 5 * w) * (cosineKernel w) ^ 2 := by
  rw [integral_two_sub_five_w_cos_sq]
  have hpi_hi : π < (31416 / 10000 : ℝ) := by linarith [pi_lt_d4]
  have hs3_lo := sqrt_three_gt
  have hpi_pos : 0 < π := pi_pos
  have h1 : (1732 / 1000 : ℝ) / (6 * (31416 / 10000 : ℝ)) < sqrt 3 / (6 * π) := by
    calc (1732 / 1000 : ℝ) / (6 * (31416 / 10000 : ℝ))
        < (1732 / 1000 : ℝ) / (6 * π) :=
          div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
      _ < sqrt 3 / (6 * π) := div_lt_div_of_pos_right hs3_lo (by positivity)
  have h2 : 15 / (16 * (31416 / 10000 : ℝ) ^ 2) < 15 / (16 * π ^ 2) := by
    apply div_lt_div_of_pos_left (by norm_num) (by positivity)
    have : π ^ 2 < (31416 / 10000 : ℝ) ^ 2 := sq_lt_sq' (by linarith) hpi_hi
    linarith
  linarith

/-- Exact evaluation and upper bound `τ_2 < 43 / 100`. -/
theorem tauCoeff_two_lt : tauCoeff 2 < (43 / 100 : ℝ) := by
  have hpi : π ≠ 0 := pi_ne_zero
  -- First compute `∫_0^{2/3} w cos²(π w) dw` and `∫_0^1 (1 - w) cos²(π w) dw`:
  have hA2 : 3 * ∫ w in (0 : ℝ)..(2 / 3), w * (cosineKernel w) ^ 2 =
      1 / 3 - sqrt 3 / (4 * π) - 9 / (16 * π ^ 2) := by
    have hderiv : ∀ w ∈ uIcc (0 : ℝ) (2 / 3),
        HasDerivAt (fun x : ℝ => x ^ 2 / 4 + x * sin (2 * π * x) / (4 * π) +
          cos (2 * π * x) / (8 * π ^ 2))
          (w * (cosineKernel w) ^ 2) w := by
      intro w _
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 4) (w / 2) w := by
        convert (hasDerivAt_pow 2 w).div_const (4 : ℝ) using 1; ring
      have h2 : HasDerivAt (fun x : ℝ => x * sin (2 * π * x) / (4 * π))
          ((sin (2 * π * w) + w * (cos (2 * π * w) * (2 * π))) / (4 * π)) w := by
        have hs : HasDerivAt (fun x : ℝ => sin (2 * π * x)) (cos (2 * π * w) * (2 * π)) w := by
          have := ((hasDerivAt_id' w).const_mul (2 * π)).sin
          convert this using 1; ring
        convert ((hasDerivAt_id' w).fun_mul hs).div_const (4 * π) using 1; ring
      have h3 : HasDerivAt (fun x : ℝ => cos (2 * π * x) / (8 * π ^ 2))
          (-(sin (2 * π * w) / (4 * π))) w := by
        have hc : HasDerivAt (fun x : ℝ => cos (2 * π * x)) (-sin (2 * π * w) * (2 * π)) w := by
          have := ((hasDerivAt_id' w).const_mul (2 * π)).cos
          convert this using 1; ring
        convert hc.div_const (8 * π ^ 2) using 1; field_simp [hpi]; ring
      convert (h1.fun_add h2).fun_add h3 using 1
      unfold cosineKernel
      have hcos2 : cos (2 * π * w) = 2 * cos (π * w) ^ 2 - 1 := by
        rw [show 2 * π * w = 2 * (π * w) by ring, Real.cos_two_mul]
      rw [hcos2]; field_simp [hpi]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by unfold cosineKernel; fun_prop : Continuous _).intervalIntegrable _ _)]
    have hsin43 : sin (2 * π * (2 / 3)) = -(sqrt 3 / 2) := by
      rw [show 2 * π * (2 / 3) = π / 3 + π by ring, Real.sin_add_pi, Real.sin_pi_div_three]
    have hcos43 : cos (2 * π * (2 / 3)) = -1 / 2 := by
      rw [show 2 * π * (2 / 3) = π / 3 + π by ring, Real.cos_add_pi, Real.cos_pi_div_three]; ring
    simp only [mul_zero, sin_zero, cos_zero, hsin43, hcos43]
    field_simp [hpi]; ring
  have hB2 : 2 * ∫ w in (0 : ℝ)..(1 : ℝ), (1 - w) * (cosineKernel w) ^ 2 = 1 / 2 := by
    have hderiv : ∀ w ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => (x - x ^ 2 / 2) / 2 + (1 - x) * sin (2 * π * x) / (4 * π) -
          cos (2 * π * x) / (8 * π ^ 2))
          ((1 - w) * (cosineKernel w) ^ 2) w := by
      intro w _
      have h1 : HasDerivAt (fun x : ℝ => (x - x ^ 2 / 2) / 2) ((1 - w) / 2) w := by
        have ha := (hasDerivAt_id' w).fun_sub ((hasDerivAt_pow 2 w).div_const (2 : ℝ))
        convert ha.div_const (2 : ℝ) using 1; ring
      have h2 : HasDerivAt (fun x : ℝ => (1 - x) * sin (2 * π * x) / (4 * π))
          ((-sin (2 * π * w) + (1 - w) * (cos (2 * π * w) * (2 * π))) / (4 * π)) w := by
        have ha : HasDerivAt (fun x : ℝ => 1 - x) (-1) w := (hasDerivAt_id' w).const_sub 1
        have hs : HasDerivAt (fun x : ℝ => sin (2 * π * x)) (cos (2 * π * w) * (2 * π)) w := by
          have := ((hasDerivAt_id' w).const_mul (2 * π)).sin
          convert this using 1; ring
        convert (ha.fun_mul hs).div_const (4 * π) using 1; ring
      have h3 : HasDerivAt (fun x : ℝ => cos (2 * π * x) / (8 * π ^ 2))
          (-(sin (2 * π * w) / (4 * π))) w := by
        have hc : HasDerivAt (fun x : ℝ => cos (2 * π * x)) (-sin (2 * π * w) * (2 * π)) w := by
          have := ((hasDerivAt_id' w).const_mul (2 * π)).cos
          convert this using 1; ring
        convert hc.div_const (8 * π ^ 2) using 1; field_simp [hpi]; ring
      convert (h1.fun_add h2).fun_sub h3 using 1
      unfold cosineKernel
      have hcos2 : cos (2 * π * w) = 2 * cos (π * w) ^ 2 - 1 := by
        rw [show 2 * π * w = 2 * (π * w) by ring, Real.cos_two_mul]
      rw [hcos2]; field_simp [hpi]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by unfold cosineKernel; fun_prop : Continuous _).intervalIntegrable _ _)]
    simp only [mul_one, mul_zero, sin_two_pi, sin_zero, cos_two_pi, cos_zero]
    ring
  have htau2 : tauCoeff 2 =
      (7 / 6 - (3 / 2) * secantConstant - sqrt 3 / (4 * π) - 9 / (16 * π ^ 2)) / 2 := by
    unfold tauCoeff aCoeff bCoeff
    rw [hA2, hB2]; ring
  rw [htau2]
  have hC := secantConstant_gt
  have hpi_hi : π < (31416 / 10000 : ℝ) := by linarith [pi_lt_d4]
  have hs3_lo := sqrt_three_gt
  have hpi_pos : 0 < π := pi_pos
  have h1 : (1732 / 1000 : ℝ) / (4 * (31416 / 10000 : ℝ)) < sqrt 3 / (4 * π) := by
    calc (1732 / 1000 : ℝ) / (4 * (31416 / 10000 : ℝ))
        < (1732 / 1000 : ℝ) / (4 * π) :=
          div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
      _ < sqrt 3 / (4 * π) := div_lt_div_of_pos_right hs3_lo (by positivity)
  have h2 : 9 / (16 * (31416 / 10000 : ℝ) ^ 2) < 9 / (16 * π ^ 2) := by
    apply div_lt_div_of_pos_left (by norm_num) (by positivity)
    linarith [sq_lt_sq' (by linarith) hpi_hi]
  linarith

/-! ### Section 4: Lemma 5 (`lem:Wconvex`) — Strict Convexity of `W_sec` and Monotonicity of `D_tilde(z)/z` -/

/-- Explicit first derivative `W_sec'(a)`. -/
noncomputable def diagCoefficientDeriv (a : ℝ) : ℝ :=
  (2 * (∫ w in (0 : ℝ)..(1 : ℝ), (1 - w) * cosineKernel w * exponentialKernel a w) -
    (3 * (∫ w in (0 : ℝ)..(2 / 3), w * cosineKernel w * exponentialKernel a w) -
      (1 / 3 - 2 * secantConstant) * exp (-a) - secantConstant * exp (-a / 2))) / 4

/-- Explicit second derivative `W_sec''(a)`. -/
noncomputable def diagCoefficientDeriv2 (a : ℝ) : ℝ :=
  (2 * (∫ w in (0 : ℝ)..(1 : ℝ), (1 - w) * (cosineKernel w) ^ 2 * exponentialKernel a w) -
    (3 * (∫ w in (0 : ℝ)..(2 / 3), w * (cosineKernel w) ^ 2 * exponentialKernel a w) +
      (1 / 3 - 2 * secantConstant) * exp (-a) + (1 / 2) * secantConstant * exp (-a / 2))) / 4

/-- Differentiating `a ↦ ∫_u^v g(w) e^{a cos(π w)} dw` under the integral sign. -/
private lemma hasDerivAt_integral_mul_exp {u v : ℝ} (huv : u ≤ v) {g : ℝ → ℝ}
    (hg : Continuous g) (a : ℝ) :
    HasDerivAt (fun t => ∫ w in u..v, g w * exponentialKernel t w)
      (∫ w in u..v, g w * cosineKernel w * exponentialKernel a w) a := by
  have hrew : (fun t => ∫ w in u..v, g w * exponentialKernel t w) =
      fun t => ∫ w in Ioc u v, g w * exponentialKernel t w := by
    ext t; exact intervalIntegral.integral_of_le huv
  rw [hrew, intervalIntegral.integral_of_le huv]
  have hmeas : ∀ᶠ t in 𝓝 a, AEStronglyMeasurable (fun w => g w * exponentialKernel t w)
      (volume.restrict (Ioc u v)) :=
    Eventually.of_forall fun t =>
      (hg.mul (by unfold exponentialKernel cosineKernel; fun_prop)).aestronglyMeasurable
  have hint : Integrable (fun w => g w * exponentialKernel a w) (volume.restrict (Ioc u v)) :=
    ((hg.mul (by unfold exponentialKernel cosineKernel; fun_prop)).intervalIntegrable u v).1
  have hmeas' : AEStronglyMeasurable (fun w => g w * cosineKernel w * exponentialKernel a w)
      (volume.restrict (Ioc u v)) :=
    ((hg.mul (by unfold cosineKernel; fun_prop)).mul
      (by unfold exponentialKernel cosineKernel; fun_prop)).aestronglyMeasurable
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  have hM0 : 0 ≤ M := by
    have := hM u ⟨le_refl u, huv⟩; exact (norm_nonneg _).trans this
  have hbound_int : Integrable (fun _ : ℝ => M * exp (|a| + 1)) (volume.restrict (Ioc u v)) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hbound : ∀ᵐ w ∂(volume.restrict (Ioc u v)), ∀ t ∈ Metric.ball a 1,
      ‖g w * cosineKernel w * exponentialKernel t w‖ ≤ M * exp (|a| + 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw t ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hg_le : |g w| ≤ M := by simpa [Real.norm_eq_abs] using hM w ⟨hw.1.le, hw.2⟩
    have hc_le : |cosineKernel w| ≤ 1 := by unfold cosineKernel; exact abs_cos_le_one _
    have ht_le : |t| ≤ |a| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have := abs_sub_abs_le_abs_sub t a; linarith
    have hexp_le : |exponentialKernel t w| ≤ exp (|a| + 1) := by
      unfold exponentialKernel
      rw [abs_of_pos (exp_pos _)]
      apply exp_le_exp.mpr
      calc t * cosineKernel w ≤ |t * cosineKernel w| := le_abs_self _
        _ = |t| * |cosineKernel w| := abs_mul _ _
        _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left hc_le (abs_nonneg _)
        _ ≤ |a| + 1 := by linarith
    calc |g w| * |cosineKernel w| * |exponentialKernel t w|
        ≤ M * 1 * exp (|a| + 1) := by
          apply mul_le_mul _ hexp_le (abs_nonneg _) (by positivity)
          exact mul_le_mul hg_le hc_le (abs_nonneg _) hM0
      _ = M * exp (|a| + 1) := by ring
  have hdiff : ∀ᵐ w ∂(volume.restrict (Ioc u v)), ∀ t ∈ Metric.ball a 1,
      HasDerivAt (fun x => g w * exponentialKernel x w)
        (g w * cosineKernel w * exponentialKernel t w) t := by
    refine Eventually.of_forall fun w t _ => ?_
    unfold exponentialKernel
    have h1 : HasDerivAt (fun x => exp (x * cosineKernel w))
        (exp (t * cosineKernel w) * cosineKernel w) t := by
      have := ((hasDerivAt_id' t).mul_const (cosineKernel w)).exp
      convert this using 1; ring
    convert h1.const_mul (g w) using 1; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds a zero_lt_one) hmeas hint hmeas' hbound hbound_int hdiff).2

theorem hasDerivAt_diagCoefficient (a : ℝ) :
    HasDerivAt diagCoefficient (diagCoefficientDeriv a) a := by
  unfold diagCoefficient diagCoefficientDeriv differenceCoefficient secantCoefficient
  have hB := (hasDerivAt_integral_mul_exp (by norm_num : (0 : ℝ) ≤ 1)
    (g := fun w => 1 - w) (continuous_const.sub continuous_id) a).const_mul (2 : ℝ)
  have hA1 := (hasDerivAt_integral_mul_exp (by norm_num : (0 : ℝ) ≤ 2 / 3)
    (g := fun w => w) continuous_id a).const_mul (3 : ℝ)
  have hA2 : HasDerivAt (fun t : ℝ => (1 / 3 - 2 * secantConstant) * exp (-t))
      (-((1 / 3 - 2 * secantConstant) * exp (-a))) a := by
    have hd : HasDerivAt (fun t : ℝ => (1 / 3 - 2 * secantConstant) * exp (-t))
        ((1 / 3 - 2 * secantConstant) * (exp (-a) * -1)) a :=
      ((hasDerivAt_neg a).exp).const_mul (1 / 3 - 2 * secantConstant)
    exact hd.congr_deriv (by ring)
  have hA3 : HasDerivAt (fun t : ℝ => 2 * secantConstant * exp (-t / 2))
      (-(secantConstant * exp (-a / 2))) a := by
    have h1 : HasDerivAt (fun t : ℝ => -t / 2) (-1 / 2) a := (hasDerivAt_neg a).div_const (2 : ℝ)
    exact (h1.exp.const_mul (2 * secantConstant)).congr_deriv (by ring)
  exact ((hB.fun_sub ((hA1.fun_add hA2).fun_add hA3)).div_const (4 : ℝ)).congr_deriv (by ring)

theorem hasDerivAt_diagCoefficientDeriv (a : ℝ) :
    HasDerivAt diagCoefficientDeriv (diagCoefficientDeriv2 a) a := by
  unfold diagCoefficientDeriv diagCoefficientDeriv2
  have hB := (hasDerivAt_integral_mul_exp (by norm_num : (0 : ℝ) ≤ 1)
    (g := fun w => (1 - w) * cosineKernel w) (by unfold cosineKernel; fun_prop) a).const_mul (2 : ℝ)
  have hA1 := (hasDerivAt_integral_mul_exp (by norm_num : (0 : ℝ) ≤ 2 / 3)
    (g := fun w => w * cosineKernel w) (by unfold cosineKernel; fun_prop) a).const_mul (3 : ℝ)
  have hA2 : HasDerivAt (fun t : ℝ => (1 / 3 - 2 * secantConstant) * exp (-t))
      (-((1 / 3 - 2 * secantConstant) * exp (-a))) a := by
    have hd : HasDerivAt (fun t : ℝ => (1 / 3 - 2 * secantConstant) * exp (-t))
        ((1 / 3 - 2 * secantConstant) * (exp (-a) * -1)) a :=
      ((hasDerivAt_neg a).exp).const_mul (1 / 3 - 2 * secantConstant)
    exact hd.congr_deriv (by ring)
  have hA3 : HasDerivAt (fun t : ℝ => secantConstant * exp (-t / 2))
      (-((1 / 2) * secantConstant * exp (-a / 2))) a := by
    have h1 : HasDerivAt (fun t : ℝ => -t / 2) (-1 / 2) a := (hasDerivAt_neg a).div_const (2 : ℝ)
    exact (h1.exp.const_mul secantConstant).congr_deriv (by ring)
  have hAll := (hB.fun_sub ((hA1.fun_sub hA2).fun_sub hA3)).div_const (4 : ℝ)
  have h1 : ∫ w in (0 : ℝ)..(1 : ℝ), (1 - w) * cosineKernel w * cosineKernel w * exponentialKernel a w =
      ∫ w in (0 : ℝ)..(1 : ℝ), (1 - w) * (cosineKernel w) ^ 2 * exponentialKernel a w :=
    intervalIntegral.integral_congr fun w _ => by ring
  have h2 : ∫ w in (0 : ℝ)..(2 / 3), w * cosineKernel w * cosineKernel w * exponentialKernel a w =
      ∫ w in (0 : ℝ)..(2 / 3), w * (cosineKernel w) ^ 2 * exponentialKernel a w :=
    intervalIntegral.integral_congr fun w _ => by ring
  rw [h1, h2] at hAll
  exact hAll.congr_deriv (by ring)

theorem diagCoefficient_zero : diagCoefficient 0 = 0 := by
  unfold diagCoefficient
  have hker : exponentialKernel 0 = fun _ => 1 := by ext x; simp [exponentialKernel]
  have hA : secantCoefficient 0 = 1 := by
    unfold secantCoefficient
    simp only [hker, mul_one, integral_id, neg_zero, zero_div, exp_zero]; ring
  have hB : differenceCoefficient (exponentialKernel 0) = 1 := by
    unfold differenceCoefficient
    rw [hker]; simp only [mul_one]
    rw [intervalIntegral.integral_sub (f := fun _ => (1 : ℝ)) (g := fun w => w)
      (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_id]
    norm_num
  rw [hA, hB]; norm_num

theorem diagCoefficientDeriv_zero : diagCoefficientDeriv 0 = 11 / (8 * π ^ 2) := by
  unfold diagCoefficientDeriv
  have hker : ∀ w, exponentialKernel 0 w = 1 := fun w => by simp [exponentialKernel]
  simp only [hker, mul_one, neg_zero, zero_div, exp_zero]
  have hb := bCoeff_one
  have ha := aCoeff_one
  unfold bCoeff at hb
  unfold aCoeff at ha
  simp only [pow_one] at hb ha
  linear_combination (hb - ha) / 4

/-- **Lemma 5 (`lem:Wconvex`), Strict Positivity of `W_sec''(a)` for all `a ≥ 0`:** -/
theorem diagCoefficientDeriv2_pos {a : ℝ} (ha : 0 ≤ a) : 0 < diagCoefficientDeriv2 a := by
  unfold diagCoefficientDeriv2
  -- Split `2 ∫_0^1 (1 - w) cos²(π w) e^{a cos(π w)} dw` at `2/3`:
  have hcont_B : Continuous (fun w => (1 - w) * (cosineKernel w) ^ 2 * exponentialKernel a w) := by
    unfold exponentialKernel cosineKernel; fun_prop
  have hcont_A : Continuous (fun w => w * (cosineKernel w) ^ 2 * exponentialKernel a w) := by
    unfold exponentialKernel cosineKernel; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont_B.intervalIntegrable 0 (2 / 3)) (hcont_B.intervalIntegrable (2 / 3) 1)]
  -- Second integral `2 ∫_{2/3}^1 (1 - w) cos² e^{a cos} dw ≥ 0`:
  have htail_nn : 0 ≤ ∫ w in (2 / 3 : ℝ)..(1 : ℝ),
      (1 - w) * (cosineKernel w) ^ 2 * exponentialKernel a w := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro w hw
    exact mul_nonneg (mul_nonneg (by linarith [hw.2]) (sq_nonneg _)) (exp_pos _).le
  -- Combine `[0, 2/3]` integrals into `∫_0^{2/3} (2 - 5 w) cos²(π w) e^{a cos(π w)} dw`:
  have hcomb :
      2 * (∫ w in (0 : ℝ)..(2 / 3), (1 - w) * (cosineKernel w) ^ 2 * exponentialKernel a w) -
      3 * (∫ w in (0 : ℝ)..(2 / 3), w * (cosineKernel w) ^ 2 * exponentialKernel a w) =
      ∫ w in (0 : ℝ)..(2 / 3), (2 - 5 * w) * (cosineKernel w) ^ 2 * exponentialKernel a w := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub
        ((hcont_B.intervalIntegrable _ _).const_mul 2)
        ((hcont_A.intervalIntegrable _ _).const_mul 3)]
    exact intervalIntegral.integral_congr fun w _ => by ring
  -- Lower bound `(2 - 5 w) cos²(π w) e^{a cos(π w)} ≥ (2 - 5 w) cos²(π w) e^{a cos(2π/5)}` on `[0, 2/3]`:
  have hmain_ge :
      exp (a * cos (2 * π / 5)) * ∫ w in (0 : ℝ)..(2 / 3), (2 - 5 * w) * (cosineKernel w) ^ 2 ≤
      ∫ w in (0 : ℝ)..(2 / 3), (2 - 5 * w) * (cosineKernel w) ^ 2 * exponentialKernel a w := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((by unfold cosineKernel; fun_prop : Continuous _).intervalIntegrable _ _)
      ((by unfold exponentialKernel cosineKernel; fun_prop : Continuous _).intervalIntegrable _ _)
    intro w hw
    have hcos_eq : cos (2 * π / 5) = cosineKernel (2 / 5) := by
      unfold cosineKernel; congr 1; ring
    rw [hcos_eq]
    rcases le_total w (2 / 5) with hle | hge
    · have hcos_ge : cosineKernel (2 / 5) ≤ cosineKernel w := by
        unfold cosineKernel
        exact antitoneOn_cos ⟨mul_nonneg pi_pos.le hw.1, by nlinarith [pi_pos, hw.2]⟩
          ⟨by positivity, by nlinarith [pi_pos]⟩ (mul_le_mul_of_nonneg_left hle pi_pos.le)
      have hexp_ge : exp (a * cosineKernel (2 / 5)) ≤ exponentialKernel a w :=
        exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcos_ge ha)
      have hfac : 0 ≤ (2 - 5 * w) * (cosineKernel w) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      nlinarith
    · have hcos_le : cosineKernel w ≤ cosineKernel (2 / 5) := by
        unfold cosineKernel
        exact antitoneOn_cos ⟨by positivity, by nlinarith [pi_pos]⟩
          ⟨mul_nonneg pi_pos.le hw.1, by nlinarith [pi_pos, hw.2]⟩
          (mul_le_mul_of_nonneg_left hge pi_pos.le)
      have hexp_le : exponentialKernel a w ≤ exp (a * cosineKernel (2 / 5)) :=
        exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcos_le ha)
      have hfac : (2 - 5 * w) * (cosineKernel w) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      nlinarith
  have hexp_ge_one : 1 ≤ exp (a * cos (2 * π / 5)) := by
    apply one_le_exp
    have hcos_pos : 0 < cos (2 * π / 5) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    exact mul_nonneg ha hcos_pos.le
  have hint_gt := integral_two_sub_five_w_cos_sq_gt
  have hint_ge : (297 / 1000 : ℝ) <
      ∫ w in (0 : ℝ)..(2 / 3), (2 - 5 * w) * (cosineKernel w) ^ 2 * exponentialKernel a w := by
    have : (297 / 1000 : ℝ) * 1 <
        exp (a * cos (2 * π / 5)) * ∫ w in (0 : ℝ)..(2 / 3), (2 - 5 * w) * (cosineKernel w) ^ 2 := by
      nlinarith
    linarith
  -- Upper bound on subtracted exponential terms: `≤ 1/3 - (3/2) C_sec < 21/100`:
  have hsub_le : (1 / 3 - 2 * secantConstant) * exp (-a) + (1 / 2) * secantConstant * exp (-a / 2) <
      21 / 100 := by
    have he1 : exp (-a) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have he2 : exp (-a / 2) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have hc1 := one_third_sub_two_secantConstant_pos
    have hc2 := secantConstant_pos
    have hc3 := secantConstant_gt
    have h1 : (1 / 3 - 2 * secantConstant) * exp (-a) ≤ (1 / 3 - 2 * secantConstant) * 1 :=
      mul_le_mul_of_nonneg_left he1 hc1.le
    have h2 : (1 / 2) * secantConstant * exp (-a / 2) ≤ (1 / 2) * secantConstant * 1 :=
      mul_le_mul_of_nonneg_left he2 (by linarith)
    linarith
  have h4 :
      2 * ((∫ w in (0 : ℝ)..(2 / 3), (1 - w) * (cosineKernel w) ^ 2 * exponentialKernel a w) +
           (∫ w in (2 / 3 : ℝ)..(1 : ℝ), (1 - w) * (cosineKernel w) ^ 2 * exponentialKernel a w)) -
      (3 * (∫ w in (0 : ℝ)..(2 / 3), w * (cosineKernel w) ^ 2 * exponentialKernel a w) +
       (1 / 3 - 2 * secantConstant) * exp (-a) + (1 / 2) * secantConstant * exp (-a / 2)) =
      (∫ w in (0 : ℝ)..(2 / 3), (2 - 5 * w) * (cosineKernel w) ^ 2 * exponentialKernel a w) +
      2 * (∫ w in (2 / 3 : ℝ)..(1 : ℝ), (1 - w) * (cosineKernel w) ^ 2 * exponentialKernel a w) -
      ((1 / 3 - 2 * secantConstant) * exp (-a) + (1 / 2) * secantConstant * exp (-a / 2)) := by
    linarith [hcomb]
  linarith

/-- **Lemma 5 (`lem:Wconvex`), Linear Lower Bound `W_sec(a) ≥ W_1 a` for `a ≥ 0`:** -/
theorem diagCoefficient_ge_linear {a : ℝ} (ha : 0 ≤ a) :
    wCoeff 1 * a ≤ diagCoefficient a := by
  have hderiv_mono : MonotoneOn diagCoefficientDeriv (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun t =>
        (hasDerivAt_diagCoefficientDeriv t).continuousAt).continuousOn
    · exact fun t _ => (hasDerivAt_diagCoefficientDeriv t).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ici] at ht
      rw [(hasDerivAt_diagCoefficientDeriv t).deriv]
      exact (diagCoefficientDeriv2_pos ht.le).le
  have hg_mono : MonotoneOn (fun t => diagCoefficient t - wCoeff 1 * t) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun t =>
        ((hasDerivAt_diagCoefficient t).sub ((hasDerivAt_id' t).const_mul (wCoeff 1))).continuousAt).continuousOn
    · exact fun t _ => ((hasDerivAt_diagCoefficient t).sub
        ((hasDerivAt_id' t).const_mul (wCoeff 1))).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ici] at ht
      have hd : HasDerivAt (fun x => diagCoefficient x - wCoeff 1 * x)
          (diagCoefficientDeriv t - wCoeff 1) t := by
        convert (hasDerivAt_diagCoefficient t).sub ((hasDerivAt_id' t).const_mul (wCoeff 1)) using 1
        ring
      rw [hd.deriv]
      have hge := hderiv_mono (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr ht.le) ht.le
      rw [diagCoefficientDeriv_zero] at hge
      rw [wCoeff_one]
      linarith
  have h0 := hg_mono (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr ha) ha
  simp only [diagCoefficient_zero, mul_zero, sub_zero] at h0
  linarith

/-- **Lemma 5 (`lem:Wconvex`), Part (a) — `a ↦ W_sec(a) / a` is strictly increasing on `(0, ∞)`:** -/
theorem diagCoefficient_div_strictMono :
    StrictMonoOn (fun a => diagCoefficient a / a) (Ioi 0) := by
  -- First show `g(a) = a W_sec'(a) - W_sec(a) > 0` for `a > 0` since `g(0) = 0` and `g'(a) = a W_sec''(a) > 0`:
  have hg_strict : StrictMonoOn (fun a => a * diagCoefficientDeriv a - diagCoefficient a) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun t =>
        (((hasDerivAt_id' t).fun_mul (hasDerivAt_diagCoefficientDeriv t)).fun_sub
          (hasDerivAt_diagCoefficient t)).continuousAt).continuousOn
    · intro t ht; rw [interior_Ici] at ht
      have hd : HasDerivAt (fun x => x * diagCoefficientDeriv x - diagCoefficient x)
          (t * diagCoefficientDeriv2 t) t := by
        convert ((hasDerivAt_id' t).fun_mul (hasDerivAt_diagCoefficientDeriv t)).fun_sub
          (hasDerivAt_diagCoefficient t) using 1
        ring
      rw [hd.deriv]
      exact mul_pos ht (diagCoefficientDeriv2_pos ht.le)
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · exact ((continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_diagCoefficient t).continuousAt).continuousOn).div
      continuousOn_id (fun t ht => ne_of_gt ht)
  · intro t ht; rw [interior_Ioi] at ht
    have hd : HasDerivAt (fun x => diagCoefficient x / x)
        ((t * diagCoefficientDeriv t - diagCoefficient t) / t ^ 2) t := by
      convert (hasDerivAt_diagCoefficient t).div (hasDerivAt_id' t) ht.ne' using 1
      ring
    rw [hd.deriv]
    have hnum : 0 < t * diagCoefficientDeriv t - diagCoefficient t := by
      have h0 := hg_strict (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr ht.le) ht
      simp only [zero_mul, diagCoefficient_zero, sub_zero] at h0
      exact h0
    exact div_pos hnum (sq_pos_of_pos ht)

/-- Radial diagonal kernel `D_tilde(z) = 4 ∫_0^∞ y e^{-y²} W_sec(2 z y) dy`. -/
noncomputable def radialDiagKernel (z : ℝ) : ℝ :=
  4 * ∫ y in Ioi (0 : ℝ), y * exp (-y ^ 2) * diagCoefficient (2 * z * y)

/-- `D_sec(ρ, x) = D_tilde(ρ x)`. -/
noncomputable def radialDiagWeight (ρ x : ℝ) : ℝ := radialDiagKernel (ρ * x)

/-- Upper bound `|W_sec(a)| ≤ exp(|a|) / 2` for all `a : ℝ`, ensuring integrability in `D_tilde(z)`. -/
theorem abs_diagCoefficient_le (a : ℝ) : |diagCoefficient a| ≤ exp |a| := by
  unfold diagCoefficient
  have hA : |secantCoefficient a| ≤ exp |a| := by
    unfold secantCoefficient
    have hc1 := one_third_sub_two_secantConstant_pos
    have hc2 := secantConstant_pos
    have hexp_le : ∀ w : ℝ, |exponentialKernel a w| ≤ exp |a| := fun w => by
      unfold exponentialKernel
      rw [abs_of_pos (exp_pos _)]
      apply exp_le_exp.mpr
      calc a * cosineKernel w ≤ |a * cosineKernel w| := le_abs_self _
        _ = |a| * |cosineKernel w| := abs_mul _ _
        _ ≤ |a| * 1 := mul_le_mul_of_nonneg_left (by unfold cosineKernel; exact abs_cos_le_one _) (abs_nonneg _)
        _ = |a| := mul_one _
    have hint : |∫ w in (0 : ℝ)..(2 / 3), w * exponentialKernel a w| ≤ (2 / 9) * exp |a| := by
      calc |∫ w in (0 : ℝ)..(2 / 3), w * exponentialKernel a w|
          ≤ ∫ w in (0 : ℝ)..(2 / 3), |w * exponentialKernel a w| :=
            intervalIntegral.abs_integral_le_integral_abs (by norm_num)
        _ ≤ ∫ w in (0 : ℝ)..(2 / 3), w * exp |a| := by
            apply intervalIntegral.integral_mono_on (by norm_num)
              ((by unfold exponentialKernel cosineKernel; fun_prop : Continuous _).abs.intervalIntegrable _ _)
              ((continuous_id.mul continuous_const).intervalIntegrable _ _)
            intro w hw
            rw [abs_mul, abs_of_nonneg hw.1]
            exact mul_le_mul_of_nonneg_left (hexp_le w) hw.1
        _ = (2 / 9) * exp |a| := by
            rw [intervalIntegral.integral_mul_const, integral_id]; norm_num
    have he1 : exp (-a) ≤ exp |a| := exp_le_exp.mpr (neg_le_abs a)
    have he2 : exp (-a / 2) ≤ exp |a| := exp_le_exp.mpr (by linarith [neg_le_abs a, abs_nonneg a])
    calc |3 * (∫ w in (0 : ℝ)..(2 / 3), w * exponentialKernel a w) +
            (1 / 3 - 2 * secantConstant) * exp (-a) +
            2 * secantConstant * exp (-a / 2)|
        ≤ 3 * |∫ w in (0 : ℝ)..(2 / 3), w * exponentialKernel a w| +
            (1 / 3 - 2 * secantConstant) * exp (-a) +
            2 * secantConstant * exp (-a / 2) := by
          have t1 := abs_add_le (3 * ∫ w in (0 : ℝ)..(2 / 3), w * exponentialKernel a w)
            ((1 / 3 - 2 * secantConstant) * exp (-a))
          have t2 := abs_add_le (3 * (∫ w in (0 : ℝ)..(2 / 3), w * exponentialKernel a w) +
            (1 / 3 - 2 * secantConstant) * exp (-a)) (2 * secantConstant * exp (-a / 2))
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
            abs_mul, abs_of_nonneg hc1.le, abs_of_pos (exp_pos _)] at t1
          rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * secantConstant), abs_of_pos (exp_pos _)] at t2
          linarith
      _ ≤ 3 * ((2 / 9) * exp |a|) + (1 / 3 - 2 * secantConstant) * exp |a| +
            2 * secantConstant * exp |a| := by nlinarith
      _ = exp |a| := by ring
  have hB : |differenceCoefficient (exponentialKernel a)| ≤ exp |a| := by
    unfold differenceCoefficient
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp_le : ∀ w : ℝ, |exponentialKernel a w| ≤ exp |a| := fun w => by
      unfold exponentialKernel
      rw [abs_of_pos (exp_pos _)]
      apply exp_le_exp.mpr
      calc a * cosineKernel w ≤ |a * cosineKernel w| := le_abs_self _
        _ = |a| * |cosineKernel w| := abs_mul _ _
        _ ≤ |a| * 1 := mul_le_mul_of_nonneg_left (by unfold cosineKernel; exact abs_cos_le_one _) (abs_nonneg _)
        _ = |a| := mul_one _
    have hint : |∫ w in (0 : ℝ)..(1 : ℝ), (1 - w) * exponentialKernel a w| ≤ (1 / 2) * exp |a| := by
      calc |∫ w in (0 : ℝ)..(1 : ℝ), (1 - w) * exponentialKernel a w|
          ≤ ∫ w in (0 : ℝ)..(1 : ℝ), |(1 - w) * exponentialKernel a w| :=
            intervalIntegral.abs_integral_le_integral_abs (by norm_num)
        _ ≤ ∫ w in (0 : ℝ)..(1 : ℝ), (1 - w) * exp |a| := by
            apply intervalIntegral.integral_mono_on (by norm_num)
              ((by unfold exponentialKernel cosineKernel; fun_prop : Continuous _).abs.intervalIntegrable _ _)
              (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable _ _)
            intro w hw
            rw [abs_mul, abs_of_nonneg (by linarith [hw.2])]
            exact mul_le_mul_of_nonneg_left (hexp_le w) (by linarith [hw.2])
        _ = (1 / 2) * exp |a| := by
            rw [intervalIntegral.integral_mul_const,
              intervalIntegral.integral_sub (f := fun _ => (1 : ℝ)) (g := fun w => w)
                (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _),
              intervalIntegral.integral_const, integral_id]
            norm_num
    linarith
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  have hsub := abs_sub (differenceCoefficient (exponentialKernel a)) (secantCoefficient a)
  linarith [exp_pos |a|]

/-- Integrability of `y ↦ y * exp (-y^2) * diagCoefficient (2 * z * y)` on `(0, ∞)`. -/
theorem integrableOn_radialDiagKernel (z : ℝ) :
    IntegrableOn (fun y => y * exp (-y ^ 2) * diagCoefficient (2 * z * y)) (Ioi 0) volume := by
  -- Dominate by `y * exp (-y^2 + 2 |z| y) = exp(z^2) * y * exp(-(y - |z|)^2)`:
  have hdom : IntegrableOn (fun y => exp (z ^ 2) * (y * exp (-(y - |z|) ^ 2))) (Ioi 0) volume := by
    have h1 : Integrable (fun y : ℝ => (y - |z|) * exp (-(y - |z|) ^ 2)) volume := by
      have h0 : Integrable (fun u : ℝ => u * exp (-u ^ 2)) volume := by
        simpa [neg_mul] using integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
      exact h0.comp_sub_right |z|
    have h2 : Integrable (fun y : ℝ => |z| * exp (-(y - |z|) ^ 2)) volume := by
      have h0 : Integrable (fun u : ℝ => exp (-u ^ 2)) volume := by
        simpa [neg_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
      exact (h0.comp_sub_right |z|).const_mul |z|
    have h3 : Integrable (fun y : ℝ => y * exp (-(y - |z|) ^ 2)) volume := by
      have heq : (fun y : ℝ => y * exp (-(y - |z|) ^ 2)) =
          fun y => (y - |z|) * exp (-(y - |z|) ^ 2) + |z| * exp (-(y - |z|) ^ 2) := by
        ext y; ring
      rw [heq]; exact h1.add h2
    exact (h3.const_mul (exp (z ^ 2))).integrableOn
  refine hdom.mono' ?_ ?_
  · have hcont : Continuous (fun y => y * exp (-y ^ 2) * diagCoefficient (2 * z * y)) := by
      have hW : Continuous diagCoefficient :=
        continuous_iff_continuousAt.mpr fun t => (hasDerivAt_diagCoefficient t).continuousAt
      exact (continuous_id.mul (Real.continuous_exp.comp (continuous_id.pow 2).neg)).mul
        (hW.comp (continuous_const.mul continuous_id))
    exact hcont.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hy, abs_of_pos (exp_pos _)]
    have hW := abs_diagCoefficient_le (2 * z * y)
    have hy0 : 0 < y := hy
    have habs : |2 * z * y| = 2 * |z| * y := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hy0]
    rw [habs] at hW
    have hexp_eq : exp (-y ^ 2) * exp (2 * |z| * y) = exp (z ^ 2) * exp (-(y - |z|) ^ 2) := by
      rw [← exp_add, ← exp_add]
      congr 1; nlinarith [sq_abs z]
    calc y * exp (-y ^ 2) * |diagCoefficient (2 * z * y)|
        ≤ y * exp (-y ^ 2) * exp (2 * |z| * y) :=
          mul_le_mul_of_nonneg_left hW (mul_nonneg hy0.le (exp_pos _).le)
      _ = exp (z ^ 2) * (y * exp (-(y - |z|) ^ 2)) := by
          rw [mul_assoc, hexp_eq]; ring

/-- Standard Gaussian moment `∫_0^∞ y² e^{-y²} dy = √π / 4`. -/
theorem integral_sq_mul_exp_neg_sq_Ioi :
    ∫ y in Ioi (0 : ℝ), y ^ 2 * exp (-y ^ 2) = sqrt π / 4 := by
  have h0_int : Integrable (fun y : ℝ => exp (-y ^ 2)) volume := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq zero_lt_one
  have h0_eval : ∫ y in Ioi (0 : ℝ), exp (-y ^ 2) = sqrt π / 2 := by
    simpa using integral_gaussian_Ioi (1 : ℝ)
  have h2_int : IntegrableOn (fun y : ℝ => y ^ 2 * exp (-y ^ 2)) (Ioi 0) volume := by
    have h := integrable_rpow_mul_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one (s := (2 : ℝ)) (by norm_num)
    exact (by simpa [Real.rpow_two, neg_mul] using h : Integrable _ volume).integrableOn
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * t * exp (-t ^ 2))
        (x ^ 2 * exp (-x ^ 2) - (1 / 2 : ℝ) * exp (-x ^ 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * t) (-(1 / 2 : ℝ)) x := by
      simpa using (hasDerivAt_id' x).const_mul (-(1 / 2 : ℝ))
    have h2 : HasDerivAt (fun t : ℝ => exp (-t ^ 2)) ((-2 * x) * exp (-x ^ 2)) x := by
      have hsq : HasDerivAt (fun t : ℝ => -t ^ 2) (-2 * x) x := by
        convert (hasDerivAt_pow 2 x).neg using 1; ring
      have he := hsq.exp
      have heq : exp (-x ^ 2) * (-2 * x) = (-2 * x) * exp (-x ^ 2) := by ring
      rwa [heq] at he
    convert h1.fun_mul h2 using 1; ring
  have hlim : Tendsto (fun t : ℝ => -(1 / 2 : ℝ) * t * exp (-t ^ 2)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => t * exp (-t ^ 2)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun t : ℝ => t * exp (-t)) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht; positivity
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) (by linarith)
    simpa [mul_assoc] using h0.const_mul (-(1 / 2 : ℝ))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (h2_int.sub (h0_int.integrableOn.const_mul _)) hlim
  simp only [mul_zero, zero_mul, sub_zero] at hftc
  rw [integral_sub h2_int (h0_int.integrableOn.const_mul _), integral_const_mul, h0_eval] at hftc
  linarith

/-- **Lemma 5 (`lem:Wconvex`), Part (b) — Linear Lower Bound on `D_tilde(z)` and `D_sec(ρ, x)`:**
for every `z ≥ 0`, `D_tilde(z) ≥ 2 √π W_1 z`. -/
theorem radialDiagKernel_ge_linear {z : ℝ} (hz : 0 ≤ z) :
    2 * sqrt π * wCoeff 1 * z ≤ radialDiagKernel z := by
  unfold radialDiagKernel
  have hlin_int : IntegrableOn (fun y => y * exp (-y ^ 2) * (wCoeff 1 * (2 * z * y))) (Ioi 0) volume := by
    have h0 : IntegrableOn (fun y : ℝ => y ^ 2 * exp (-y ^ 2)) (Ioi 0) volume := by
      have h := integrable_rpow_mul_exp_neg_mul_sq (b := (1 : ℝ)) (by norm_num) (s := (2 : ℝ)) (by norm_num)
      exact (by simpa [Real.rpow_two] using h : Integrable (fun y : ℝ => y ^ 2 * exp (-y ^ 2)) volume).integrableOn
    have heq : (fun y : ℝ => y * exp (-y ^ 2) * (wCoeff 1 * (2 * z * y))) =
        fun y => (2 * wCoeff 1 * z) * (y ^ 2 * exp (-y ^ 2)) := by ext y; ring
    rw [heq]; exact h0.const_mul _
  have hmono : ∫ y in Ioi (0 : ℝ), y * exp (-y ^ 2) * (wCoeff 1 * (2 * z * y)) ≤
      ∫ y in Ioi (0 : ℝ), y * exp (-y ^ 2) * diagCoefficient (2 * z * y) := by
    apply setIntegral_mono_on hlin_int (integrableOn_radialDiagKernel z) measurableSet_Ioi
    intro y hy
    have hy0 : 0 < y := hy
    exact mul_le_mul_of_nonneg_left (diagCoefficient_ge_linear (by positivity))
      (mul_nonneg hy0.le (exp_pos _).le)
  have heval : ∫ y in Ioi (0 : ℝ), y * exp (-y ^ 2) * (wCoeff 1 * (2 * z * y)) =
      (2 * wCoeff 1 * z) * (sqrt π / 4) := by
    have heq : (fun y : ℝ => y * exp (-y ^ 2) * (wCoeff 1 * (2 * z * y))) =
        fun y => (2 * wCoeff 1 * z) * (y ^ 2 * exp (-y ^ 2)) := by ext y; ring
    rw [heq, integral_const_mul, integral_sq_mul_exp_neg_sq_Ioi]
  linarith

/-- **Lemma 5 (`lem:Wconvex`), Part (a) — `z ↦ D_tilde(z) / z` is strictly increasing on `(0, ∞)`:** -/
theorem radialDiagKernel_div_strictMono :
    StrictMonoOn (fun z => radialDiagKernel z / z) (Ioi 0) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  dsimp only
  unfold radialDiagKernel
  have hrew' : ∀ z : ℝ, 0 < z →
      4 * (∫ y in Ioi (0 : ℝ), y * exp (-y ^ 2) * diagCoefficient (2 * z * y)) / z =
      4 * ∫ y in Ioi (0 : ℝ), y * exp (-y ^ 2) * (diagCoefficient (2 * z * y) / z) := by
    intro z _
    rw [mul_div_assoc, ← integral_div]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun y _ => by ring
  rw [hrew' z₁ hz₁, hrew' z₂ hz₂]
  have hint1 : IntegrableOn (fun y => y * exp (-y ^ 2) * (diagCoefficient (2 * z₁ * y) / z₁)) (Ioi 0) volume := by
    have heq : (fun y => y * exp (-y ^ 2) * (diagCoefficient (2 * z₁ * y) / z₁)) =
        fun y => (1 / z₁) * (y * exp (-y ^ 2) * diagCoefficient (2 * z₁ * y)) := by ext y; ring
    rw [heq]; exact (integrableOn_radialDiagKernel z₁).const_mul _
  have hint2 : IntegrableOn (fun y => y * exp (-y ^ 2) * (diagCoefficient (2 * z₂ * y) / z₂)) (Ioi 0) volume := by
    have heq : (fun y => y * exp (-y ^ 2) * (diagCoefficient (2 * z₂ * y) / z₂)) =
        fun y => (1 / z₂) * (y * exp (-y ^ 2) * diagCoefficient (2 * z₂ * y)) := by ext y; ring
    rw [heq]; exact (integrableOn_radialDiagKernel z₂).const_mul _
  have hdiff_pos : 0 < ∫ y in Ioi (0 : ℝ),
      (y * exp (-y ^ 2) * (diagCoefficient (2 * z₂ * y) / z₂) -
       y * exp (-y ^ 2) * (diagCoefficient (2 * z₁ * y) / z₁)) := by
    have hz₁' : 0 < z₁ := hz₁
    have hz₂' : 0 < z₂ := hz₂
    have hpt : ∀ y ∈ Ioi (0 : ℝ),
        0 < y * exp (-y ^ 2) * (diagCoefficient (2 * z₂ * y) / z₂) -
            y * exp (-y ^ 2) * (diagCoefficient (2 * z₁ * y) / z₁) := by
      intro y hy
      have hy' : 0 < y := hy
      have hmono := diagCoefficient_div_strictMono
        (mem_Ioi.mpr (show (0 : ℝ) < 2 * z₁ * y by positivity))
        (mem_Ioi.mpr (show (0 : ℝ) < 2 * z₂ * y by positivity))
        (by nlinarith : 2 * z₁ * y < 2 * z₂ * y)
      have hy0 : (0 : ℝ) < 2 * y := by positivity
      have hdiv : diagCoefficient (2 * z₁ * y) / z₁ < diagCoefficient (2 * z₂ * y) / z₂ := by
        have h1 : diagCoefficient (2 * z₁ * y) / z₁ = 2 * y * (diagCoefficient (2 * z₁ * y) / (2 * z₁ * y)) := by
          field_simp [hz₁'.ne', hy'.ne']
        have h2 : diagCoefficient (2 * z₂ * y) / z₂ = 2 * y * (diagCoefficient (2 * z₂ * y) / (2 * z₂ * y)) := by
          field_simp [hz₂'.ne', hy'.ne']
        rw [h1, h2]; exact mul_lt_mul_of_pos_left hmono hy0
      have hye : 0 < y * exp (-y ^ 2) := mul_pos hy' (exp_pos _)
      nlinarith
    have hcont : ContinuousOn (fun y => y * exp (-y ^ 2) * (diagCoefficient (2 * z₂ * y) / z₂) -
        y * exp (-y ^ 2) * (diagCoefficient (2 * z₁ * y) / z₁)) (Icc 1 2) := by
      have hW : Continuous diagCoefficient :=
        continuous_iff_continuousAt.mpr fun t => (hasDerivAt_diagCoefficient t).continuousAt
      refine Continuous.continuousOn ?_
      exact ((continuous_id.mul (Real.continuous_exp.comp (continuous_id.pow 2).neg)).mul
        ((hW.comp (continuous_const.mul continuous_id)).div_const z₂)).sub
        ((continuous_id.mul (Real.continuous_exp.comp (continuous_id.pow 2).neg)).mul
        ((hW.comp (continuous_const.mul continuous_id)).div_const z₁))
    obtain ⟨y₀, hy₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨(1 : ℝ), by norm_num, by norm_num⟩ hcont
    have hm_pos : 0 < y₀ * exp (-y₀ ^ 2) * (diagCoefficient (2 * z₂ * y₀) / z₂) -
        y₀ * exp (-y₀ ^ 2) * (diagCoefficient (2 * z₁ * y₀) / z₁) :=
      hpt y₀ (mem_Ioi.mpr (by linarith [hy₀.1]))
    set m := y₀ * exp (-y₀ ^ 2) * (diagCoefficient (2 * z₂ * y₀) / z₂) -
        y₀ * exp (-y₀ ^ 2) * (diagCoefficient (2 * z₁ * y₀) / z₁)
    have hsub_set : Icc (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun y hy => mem_Ioi.mpr (by linarith [hy.1])
    have hge_Icc : ∫ y in Icc (1 : ℝ) 2,
        (y * exp (-y ^ 2) * (diagCoefficient (2 * z₂ * y) / z₂) -
         y * exp (-y ^ 2) * (diagCoefficient (2 * z₁ * y) / z₁)) ≤
        ∫ y in Ioi (0 : ℝ),
        (y * exp (-y ^ 2) * (diagCoefficient (2 * z₂ * y) / z₂) -
         y * exp (-y ^ 2) * (diagCoefficient (2 * z₁ * y) / z₁)) := by
      apply setIntegral_mono_set (hint2.sub hint1)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy; exact (hpt y hy).le
      · exact Eventually.of_forall hsub_set
    have hge_m : m ≤ ∫ y in Icc (1 : ℝ) 2,
        (y * exp (-y ^ 2) * (diagCoefficient (2 * z₂ * y) / z₂) -
         y * exp (-y ^ 2) * (diagCoefficient (2 * z₁ * y) / z₁)) := by
      have h1 : ∫ _ in Icc (1 : ℝ) 2, m = m := by
        rw [setIntegral_const]; simp [Measure.real, Real.volume_Icc]
        ring
      rw [← h1]
      apply setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        ((hint2.sub hint1).mono_set hsub_set) measurableSet_Icc
      intro y hy; exact hmin hy
    linarith
  rw [integral_sub hint2 hint1] at hdiff_pos
  linarith

end InfoTheory.PaperProofs.StandardSimplexDecoupledSecant
