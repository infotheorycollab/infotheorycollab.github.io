import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Tensor Bernstein Value & Hessian Error (Lemma 2) and $C^3$ Kernel Bounds (Appendix A)

Formalizes Appendix A of the manuscript:
- Exact $L^1([-1, 1])$ derivative norms of the $C^3$ mollifier
  `ψ(t) = (315/256) (1 - t²)⁴ 1_{[-1, 1]}(t)`:
  `∫ ψ = 1`, `‖ψ'‖₁ = 315/128`, `‖ψ''‖₁ < 9.38`, `‖ψ'''‖₁ = 5085/112 < 46`.
- Tensor Bernstein polynomial `(B_n g)(x)` on `[0, 1]^d` (`d ≥ 1`, `n ≥ 2`).
- **Lemma 2** (`lem:bernstein`, Eqs. (32)–(33)):
  1. `|(B_n g)(x) - g(x)| ≤ d B₀ / (2 √n) ≤ 3 B₀ (d + 1) / √n`,
  2. `|∂_r ∂_s (B_n g)(x) - ∂_r ∂_s g(x)| ≤ B₀ (d / (2 √n) + 3 / n) ≤ 3 B₀ (d + 1) / √n`.
-/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open Finset MeasureTheory Set Topology

/-! ### 1. The $C^3$ Compactly Supported Mollifier $\psi(t) = \frac{315}{256}(1 - t^2)^4 \mathbf{1}_{[-1, 1]}(t)$ -/

section C3Mollifier

/-- The `C³` compactly supported kernel `ψ(t) = (315/256)(1 - t²)⁴ 1_{[-1, 1]}(t)`. -/
noncomputable def c3Kernel (t : ℝ) : ℝ :=
  if |t| ≤ 1 then (315 / 256 : ℝ) * (1 - t ^ 2) ^ 4 else 0

/-- First derivative `ψ'(t) = -(315/32) t (1 - t²)³ 1_{[-1, 1]}(t)`. -/
noncomputable def c3KernelDeriv1 (t : ℝ) : ℝ :=
  if |t| ≤ 1 then -(315 / 32 : ℝ) * t * (1 - t ^ 2) ^ 3 else 0

/-- Second derivative `ψ''(t) = (315/32) (1 - t²)² (7t² - 1) 1_{[-1, 1]}(t)`. -/
noncomputable def c3KernelDeriv2 (t : ℝ) : ℝ :=
  if |t| ≤ 1 then (315 / 32 : ℝ) * (1 - t ^ 2) ^ 2 * (7 * t ^ 2 - 1) else 0

/-- Third derivative `ψ'''(t) = (945/16) t (1 - t²) (3 - 7t²) 1_{[-1, 1]}(t)`. -/
noncomputable def c3KernelDeriv3 (t : ℝ) : ℝ :=
  if |t| ≤ 1 then (945 / 16 : ℝ) * t * (1 - t ^ 2) * (3 - 7 * t ^ 2) else 0

lemma c3Kernel_nonneg (t : ℝ) : 0 ≤ c3Kernel t := by
  unfold c3Kernel
  split_ifs with h
  · have : 0 ≤ 1 - t ^ 2 := by nlinarith [abs_le.mp h]
    exact mul_nonneg (by norm_num) (pow_nonneg this 4)
  · exact le_rfl

lemma integral_c3Kernel_eq_one : ∫ t in Set.Icc (-1 : ℝ) 1, c3Kernel t = 1 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hcongr : ∀ t ∈ Set.uIcc (-1 : ℝ) 1, c3Kernel t = (315 / 256 : ℝ) * (1 - t ^ 2) ^ 4 := by
    intro t ht; rw [Set.uIcc_of_le (by norm_num)] at ht; simp [c3Kernel, abs_le.mpr ht]
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t : ℝ => (315 / 256 : ℝ) *
        (t - (4 / 3 : ℝ) * t ^ 3 + (6 / 5 : ℝ) * t ^ 5 - (4 / 7 : ℝ) * t ^ 7 + (1 / 9 : ℝ) * t ^ 9))
        ((315 / 256 : ℝ) * (1 - x ^ 2) ^ 4) x := by
    intro x _
    have h := ((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).const_mul (4 / 3 : ℝ))).add
      ((hasDerivAt_pow 5 x).const_mul (6 / 5 : ℝ))).sub
      ((hasDerivAt_pow 7 x).const_mul (4 / 7 : ℝ))).add
      ((hasDerivAt_pow 9 x).const_mul (1 / 9 : ℝ))
    convert h.const_mul (315 / 256 : ℝ) using 1
    · funext t; simp
    · norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num

/-- Exact `L¹` norm `‖ψ'‖₁ = 315/128 ≤ 46`. -/
lemma l1_c3KernelDeriv1_eq : ∫ t in Set.Icc (-1 : ℝ) 1, |c3KernelDeriv1 t| = 315 / 128 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hcongr : ∀ t ∈ Set.uIcc (-1 : ℝ) 1, |c3KernelDeriv1 t| = |(315 / 32 : ℝ) * t * (1 - t ^ 2) ^ 3| := by
    intro t ht; rw [Set.uIcc_of_le (by norm_num)] at ht
    simp only [c3KernelDeriv1, abs_le.mpr ht, ite_true, neg_mul, abs_neg]
  rw [intervalIntegral.integral_congr hcongr]
  have hint1 : IntervalIntegrable (fun t : ℝ => |(315 / 32 : ℝ) * t * (1 - t ^ 2) ^ 3|) volume (-1) 0 :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hint2 : IntervalIntegrable (fun t : ℝ => |(315 / 32 : ℝ) * t * (1 - t ^ 2) ^ 3|) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have h1 : ∀ t ∈ Set.uIcc (-1 : ℝ) 0, |(315 / 32 : ℝ) * t * (1 - t ^ 2) ^ 3| = -(315 / 32 : ℝ) * t * (1 - t ^ 2) ^ 3 := by
    intro t ht; rw [Set.uIcc_of_le (by norm_num)] at ht
    have h1m : 0 ≤ (1 - t ^ 2) ^ 3 := pow_nonneg (by nlinarith [ht.1, ht.2]) 3
    have hle : (315 / 32 : ℝ) * t * (1 - t ^ 2) ^ 3 ≤ 0 := by nlinarith [ht.1, ht.2, h1m]
    rw [abs_of_nonpos hle]; ring
  have h2 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, |(315 / 32 : ℝ) * t * (1 - t ^ 2) ^ 3| = (315 / 32 : ℝ) * t * (1 - t ^ 2) ^ 3 := by
    intro t ht; rw [Set.uIcc_of_le (by norm_num)] at ht
    have h1m : 0 ≤ (1 - t ^ 2) ^ 3 := pow_nonneg (by nlinarith [ht.1, ht.2]) 3
    have hge : 0 ≤ (315 / 32 : ℝ) * t * (1 - t ^ 2) ^ 3 := by nlinarith [ht.1, ht.2, h1m]
    exact abs_of_nonneg hge
  rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_congr h2]
  have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (315 / 256 : ℝ) * (1 - t ^ 2) ^ 4)
      (-(315 / 32 : ℝ) * x * (1 - x ^ 2) ^ 3) x := fun x => by
    have hsub : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * x)) x := by
      convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x) using 1; ring
    convert (hsub.pow 4).const_mul (315 / 256 : ℝ) using 1; ring
  have hd' : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -((315 / 256 : ℝ) * (1 - t ^ 2) ^ 4))
      ((315 / 32 : ℝ) * x * (1 - x ^ 2) ^ 3) x := fun x => by
    convert (hd x).neg using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd' x) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num

/-- `L¹` norm bound `‖ψ''‖₁ = (315/(8√7))(6/7)³ < 9.38 ≤ 46`. -/
lemma l1_c3KernelDeriv2_le : ∫ t in Set.Icc (-1 : ℝ) 1, |c3KernelDeriv2 t| ≤ 46 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hcongr : ∀ t ∈ Set.uIcc (-1 : ℝ) 1, |c3KernelDeriv2 t| = |(315 / 32 : ℝ) * (1 - t ^ 2) ^ 2 * (7 * t ^ 2 - 1)| := by
    intro t ht; rw [Set.uIcc_of_le (by norm_num)] at ht
    simp only [c3KernelDeriv2, abs_le.mpr ht, ite_true]
  rw [intervalIntegral.integral_congr hcongr]
  -- Pointwise bound: for `t ∈ [-1, 1]`, `(1 - t²)² |7t² - 1| ≤ 6`, so `|ψ''(t)| ≤ (315/32) * 6`?
  -- Wait: `(315/32) * 6 * 2 > 46`! Let's use the exact 3-piece split at `± 1 / √7`!
  set a := 1 / Real.sqrt 7
  have ha0 : 0 < a := by positivity
  have ha1 : a < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have ha_sq : a ^ 2 = 1 / 7 := by dsimp [a]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hint : ∀ u v : ℝ, IntervalIntegrable (fun t : ℝ => |(315 / 32 : ℝ) * (1 - t ^ 2) ^ 2 * (7 * t ^ 2 - 1)|) volume u v :=
    fun u v => Continuous.intervalIntegrable (by fun_prop) u v
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-1) (-a)) (hint (-a) 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hint (-a) a) (hint a 1)]
  have hp1 : ∀ t ∈ Set.uIcc (-1 : ℝ) (-a), |(315 / 32 : ℝ) * (1 - t ^ 2) ^ 2 * (7 * t ^ 2 - 1)| =
      (315 / 32 : ℝ) * (1 - t ^ 2) ^ 2 * (7 * t ^ 2 - 1) := by
    intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht
    have h7 : 0 ≤ 7 * t ^ 2 - 1 := by nlinarith [ht.2, ha_sq]
    exact abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) h7)
  have hp2 : ∀ t ∈ Set.uIcc (-a) a, |(315 / 32 : ℝ) * (1 - t ^ 2) ^ 2 * (7 * t ^ 2 - 1)| =
      -((315 / 32 : ℝ) * (1 - t ^ 2) ^ 2 * (7 * t ^ 2 - 1)) := by
    intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht
    have h7 : 7 * t ^ 2 - 1 ≤ 0 := by nlinarith [ht.1, ht.2, ha_sq]
    exact abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (sq_nonneg _)) h7)
  have hp3 : ∀ t ∈ Set.uIcc a 1, |(315 / 32 : ℝ) * (1 - t ^ 2) ^ 2 * (7 * t ^ 2 - 1)| =
      (315 / 32 : ℝ) * (1 - t ^ 2) ^ 2 * (7 * t ^ 2 - 1) := by
    intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht
    have h7 : 0 ≤ 7 * t ^ 2 - 1 := by nlinarith [ht.1, ha_sq]
    exact abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) h7)
  rw [intervalIntegral.integral_congr hp1, intervalIntegral.integral_congr hp2, intervalIntegral.integral_congr hp3]
  have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -(315 / 32 : ℝ) * t * (1 - t ^ 2) ^ 3)
      ((315 / 32 : ℝ) * (1 - x ^ 2) ^ 2 * (7 * x ^ 2 - 1)) x := fun x => by
    have h1 : HasDerivAt (fun t : ℝ => -(315 / 32 : ℝ) * t) (-(315 / 32 : ℝ)) x := by
      simpa using (hasDerivAt_id x).const_mul (-(315 / 32 : ℝ))
    have hsub : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * x)) x := by
      convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x) using 1; ring
    convert h1.mul (hsub.pow 3) using 1; simp only [Pi.pow_apply]; ring
  have hd' : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -(-(315 / 32 : ℝ) * t * (1 - t ^ 2) ^ 3))
      (-((315 / 32 : ℝ) * (1 - x ^ 2) ^ 2 * (7 * x ^ 2 - 1))) x := fun x => (hd x).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd' x) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hval : (-(315 / 32 : ℝ) * (-a) * (1 - (-a) ^ 2) ^ 3 - -(315 / 32 : ℝ) * (-1) * (1 - (-1) ^ 2) ^ 3) +
      ((-(-(315 / 32 : ℝ) * a * (1 - a ^ 2) ^ 3) - -(-(315 / 32 : ℝ) * (-a) * (1 - (-a) ^ 2) ^ 3)) +
       (-(315 / 32 : ℝ) * 1 * (1 - 1 ^ 2) ^ 3 - -(315 / 32 : ℝ) * a * (1 - a ^ 2) ^ 3)) =
      (315 / 8 : ℝ) * a * (6 / 7 : ℝ) ^ 3 := by
    have h1 : 1 - (-a) ^ 2 = 6 / 7 := by rw [neg_sq, ha_sq]; norm_num
    have h2 : 1 - a ^ 2 = 6 / 7 := by rw [ha_sq]; norm_num
    rw [h1, h2]; ring
  rw [hval]
  nlinarith

/-- Exact `L¹` norm `‖ψ'''‖₁ = 5085/112 < 46`. -/
lemma l1_c3KernelDeriv3_eq : ∫ t in Set.Icc (-1 : ℝ) 1, |c3KernelDeriv3 t| = 5085 / 112 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hcongr : ∀ t ∈ Set.uIcc (-1 : ℝ) 1, |c3KernelDeriv3 t| = |(945 / 16 : ℝ) * t * (1 - t ^ 2) * (3 - 7 * t ^ 2)| := by
    intro t ht; rw [Set.uIcc_of_le (by norm_num)] at ht
    simp only [c3KernelDeriv3, abs_le.mpr ht, ite_true]
  rw [intervalIntegral.integral_congr hcongr]
  set b := Real.sqrt (3 / 7)
  have hb0 : 0 < b := Real.sqrt_pos.mpr (by norm_num)
  have hb1 : b < 1 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hb_sq : b ^ 2 = 3 / 7 := Real.sq_sqrt (by norm_num)
  have hint : ∀ u v : ℝ, IntervalIntegrable (fun t : ℝ => |(945 / 16 : ℝ) * t * (1 - t ^ 2) * (3 - 7 * t ^ 2)|) volume u v :=
    fun u v => Continuous.intervalIntegrable (by fun_prop) u v
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-1) 0) (hint 0 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hint (-1) (-b)) (hint (-b) 0),
      ← intervalIntegral.integral_add_adjacent_intervals (hint 0 b) (hint b 1)]
  have hp1 : ∀ t ∈ Set.uIcc (-1 : ℝ) (-b), |(945 / 16 : ℝ) * t * (1 - t ^ 2) * (3 - 7 * t ^ 2)| =
      (945 / 16 : ℝ) * t * (1 - t ^ 2) * (3 - 7 * t ^ 2) := by
    intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht
    have h1m : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have h37 : 3 - 7 * t ^ 2 ≤ 0 := by nlinarith [ht.2, hb_sq]
    have ht0 : t ≤ 0 := by linarith [ht.2, Real.sqrt_nonneg (3 / 7 : ℝ)]
    have hp : (945 / 16 : ℝ) * t * (1 - t ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) h1m
    exact abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos hp h37)
  have hp2 : ∀ t ∈ Set.uIcc (-b) 0, |(945 / 16 : ℝ) * t * (1 - t ^ 2) * (3 - 7 * t ^ 2)| =
      -((945 / 16 : ℝ) * t * (1 - t ^ 2) * (3 - 7 * t ^ 2)) := by
    intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht
    have h1m : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hb1]
    have h37 : 0 ≤ 3 - 7 * t ^ 2 := by nlinarith [ht.1, ht.2, hb_sq]
    have hp : (945 / 16 : ℝ) * t * (1 - t ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) h1m
    exact abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hp h37)
  have hp3 : ∀ t ∈ Set.uIcc (0 : ℝ) b, |(945 / 16 : ℝ) * t * (1 - t ^ 2) * (3 - 7 * t ^ 2)| =
      (945 / 16 : ℝ) * t * (1 - t ^ 2) * (3 - 7 * t ^ 2) := by
    intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht
    have h1m : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hb1]
    have h37 : 0 ≤ 3 - 7 * t ^ 2 := by nlinarith [ht.1, ht.2, hb_sq]
    have hp : 0 ≤ (945 / 16 : ℝ) * t * (1 - t ^ 2) := mul_nonneg (by linarith [ht.1]) h1m
    exact abs_of_nonneg (mul_nonneg hp h37)
  have hp4 : ∀ t ∈ Set.uIcc b 1, |(945 / 16 : ℝ) * t * (1 - t ^ 2) * (3 - 7 * t ^ 2)| =
      -((945 / 16 : ℝ) * t * (1 - t ^ 2) * (3 - 7 * t ^ 2)) := by
    intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht
    have h1m : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have h37 : 3 - 7 * t ^ 2 ≤ 0 := by nlinarith [ht.1, hb_sq]
    have hp : 0 ≤ (945 / 16 : ℝ) * t * (1 - t ^ 2) :=
      mul_nonneg (by linarith [ht.1, Real.sqrt_nonneg (3 / 7 : ℝ)]) h1m
    exact abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hp h37)
  rw [intervalIntegral.integral_congr hp1, intervalIntegral.integral_congr hp2,
      intervalIntegral.integral_congr hp3, intervalIntegral.integral_congr hp4]
  have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (315 / 32 : ℝ) * (1 - t ^ 2) ^ 2 * (7 * t ^ 2 - 1))
      ((945 / 16 : ℝ) * x * (1 - x ^ 2) * (3 - 7 * x ^ 2)) x := fun x => by
    have hsub : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * x)) x := by
      convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x) using 1; ring
    have h7 : HasDerivAt (fun t : ℝ => 7 * t ^ 2 - 1) (14 * x) x := by
      convert ((hasDerivAt_pow 2 x).const_mul (7 : ℝ)).sub (hasDerivAt_const x (1 : ℝ)) using 1; ring
    convert ((hsub.pow 2).const_mul (315 / 32 : ℝ)).mul h7 using 1; simp only [Pi.pow_apply]; ring
  have hd' : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -((315 / 32 : ℝ) * (1 - t ^ 2) ^ 2 * (7 * t ^ 2 - 1)))
      (-((945 / 16 : ℝ) * x * (1 - x ^ 2) * (3 - 7 * x ^ 2))) x := fun x => (hd x).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd' x) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd' x) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have h1 : (-b) ^ 2 = 3 / 7 := by rw [neg_sq, hb_sq]
  rw [h1, hb_sq]; norm_num

end C3Mollifier

/-! ### 2. Tensor Bernstein Polynomials and Lemma 2 -/

section TensorBernstein

/-- 1D Bernstein basis polynomial `B_{n, j}(t) = C(n, j) t^j (1 - t)^(n - j)`. -/
def bernBasis (n j : ℕ) (t : ℝ) : ℝ :=
  (Nat.choose n j : ℝ) * t ^ j * (1 - t) ^ (n - j)

lemma bernBasis_nonneg {n j : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ bernBasis n j t :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht0 _)) (pow_nonneg (by linarith) _)

lemma sum_bernBasis (n : ℕ) (t : ℝ) :
    ∑ j : Fin (n + 1), bernBasis n j.1 t = 1 := by
  have h := add_pow t (1 - t) n
  rw [add_sub_cancel, one_pow] at h
  rw [Fin.sum_univ_eq_sum_range (fun j => bernBasis n j t)]
  calc ∑ j ∈ range (n + 1), (Nat.choose n j : ℝ) * t ^ j * (1 - t) ^ (n - j)
      = ∑ j ∈ range (n + 1), t ^ j * (1 - t) ^ (n - j) * (Nat.choose n j : ℝ) :=
        sum_congr rfl fun j _ => by ring
    _ = 1 := h.symm

lemma sum_bernBasis_mul_idx (n : ℕ) (t : ℝ) :
    ∑ j : Fin (n + 1), bernBasis n j.1 t * (j.1 : ℝ) = (n : ℝ) * t := by
  cases n with
  | zero => simp [bernBasis]
  | succ m =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_add, Fin.val_succ]
    have hpt : ∀ j : Fin (m + 1),
        bernBasis (m + 1) (j.1 + 1) t * ((j.1 + 1 : ℕ) : ℝ) =
        ((m + 1 : ℕ) : ℝ) * t * bernBasis m j.1 t := by
      intro j
      unfold bernBasis
      have hchoose : (Nat.choose (m + 1) (j.1 + 1) : ℝ) * ((j.1 + 1 : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (Nat.choose m j.1 : ℝ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq m j.1).symm
      have hsub : m + 1 - (j.1 + 1) = m - j.1 := Nat.succ_sub_succ m j.1
      rw [hsub, pow_succ]
      calc (Nat.choose (m + 1) (j.1 + 1) : ℝ) * (t ^ j.1 * t) * (1 - t) ^ (m - j.1) * ((j.1 + 1 : ℕ) : ℝ)
          = ((Nat.choose (m + 1) (j.1 + 1) : ℝ) * ((j.1 + 1 : ℕ) : ℝ)) * t ^ j.1 * t * (1 - t) ^ (m - j.1) := by ring
        _ = (((m + 1 : ℕ) : ℝ) * (Nat.choose m j.1 : ℝ)) * t ^ j.1 * t * (1 - t) ^ (m - j.1) := by rw [hchoose]
        _ = _ := by ring
    simp_rw [hpt, ← mul_sum, sum_bernBasis, mul_one]

lemma sum_bernBasis_mul_sq_sub (n : ℕ) (t : ℝ) :
    ∑ j : Fin (n + 1), bernBasis n j.1 t * ((j.1 : ℝ) - (n : ℝ) * t) ^ 2 = (n : ℝ) * t * (1 - t) := by
  -- Compute `∑ B_{n, j}(t) * j * (j - 1) = n (n - 1) t²`
  have hfall : ∑ j : Fin (n + 1), bernBasis n j.1 t * ((j.1 : ℝ) * ((j.1 : ℝ) - 1)) =
      (n : ℝ) * ((n : ℝ) - 1) * t ^ 2 := by
    cases n with
    | zero => simp [bernBasis]
    | succ m =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.cast_zero, zero_mul, mul_zero, zero_add, Fin.val_succ]
      have hpt : ∀ j : Fin (m + 1),
          bernBasis (m + 1) (j.1 + 1) t * (((j.1 + 1 : ℕ) : ℝ) * (((j.1 + 1 : ℕ) : ℝ) - 1)) =
          ((m + 1 : ℕ) : ℝ) * t * (bernBasis m j.1 t * (j.1 : ℝ)) := by
        intro j
        unfold bernBasis
        have hchoose : (Nat.choose (m + 1) (j.1 + 1) : ℝ) * ((j.1 + 1 : ℕ) : ℝ) =
            ((m + 1 : ℕ) : ℝ) * (Nat.choose m j.1 : ℝ) := by
          exact_mod_cast (Nat.add_one_mul_choose_eq m j.1).symm
        have hsub : m + 1 - (j.1 + 1) = m - j.1 := Nat.succ_sub_succ m j.1
        rw [hsub, pow_succ]
        have hjm1 : ((j.1 + 1 : ℕ) : ℝ) - 1 = (j.1 : ℝ) := by push_cast; ring
        rw [hjm1]
        calc (Nat.choose (m + 1) (j.1 + 1) : ℝ) * (t ^ j.1 * t) * (1 - t) ^ (m - j.1) *
              (((j.1 + 1 : ℕ) : ℝ) * (j.1 : ℝ))
            = ((Nat.choose (m + 1) (j.1 + 1) : ℝ) * ((j.1 + 1 : ℕ) : ℝ)) *
                t ^ j.1 * t * (1 - t) ^ (m - j.1) * (j.1 : ℝ) := by ring
          _ = (((m + 1 : ℕ) : ℝ) * (Nat.choose m j.1 : ℝ)) *
                t ^ j.1 * t * (1 - t) ^ (m - j.1) * (j.1 : ℝ) := by rw [hchoose]
          _ = _ := by ring
      simp_rw [hpt, ← mul_sum, sum_bernBasis_mul_idx]
      push_cast; ring
  have hexp : ∀ j : Fin (n + 1),
      bernBasis n j.1 t * ((j.1 : ℝ) - (n : ℝ) * t) ^ 2 =
      bernBasis n j.1 t * ((j.1 : ℝ) * ((j.1 : ℝ) - 1)) +
      (1 - 2 * (n : ℝ) * t) * (bernBasis n j.1 t * (j.1 : ℝ)) +
      ((n : ℝ) * t) ^ 2 * bernBasis n j.1 t := fun j => by ring
  simp_rw [hexp, sum_add_distrib, ← mul_sum, hfall, sum_bernBasis_mul_idx, sum_bernBasis]
  ring

/-- 1D Bernstein `L¹` deviation bound: `∑_j B_{n, j}(t) |j/n - t| ≤ 1 / (2 √n)` for `n ≥ 1`, `t ∈ [0, 1]`. -/
lemma sum_bernBasis_abs_dev_le {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∑ j : Fin (n + 1), bernBasis n j.1 t * |(j.1 : ℝ) / (n : ℝ) - t| ≤ 1 / (2 * Real.sqrt (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnn : 0 ≤ ∑ j : Fin (n + 1), bernBasis n j.1 t * |(j.1 : ℝ) / (n : ℝ) - t| :=
    sum_nonneg fun j _ => mul_nonneg (bernBasis_nonneg ht0 ht1) (abs_nonneg _)
  have hcs := sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin (n + 1))))
    (f := fun j => Real.sqrt (bernBasis n j.1 t))
    (g := fun j => Real.sqrt (bernBasis n j.1 t) * |(j.1 : ℝ) / (n : ℝ) - t|)
  have hL : ∑ j : Fin (n + 1), Real.sqrt (bernBasis n j.1 t) *
      (Real.sqrt (bernBasis n j.1 t) * |(j.1 : ℝ) / (n : ℝ) - t|) =
      ∑ j : Fin (n + 1), bernBasis n j.1 t * |(j.1 : ℝ) / (n : ℝ) - t| :=
    sum_congr rfl fun j _ => by rw [← mul_assoc, Real.mul_self_sqrt (bernBasis_nonneg ht0 ht1)]
  have hR1 : ∑ j : Fin (n + 1), (Real.sqrt (bernBasis n j.1 t)) ^ 2 = 1 := by
    simp_rw [Real.sq_sqrt (bernBasis_nonneg ht0 ht1)]
    exact sum_bernBasis n t
  have hR2 : ∑ j : Fin (n + 1), (Real.sqrt (bernBasis n j.1 t) * |(j.1 : ℝ) / (n : ℝ) - t|) ^ 2 =
      t * (1 - t) / (n : ℝ) := by
    have hpt : ∀ j : Fin (n + 1),
        (Real.sqrt (bernBasis n j.1 t) * |(j.1 : ℝ) / (n : ℝ) - t|) ^ 2 =
        (1 / (n : ℝ) ^ 2) * (bernBasis n j.1 t * ((j.1 : ℝ) - (n : ℝ) * t) ^ 2) := fun j => by
      rw [mul_pow, Real.sq_sqrt (bernBasis_nonneg ht0 ht1), sq_abs]
      field_simp [hn_pos.ne']
    simp_rw [hpt, ← mul_sum, sum_bernBasis_mul_sq_sub]
    field_simp [hn_pos.ne']
  rw [hL, hR1, hR2, one_mul] at hcs
  have hquarter : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have hsq : (∑ j : Fin (n + 1), bernBasis n j.1 t * |(j.1 : ℝ) / (n : ℝ) - t|) ^ 2 ≤
      (1 / (2 * Real.sqrt (n : ℝ))) ^ 2 := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hn_pos.le]
    calc _ ≤ (1 / 4 : ℝ) / (n : ℝ) := hcs.trans (div_le_div_of_nonneg_right hquarter hn_pos.le)
      _ = 1 / (2 ^ 2 * (n : ℝ)) := by ring
  have hpos : 0 ≤ 1 / (2 * Real.sqrt (n : ℝ)) := by positivity
  nlinarith [sq_nonneg ((∑ j : Fin (n + 1), bernBasis n j.1 t * |(j.1 : ℝ) / (n : ℝ) - t|) -
    1 / (2 * Real.sqrt (n : ℝ)))]

/-- Derivative of 1D Bernstein basis:
`d/dt B_{n+1, j}(t) = (n+1) (B_{n, j-1}(t) - B_{n, j}(t))` (with `B_{n, -1} = 0` and `B_{n, n+1} = 0`). -/
lemma hasDerivAt_bernBasis_succ (n : ℕ) (j : Fin (n + 2)) (t : ℝ) :
    HasDerivAt (fun s => bernBasis (n + 1) j.1 s)
      (((n + 1 : ℕ) : ℝ) * ((if h : 0 < j.1 then bernBasis n (j.1 - 1) t else 0) -
        (if j.1 ≤ n then bernBasis n j.1 t else 0))) t := by
  unfold bernBasis
  have h1 : HasDerivAt (fun s : ℝ => s ^ j.1) ((j.1 : ℝ) * t ^ (j.1 - 1)) t := by
    cases hj : j.1 with
    | zero => simp [hasDerivAt_const]
    | succ k => simpa using hasDerivAt_pow (k + 1) t
  have h2 : HasDerivAt (fun s : ℝ => (1 - s) ^ (n + 1 - j.1))
      (-(((n + 1 - j.1 : ℕ) : ℝ) * (1 - t) ^ (n + 1 - j.1 - 1))) t := by
    cases hk : n + 1 - j.1 with
    | zero => simp [hasDerivAt_const]
    | succ k =>
      have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
        · funext s; simp
        · ring
      convert hsub.pow (k + 1) using 1
      ring
  have hprod := (h1.const_mul (Nat.choose (n + 1) j.1 : ℝ)).mul h2
  convert hprod using 1
  -- Split into `j = 0`, `j = n + 1`, and `1 ≤ j ≤ n`
  by_cases hj0 : j.1 = 0
  · simp only [hj0, lt_self_iff_false, dite_false, Nat.zero_le, ite_true, Nat.sub_zero,
      Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.cast_zero, zero_mul, one_mul, zero_sub]
    have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    rw [hsub]; ring
  · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj0
    by_cases hjn : j.1 ≤ n
    · simp only [hjpos, dite_true, hjn, ite_true]
      have hch1 : (Nat.choose (n + 1) j.1 : ℝ) * (j.1 : ℝ) =
          ((n + 1 : ℕ) : ℝ) * (Nat.choose n (j.1 - 1) : ℝ) := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        rw [hk, Nat.succ_sub_one]
        exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
      have hch2 : (Nat.choose (n + 1) j.1 : ℝ) * ((n + 1 - j.1 : ℕ) : ℝ) =
          ((n + 1 : ℕ) : ℝ) * (Nat.choose n j.1 : ℝ) := by
        have hsym := Nat.choose_symm (by omega : j.1 ≤ n + 1)
        have hsym' := Nat.choose_symm hjn
        have hk : 1 ≤ n + 1 - j.1 := by omega
        obtain ⟨k, hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n + 1 - j.1 ≠ 0)
        have hstep : Nat.choose (n + 1) (n + 1 - j.1) * (n + 1 - j.1) = (n + 1) * Nat.choose n (n - j.1) := by
          rw [hk', show n - j.1 = k by omega]
          have := Nat.add_one_mul_choose_eq n k
          linarith
        rw [hsym, hsym'] at hstep
        exact_mod_cast hstep
      have hsub1 : n + 1 - j.1 = n - (j.1 - 1) := by omega
      have hsub2 : n + 1 - j.1 - 1 = n - j.1 := by omega
      rw [hsub2, hsub1]
      calc ((n + 1 : ℕ) : ℝ) * ((Nat.choose n (j.1 - 1) : ℝ) * t ^ (j.1 - 1) * (1 - t) ^ (n - (j.1 - 1)) -
              (Nat.choose n j.1 : ℝ) * t ^ j.1 * (1 - t) ^ (n - j.1))
          = (((n + 1 : ℕ) : ℝ) * (Nat.choose n (j.1 - 1) : ℝ)) * t ^ (j.1 - 1) * (1 - t) ^ (n - (j.1 - 1)) -
            (((n + 1 : ℕ) : ℝ) * (Nat.choose n j.1 : ℝ)) * t ^ j.1 * (1 - t) ^ (n - j.1) := by ring
        _ = ((Nat.choose (n + 1) j.1 : ℝ) * (j.1 : ℝ)) * t ^ (j.1 - 1) * (1 - t) ^ (n - (j.1 - 1)) -
            ((Nat.choose (n + 1) j.1 : ℝ) * ((n + 1 - j.1 : ℕ) : ℝ)) * t ^ j.1 * (1 - t) ^ (n - j.1) := by
            rw [← hch1, ← hch2]
        _ = _ := by rw [← hsub1, ← hsub2]; ring
    · have hjeq : j.1 = n + 1 := by omega
      simp only [hjeq, Nat.succ_pos, dite_true, Nat.add_sub_cancel, Nat.choose_self, Nat.cast_one,
        Nat.sub_self, pow_zero, mul_one, not_le.mpr (Nat.lt_succ_self n), ite_false, sub_zero,
        Nat.cast_zero, zero_mul, neg_zero, add_zero, one_mul]
      ring

/-- Tensor Bernstein polynomial `(B_n g)(x)` on `Fin d → ℝ`. -/
noncomputable def tensorBernstein {d : ℕ} (n : ℕ) (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d → Fin (n + 1),
    g (fun i => ((j i).1 : ℝ) / (n : ℝ)) * ∏ i : Fin d, bernBasis n (j i).1 (x i)

/-- Product of `sum_bernBasis` over all `d` coordinates equals `1`. -/
lemma sum_tensorBernstein_weights {d : ℕ} (n : ℕ) (x : Fin d → ℝ) :
    ∑ j : Fin d → Fin (n + 1), ∏ i : Fin d, bernBasis n (j i).1 (x i) = 1 := by
  rw [← Fintype.prod_sum (fun (i : Fin d) (k : Fin (n + 1)) => bernBasis n k.1 (x i))]
  simp [sum_bernBasis]

/-- Marginalization of tensor Bernstein weights at a single coordinate `r : Fin d`. -/
lemma sum_tensorBernstein_coord {d : ℕ} (n : ℕ) (x : Fin d → ℝ) (r : Fin d) (f : Fin (n + 1) → ℝ) :
    ∑ j : Fin d → Fin (n + 1), (∏ i : Fin d, bernBasis n (j i).1 (x i)) * f (j r) =
      ∑ k : Fin (n + 1), bernBasis n k.1 (x r) * f k := by
  have hpt : ∀ j : Fin d → Fin (n + 1),
      (∏ i : Fin d, bernBasis n (j i).1 (x i)) * f (j r) =
      ∏ i : Fin d, (if i = r then bernBasis n (j i).1 (x i) * f (j i) else bernBasis n (j i).1 (x i)) := by
    intro j
    rw [← Finset.mul_prod_erase Finset.univ (fun i => bernBasis n (j i).1 (x i)) (Finset.mem_univ r),
      ← Finset.mul_prod_erase Finset.univ
        (fun i => if i = r then bernBasis n (j i).1 (x i) * f (j i) else bernBasis n (j i).1 (x i))
        (Finset.mem_univ r)]
    simp only [ite_true]
    have herase : ∏ i ∈ Finset.univ.erase r,
        (if i = r then bernBasis n (j i).1 (x i) * f (j i) else bernBasis n (j i).1 (x i)) =
        ∏ i ∈ Finset.univ.erase r, bernBasis n (j i).1 (x i) :=
      Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
    rw [herase]; ring
  simp_rw [hpt]
  rw [← Fintype.prod_sum (fun (i : Fin d) (k : Fin (n + 1)) =>
    if i = r then bernBasis n k.1 (x i) * f k else bernBasis n k.1 (x i))]
  rw [Finset.prod_eq_single r]
  · simp
  · intro i _ hi
    simp only [hi, ite_false]
    exact sum_bernBasis n (x i)
  · intro h; exact absurd (Finset.mem_univ r) h

/-- Scaled 1D Bernstein `L¹` deviation: `∑_k B_{m, k}(t) |k - m t| ≤ √m / 2` for all `m : ℕ`, `t ∈ [0, 1]`. -/
lemma sum_bernBasis_abs_scaled_le (m : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∑ k : Fin (m + 1), bernBasis m k.1 t * |(k.1 : ℝ) - (m : ℝ) * t| ≤ Real.sqrt (m : ℝ) / 2 := by
  have hnn : 0 ≤ ∑ k : Fin (m + 1), bernBasis m k.1 t * |(k.1 : ℝ) - (m : ℝ) * t| :=
    sum_nonneg fun k _ => mul_nonneg (bernBasis_nonneg ht0 ht1) (abs_nonneg _)
  have hcs := sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin (m + 1))))
    (f := fun k => Real.sqrt (bernBasis m k.1 t))
    (g := fun k => Real.sqrt (bernBasis m k.1 t) * |(k.1 : ℝ) - (m : ℝ) * t|)
  have hL : ∑ k : Fin (m + 1), Real.sqrt (bernBasis m k.1 t) *
      (Real.sqrt (bernBasis m k.1 t) * |(k.1 : ℝ) - (m : ℝ) * t|) =
      ∑ k : Fin (m + 1), bernBasis m k.1 t * |(k.1 : ℝ) - (m : ℝ) * t| :=
    sum_congr rfl fun k _ => by rw [← mul_assoc, Real.mul_self_sqrt (bernBasis_nonneg ht0 ht1)]
  have hR1 : ∑ k : Fin (m + 1), (Real.sqrt (bernBasis m k.1 t)) ^ 2 = 1 := by
    simp_rw [Real.sq_sqrt (bernBasis_nonneg ht0 ht1)]
    exact sum_bernBasis m t
  have hR2 : ∑ k : Fin (m + 1), (Real.sqrt (bernBasis m k.1 t) * |(k.1 : ℝ) - (m : ℝ) * t|) ^ 2 =
      (m : ℝ) * t * (1 - t) := by
    have hpt : ∀ k : Fin (m + 1),
        (Real.sqrt (bernBasis m k.1 t) * |(k.1 : ℝ) - (m : ℝ) * t|) ^ 2 =
        bernBasis m k.1 t * ((k.1 : ℝ) - (m : ℝ) * t) ^ 2 := fun k => by
      rw [mul_pow, Real.sq_sqrt (bernBasis_nonneg ht0 ht1), sq_abs]
    simp_rw [hpt]
    exact sum_bernBasis_mul_sq_sub m t
  rw [hL, hR1, hR2, one_mul] at hcs
  have hquarter : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have hsq : (∑ k : Fin (m + 1), bernBasis m k.1 t * |(k.1 : ℝ) - (m : ℝ) * t|) ^ 2 ≤
      (Real.sqrt (m : ℝ) / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    calc _ ≤ (m : ℝ) * (1 / 4) := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
      _ = (m : ℝ) / 2 ^ 2 := by ring
  have hpos : 0 ≤ Real.sqrt (m : ℝ) / 2 := by positivity
  nlinarith [sq_nonneg ((∑ k : Fin (m + 1), bernBasis m k.1 t * |(k.1 : ℝ) - (m : ℝ) * t|) -
    Real.sqrt (m : ℝ) / 2)]

/-- Tensor Bernstein polynomial with arbitrary per-coordinate degree vector `deg : Fin d → ℕ`. -/
noncomputable def tensorBernsteinPoly {d : ℕ} (deg : Fin d → ℕ)
    (c : ((i : Fin d) → Fin (deg i + 1)) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ j : (i : Fin d) → Fin (deg i + 1),
    c j * ∏ i : Fin d, bernBasis (deg i) (j i).1 (x i)

/-- Weights of `tensorBernsteinPoly` sum to `1`. -/
lemma sum_tensorBernsteinPoly_weights {d : ℕ} (deg : Fin d → ℕ) (x : Fin d → ℝ) :
    ∑ j : (i : Fin d) → Fin (deg i + 1), ∏ i : Fin d, bernBasis (deg i) (j i).1 (x i) = 1 := by
  rw [← Fintype.prod_sum (fun (i : Fin d) (k : Fin (deg i + 1)) => bernBasis (deg i) k.1 (x i))]
  simp [sum_bernBasis]

/-- Marginalization of `tensorBernsteinPoly` weights at coordinate `r`. -/
lemma sum_tensorBernsteinPoly_coord {d : ℕ} (deg : Fin d → ℕ) (x : Fin d → ℝ) (r : Fin d)
    (f : Fin (deg r + 1) → ℝ) :
    ∑ j : (i : Fin d) → Fin (deg i + 1),
      (∏ i : Fin d, bernBasis (deg i) (j i).1 (x i)) * f (j r) =
      ∑ k : Fin (deg r + 1), bernBasis (deg r) k.1 (x r) * f k := by
  have hpt : ∀ j : (i : Fin d) → Fin (deg i + 1),
      (∏ i : Fin d, bernBasis (deg i) (j i).1 (x i)) * f (j r) =
      ∏ i : Fin d, (if h : i = r then bernBasis (deg i) (j i).1 (x i) * f (h ▸ j i)
        else bernBasis (deg i) (j i).1 (x i)) := by
    intro j
    rw [← Finset.mul_prod_erase Finset.univ (fun i => bernBasis (deg i) (j i).1 (x i)) (Finset.mem_univ r),
      ← Finset.mul_prod_erase Finset.univ
        (fun i => if h : i = r then bernBasis (deg i) (j i).1 (x i) * f (h ▸ j i)
          else bernBasis (deg i) (j i).1 (x i))
        (Finset.mem_univ r)]
    simp only [dite_true]
    have herase : ∏ i ∈ Finset.univ.erase r,
        (if h : i = r then bernBasis (deg i) (j i).1 (x i) * f (h ▸ j i)
          else bernBasis (deg i) (j i).1 (x i)) =
        ∏ i ∈ Finset.univ.erase r, bernBasis (deg i) (j i).1 (x i) :=
      Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
    rw [herase]; ring
  simp_rw [hpt]
  rw [← Fintype.prod_sum (fun (i : Fin d) (k : Fin (deg i + 1)) =>
    if h : i = r then bernBasis (deg i) k.1 (x i) * f (h ▸ k) else bernBasis (deg i) k.1 (x i))]
  rw [Finset.prod_eq_single r]
  · simp
  · intro i _ hi
    simp only [hi, dite_false]
    exact sum_bernBasis (deg i) (x i)
  · intro h; exact absurd (Finset.mem_univ r) h

/-- 1D Bernstein sum derivative: `d/dt ∑_{k=0}^{m+1} a_k B_{m+1,k}(t) = ∑_{k=0}^m (m+1)(a_{k+1} - a_k) B_{m,k}(t)`. -/
lemma hasDerivAt_bernSum (m : ℕ) (a : Fin (m + 2) → ℝ) (t : ℝ) :
    HasDerivAt (fun s => ∑ k : Fin (m + 2), a k * bernBasis (m + 1) k.1 s)
      (∑ k : Fin (m + 1), ((m + 1 : ℕ) : ℝ) * (a k.succ - a k.castSucc) * bernBasis m k.1 t) t := by
  have hterm : ∀ k : Fin (m + 2),
      HasDerivAt (fun s => a k * bernBasis (m + 1) k.1 s)
        (a k * (((m + 1 : ℕ) : ℝ) *
          ((if 0 < k.1 then bernBasis m (k.1 - 1) t else 0) -
            (if k.1 ≤ m then bernBasis m k.1 t else 0)))) t :=
    fun k => (hasDerivAt_bernBasis_succ m k t).const_mul (a k)
  convert HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => hterm k) using 1
  have hsplit :
      ∑ k : Fin (m + 2), a k * (((m + 1 : ℕ) : ℝ) *
        ((if 0 < k.1 then bernBasis m (k.1 - 1) t else 0) -
          (if k.1 ≤ m then bernBasis m k.1 t else 0))) =
      (∑ k : Fin (m + 2), a k * ((m + 1 : ℕ) : ℝ) * (if 0 < k.1 then bernBasis m (k.1 - 1) t else 0)) -
      (∑ k : Fin (m + 2), a k * ((m + 1 : ℕ) : ℝ) * (if k.1 ≤ m then bernBasis m k.1 t else 0)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsplit]
  have h1 : ∑ k : Fin (m + 2), a k * ((m + 1 : ℕ) : ℝ) * (if 0 < k.1 then bernBasis m (k.1 - 1) t else 0) =
      ∑ k : Fin (m + 1), a k.succ * ((m + 1 : ℕ) : ℝ) * bernBasis m k.1 t := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ite_false, mul_zero, zero_add, Fin.val_succ,
      Nat.succ_pos, ite_true, Nat.add_sub_cancel]
  have h2 : ∑ k : Fin (m + 2), a k * ((m + 1 : ℕ) : ℝ) * (if k.1 ≤ m then bernBasis m k.1 t else 0) =
      ∑ k : Fin (m + 1), a k.castSucc * ((m + 1 : ℕ) : ℝ) * bernBasis m k.1 t := by
    rw [Fin.sum_univ_castSucc]
    have hlast : ¬ ((Fin.last (m + 1)).1 ≤ m) := by simp
    simp only [hlast, ite_false, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ => by
      have hk : k.1 ≤ m := Nat.le_of_lt_succ k.2
      simp only [Fin.val_castSucc, hk, ite_true]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma fin_val_eqRec {a b : ℕ} (h : a = b) (x : Fin a) : (h ▸ x : Fin b).1 = x.1 := by
  subst h; rfl

/-- Helper: lift a multi-index `j` for `Function.update deg r m` to `deg` by replacing coordinate `r`
with `k : Fin (deg r + 1)`. -/
def liftIndex {d : ℕ} (deg : Fin d → ℕ) (r : Fin d) (m : ℕ)
    (j : (i : Fin d) → Fin (Function.update deg r m i + 1)) (k : Fin (deg r + 1)) :
    (i : Fin d) → Fin (deg i + 1) :=
  fun i => if h : i = r then h ▸ k else (by simp [Function.update, h] : Function.update deg r m i + 1 = deg i + 1) ▸ j i

/-- Forward-difference operator on tensor Bernstein coefficients in direction `r` (when `deg r = m + 1`). -/
noncomputable def fwdDiffCoeff {d : ℕ} (deg : Fin d → ℕ) (r : Fin d) {m : ℕ} (hr : deg r = m + 1)
    (c : ((i : Fin d) → Fin (deg i + 1)) → ℝ) :
    ((i : Fin d) → Fin (Function.update deg r m i + 1)) → ℝ :=
  fun j =>
    let kr : Fin (m + 1) := (by simp [Function.update] : Function.update deg r m r + 1 = m + 1) ▸ j r
    let k1 : Fin (deg r + 1) := ⟨kr.1 + 1, by omega⟩
    let k0 : Fin (deg r + 1) := ⟨kr.1, by omega⟩
    ((m + 1 : ℕ) : ℝ) * (c (liftIndex deg r m j k1) - c (liftIndex deg r m j k0))

/-- Partial derivative of `tensorBernsteinPoly` in direction `r` (when `deg r = m + 1`) is
`tensorBernsteinPoly` of degree `Function.update deg r m` with coefficients `fwdDiffCoeff`. -/
lemma hasDerivAt_tensorBernsteinPoly {d : ℕ} (deg : Fin d → ℕ) (r : Fin d) {m : ℕ}
    (hr : deg r = m + 1) (c : ((i : Fin d) → Fin (deg i + 1)) → ℝ) (x : Fin d → ℝ) :
    HasDerivAt (fun t => tensorBernsteinPoly deg c (Function.update x r t))
      (tensorBernsteinPoly (Function.update deg r m) (fwdDiffCoeff deg r hr c) x) (x r) := by
  classical
  -- Factor `j : (i : Fin d) → Fin (deg i + 1)` into `(j_r, j_{≠ r})` via `Equiv.piSplitAt`
  let e1 := Equiv.piSplitAt r (fun i => Fin (deg i + 1))
  let e2 := Equiv.piSplitAt r (fun i => Fin (Function.update deg r m i + 1))
  have hfun : (fun t => tensorBernsteinPoly deg c (Function.update x r t)) =
      fun t => ∑ j' : (i : {i : Fin d // i ≠ r}) → Fin (deg i.1 + 1),
        (∏ i : {i : Fin d // i ≠ r}, bernBasis (deg i.1) (j' i).1 (x i.1)) *
        (∑ k : Fin (m + 2),
          c (e1.symm (⟨k.1, by omega⟩, j')) * bernBasis (m + 1) k.1 t) := by
    funext t
    unfold tensorBernsteinPoly
    rw [← e1.symm.sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [Finset.mul_sum]
    let eFin : Fin (m + 2) ≃ Fin (deg r + 1) := finCongr (by omega)
    rw [← eFin.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hprod : ∏ i : Fin d, bernBasis (deg i) (e1.symm (eFin k, j') i).1 (Function.update x r t i) =
        bernBasis (m + 1) k.1 t *
        ∏ i : {i : Fin d // i ≠ r}, bernBasis (deg i.1) (j' i).1 (x i.1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
      congr 1
      · simp [e1, eFin, hr]
      · rw [Finset.prod_bij (fun (i : Fin d) (hi : i ∈ Finset.univ.erase r) => (⟨i, Finset.ne_of_mem_erase hi⟩ : {i : Fin d // i ≠ r}))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun i _ => ⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩, rfl⟩)]
        intro i hi
        have hne : i ≠ r := Finset.ne_of_mem_erase hi
        simp [e1, hne, Function.update]
    rw [hprod]
    have heFin : eFin k = ⟨k.1, by omega⟩ := by ext; simp [eFin]
    rw [heFin]; ring
  rw [hfun]
  have hderiv : HasDerivAt
      (fun t => ∑ j' : (i : {i : Fin d // i ≠ r}) → Fin (deg i.1 + 1),
        (∏ i : {i : Fin d // i ≠ r}, bernBasis (deg i.1) (j' i).1 (x i.1)) *
        (∑ k : Fin (m + 2), c (e1.symm (⟨k.1, by omega⟩, j')) * bernBasis (m + 1) k.1 t))
      (∑ j' : (i : {i : Fin d // i ≠ r}) → Fin (deg i.1 + 1),
        (∏ i : {i : Fin d // i ≠ r}, bernBasis (deg i.1) (j' i).1 (x i.1)) *
        (∑ k : Fin (m + 1), ((m + 1 : ℕ) : ℝ) *
          (c (e1.symm (⟨k.1 + 1, by omega⟩, j')) - c (e1.symm (⟨k.1, by omega⟩, j'))) *
          bernBasis m k.1 (x r))) (x r) := by
    refine HasDerivAt.fun_sum fun j' _ => ?_
    exact (hasDerivAt_bernSum m (fun k => c (e1.symm (⟨k.1, by omega⟩, j'))) (x r)).const_mul _
  convert hderiv using 1
  -- Rewrite the RHS `tensorBernsteinPoly (Function.update deg r m) ...` via `e2`
  unfold tensorBernsteinPoly
  rw [← e2.symm.sum_comp, Fintype.sum_prod_type_right]
  let eTail : ((i : {i : Fin d // i ≠ r}) → Fin (deg i.1 + 1)) ≃
      ((i : {i : Fin d // i ≠ r}) → Fin (Function.update deg r m i.1 + 1)) :=
    Equiv.piCongrRight fun i => finCongr (by simp [Function.update, i.2])
  rw [← eTail.sum_comp]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [Finset.mul_sum]
  let eFinM : Fin (m + 1) ≃ Fin (Function.update deg r m r + 1) :=
    finCongr (by simp [Function.update])
  rw [← eFinM.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hprod2 : ∏ i : Fin d, bernBasis (Function.update deg r m i) (e2.symm (eFinM k, eTail j') i).1 (x i) =
      bernBasis m k.1 (x r) *
      ∏ i : {i : Fin d // i ≠ r}, bernBasis (deg i.1) (j' i).1 (x i.1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
    congr 1
    · have h1 : (e2.symm (eFinM k, eTail j') r).1 = k.1 := by
        simp [e2, eFinM]
      rw [h1]; simp [Function.update]
    · rw [Finset.prod_bij (fun (i : Fin d) (hi : i ∈ Finset.univ.erase r) => (⟨i, Finset.ne_of_mem_erase hi⟩ : {i : Fin d // i ≠ r}))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun i _ => ⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩, rfl⟩)]
      intro i hi
      have hne : i ≠ r := Finset.ne_of_mem_erase hi
      have h2 : (e2.symm (eFinM k, eTail j') i).1 = (j' ⟨i, hne⟩).1 := by
        simp [e2, eTail, hne]
      rw [h2]; simp [Function.update, hne]
  rw [hprod2]
  have hcoeff : fwdDiffCoeff deg r hr c (e2.symm (eFinM k, eTail j')) =
      ((m + 1 : ℕ) : ℝ) *
        (c (e1.symm (⟨k.1 + 1, by omega⟩, j')) - c (e1.symm (⟨k.1, by omega⟩, j'))) := by
    unfold fwdDiffCoeff
    dsimp only
    have hkr_val : ((by simp [Function.update] : Function.update deg r m r + 1 = m + 1) ▸
        e2.symm (eFinM k, eTail j') r : Fin (m + 1)).1 = k.1 := by
      rw [fin_val_eqRec]
      simp [e2, eFinM]
    have h1 : liftIndex deg r m (e2.symm (eFinM k, eTail j'))
        ⟨((by simp [Function.update] : Function.update deg r m r + 1 = m + 1) ▸
          e2.symm (eFinM k, eTail j') r : Fin (m + 1)).1 + 1, by omega⟩ =
        e1.symm (⟨k.1 + 1, by omega⟩, j') := by
      funext i
      by_cases hi : i = r
      · subst hi; ext; simp [liftIndex, e1, hkr_val]
      · ext; simp [liftIndex, hi, fin_val_eqRec, e1, e2, eTail]
    have h0 : liftIndex deg r m (e2.symm (eFinM k, eTail j'))
        ⟨((by simp [Function.update] : Function.update deg r m r + 1 = m + 1) ▸
          e2.symm (eFinM k, eTail j') r : Fin (m + 1)).1, by omega⟩ =
        e1.symm (⟨k.1, by omega⟩, j') := by
      funext i
      by_cases hi : i = r
      · subst hi; ext; simp [liftIndex, e1, hkr_val]
      · ext; simp [liftIndex, hi, fin_val_eqRec, e1, e2, eTail]
    rw [h1, h0]
  rw [hcoeff]; ring

/-- Coordinatewise Mean Value Theorem on `[0, 1]^d`: if every 1st partial derivative of `f` on `[0, 1]^d`
is bounded in absolute value by `B`, then `|f y - f x| ≤ B * ∑ i, |y i - x i|`. -/
lemma lipschitz_of_partial_bound {d : ℕ} {f : (Fin d → ℝ) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → ∀ i : Fin d,
      ∃ df : ℝ, HasDerivAt (fun t => f (Function.update x i t)) df (x i) ∧ |df| ≤ B)
    {x y : Fin d → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) :
    |f y - f x| ≤ B * ∑ i : Fin d, |y i - x i| := by
  let interp : ℕ → Fin d → ℝ := fun m i => if i.1 < m then y i else x i
  have hinterp_mem : ∀ m i, interp m i ∈ Set.Icc (0 : ℝ) 1 := by
    intro m i; dsimp [interp]; split_ifs <;> [exact hy i; exact hx i]
  have hstep : ∀ m (hm : m < d),
      |f (interp (m + 1)) - f (interp m)| ≤ B * |y ⟨m, hm⟩ - x ⟨m, hm⟩| := by
    intro m hm
    let idx : Fin d := ⟨m, hm⟩
    let g1 : ℝ → ℝ := fun t => f (Function.update (interp m) idx t)
    have h0 : interp m = Function.update (interp m) idx (x idx) := by
      funext i; by_cases hi : i = idx
      · subst hi; simp [interp, idx]
      · simp [Function.update, hi]
    have h1 : interp (m + 1) = Function.update (interp m) idx (y idx) := by
      funext i; by_cases hi : i = idx
      · subst hi; simp [interp, idx]
      · simp only [Function.update, hi, dite_false, interp]
        have hne : i.1 ≠ m := fun h => hi (Fin.ext h)
        have hiff : (i.1 < m + 1) ↔ (i.1 < m) := by omega
        simp [hiff]
    have h01 : f (interp (m + 1)) - f (interp m) = g1 (y idx) - g1 (x idx) := by
      dsimp only [g1]; rw [← h1, ← h0]
    rw [h01]
    have h1d : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ df, HasDerivAt g1 df t ∧ |df| ≤ B := by
      intro t ht
      have hmem : ∀ i, Function.update (interp m) idx t i ∈ Set.Icc (0 : ℝ) 1 := by
        intro i; by_cases hi : i = idx
        · subst hi; simp [ht]
        · simp [Function.update, hi, hinterp_mem]
      obtain ⟨df, hdf, hle⟩ := hf (Function.update (interp m) idx t) hmem idx
      refine ⟨df, ?_, hle⟩
      have hcomp : (fun s => f (Function.update (Function.update (interp m) idx t) idx s)) = g1 := by
        funext s; simp [g1]
      rw [hcomp] at hdf
      simpa using hdf
    rcases lt_trichotomy (x idx) (y idx) with hlt | heq | hgt
    · have hcont : ContinuousOn g1 (Set.Icc (x idx) (y idx)) := fun t ht => by
        have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨(hx idx).1.trans ht.1, ht.2.trans (hy idx).2⟩
        obtain ⟨_, hdf, _⟩ := h1d t ht01
        exact hdf.continuousAt.continuousWithinAt
      have hdiff : ∀ t ∈ Set.Ioo (x idx) (y idx), DifferentiableAt ℝ g1 t := fun t ht => by
        have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨(hx idx).1.trans ht.1.le, ht.2.le.trans (hy idx).2⟩
        obtain ⟨_, hdf, _⟩ := h1d t ht01
        exact hdf.differentiableAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g1 (fun t => deriv g1 t) hlt hcont
        (fun t ht => (hdiff t ht).hasDerivAt)
      have hc01 : c ∈ Set.Icc (0 : ℝ) 1 := ⟨(hx idx).1.trans hc.1.le, hc.2.le.trans (hy idx).2⟩
      obtain ⟨df, hdf, hle⟩ := h1d c hc01
      have hdeq : deriv g1 c = df := hdf.deriv
      rw [hdeq] at hslope
      have hsub : g1 (y idx) - g1 (x idx) = df * (y idx - x idx) := by
        have hne : y idx - x idx ≠ 0 := sub_ne_zero.mpr hlt.ne'
        field_simp [hne] at hslope ⊢; linarith
      rw [hsub, abs_mul]
      exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    · simp [idx, heq]
    · have hcont : ContinuousOn g1 (Set.Icc (y idx) (x idx)) := fun t ht => by
        have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨(hy idx).1.trans ht.1, ht.2.trans (hx idx).2⟩
        obtain ⟨_, hdf, _⟩ := h1d t ht01
        exact hdf.continuousAt.continuousWithinAt
      have hdiff : ∀ t ∈ Set.Ioo (y idx) (x idx), DifferentiableAt ℝ g1 t := fun t ht => by
        have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨(hy idx).1.trans ht.1.le, ht.2.le.trans (hx idx).2⟩
        obtain ⟨_, hdf, _⟩ := h1d t ht01
        exact hdf.differentiableAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g1 (fun t => deriv g1 t) hgt hcont
        (fun t ht => (hdiff t ht).hasDerivAt)
      have hc01 : c ∈ Set.Icc (0 : ℝ) 1 := ⟨(hy idx).1.trans hc.1.le, hc.2.le.trans (hx idx).2⟩
      obtain ⟨df, hdf, hle⟩ := h1d c hc01
      have hdeq : deriv g1 c = df := hdf.deriv
      rw [hdeq] at hslope
      have hsub : g1 (x idx) - g1 (y idx) = df * (x idx - y idx) := by
        have hne : x idx - y idx ≠ 0 := sub_ne_zero.mpr hgt.ne'
        field_simp [hne] at hslope ⊢; linarith
      rw [← abs_neg, neg_sub, hsub, abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  have hind : ∀ m ≤ d, |f (interp m) - f (interp 0)| ≤
      B * ∑ i : Fin d, if i.1 < m then |y i - x i| else 0 := by
    intro m hm
    induction m with
    | zero => simp
    | succ k ih =>
      have hk : k < d := hm
      have htri : |f (interp (k + 1)) - f (interp 0)| ≤
          |f (interp (k + 1)) - f (interp k)| + |f (interp k) - f (interp 0)| := by
        simpa [sub_add_sub_cancel] using
          abs_add_le (f (interp (k + 1)) - f (interp k)) (f (interp k) - f (interp 0))
      have hsum : (∑ i : Fin d, if i.1 < k + 1 then |y i - x i| else 0) =
          |y ⟨k, hk⟩ - x ⟨k, hk⟩| + ∑ i : Fin d, if i.1 < k then |y i - x i| else 0 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨k, hk⟩ : Fin d)),
          ← Finset.add_sum_erase Finset.univ (fun i : Fin d => if i.1 < k then |y i - x i| else 0)
            (Finset.mem_univ (⟨k, hk⟩ : Fin d))]
        simp only [Nat.lt_succ_self, ite_true, lt_self_iff_false, ite_false, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i.1 ≠ k := fun h => Finset.ne_of_mem_erase hi (Fin.ext h)
        have hiff : (i.1 < k + 1) ↔ (i.1 < k) := by omega
        simp [hiff]
      rw [hsum, mul_add]
      exact htri.trans (add_le_add (hstep k hk) (ih hk.le))
  have h0 : interp 0 = x := by funext i; simp [interp]
  have hd : interp d = y := by funext i; simp [interp, i.2]
  have hres := hind d le_rfl
  rw [h0, hd] at hres
  simpa [Fin.is_lt] using hres

/-- Exact 1D Mean Value Theorem on `[a, b]` (`a < b`): `h b - h a = (b - a) * h'(c)` for some `c ∈ (a, b)`. -/
lemma exists_mvt_Ioo {h h' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hh : ∀ t ∈ Set.Icc a b, HasDerivAt h (h' t) t) :
    ∃ c ∈ Set.Ioo a b, h b - h a = (b - a) * h' c := by
  have hcont : ContinuousOn h (Set.Icc a b) := fun t ht => (hh t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h h' hab hcont
    (fun t ht => hh t ⟨ht.1.le, ht.2.le⟩)
  refine ⟨c, hc, ?_⟩
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  field_simp [hne] at hslope ⊢
  linarith

/-- Structure packaging `C³` partial-derivative bounds up to order `3` on `[0, 1]^d`. -/
structure C3UnitCubeBound {d : ℕ} (g : (Fin d → ℝ) → ℝ) (B0 : ℝ) where
  B0_nonneg : 0 ≤ B0
  d1 : Fin d → (Fin d → ℝ) → ℝ
  d2 : Fin d → Fin d → (Fin d → ℝ) → ℝ
  d3 : Fin d → Fin d → Fin d → (Fin d → ℝ) → ℝ
  hasDeriv_d1 : ∀ x, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → ∀ r,
    HasDerivAt (fun t => g (Function.update x r t)) (d1 r x) (x r)
  hasDeriv_d2 : ∀ x, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → ∀ r s,
    HasDerivAt (fun t => d1 r (Function.update x s t)) (d2 r s x) (x s)
  hasDeriv_d3 : ∀ x, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → ∀ r s u,
    HasDerivAt (fun t => d2 r s (Function.update x u t)) (d3 r s u x) (x u)
  bound_d1 : ∀ x, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → ∀ r, |d1 r x| ≤ B0
  bound_d2 : ∀ x, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → ∀ r s, |d2 r s x| ≤ B0
  bound_d3 : ∀ x, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → ∀ r s u, |d3 r s u x| ≤ B0

/-- Helper: marginal `L¹` deviation bound for an opaque degree vector `deg : Fin d → ℕ`,
handling `deg i = m ≤ n` with shift `c / n`. -/
private lemma sum_tensorBernsteinPoly_abs_shift_le {d n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n)
    (deg : Fin d → ℕ) (x : Fin d → ℝ) (hx : ∀ l, x l ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin d) (hdeg : deg i = m) (c : ℝ) :
    ∑ j : (l : Fin d) → Fin (deg l + 1),
      (∏ l : Fin d, bernBasis (deg l) (j l).1 (x l)) *
        (|((j i).1 : ℝ) / (n : ℝ) - (m : ℝ) / (n : ℝ) * x i| + c) ≤
      1 / (2 * Real.sqrt (n : ℝ)) + c := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  rw [sum_tensorBernsteinPoly_coord deg x i
    (fun k => |(k.1 : ℝ) / (n : ℝ) - (m : ℝ) / (n : ℝ) * x i| + c)]
  have hdegR : (deg i : ℝ) = (m : ℝ) := by rw [hdeg]
  have hpt : ∀ k : Fin (deg i + 1),
      bernBasis (deg i) k.1 (x i) *
        (|(k.1 : ℝ) / (n : ℝ) - (m : ℝ) / (n : ℝ) * x i| + c) =
      (1 / (n : ℝ)) * (bernBasis (deg i) k.1 (x i) * |(k.1 : ℝ) - (deg i : ℝ) * x i|) +
      c * bernBasis (deg i) k.1 (x i) := fun k => by
    rw [hdegR]
    have habs : |(k.1 : ℝ) / (n : ℝ) - (m : ℝ) / (n : ℝ) * x i| =
        (1 / (n : ℝ)) * |(k.1 : ℝ) - (m : ℝ) * x i| := by
      rw [← abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ)), ← abs_mul]
      congr 1; ring
    rw [habs]; ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, sum_bernBasis, mul_one]
  have h1 : ∑ k : Fin (deg i + 1), bernBasis (deg i) k.1 (x i) * |(k.1 : ℝ) - (deg i : ℝ) * x i| ≤
      Real.sqrt (deg i : ℝ) / 2 := sum_bernBasis_abs_scaled_le (deg i) (hx i).1 (hx i).2
  have h2 : Real.sqrt (deg i : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.sqrt_le_sqrt (by rw [hdeg]; exact_mod_cast hm)
  have h3 : (1 / (n : ℝ)) * (Real.sqrt (n : ℝ) / 2) = 1 / (2 * Real.sqrt (n : ℝ)) := by
    field_simp [hn_pos.ne', hsqrt_pos.ne']
    rw [Real.sq_sqrt hn_pos.le]
  have h4 : (1 / (n : ℝ)) * (Real.sqrt (deg i : ℝ) / 2) ≤ 1 / (2 * Real.sqrt (n : ℝ)) := by
    rw [← h3]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 (by norm_num)) (by positivity)
  have h5 : (1 / (n : ℝ)) * ∑ k : Fin (deg i + 1),
      bernBasis (deg i) k.1 (x i) * |(k.1 : ℝ) - (deg i : ℝ) * x i| ≤
      (1 / (n : ℝ)) * (Real.sqrt (deg i : ℝ) / 2) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith

set_option maxHeartbeats 800000 in
/-- **Lemma 2 (Tensor Bernstein Value and Hessian Error, Eqs. (32)–(33))**:
For `g ∈ C³([0, 1]^d)` with partial derivatives of orders `1, 2, 3` bounded by `B₀`, and every
integer `n ≥ 2`, the tensor Bernstein polynomial `B_n g` satisfies:
1. `|(B_n g)(x) - g(x)| ≤ d B₀ / (2 √n) ≤ 3 B₀ (d + 1) / √n`, and
2. `|∂_r ∂_s (B_n g)(x) - ∂_r ∂_s g(x)| ≤ B₀ (d / (2 √n) + 3 / n) ≤ 3 B₀ (d + 1) / √n`
   for all `x ∈ [0, 1]^d` and all `r, s : Fin d`. -/
theorem lemma2_tensor_bernstein_error {d : ℕ} (g : (Fin d → ℝ) → ℝ) {B0 : ℝ}
    (hg : C3UnitCubeBound g B0) {n : ℕ} (hn : 2 ≤ n)
    {x : Fin d → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    -- (1) Value error (Eq. 32)
    |tensorBernstein n g x - g x| ≤ (d : ℝ) * B0 / (2 * Real.sqrt (n : ℝ)) ∧
    |tensorBernstein n g x - g x| ≤ 3 * B0 * ((d : ℝ) + 1) / Real.sqrt (n : ℝ) ∧
    -- (2) Hessian entry error (Eq. 33) for all r, s
    (∀ r s : Fin d,
      ∃ d1B : (Fin d → ℝ) → ℝ, ∃ d2B : ℝ,
        (∀ y : Fin d → ℝ, HasDerivAt (fun t => tensorBernstein n g (Function.update y r t)) (d1B y) (y r)) ∧
        HasDerivAt (fun t => d1B (Function.update x s t)) d2B (x s) ∧
        |d2B - hg.d2 r s x| ≤ B0 * ((d : ℝ) / (2 * Real.sqrt (n : ℝ)) + 3 / (n : ℝ)) ∧
        |d2B - hg.d2 r s x| ≤ 3 * B0 * ((d : ℝ) + 1) / Real.sqrt (n : ℝ)) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hB0 : 0 ≤ B0 := hg.B0_nonneg
  -- Part (1): Value error (Eq. 32)
  have hval : |tensorBernstein n g x - g x| ≤ (d : ℝ) * B0 / (2 * Real.sqrt (n : ℝ)) := by
    have hdiff : tensorBernstein n g x - g x =
        ∑ j : Fin d → Fin (n + 1),
          (∏ i : Fin d, bernBasis n (j i).1 (x i)) * (g (fun i => ((j i).1 : ℝ) / (n : ℝ)) - g x) := by
      unfold tensorBernstein
      have h1 : g x = ∑ j : Fin d → Fin (n + 1), (∏ i : Fin d, bernBasis n (j i).1 (x i)) * g x := by
        rw [← Finset.sum_mul, sum_tensorBernstein_weights, one_mul]
      conv_lhs => rw [h1]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hdiff]
    have hlip : ∀ j : Fin d → Fin (n + 1),
        |g (fun i => ((j i).1 : ℝ) / (n : ℝ)) - g x| ≤
        B0 * ∑ i : Fin d, |((j i).1 : ℝ) / (n : ℝ) - x i| := by
      intro j
      refine lipschitz_of_partial_bound hB0
        (fun z hz i => ⟨hg.d1 i z, hg.hasDeriv_d1 z hz i, hg.bound_d1 z hz i⟩) hx ?_
      intro i
      exact ⟨by positivity, (div_le_one hn_pos).mpr (Nat.cast_le.mpr (Nat.le_of_lt_succ (j i).2))⟩
    calc |∑ j : Fin d → Fin (n + 1), (∏ i : Fin d, bernBasis n (j i).1 (x i)) *
            (g (fun i => ((j i).1 : ℝ) / (n : ℝ)) - g x)|
        ≤ ∑ j : Fin d → Fin (n + 1), |(∏ i : Fin d, bernBasis n (j i).1 (x i)) *
            (g (fun i => ((j i).1 : ℝ) / (n : ℝ)) - g x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin d → Fin (n + 1), (∏ i : Fin d, bernBasis n (j i).1 (x i)) *
            (B0 * ∑ i : Fin d, |((j i).1 : ℝ) / (n : ℝ) - x i|) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hw : 0 ≤ ∏ i : Fin d, bernBasis n (j i).1 (x i) :=
            Finset.prod_nonneg fun i _ => bernBasis_nonneg (hx i).1 (hx i).2
          rw [abs_mul, abs_of_nonneg hw]
          exact mul_le_mul_of_nonneg_left (hlip j) hw
      _ = B0 * ∑ i : Fin d, ∑ j : Fin d → Fin (n + 1),
            (∏ l : Fin d, bernBasis n (j l).1 (x l)) * |((j i).1 : ℝ) / (n : ℝ) - x i| := by
          simp_rw [← mul_assoc, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = B0 * ∑ i : Fin d, ∑ k : Fin (n + 1),
            bernBasis n k.1 (x i) * |(k.1 : ℝ) / (n : ℝ) - x i| := by
          congr 1
          refine Finset.sum_congr rfl fun i _ =>
            sum_tensorBernstein_coord n x i (fun k => |(k.1 : ℝ) / (n : ℝ) - x i|)
      _ ≤ B0 * ∑ _i : Fin d, (1 / (2 * Real.sqrt (n : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            sum_bernBasis_abs_dev_le hn1 (hx i).1 (hx i).2) hB0
      _ = (d : ℝ) * B0 / (2 * Real.sqrt (n : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hval_coarse : |tensorBernstein n g x - g x| ≤ 3 * B0 * ((d : ℝ) + 1) / Real.sqrt (n : ℝ) := by
    refine hval.trans ?_
    have hnum : (d : ℝ) * B0 / 2 ≤ 3 * B0 * ((d : ℝ) + 1) := by
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      nlinarith
    calc (d : ℝ) * B0 / (2 * Real.sqrt (n : ℝ))
        = ((d : ℝ) * B0 / 2) / Real.sqrt (n : ℝ) := by ring
      _ ≤ (3 * B0 * ((d : ℝ) + 1)) / Real.sqrt (n : ℝ) :=
          div_le_div_of_nonneg_right hnum hsqrt_pos.le
  refine ⟨hval, hval_coarse, ?_⟩
  -- Part (2): Hessian entry error (Eq. 33)
  intro r s
  let c0 : ((i : Fin d) → Fin ((fun _ : Fin d => n) i + 1)) → ℝ :=
    fun j => g (fun i => ((j i).1 : ℝ) / (n : ℝ))
  have hTB_eq : ∀ y, tensorBernstein n g y = tensorBernsteinPoly (fun _ => n) c0 y := fun y => rfl
  have hr1 : (fun _ : Fin d => n) r = (n - 1) + 1 := by dsimp; omega
  let deg1 : Fin d → ℕ := Function.update (fun _ => n) r (n - 1)
  let c1 := fwdDiffCoeff (fun _ => n) r hr1 c0
  let d1B : (Fin d → ℝ) → ℝ := tensorBernsteinPoly deg1 c1
  have hd1B : ∀ y : Fin d → ℝ,
      HasDerivAt (fun t => tensorBernstein n g (Function.update y r t)) (d1B y) (y r) := by
    intro y
    simpa [hTB_eq, d1B] using hasDerivAt_tensorBernsteinPoly (fun _ => n) r hr1 c0 y
  -- Helper: Lipschitz bound for `hg.d2 r s` on `[0, 1]^d`
  have hlip_d2 : ∀ y z : Fin d → ℝ,
      (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) → (∀ i, z i ∈ Set.Icc (0 : ℝ) 1) →
      |hg.d2 r s y - hg.d2 r s z| ≤ B0 * ∑ i : Fin d, |y i - z i| :=
    fun y z hy hz => lipschitz_of_partial_bound hB0
      (fun w hw u => ⟨hg.d3 r s u w, hg.hasDeriv_d3 w hw r s u, hg.bound_d3 w hw r s u⟩) hz hy
  -- Helper: coarse bound `B0 * (d / (2 √n) + 3 / n) ≤ 3 B0 (d + 1) / √n`
  have hcoarse : B0 * ((d : ℝ) / (2 * Real.sqrt (n : ℝ)) + 3 / (n : ℝ)) ≤
      3 * B0 * ((d : ℝ) + 1) / Real.sqrt (n : ℝ) := by
    have h1 : (1 : ℝ) / (n : ℝ) ≤ 1 / Real.sqrt (n : ℝ) := by
      rw [one_div_le_one_div hn_pos hsqrt_pos]
      have hge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      calc Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = (n : ℝ) := Real.sqrt_sq hn_pos.le
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hinner : (d : ℝ) / (2 * Real.sqrt (n : ℝ)) + 3 / (n : ℝ) ≤
        3 * ((d : ℝ) + 1) / Real.sqrt (n : ℝ) := by
      have h3 : (3 : ℝ) / (n : ℝ) ≤ 3 / Real.sqrt (n : ℝ) := by
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 3)
      have hd_le : (d : ℝ) / (2 * Real.sqrt (n : ℝ)) ≤ 3 * (d : ℝ) / Real.sqrt (n : ℝ) := by
        calc (d : ℝ) / (2 * Real.sqrt (n : ℝ))
            = ((d : ℝ) / 2) / Real.sqrt (n : ℝ) := by ring
          _ ≤ (3 * (d : ℝ)) / Real.sqrt (n : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) hsqrt_pos.le
      linarith [show 3 * (d : ℝ) / Real.sqrt (n : ℝ) + 3 / Real.sqrt (n : ℝ) =
        3 * ((d : ℝ) + 1) / Real.sqrt (n : ℝ) by ring]
    calc B0 * ((d : ℝ) / (2 * Real.sqrt (n : ℝ)) + 3 / (n : ℝ))
        ≤ B0 * (3 * ((d : ℝ) + 1) / Real.sqrt (n : ℝ)) := mul_le_mul_of_nonneg_left hinner hB0
      _ = 3 * B0 * ((d : ℝ) + 1) / Real.sqrt (n : ℝ) := by ring
  -- Split cases: `r ≠ s` vs `r = s`
  by_cases hrs : s = r
  · -- Case `s = r`: `deg1 r = n - 1 = (n - 2) + 1`
    subst hrs
    have hs2 : deg1 s = (n - 2) + 1 := by simp [deg1, Function.update]; omega
    let deg2 : Fin d → ℕ := Function.update deg1 s (n - 2)
    let c2 := fwdDiffCoeff deg1 s hs2 c1
    -- Prove `|tensorBernsteinPoly deg2 c2 x - hg.d2 s s x| ≤ B0 * (d / (2 √n) + 3 / n)`
    have hmain : |tensorBernsteinPoly deg2 c2 x - hg.d2 s s x| ≤
        B0 * ((d : ℝ) / (2 * Real.sqrt (n : ℝ)) + 3 / (n : ℝ)) := by
      -- For every multi-index `j` of `deg2`, `c2 j = (1 - 1/n) * hg.d2 s s (z_j)` for some `z_j`
      -- differing from `j/n` only in coordinate `s` by `(u + v) / n` with `u, v ∈ (0, 1)`.
      have hc2_mvt : ∀ j : (i : Fin d) → Fin (deg2 i + 1),
          ∃ z : Fin d → ℝ, (∀ i, z i ∈ Set.Icc (0 : ℝ) 1) ∧
            (∀ i, i ≠ s → z i = ((j i).1 : ℝ) / (n : ℝ)) ∧
            |z s - x s| ≤ |((j s).1 : ℝ) / (n : ℝ) - ((n - 2 : ℕ) : ℝ) / (n : ℝ) * x s| + 2 / (n : ℝ) ∧
            c2 j = (1 - 1 / (n : ℝ)) * hg.d2 s s z := by
        intro j
        let js : ℕ := (j s).1
        have hjs_le : js ≤ n - 2 := by
          have hlt := (j s).2
          have hdeg2s : deg2 s = n - 2 := by simp [deg2, Function.update]
          omega
        let base : Fin d → ℝ := fun i => ((j i).1 : ℝ) / (n : ℝ)
        have hbase_mem : ∀ i, i ≠ s → base i ∈ Set.Icc (0 : ℝ) 1 := fun i hi => by
          have hdeg2i : deg2 i = n := by simp [deg2, deg1, Function.update, hi]
          have hlt : (j i).1 ≤ n := by have := (j i).2; omega
          exact ⟨by positivity, (div_le_one hn_pos).mpr (Nat.cast_le.mpr hlt)⟩
        -- Unfold `c2 j = n * (n - 1) * (g(base + 2/n e_s) - 2 g(base + 1/n e_s) + g(base))`
        have hc2_eq : c2 j = ((n - 1 : ℕ) : ℝ) * (n : ℝ) *
            ((g (Function.update base s (((js + 2 : ℕ) : ℝ) / (n : ℝ))) -
              g (Function.update base s (((js + 1 : ℕ) : ℝ) / (n : ℝ)))) -
             (g (Function.update base s (((js + 1 : ℕ) : ℝ) / (n : ℝ))) -
              g (Function.update base s ((js : ℝ) / (n : ℝ))))) := by
          have hdeg1s : deg1 s = n - 1 := by simp [deg1, Function.update]
          have hdeg2s : deg2 s = n - 2 := by simp [deg2, Function.update]
          have hlift : ∀ (a b : ℕ) (ha : a < n - 1 + 1) (hb : b < n + 1),
              (fun i => ((liftIndex (fun _ => n) s (n - 1)
                (liftIndex deg1 s (n - 2) j ⟨a, by omega⟩) ⟨b, by omega⟩ i).1 : ℝ) / (n : ℝ)) =
              Function.update base s ((b : ℝ) / (n : ℝ)) := by
            intro a b ha hb
            funext i
            by_cases hi : i = s
            · subst hi; simp [liftIndex]
            · simp [liftIndex, base, hi, fin_val_eqRec]
          simp only [c2, c1, c0, fwdDiffCoeff]
          have hjs_cast : ((by simp [Function.update] : Function.update deg1 s (n - 2) s + 1 = n - 2 + 1) ▸ j s : Fin (n - 2 + 1)).1 = js := by
            rw [fin_val_eqRec]
          have hinner_val : ∀ (a : ℕ) (ha : a < deg1 s + 1),
              ((by simp [Function.update] : Function.update (fun _ => n) s (n - 1) s + 1 = n - 1 + 1) ▸
                liftIndex deg1 s (n - 2) j ⟨a, ha⟩ s : Fin (n - 1 + 1)).1 = a := by
            intro a ha; rw [fin_val_eqRec]; simp [liftIndex]
          simp only [hjs_cast, hinner_val]
          rw [hlift (js + 1) (js + 1 + 1) (by omega) (by omega),
            hlift (js + 1) (js + 1) (by omega) (by omega),
            hlift js (js + 1) (by omega) (by omega),
            hlift js js (by omega) (by omega)]
          have hn21 : n - 2 + 1 = n - 1 := by omega
          have hn11 : n - 1 + 1 = n := by omega
          rw [hn21, hn11]
          ring
        -- Apply 1D MVT twice on `[0, 1/n]` to `φ(t) = g(base + (js/n + t + 1/n) e_s) - g(base + (js/n + t) e_s)`
        let phi : ℝ → ℝ := fun t =>
          g (Function.update base s ((js : ℝ) / (n : ℝ) + t + 1 / (n : ℝ))) -
          g (Function.update base s ((js : ℝ) / (n : ℝ) + t))
        let phi' : ℝ → ℝ := fun t =>
          hg.d1 s (Function.update base s ((js : ℝ) / (n : ℝ) + t + 1 / (n : ℝ))) -
          hg.d1 s (Function.update base s ((js : ℝ) / (n : ℝ) + t))
        have hphi_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / (n : ℝ)), HasDerivAt phi (phi' t) t := by
          intro t ht
          have ht1 : (js : ℝ) / (n : ℝ) + t + 1 / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
            refine ⟨add_nonneg (add_nonneg (by positivity) ht.1) (by positivity), ?_⟩
            have hle : (js : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : js + 2 ≤ n)
            have ht_le : t ≤ 1 / (n : ℝ) := ht.2
            have hadd : (js : ℝ) / (n : ℝ) + t + 1 / (n : ℝ) ≤ ((js : ℝ) + 2) / (n : ℝ) := by
              have : ((js : ℝ) + 2) / (n : ℝ) = (js : ℝ) / (n : ℝ) + 1 / (n : ℝ) + 1 / (n : ℝ) := by ring
              linarith
            exact hadd.trans ((div_le_one hn_pos).mpr hle)
          have ht0 : (js : ℝ) / (n : ℝ) + t ∈ Set.Icc (0 : ℝ) 1 := by
            refine ⟨add_nonneg (by positivity) ht.1, ?_⟩
            have hle0 : (js : ℝ) / (n : ℝ) + t ≤ (js : ℝ) / (n : ℝ) + t + 1 / (n : ℝ) := by
              linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]
            exact hle0.trans ht1.2
          let x1 := Function.update base s ((js : ℝ) / (n : ℝ) + t + 1 / (n : ℝ))
          let x0 := Function.update base s ((js : ℝ) / (n : ℝ) + t)
          have hmem1 : ∀ i, x1 i ∈ Set.Icc (0 : ℝ) 1 := by
            intro i; by_cases hi : i = s
            · subst hi; simp only [x1, Function.update_self]; exact ht1
            · simp only [x1, Function.update, hi, dite_false]; exact hbase_mem i hi
          have hmem0 : ∀ i, x0 i ∈ Set.Icc (0 : ℝ) 1 := by
            intro i; by_cases hi : i = s
            · subst hi; simp only [x0, Function.update_self]; exact ht0
            · simp only [x0, Function.update, hi, dite_false]; exact hbase_mem i hi
          have hd1_raw := hg.hasDeriv_d1 x1 hmem1 s
          have hd1_fun : (fun τ => g (Function.update x1 s τ)) = (fun τ => g (Function.update base s τ)) := by
            funext τ; simp [x1]
          rw [hd1_fun] at hd1_raw
          have hx1s : x1 s = ((js : ℝ) / (n : ℝ) + 1 / (n : ℝ)) + t := by simp [x1]; ring
          rw [hx1s] at hd1_raw
          have hd0_raw := hg.hasDeriv_d1 x0 hmem0 s
          have hd0_fun : (fun τ => g (Function.update x0 s τ)) = (fun τ => g (Function.update base s τ)) := by
            funext τ; simp [x0]
          rw [hd0_fun] at hd0_raw
          have hx0s : x0 s = (js : ℝ) / (n : ℝ) + t := by simp [x0]
          rw [hx0s] at hd0_raw
          have hd1 : HasDerivAt (fun τ => g (Function.update base s ((js : ℝ) / (n : ℝ) + τ + 1 / (n : ℝ))))
              (hg.d1 s x1) t := by
            have hlin1 : HasDerivAt (fun τ : ℝ => ((js : ℝ) / (n : ℝ) + 1 / (n : ℝ)) + τ) 1 t :=
              (hasDerivAt_id t).const_add ((js : ℝ) / (n : ℝ) + 1 / (n : ℝ))
            have h1 := hd1_raw.comp t hlin1
            rw [mul_one] at h1
            convert h1 using 1
            funext τ; congr 2; ring
          have hd0 : HasDerivAt (fun τ => g (Function.update base s ((js : ℝ) / (n : ℝ) + τ)))
              (hg.d1 s x0) t := by
            have hlin0 : HasDerivAt (fun τ : ℝ => (js : ℝ) / (n : ℝ) + τ) 1 t :=
              (hasDerivAt_id t).const_add ((js : ℝ) / (n : ℝ))
            have h0 := hd0_raw.comp t hlin0
            rwa [mul_one] at h0
          exact hd1.sub hd0
        obtain ⟨u, hu, hmvt1⟩ := exists_mvt_Ioo (by positivity : (0 : ℝ) < 1 / (n : ℝ)) hphi_deriv
        -- Second MVT on `[js/n + u, js/n + u + 1/n]` for `hg.d1 s`
        have hderiv2 : ∀ t ∈ Set.Icc ((js : ℝ) / (n : ℝ) + u) ((js : ℝ) / (n : ℝ) + u + 1 / (n : ℝ)),
            HasDerivAt (fun τ => hg.d1 s (Function.update base s τ))
              (hg.d2 s s (Function.update base s t)) t := by
          intro t ht
          have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := by
            refine ⟨le_trans (by linarith [hu.1, show (0 : ℝ) ≤ (js : ℝ) / (n : ℝ) by positivity]) ht.1, ?_⟩
            have hle : (js : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : js + 2 ≤ n)
            have hsum_le : (js : ℝ) / (n : ℝ) + u + 1 / (n : ℝ) ≤ ((js : ℝ) + 2) / (n : ℝ) := by
              have : ((js : ℝ) + 2) / (n : ℝ) = (js : ℝ) / (n : ℝ) + 1 / (n : ℝ) + 1 / (n : ℝ) := by ring
              linarith [hu.2]
            exact ht.2.trans (hsum_le.trans ((div_le_one hn_pos).mpr hle))
          have hmem : ∀ i, Function.update base s t i ∈ Set.Icc (0 : ℝ) 1 := by
            intro i; by_cases hi : i = s
            · subst hi; simp [ht01]
            · simp [Function.update, hi, hbase_mem i hi]
          simpa using hg.hasDeriv_d2 _ hmem s s
        obtain ⟨ξ, hξ, hmvt2⟩ := exists_mvt_Ioo (by linarith [show (0 : ℝ) < 1 / (n : ℝ) by positivity] :
          (js : ℝ) / (n : ℝ) + u < (js : ℝ) / (n : ℝ) + u + 1 / (n : ℝ)) hderiv2
        refine ⟨Function.update base s ξ, ?_, ?_, ?_, ?_⟩
        · intro i; by_cases hi : i = s
          · subst hi; simp only [Function.update_self]
            refine ⟨le_trans (by linarith [hu.1, show (0 : ℝ) ≤ (js : ℝ) / (n : ℝ) by positivity]) hξ.1.le, ?_⟩
            have hle : (js : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : js + 2 ≤ n)
            have hsum_le : (js : ℝ) / (n : ℝ) + u + 1 / (n : ℝ) ≤ ((js : ℝ) + 2) / (n : ℝ) := by
              have : ((js : ℝ) + 2) / (n : ℝ) = (js : ℝ) / (n : ℝ) + 1 / (n : ℝ) + 1 / (n : ℝ) := by ring
              linarith [hu.2]
            exact hξ.2.le.trans (hsum_le.trans ((div_le_one hn_pos).mpr hle))
          · simp [Function.update, hi, hbase_mem i hi]
        · intro i hi; simp [Function.update, hi, base]
        · simp only [Function.update_self]
          have hξ_lo : (js : ℝ) / (n : ℝ) ≤ ξ := by linarith [hu.1, hξ.1]
          have hξ_hi : ξ ≤ (js : ℝ) / (n : ℝ) + 2 / (n : ℝ) := by
            have : 2 / (n : ℝ) = 1 / (n : ℝ) + 1 / (n : ℝ) := by ring
            linarith [hu.2, hξ.2]
          have hdiff_s : ξ - x s = ((js : ℝ) / (n : ℝ) - ((n - 2 : ℕ) : ℝ) / (n : ℝ) * x s) +
              ((ξ - (js : ℝ) / (n : ℝ)) - 2 / (n : ℝ) * x s) := by
            have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
              rw [Nat.cast_sub hn]; norm_num
            rw [hn2]; field_simp [hn_pos.ne']; ring
          rw [hdiff_s]
          have hrem : |(ξ - (js : ℝ) / (n : ℝ)) - 2 / (n : ℝ) * x s| ≤ 2 / (n : ℝ) := by
            rw [abs_le]
            have hxs0 := (hx s).1
            have hxs1 := (hx s).2
            have h2n : (0 : ℝ) ≤ 2 / (n : ℝ) := by positivity
            constructor <;> nlinarith
          exact (abs_add_le _ _).trans (add_le_add le_rfl hrem)
        · rw [hc2_eq]
          have hphi_eq : ((g (Function.update base s (((js + 2 : ℕ) : ℝ) / (n : ℝ))) -
              g (Function.update base s (((js + 1 : ℕ) : ℝ) / (n : ℝ)))) -
             (g (Function.update base s (((js + 1 : ℕ) : ℝ) / (n : ℝ))) -
              g (Function.update base s ((js : ℝ) / (n : ℝ))))) =
              phi (1 / (n : ℝ)) - phi 0 := by
            have hb : (js : ℝ) / (n : ℝ) + 1 / (n : ℝ) = ((js + 1 : ℕ) : ℝ) / (n : ℝ) := by
              push_cast; ring
            have ha : ((js + 1 : ℕ) : ℝ) / (n : ℝ) + 1 / (n : ℝ) = ((js + 2 : ℕ) : ℝ) / (n : ℝ) := by
              push_cast; ring
            have hd : (js : ℝ) / (n : ℝ) + 0 = (js : ℝ) / (n : ℝ) := by ring
            dsimp only [phi]
            rw [hd, hb, ha]
          rw [hphi_eq, hmvt1]
          have hphi'_eq : phi' u = (1 / (n : ℝ)) * hg.d2 s s (Function.update base s ξ) := by
            have hsub : (js : ℝ) / (n : ℝ) + u + 1 / (n : ℝ) - ((js : ℝ) / (n : ℝ) + u) = 1 / (n : ℝ) := by ring
            rw [hsub] at hmvt2
            exact hmvt2
          rw [hphi'_eq]
          have hn1' : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub hn1]; norm_num
          rw [hn1']; field_simp [hn_pos.ne']; ring
      -- Choose witness `z j` for each `j`
      choose z hz_mem hz_ne hz_s hc2_val using hc2_mvt
      have hdecomp : tensorBernsteinPoly deg2 c2 x - hg.d2 s s x =
          (-(1 / (n : ℝ))) * hg.d2 s s x +
          (1 - 1 / (n : ℝ)) * ∑ j : (i : Fin d) → Fin (deg2 i + 1),
            (∏ i : Fin d, bernBasis (deg2 i) (j i).1 (x i)) * (hg.d2 s s (z j) - hg.d2 s s x) := by
        unfold tensorBernsteinPoly
        have hsum1 : hg.d2 s s x = ∑ j : (i : Fin d) → Fin (deg2 i + 1),
            (∏ i : Fin d, bernBasis (deg2 i) (j i).1 (x i)) * hg.d2 s s x := by
          rw [← Finset.sum_mul, sum_tensorBernsteinPoly_weights, one_mul]
        have hrew : ∑ j : (i : Fin d) → Fin (deg2 i + 1),
            c2 j * ∏ i : Fin d, bernBasis (deg2 i) (j i).1 (x i) =
            (1 - 1 / (n : ℝ)) * ∑ j : (i : Fin d) → Fin (deg2 i + 1),
              (∏ i : Fin d, bernBasis (deg2 i) (j i).1 (x i)) * hg.d2 s s (z j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [hc2_val j]; ring
        rw [hrew]
        have hdiff_sum :
            (∑ j : (i : Fin d) → Fin (deg2 i + 1), (∏ i : Fin d, bernBasis (deg2 i) (j i).1 (x i)) * hg.d2 s s (z j)) -
            (∑ j : (i : Fin d) → Fin (deg2 i + 1), (∏ i : Fin d, bernBasis (deg2 i) (j i).1 (x i)) * hg.d2 s s x) =
            ∑ j : (i : Fin d) → Fin (deg2 i + 1),
              (∏ i : Fin d, bernBasis (deg2 i) (j i).1 (x i)) * (hg.d2 s s (z j) - hg.d2 s s x) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [← hdiff_sum, ← hsum1]
        ring
      rw [hdecomp]
      have hterm1 : |(-(1 / (n : ℝ))) * hg.d2 s s x| ≤ B0 / (n : ℝ) := by
        rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))]
        calc (1 / (n : ℝ)) * |hg.d2 s s x| ≤ (1 / (n : ℝ)) * B0 :=
              mul_le_mul_of_nonneg_left (hg.bound_d2 x hx s s) (by positivity)
          _ = B0 / (n : ℝ) := by ring
      have h1m : 0 ≤ 1 - 1 / (n : ℝ) := by
        have : (1 : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hn1)
        linarith
      have h1m_le : 1 - 1 / (n : ℝ) ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]
      have hterm2 : |∑ j : (i : Fin d) → Fin (deg2 i + 1),
          (∏ i : Fin d, bernBasis (deg2 i) (j i).1 (x i)) * (hg.d2 s s (z j) - hg.d2 s s x)| ≤
          B0 * ((d : ℝ) / (2 * Real.sqrt (n : ℝ)) + 2 / (n : ℝ)) := by
        calc
          _ ≤ ∑ j : (i : Fin d) → Fin (deg2 i + 1),
                (∏ i : Fin d, bernBasis (deg2 i) (j i).1 (x i)) *
                  (B0 * ∑ i : Fin d, |z j i - x i|) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            have hw : 0 ≤ ∏ i : Fin d, bernBasis (deg2 i) (j i).1 (x i) :=
              Finset.prod_nonneg fun i _ => bernBasis_nonneg (hx i).1 (hx i).2
            rw [abs_mul, abs_of_nonneg hw]
            exact mul_le_mul_of_nonneg_left (hlip_d2 (z j) x (hz_mem j) hx) hw
          _ = B0 * ∑ i : Fin d, ∑ j : (i : Fin d) → Fin (deg2 i + 1),
                (∏ l : Fin d, bernBasis (deg2 l) (j l).1 (x l)) * |z j i - x i| := by
            simp_rw [← mul_assoc, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          _ ≤ B0 * ∑ i : Fin d, (1 / (2 * Real.sqrt (n : ℝ)) + if i = s then 2 / (n : ℝ) else 0) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hB0
            by_cases hi : i = s
            · subst hi
              simp only [ite_true]
              refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hz_s j)
                (Finset.prod_nonneg fun l _ => bernBasis_nonneg (hx l).1 (hx l).2)).trans ?_
              exact sum_tensorBernsteinPoly_abs_shift_le hn1 (Nat.sub_le n 2) deg2 x hx i
                (by simp [deg2]) (2 / (n : ℝ))
            · simp only [hi, ite_false, add_zero]
              have hcongr : ∑ j : (l : Fin d) → Fin (deg2 l + 1),
                  (∏ l, bernBasis (deg2 l) (j l).1 (x l)) * |z j i - x i| =
                  ∑ j : (l : Fin d) → Fin (deg2 l + 1),
                    (∏ l, bernBasis (deg2 l) (j l).1 (x l)) * (|((j i).1 : ℝ) / (n : ℝ) - (n : ℝ) / (n : ℝ) * x i| + 0) :=
                Finset.sum_congr rfl fun j _ => by rw [hz_ne j i hi, div_self hn_pos.ne', one_mul, add_zero]
              rw [hcongr]
              simpa using sum_tensorBernsteinPoly_abs_shift_le hn1 le_rfl deg2 x hx i
                (by simp [deg2, deg1, hi]) 0
          _ = B0 * ((d : ℝ) / (2 * Real.sqrt (n : ℝ)) + 2 / (n : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, Finset.sum_ite_eq', if_pos (Finset.mem_univ s)]
            ring
      have hterm2_scaled : |(1 - 1 / (n : ℝ)) * ∑ j : (i : Fin d) → Fin (deg2 i + 1),
          (∏ i : Fin d, bernBasis (deg2 i) (j i).1 (x i)) * (hg.d2 s s (z j) - hg.d2 s s x)| ≤
          1 * (B0 * ((d : ℝ) / (2 * Real.sqrt (n : ℝ)) + 2 / (n : ℝ))) := by
        rw [abs_mul, abs_of_nonneg h1m]
        exact mul_le_mul h1m_le hterm2 (abs_nonneg _) zero_le_one
      calc |(-(1 / (n : ℝ))) * hg.d2 s s x + (1 - 1 / (n : ℝ)) * _|
          ≤ |(-(1 / (n : ℝ))) * hg.d2 s s x| + |(1 - 1 / (n : ℝ)) * _| := abs_add_le _ _
        _ ≤ B0 / (n : ℝ) + 1 * (B0 * ((d : ℝ) / (2 * Real.sqrt (n : ℝ)) + 2 / (n : ℝ))) :=
            add_le_add hterm1 hterm2_scaled
        _ = B0 * ((d : ℝ) / (2 * Real.sqrt (n : ℝ)) + 3 / (n : ℝ)) := by ring
    exact ⟨d1B, tensorBernsteinPoly deg2 c2 x, hd1B,
      hasDerivAt_tensorBernsteinPoly deg1 s hs2 c1 x, hmain, hmain.trans hcoarse⟩
  · -- Case `s ≠ r`: `deg1 s = n = (n - 1) + 1`
    have hs2 : deg1 s = (n - 1) + 1 := by simp [deg1, Function.update, hrs]; omega
    let deg2 : Fin d → ℕ := Function.update deg1 s (n - 1)
    let c2 := fwdDiffCoeff deg1 s hs2 c1
    have hmain : |tensorBernsteinPoly deg2 c2 x - hg.d2 r s x| ≤
        B0 * ((d : ℝ) / (2 * Real.sqrt (n : ℝ)) + 3 / (n : ℝ)) := by
      have hc2_mvt : ∀ j : (i : Fin d) → Fin (deg2 i + 1),
          ∃ z : Fin d → ℝ, (∀ i, z i ∈ Set.Icc (0 : ℝ) 1) ∧
            (∀ i, i ≠ r → i ≠ s → z i = ((j i).1 : ℝ) / (n : ℝ)) ∧
            |z r - x r| ≤ |((j r).1 : ℝ) / (n : ℝ) - ((n - 1 : ℕ) : ℝ) / (n : ℝ) * x r| + 1 / (n : ℝ) ∧
            |z s - x s| ≤ |((j s).1 : ℝ) / (n : ℝ) - ((n - 1 : ℕ) : ℝ) / (n : ℝ) * x s| + 1 / (n : ℝ) ∧
            c2 j = hg.d2 r s z := by
        intro j
        let jr : ℕ := (j r).1
        let js : ℕ := (j s).1
        have hjr_le : jr ≤ n - 1 := by
          have hlt := (j r).2
          have hdeg2r : deg2 r = n - 1 := by simp [deg2, deg1, Function.update, Ne.symm hrs]
          omega
        have hjs_le : js ≤ n - 1 := by
          have hlt := (j s).2
          have hdeg2s : deg2 s = n - 1 := by simp [deg2, Function.update]
          omega
        let base : Fin d → ℝ := fun i => ((j i).1 : ℝ) / (n : ℝ)
        have hbase_mem : ∀ i, i ≠ r → i ≠ s → base i ∈ Set.Icc (0 : ℝ) 1 := fun i hir his => by
          have hdeg2i : deg2 i = n := by simp [deg2, deg1, Function.update, hir, his]
          have hlt : (j i).1 ≤ n := by have := (j i).2; omega
          exact ⟨by positivity, (div_le_one hn_pos).mpr (Nat.cast_le.mpr hlt)⟩
        have hc2_eq : c2 j = (n : ℝ) * (n : ℝ) *
            ((g (Function.update (Function.update base s (((js + 1 : ℕ) : ℝ) / (n : ℝ))) r (((jr + 1 : ℕ) : ℝ) / (n : ℝ))) -
              g (Function.update (Function.update base s (((js + 1 : ℕ) : ℝ) / (n : ℝ))) r ((jr : ℝ) / (n : ℝ)))) -
             (g (Function.update (Function.update base s ((js : ℝ) / (n : ℝ))) r (((jr + 1 : ℕ) : ℝ) / (n : ℝ))) -
              g (Function.update (Function.update base s ((js : ℝ) / (n : ℝ))) r ((jr : ℝ) / (n : ℝ))))) := by
          have hlift : ∀ (a b : ℕ) (ha : a < deg1 s + 1) (hb : b < n + 1),
              (fun i => ((liftIndex (fun _ => n) r (n - 1)
                (liftIndex deg1 s (n - 1) j ⟨a, ha⟩) ⟨b, hb⟩ i).1 : ℝ) / (n : ℝ)) =
              Function.update (Function.update base s ((a : ℝ) / (n : ℝ))) r ((b : ℝ) / (n : ℝ)) := by
            intro a b ha hb
            funext i
            by_cases hir : i = r
            · subst hir; simp [liftIndex]
            · by_cases his : i = s
              · subst his; simp [liftIndex, hir, fin_val_eqRec]
              · simp [liftIndex, base, hir, his, fin_val_eqRec]
          simp only [c2, c1, c0, fwdDiffCoeff]
          have hjs_cast : ((by simp [Function.update] : Function.update deg1 s (n - 1) s + 1 = n - 1 + 1) ▸ j s : Fin (n - 1 + 1)).1 = js := by
            rw [fin_val_eqRec]
          have hjr_cast : ∀ (a : ℕ) (ha : a < deg1 s + 1),
              ((by simp [Function.update] : Function.update (fun _ => n) r (n - 1) r + 1 = n - 1 + 1) ▸
                liftIndex deg1 s (n - 1) j ⟨a, ha⟩ r : Fin (n - 1 + 1)).1 = jr := by
            intro a ha; rw [fin_val_eqRec]; simp [liftIndex, Ne.symm hrs, fin_val_eqRec, jr]
          simp only [hjs_cast, hjr_cast]
          rw [hlift (js + 1) (jr + 1) (by simp [deg1, Function.update, hrs]; omega) (by omega),
            hlift (js + 1) jr (by simp [deg1, Function.update, hrs]; omega) (by omega),
            hlift js (jr + 1) (by simp [deg1, Function.update, hrs]; omega) (by omega),
            hlift js jr (by simp [deg1, Function.update, hrs]; omega) (by omega)]
          have hn11 : n - 1 + 1 = n := by omega
          rw [hn11]; ring
        -- First MVT in direction `r` on `[jr/n, (jr+1)/n]`
        let phi : ℝ → ℝ := fun t =>
          g (Function.update (Function.update base s (((js + 1 : ℕ) : ℝ) / (n : ℝ))) r t) -
          g (Function.update (Function.update base s ((js : ℝ) / (n : ℝ))) r t)
        let phi' : ℝ → ℝ := fun t =>
          hg.d1 r (Function.update (Function.update base s (((js + 1 : ℕ) : ℝ) / (n : ℝ))) r t) -
          hg.d1 r (Function.update (Function.update base s ((js : ℝ) / (n : ℝ))) r t)
        have hphi_deriv : ∀ t ∈ Set.Icc ((jr : ℝ) / (n : ℝ)) (((jr + 1 : ℕ) : ℝ) / (n : ℝ)),
            HasDerivAt phi (phi' t) t := by
          intro t ht
          have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := by
            refine ⟨le_trans (by positivity) ht.1, ht.2.trans ((div_le_one hn_pos).mpr ?_)⟩
            exact_mod_cast (by omega : jr + 1 ≤ n)
          have hs1_01 : ((js + 1 : ℕ) : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : js + 1 ≤ n))⟩
          have hs0_01 : (js : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : js ≤ n))⟩
          have hmem1 : ∀ i, Function.update (Function.update base s (((js + 1 : ℕ) : ℝ) / (n : ℝ))) r t i ∈ Set.Icc (0 : ℝ) 1 := by
            intro i; by_cases hir : i = r
            · subst hir; simp only [Function.update_self]; exact ht01
            · by_cases his : i = s
              · subst his; simp only [Function.update, hir, dite_false, Function.update_self]; exact hs1_01
              · simp only [Function.update, hir, his, dite_false]; exact hbase_mem i hir his
          have hmem0 : ∀ i, Function.update (Function.update base s ((js : ℝ) / (n : ℝ))) r t i ∈ Set.Icc (0 : ℝ) 1 := by
            intro i; by_cases hir : i = r
            · subst hir; simp only [Function.update_self]; exact ht01
            · by_cases his : i = s
              · subst his; simp only [Function.update, hir, dite_false, Function.update_self]; exact hs0_01
              · simp only [Function.update, hir, his, dite_false]; exact hbase_mem i hir his
          have hd1 : HasDerivAt (fun τ => g (Function.update (Function.update base s (((js + 1 : ℕ) : ℝ) / (n : ℝ))) r τ))
              (hg.d1 r (Function.update (Function.update base s (((js + 1 : ℕ) : ℝ) / (n : ℝ))) r t)) t := by
            simpa using hg.hasDeriv_d1 _ hmem1 r
          have hd0 : HasDerivAt (fun τ => g (Function.update (Function.update base s ((js : ℝ) / (n : ℝ))) r τ))
              (hg.d1 r (Function.update (Function.update base s ((js : ℝ) / (n : ℝ))) r t)) t := by
            simpa using hg.hasDeriv_d1 _ hmem0 r
          exact hd1.sub hd0
        have hlt_r : (jr : ℝ) / (n : ℝ) < ((jr + 1 : ℕ) : ℝ) / (n : ℝ) := by
          apply div_lt_div_of_pos_right _ hn_pos; push_cast; linarith
        obtain ⟨ξr, hξr, hmvt1⟩ := exists_mvt_Ioo hlt_r hphi_deriv
        -- Second MVT in direction `s` on `[js/n, (js+1)/n]`
        have hderiv2 : ∀ t ∈ Set.Icc ((js : ℝ) / (n : ℝ)) (((js + 1 : ℕ) : ℝ) / (n : ℝ)),
            HasDerivAt (fun τ => hg.d1 r (Function.update (Function.update base r ξr) s τ))
              (hg.d2 r s (Function.update (Function.update base r ξr) s t)) t := by
          intro t ht
          have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := by
            refine ⟨le_trans (by positivity) ht.1, ht.2.trans ((div_le_one hn_pos).mpr ?_)⟩
            exact_mod_cast (by omega : js + 1 ≤ n)
          have hr01 : ξr ∈ Set.Icc (0 : ℝ) 1 := by
            refine ⟨le_trans (by positivity) hξr.1.le, hξr.2.le.trans ((div_le_one hn_pos).mpr ?_)⟩
            exact_mod_cast (by omega : jr + 1 ≤ n)
          have hmem : ∀ i, Function.update (Function.update base r ξr) s t i ∈ Set.Icc (0 : ℝ) 1 := by
            intro i; by_cases his : i = s
            · subst his; simp [ht01]
            · by_cases hir : i = r
              · subst hir; simp [Function.update, his, hr01]
              · simp [Function.update, hir, his, hbase_mem i hir his]
          simpa using hg.hasDeriv_d2 _ hmem r s
        have hlt_s : (js : ℝ) / (n : ℝ) < ((js + 1 : ℕ) : ℝ) / (n : ℝ) := by
          apply div_lt_div_of_pos_right _ hn_pos; push_cast; linarith
        obtain ⟨ξs, hξs, hmvt2⟩ := exists_mvt_Ioo hlt_s hderiv2
        refine ⟨Function.update (Function.update base r ξr) s ξs, ?_, ?_, ?_, ?_, ?_⟩
        · intro i; by_cases his : i = s
          · subst his; simp only [Function.update_self]
            exact ⟨le_trans (by positivity) hξs.1.le,
              hξs.2.le.trans ((div_le_one hn_pos).mpr (by exact_mod_cast (by omega : js + 1 ≤ n)))⟩
          · by_cases hir : i = r
            · subst hir; simp only [Function.update, his, dite_false, Function.update_self]
              exact ⟨le_trans (by positivity) hξr.1.le,
                hξr.2.le.trans ((div_le_one hn_pos).mpr (by exact_mod_cast (by omega : jr + 1 ≤ n)))⟩
            · simp [Function.update, hir, his, hbase_mem i hir his]
        · intro i hir his; simp [Function.update, hir, his, base]
        · simp only [Function.update, Ne.symm hrs, dite_false, dite_true]
          have hdiff_r : ξr - x r = ((jr : ℝ) / (n : ℝ) - ((n - 1 : ℕ) : ℝ) / (n : ℝ) * x r) +
              ((ξr - (jr : ℝ) / (n : ℝ)) - 1 / (n : ℝ) * x r) := by
            have hn1' : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1]; norm_num
            rw [hn1']; field_simp [hn_pos.ne']; ring
          rw [hdiff_r]
          have hrem : |(ξr - (jr : ℝ) / (n : ℝ)) - 1 / (n : ℝ) * x r| ≤ 1 / (n : ℝ) := by
            rw [abs_le]
            have hxr0 := (hx r).1; have hxr1 := (hx r).2
            have h1n : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
            have hhi : ξr - (jr : ℝ) / (n : ℝ) ≤ 1 / (n : ℝ) := by
              have : ((jr + 1 : ℕ) : ℝ) / (n : ℝ) = (jr : ℝ) / (n : ℝ) + 1 / (n : ℝ) := by
                push_cast; ring
              linarith [hξr.2]
            constructor <;> nlinarith [hξr.1]
          exact (abs_add_le _ _).trans (add_le_add le_rfl hrem)
        · simp only [Function.update_self]
          have hdiff_s : ξs - x s = ((js : ℝ) / (n : ℝ) - ((n - 1 : ℕ) : ℝ) / (n : ℝ) * x s) +
              ((ξs - (js : ℝ) / (n : ℝ)) - 1 / (n : ℝ) * x s) := by
            have hn1' : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1]; norm_num
            rw [hn1']; field_simp [hn_pos.ne']; ring
          rw [hdiff_s]
          have hrem : |(ξs - (js : ℝ) / (n : ℝ)) - 1 / (n : ℝ) * x s| ≤ 1 / (n : ℝ) := by
            rw [abs_le]
            have hxs0 := (hx s).1; have hxs1 := (hx s).2
            have h1n : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
            have hhi : ξs - (js : ℝ) / (n : ℝ) ≤ 1 / (n : ℝ) := by
              have : ((js + 1 : ℕ) : ℝ) / (n : ℝ) = (js : ℝ) / (n : ℝ) + 1 / (n : ℝ) := by
                push_cast; ring
              linarith [hξs.2]
            constructor <;> nlinarith [hξs.1]
          exact (abs_add_le _ _).trans (add_le_add le_rfl hrem)
        · rw [hc2_eq]
          have hphi_eq : ((g (Function.update (Function.update base s (((js + 1 : ℕ) : ℝ) / (n : ℝ))) r (((jr + 1 : ℕ) : ℝ) / (n : ℝ))) -
              g (Function.update (Function.update base s (((js + 1 : ℕ) : ℝ) / (n : ℝ))) r ((jr : ℝ) / (n : ℝ)))) -
             (g (Function.update (Function.update base s ((js : ℝ) / (n : ℝ))) r (((jr + 1 : ℕ) : ℝ) / (n : ℝ))) -
              g (Function.update (Function.update base s ((js : ℝ) / (n : ℝ))) r ((jr : ℝ) / (n : ℝ))))) =
              phi (((jr + 1 : ℕ) : ℝ) / (n : ℝ)) - phi ((jr : ℝ) / (n : ℝ)) := by
            dsimp only [phi]; ring
          rw [hphi_eq, hmvt1]
          have hcomm1 : Function.update (Function.update base s (((js + 1 : ℕ) : ℝ) / (n : ℝ))) r ξr =
              Function.update (Function.update base r ξr) s (((js + 1 : ℕ) : ℝ) / (n : ℝ)) :=
            Function.update_comm hrs _ _ _
          have hcomm0 : Function.update (Function.update base s ((js : ℝ) / (n : ℝ))) r ξr =
              Function.update (Function.update base r ξr) s ((js : ℝ) / (n : ℝ)) :=
            Function.update_comm hrs _ _ _
          have hphi'_eq : phi' ξr = ((((js + 1 : ℕ) : ℝ) / (n : ℝ)) - ((js : ℝ) / (n : ℝ))) *
              hg.d2 r s (Function.update (Function.update base r ξr) s ξs) := by
            simp only [phi', hcomm1, hcomm0]; exact hmvt2
          rw [hphi'_eq]
          have hsub_r : ((jr + 1 : ℕ) : ℝ) / (n : ℝ) - (jr : ℝ) / (n : ℝ) = 1 / (n : ℝ) := by
            push_cast; ring
          have hsub_s : ((js + 1 : ℕ) : ℝ) / (n : ℝ) - (js : ℝ) / (n : ℝ) = 1 / (n : ℝ) := by
            push_cast; ring
          rw [hsub_r, hsub_s]; field_simp [hn_pos.ne']
      choose z hz_mem hz_ne hz_r hz_s hc2_val using hc2_mvt
      have hdecomp : tensorBernsteinPoly deg2 c2 x - hg.d2 r s x =
          ∑ j : (i : Fin d) → Fin (deg2 i + 1),
            (∏ i : Fin d, bernBasis (deg2 i) (j i).1 (x i)) * (hg.d2 r s (z j) - hg.d2 r s x) := by
        unfold tensorBernsteinPoly
        have hsum1 : hg.d2 r s x = ∑ j : (i : Fin d) → Fin (deg2 i + 1),
            (∏ i : Fin d, bernBasis (deg2 i) (j i).1 (x i)) * hg.d2 r s x := by
          rw [← Finset.sum_mul, sum_tensorBernsteinPoly_weights, one_mul]
        have hrew : ∑ j : (i : Fin d) → Fin (deg2 i + 1),
            c2 j * ∏ i : Fin d, bernBasis (deg2 i) (j i).1 (x i) =
            ∑ j : (i : Fin d) → Fin (deg2 i + 1),
              (∏ i : Fin d, bernBasis (deg2 i) (j i).1 (x i)) * hg.d2 r s (z j) :=
          Finset.sum_congr rfl fun j _ => by rw [hc2_val j]; ring
        rw [hrew]
        conv_lhs => rw [hsum1]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hdecomp]
      calc
        _ ≤ ∑ j : (i : Fin d) → Fin (deg2 i + 1),
              (∏ i : Fin d, bernBasis (deg2 i) (j i).1 (x i)) *
                (B0 * ∑ i : Fin d, |z j i - x i|) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          have hw : 0 ≤ ∏ i : Fin d, bernBasis (deg2 i) (j i).1 (x i) :=
            Finset.prod_nonneg fun i _ => bernBasis_nonneg (hx i).1 (hx i).2
          rw [abs_mul, abs_of_nonneg hw]
          exact mul_le_mul_of_nonneg_left (hlip_d2 (z j) x (hz_mem j) hx) hw
        _ = B0 * ∑ i : Fin d, ∑ j : (i : Fin d) → Fin (deg2 i + 1),
              (∏ l : Fin d, bernBasis (deg2 l) (j l).1 (x l)) * |z j i - x i| := by
          simp_rw [← mul_assoc, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ ≤ B0 * ∑ i : Fin d, (1 / (2 * Real.sqrt (n : ℝ)) +
              (if i = r then 1 / (n : ℝ) else 0) + (if i = s then 1 / (n : ℝ) else 0)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hB0
          have hbound_nm1 : ∀ (hi_deg : deg2 i = n - 1)
              (hzi : ∀ j, |z j i - x i| ≤ |((j i).1 : ℝ) / (n : ℝ) - ((n - 1 : ℕ) : ℝ) / (n : ℝ) * x i| + 1 / (n : ℝ)),
              ∑ j, (∏ l, bernBasis (deg2 l) (j l).1 (x l)) * |z j i - x i| ≤
                1 / (2 * Real.sqrt (n : ℝ)) + 1 / (n : ℝ) := by
            intro hi_deg hzi
            refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hzi j)
              (Finset.prod_nonneg fun l _ => bernBasis_nonneg (hx l).1 (hx l).2)).trans ?_
            exact sum_tensorBernsteinPoly_abs_shift_le hn1 (Nat.sub_le n 1) deg2 x hx i hi_deg (1 / (n : ℝ))
          by_cases hir : i = r
          · subst hir
            simp only [ite_true, Ne.symm hrs, ite_false, add_zero]
            exact hbound_nm1 (by simp [deg2, deg1, Ne.symm hrs]) hz_r
          · by_cases his : i = s
            · subst his
              simp only [hir, ite_false, add_zero, ite_true]
              exact hbound_nm1 (by simp [deg2]) hz_s
            · simp only [hir, his, ite_false, add_zero]
              have hcongr : ∑ j : (l : Fin d) → Fin (deg2 l + 1),
                  (∏ l, bernBasis (deg2 l) (j l).1 (x l)) * |z j i - x i| =
                  ∑ j : (l : Fin d) → Fin (deg2 l + 1),
                    (∏ l, bernBasis (deg2 l) (j l).1 (x l)) * (|((j i).1 : ℝ) / (n : ℝ) - (n : ℝ) / (n : ℝ) * x i| + 0) :=
                Finset.sum_congr rfl fun j _ => by rw [hz_ne j i hir his, div_self hn_pos.ne', one_mul, add_zero]
              rw [hcongr]
              simpa using sum_tensorBernsteinPoly_abs_shift_le hn1 le_rfl deg2 x hx i
                (by simp [deg2, deg1, hir, his]) 0
        _ ≤ B0 * ((d : ℝ) / (2 * Real.sqrt (n : ℝ)) + 3 / (n : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', if_pos (Finset.mem_univ r),
            Finset.sum_ite_eq', if_pos (Finset.mem_univ s)]
          refine mul_le_mul_of_nonneg_left ?_ hB0
          have h1n : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
          have h3n : (3 : ℝ) / (n : ℝ) = 1 / (n : ℝ) + 1 / (n : ℝ) + 1 / (n : ℝ) := by ring
          have hd_eq : (d : ℝ) * (1 / (2 * Real.sqrt (n : ℝ))) = (d : ℝ) / (2 * Real.sqrt (n : ℝ)) := by ring
          linarith
    exact ⟨d1B, tensorBernsteinPoly deg2 c2 x, hd1B,
      hasDerivAt_tensorBernsteinPoly deg1 s hs2 c1 x, hmain, hmain.trans hcoarse⟩

end TensorBernstein

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
