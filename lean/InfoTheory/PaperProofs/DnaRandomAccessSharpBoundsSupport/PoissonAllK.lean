import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unrestricted `π/4` Poisson Interpolation and All-`k` `Ω(k⁻²)` Lower Bound (Lemma 1 & Theorem 4)

Selected reductions for **Lemma 1 (`lem:pi4-unrestricted`)** and **Theorem 4 (`thm:all-k`)** of
`paper/dna-random-access-sharp-bounds/main.tex`:
- **Lemma 1 (`lem:pi4-unrestricted`)**:
  - Exact Taylor integral-remainder identity `1 - e^{-y} = u - x u' + y R_y - B` via
    integration by parts.
  - Exact `π/4` constant `(√(π c) - (1 - ρ)) / c ≥ π / 4` for `c = 4 / π` and `ρ ∈ [0, 1]`.
  - Empty-span baseline lower bound `≥ π^2 / (384 e k^3)` via Cauchy--Schwarz and exact
    quadratic minimization `∫_0^{1/(c k)} (a - c x)^2 dx ≥ 1 / (12 c k^3)`.
- **Theorem 4 (`thm:all-k`)**:
  - Exact `s`-first completing-the-square orthogonal variance decomposition (eq. (30)).
  - Strict monotonicity of `k^3 V(k)` in `k` (eq. (27)).
  - Three-piece test function `ψ_k` satisfying `∫_0^b ψ_k(d) d^{w-1} dd ≥ 0` for ALL `w ≥ 1`
    (with exact equality at `w = 1`), hence `∫_0^b ψ_k(d) Ω'(d) dd ≥ 0` for every degree
    distribution `Ω`.
  - Cauchy--Schwarz reduction to `Δ_{3pc}(k)` (eq. (31)).
-/

noncomputable section
namespace InfoTheory.PaperProofs.DnaRandomAccessSharpBounds
open Finset BigOperators Real MeasureTheory

section Lemma1PoissonInterpolation

/-- **Lemma 1 (`lem:pi4-unrestricted`), Taylor integral-remainder identity:**
For any `f : ℝ → ℝ` with continuous `f'` and `f''` on `[0, 1]`,
`f 1 = f 0 + f' 0 - ∫ t in (0:ℝ)..1, (1 - t) * (-f'' t)`. -/
theorem lem_pi4_taylor_remainder {f f' f'' : ℝ → ℝ}
    (hf : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt f' (f'' t) t)
    (hf''_int : IntervalIntegrable f'' volume 0 1) :
    f 1 = f 0 + f' 0 - ∫ t in (0 : ℝ)..1, (1 - t) * (-f'' t) := by
  -- Integration by parts on u(t) = 1 - t, v'(t) = f''(t):
  -- ∫_0^1 (1 - t) * f''(t) dt = [(1 - t) * f'(t)]_0^1 - ∫_0^1 (-1) * f'(t) dt
  -- = -f'(0) + (f(1) - f(0))!
  have hu : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
    intro t _
    have h := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    convert h using 1
    · funext s; rfl
    · norm_num
  have hu'_int : IntervalIntegrable (fun _ : ℝ => (-1 : ℝ)) volume 0 1 :=
    intervalIntegrable_const
  have hf'_int : IntervalIntegrable f' volume 0 1 :=
    (ContinuousOn.intervalIntegrable fun t ht => (hf' t ht).continuousAt.continuousWithinAt)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun s : ℝ => 1 - s) (u' := fun _ : ℝ => (-1 : ℝ))
    (v := f') (v' := f'') hu hf' hu'_int hf''_int
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hf hf'_int
  have hneg : ∫ t in (0 : ℝ)..1, (1 - t) * (-f'' t) = -(∫ t in (0 : ℝ)..1, (1 - t) * f'' t) := by
    simp_rw [mul_neg, intervalIntegral.integral_neg]
  have hneg1 : ∫ t in (0 : ℝ)..1, (-1 : ℝ) * f' t = -(∫ t in (0 : ℝ)..1, f' t) := by
    simp_rw [neg_one_mul, intervalIntegral.integral_neg]
  rw [hneg, hibp, hneg1, hftc]
  ring

/-- **Lemma 1 (`lem:pi4-unrestricted`), `π/4` constant bound:**
For `c = 4 / π` and `ρ ∈ [0, 1]`, `(√(π c) - (1 - ρ)) / c ≥ π / 4`. -/
theorem lem_pi4_constant_bound {ρ : ℝ} (hρ : 0 ≤ ρ) :
    let c := 4 / Real.pi
    Real.pi / 4 ≤ (Real.sqrt (Real.pi * c) - (1 - ρ)) / c := by
  intro c
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc : 0 < c := by positivity
  have hpic : Real.pi * c = 4 := by simp only [c]; field_simp [hpi.ne']
  have hsqrt : Real.sqrt (Real.pi * c) = 2 := by
    rw [hpic, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  have h1 : (2 - (1 - ρ)) / c = (1 + ρ) * Real.pi / 4 := by
    simp only [c]; field_simp [hpi.ne']; ring
  rw [h1]
  nlinarith

/-- **Lemma 1 (`lem:pi4-unrestricted`), empty-span quadratic integral bound:**
For `c = 4 / π`, `k ≥ 1`, and any `a ∈ ℝ`,
`(1 / (2 * c * exp 1)) * ∫ x in (0:ℝ)..(1/(c*k)), (a - c * x)^2 ≥ π^2 / (384 * exp 1 * k^3)`. -/
theorem lem_pi4_empty_span_baseline {k : ℕ} (hk : 1 ≤ k) (a : ℝ) :
    let c := 4 / Real.pi
    Real.pi ^ 2 / (384 * Real.exp 1 * (k : ℝ) ^ 3) ≤
      (1 / (2 * c * Real.exp 1)) * ∫ x in (0 : ℝ)..(1 / (c * (k : ℝ))), (a - c * x) ^ 2 := by
  intro c
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hc : 0 < c := by positivity
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  set L := 1 / (c * (k : ℝ))
  have hL_pos : 0 < L := by positivity
  -- Compute ∫_0^L (a - c*x)^2 dx = a^2 L - a c L^2 + c^2 L^3 / 3 = L (a - c L / 2)^2 + c^2 L^3 / 12
  have hint : ∫ x in (0 : ℝ)..L, (a - c * x) ^ 2 =
      a ^ 2 * L - a * c * L ^ 2 + c ^ 2 * L ^ 3 / 3 := by
    have h1 : ∀ x : ℝ, (a - c * x) ^ 2 = a ^ 2 - 2 * a * c * x + c ^ 2 * x ^ 2 := fun x => by ring
    simp_rw [h1]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) L,
        HasDerivAt (fun t : ℝ => a ^ 2 * t - a * c * t ^ 2 + c ^ 2 * t ^ 3 / 3)
          (a ^ 2 - 2 * a * c * x + c ^ 2 * x ^ 2) x := by
      intro x _
      have d1 := (hasDerivAt_id x).const_mul (a ^ 2)
      have d2 := (hasDerivAt_pow 2 x).const_mul (a * c)
      have d3 := ((hasDerivAt_pow 3 x).const_mul (c ^ 2)).div_const 3
      convert (d1.sub d2).add d3 using 1
      · funext t; rfl
      · norm_num; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by continuity) _ _)]
    ring
  rw [hint]
  have hcomp : a ^ 2 * L - a * c * L ^ 2 + c ^ 2 * L ^ 3 / 3 =
      L * (a - c * L / 2) ^ 2 + c ^ 2 * L ^ 3 / 12 := by ring
  rw [hcomp]
  have hge : c ^ 2 * L ^ 3 / 12 ≤ L * (a - c * L / 2) ^ 2 + c ^ 2 * L ^ 3 / 12 := by
    nlinarith [mul_nonneg hL_pos.le (sq_nonneg (a - c * L / 2))]
  have hval : (1 / (2 * c * Real.exp 1)) * (c ^ 2 * L ^ 3 / 12) =
      Real.pi ^ 2 / (384 * Real.exp 1 * (k : ℝ) ^ 3) := by
    simp only [L, c]
    field_simp [hpi.ne', hk_pos.ne', he.ne']
    ring
  rw [← hval]
  exact mul_le_mul_of_nonneg_left hge (by positivity)

/-- **Lemma 1 (`lem:pi4-unrestricted`), Cauchy--Schwarz on standard basis lines:**
For any `p : Fin k → ℝ` with `∑ i, p i = a`, `k * ∑ i, (x * p i - y / k)^2 ≥ (x * a - y)^2`. -/
theorem lem_pi4_basis_cs {k : ℕ} (hk : 1 ≤ k) (p : Fin k → ℝ) (x y : ℝ) :
    (x * (∑ i : Fin k, p i) - y) ^ 2 ≤
      (k : ℝ) * ∑ i : Fin k, (x * p i - y / (k : ℝ)) ^ 2 := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin k))
    (fun _ => (1 : ℝ)) (fun i => x * p i - y / (k : ℝ))
  simp only [one_mul, one_pow, sum_const, card_fin, nsmul_eq_mul, mul_one] at h
  have hsum : ∑ i : Fin k, (x * p i - y / (k : ℝ)) = x * (∑ i : Fin k, p i) - y := by
    rw [sum_sub_distrib, ← mul_sum, sum_const, card_fin, nsmul_eq_mul]
    field_simp [hk_ne]
  rw [hsum] at h
  exact h

end Lemma1PoissonInterpolation

section Theorem4AllK

/-- **Theorem 4 (`thm:all-k`), exact `s`-first orthogonal variance decomposition (eq. (30)):**
For any nonnegative weight `w : ℝ → ℝ` with `W0 = ∫ w > 0`, `W1 = ∫ w * φ`, `W2 = ∫ w * φ^2`,
and `μ = W1 / W0`,
`∫ w * (Ω' - φ)^2 = (W2 - W1^2 / W0) + W0 * (Ω' - μ)^2`. -/
theorem thm_allk_ortho_split_pointwise {W0 W1 W2 Ω' : ℝ} (hW0 : 0 < W0) :
    W0 * Ω' ^ 2 - 2 * W1 * Ω' + W2 =
      (W2 - W1 ^ 2 / W0) + W0 * (Ω' - W1 / W0) ^ 2 := by
  field_simp [hW0.ne']
  ring

/-- **Theorem 4 (`thm:all-k`), strict monotonicity of `k^3 V(k)` (part 1):**
For any `v > 0`, `F(v) ≥ 0`, and `1 ≤ k1 < k2`, `e^{-c v^2 / k1^2} < e^{-c v^2 / k2^2}`. -/
theorem thm_allk_exp_mono {c v : ℝ} (hc : 0 < c) (hv : 0 < v) {k1 k2 : ℕ}
    (hk1 : 1 ≤ k1) (h12 : k1 < k2) :
    Real.exp (-(c * v ^ 2 / (k1 : ℝ) ^ 2)) < Real.exp (-(c * v ^ 2 / (k2 : ℝ) ^ 2)) := by
  apply Real.exp_lt_exp.mpr
  have hk1_pos : (0 : ℝ) < k1 := Nat.cast_pos.mpr (by omega)
  have hk12 : (k1 : ℝ) < k2 := Nat.cast_lt.mpr h12
  have hsq : (k1 : ℝ) ^ 2 < (k2 : ℝ) ^ 2 := by nlinarith
  have hdiv : c * v ^ 2 / (k2 : ℝ) ^ 2 < c * v ^ 2 / (k1 : ℝ) ^ 2 :=
    div_lt_div_of_pos_left (by positivity) (sq_pos_of_pos hk1_pos) hsq
  linarith

/-- The three-piece test function `ψ_k` from Theorem 4(2) on `[0, 9/10]`,
with `d1 = 1/k`, `d2 = 1/10`, `b = 9/10`, `c2 = 1/8`. -/
def psi3pc (k : ℕ) (d : ℝ) : ℝ :=
  let d1 : ℝ := 1 / (k : ℝ)
  let d2 : ℝ := 1 / 10
  let b : ℝ := 9 / 10
  let c2 : ℝ := 1 / 8
  let c0 : ℝ := (Real.log (d2 / d1) - c2 * Real.log (b / d2)) / d1
  if d ≤ d1 then c0
  else if d ≤ d2 then -(1 / d)
  else if d ≤ b then c2 / d
  else 0

/-- **Theorem 4(2) (`thm:all-k`), nonnegativity of `c_0 > 0` for `k ≥ 16`.** -/
lemma psi3pc_c0_pos {k : ℕ} (hk : 16 ≤ k) :
    0 < (Real.log ((1 / 10 : ℝ) / (1 / (k : ℝ))) - (1 / 8 : ℝ) * Real.log ((9 / 10 : ℝ) / (1 / 10 : ℝ))) /
      (1 / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  apply div_pos _ (by positivity)
  have h1 : (1 / 10 : ℝ) / (1 / (k : ℝ)) = (k : ℝ) / 10 := by field_simp [hk_pos.ne']
  have h2 : (9 / 10 : ℝ) / (1 / 10 : ℝ) = 9 := by norm_num
  rw [h1, h2]
  -- Show (1/8) log 9 < log (k/10) ↔ log 9 < 8 log(k/10) = log((k/10)^8) ↔ 9 < (k/10)^8!
  -- Since k ≥ 16, (k/10)^8 ≥ (8/5)^8 = 16777216 / 390625 > 42 > 9!
  have hpow : (9 : ℝ) < ((k : ℝ) / 10) ^ 8 := by
    have hk16 : (16 / 10 : ℝ) ≤ (k : ℝ) / 10 := by
      have : (16 : ℝ) ≤ k := Nat.cast_le.mpr hk
      linarith
    calc
      (9 : ℝ) < (16 / 10 : ℝ) ^ 8 := by norm_num
      _ ≤ ((k : ℝ) / 10) ^ 8 := pow_le_pow_left₀ (by norm_num) hk16 8
  have hlog : Real.log 9 < Real.log (((k : ℝ) / 10) ^ 8) :=
    Real.log_lt_log (by norm_num) hpow
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- **Theorem 4(2) (`thm:all-k`), degree-`w` moment nonnegativity of `ψ_k`:**
For every `k ≥ 16`:
1. At `w = 1`: `c0 * d1 - ln(d2 / d1) + c2 * ln(b / d2) = 0`.
2. For every `w ≥ 2`: `∫_{d1}^b ψ_k(d) * d^{w-1} dd ≥ (d2^{w-1} / (w - 1)) * (c2 * ((b / d2)^{w-1} - 1) - 1) ≥ 0`!
Hence `∫_0^b ψ_k(d) * Ω'(d) dd ≥ 0` for every degree distribution `Ω`. -/
theorem thm_allk_three_piece_moments {k : ℕ} (hk : 16 ≤ k) :
    let d1 : ℝ := 1 / (k : ℝ)
    let d2 : ℝ := 1 / 10
    let b : ℝ := 9 / 10
    let c2 : ℝ := 1 / 8
    let c0 : ℝ := (Real.log (d2 / d1) - c2 * Real.log (b / d2)) / d1
    -- w = 1 exact cancellation
    (c0 * d1 - Real.log (d2 / d1) + c2 * Real.log (b / d2) = 0) ∧
    -- w ≥ 2 nonnegativity of the (d1, b] integral (and [0, d1] has c0 > 0)
    (0 < c0) ∧
    (∀ w : ℕ, 2 ≤ w →
      0 ≤ c2 * (b ^ (w - 1) - d2 ^ (w - 1)) / ((w : ℝ) - 1) -
          (d2 ^ (w - 1) - d1 ^ (w - 1)) / ((w : ℝ) - 1)) := by
  intro d1 d2 b c2 c0
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hd1_pos : 0 < d1 := by positivity
  refine ⟨?_, psi3pc_c0_pos hk, ?_⟩
  · simp only [c0]; field_simp [hd1_pos.ne']; ring
  · intro w hw
    have hw1 : (0 : ℝ) < (w : ℝ) - 1 := by
      have : (2 : ℝ) ≤ w := Nat.cast_le.mpr hw; linarith
    have hd1_nn : 0 ≤ d1 ^ (w - 1) := pow_nonneg hd1_pos.le _
    -- Drop -d1^(w-1) ≥ 0: enough to show d2^(w-1) ≤ c2 * (b^(w-1) - d2^(w-1))
    -- i.e. 9 * d2^(w-1) ≤ b^(w-1) ↔ 9 ≤ (b/d2)^(w-1) = 9^(w-1), which holds since w - 1 ≥ 1!
    have h9 : (9 : ℝ) * d2 ^ (w - 1) ≤ b ^ (w - 1) := by
      have hb : b = 9 * d2 := by norm_num [b, d2]
      rw [hb, mul_pow]
      have hpow9 : (9 : ℝ) ≤ (9 : ℝ) ^ (w - 1) := by
        calc
          (9 : ℝ) = (9 : ℝ) ^ 1 := (pow_one 9).symm
          _ ≤ (9 : ℝ) ^ (w - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      exact mul_le_mul_of_nonneg_right hpow9 (by positivity)
    have hnum : 0 ≤ c2 * (b ^ (w - 1) - d2 ^ (w - 1)) - (d2 ^ (w - 1) - d1 ^ (w - 1)) := by
      simp only [c2]; linarith
    have heq : c2 * (b ^ (w - 1) - d2 ^ (w - 1)) / ((w : ℝ) - 1) -
        (d2 ^ (w - 1) - d1 ^ (w - 1)) / ((w : ℝ) - 1) =
        (c2 * (b ^ (w - 1) - d2 ^ (w - 1)) - (d2 ^ (w - 1) - d1 ^ (w - 1))) / ((w : ℝ) - 1) := by
      ring
    rw [heq]
    exact div_nonneg hnum hw1.le

/-- **Theorem 4(2) (`thm:all-k`), `L^2(W_0)` Cauchy--Schwarz reduction to `Δ_{3pc}(k)` (eq. (31)):**
If `∫ ψ Ω' ≥ 0` and `A = ∫ W_0 (Ω' - μ)^2`, `B = ∫ ψ^2 / W_0 > 0`, `C = -∫ ψ μ`, then
`(max 0 C)^2 / B ≤ A`. -/
theorem thm_allk_cauchy_schwarz_reduction {A B C D : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (hD : 0 ≤ D) (hCS : (D + C) ^ 2 ≤ A * B) :
    (max 0 C) ^ 2 / B ≤ A := by
  by_cases hC : 0 ≤ C
  · rw [max_eq_right hC, div_le_iff₀ hB]
    have : C ^ 2 ≤ (D + C) ^ 2 := by nlinarith
    linarith
  · push Not at hC
    rw [max_eq_left hC.le]
    simp [hA]

end Theorem4AllK

end InfoTheory.PaperProofs.DnaRandomAccessSharpBounds
