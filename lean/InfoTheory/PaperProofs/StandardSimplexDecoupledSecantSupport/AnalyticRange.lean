import InfoTheory.PaperProofs.StandardSimplexDecoupledSecantSupport.RadialConvexity

/-!
# Theorem 2 (`thm:hand`): Purely Analytic Proof of the Radial Quadratic Inequality on `(0, 1/5]`

This module formalizes Theorem 2 (`thm:hand`): for every `ρ ∈ (0, 1/5]` and every bounded
measurable function `f : ℝ → ℝ` satisfying the Gaussian balance condition
`∫ x in Ioi 0, f x * exp (ρ² x²) * (2 * x * exp (-x²)) = 0`, the radial quadratic inequality
`(eq:radial-goal)` holds:
```
∑' k : ℕ, max (tauCoeff k) 0 * ((2 * ρ)^k / k!) * (∫ x in Ioi 0, x^k * f x * (2 * x * exp (-x²)))²
  ≤ ∫ x in Ioi 0, radialDiagWeight ρ x * (f x)² * (2 * x * exp (-x²)).
```
The proof follows Section III of the paper verbatim via the three analytic mode bounds
`S_0(ρ) ≤ 0.0239`, `S_1(ρ) ≤ 5(π - 2)/(11π) < 0.1652`, and `S_{≥ 2}(ρ) ≤ 0.7717`,
summing to `< 0.9608 < 1`.
-/

namespace InfoTheory.PaperProofs.StandardSimplexDecoupledSecant

open Real Set MeasureTheory Filter
open scoped BigOperators Topology

/-! ### Section 1: Elementary Gaussian Integrals on `(0, ∞)` -/

/-- `∫_0^∞ e^{-a x²} dx = √π / (2 √a)` for `a > 0`. -/
theorem integral_exp_neg_mul_sq_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ x in Ioi (0 : ℝ), exp (-a * x ^ 2) = sqrt π / (2 * sqrt a) := by
  rw [integral_gaussian_Ioi a, Real.sqrt_div pi_pos.le]
  ring

/-- `∫_0^∞ x e^{-a x²} dx = 1 / (2 a)` for `a > 0`. -/
theorem integral_mul_exp_neg_mul_sq_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ x in Ioi (0 : ℝ), x * exp (-a * x ^ 2) = 1 / (2 * a) := by
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => -exp (-a * t ^ 2) / (2 * a)) (x * exp (-a * x ^ 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -a * t ^ 2) (-2 * a * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul (-a) using 1; ring
    have hd := (h1.exp.neg).div_const (2 * a)
    exact hd.congr_deriv (by field_simp [ha.ne'])
  have hlim : Tendsto (fun t : ℝ => -exp (-a * t ^ 2) / (2 * a)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -a * t ^ 2) atTop atBot := by
      have hsq : Tendsto (fun t : ℝ => t ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) hsq
    have h2 : Tendsto (fun t : ℝ => exp (-a * t ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa using (h2.neg.div_const (2 * a))
  have hint : IntegrableOn (fun x : ℝ => x * exp (-a * x ^ 2)) (Ioi 0) volume :=
    (integrable_mul_exp_neg_mul_sq ha).integrableOn
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, exp_zero, zero_sub] at hftc
  rw [hftc]; ring

/-- Helper: integrability of `x ↦ x ^ m * exp (-a * x ^ 2)` on `(0, ∞)` for any `m : ℕ` and `a > 0`. -/
theorem integrableOn_pow_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) (m : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ m * exp (-a * x ^ 2)) (Ioi 0) volume := by
  have h := integrable_rpow_mul_exp_neg_mul_sq ha (s := (m : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have heq : (fun x : ℝ => x ^ m * exp (-a * x ^ 2)) =
      fun x => x ^ (m : ℝ) * exp (-a * x ^ 2) := by
    ext x; rw [Real.rpow_natCast]
  rw [heq]; exact h.integrableOn

/-- Even Gaussian moments `∫_0^∞ x^{2k} e^{-x²} dx = √π * (2k)! / (2^{2k+1} * k!)`. -/
theorem integral_pow_two_mul_exp_neg_sq_Ioi (k : ℕ) :
    ∫ x in Ioi (0 : ℝ), x ^ (2 * k) * exp (-x ^ 2) =
      sqrt π * ((2 * k).factorial : ℝ) / ((2 : ℝ) ^ (2 * k + 1) * (k.factorial : ℝ)) := by
  induction k with
  | zero =>
    simp only [mul_zero, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
    have h := integral_exp_neg_mul_sq_Ioi (a := (1 : ℝ)) zero_lt_one
    simpa using h
  | succ k ih =>
    have hint_k : IntegrableOn (fun x : ℝ => x ^ (2 * k) * exp (-x ^ 2)) (Ioi 0) volume := by
      simpa using integrableOn_pow_mul_exp_neg_mul_sq zero_lt_one (2 * k)
    have hint_succ : IntegrableOn (fun x : ℝ => x ^ (2 * (k + 1)) * exp (-x ^ 2)) (Ioi 0) volume := by
      simpa using integrableOn_pow_mul_exp_neg_mul_sq zero_lt_one (2 * (k + 1))
    -- Differentiate `F(x) = -(1/2) x^{2k+1} e^{-x²}`:
    -- `F'(x) = x^{2k+2} e^{-x²} - ((2k+1)/2) x^{2k} e^{-x²}`!
    have hderiv : ∀ x ∈ Ici (0 : ℝ),
        HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * t ^ (2 * k + 1) * exp (-t ^ 2))
          (x ^ (2 * (k + 1)) * exp (-x ^ 2) - ((2 * k + 1 : ℝ) / 2) * (x ^ (2 * k) * exp (-x ^ 2))) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * t ^ (2 * k + 1))
          (-(1 / 2 : ℝ) * ((2 * k + 1 : ℝ) * x ^ (2 * k))) x := by
        have := (hasDerivAt_pow (2 * k + 1) x).const_mul (-(1 / 2 : ℝ))
        simpa [Nat.cast_add, Nat.cast_mul] using this
      have h2 : HasDerivAt (fun t : ℝ => exp (-t ^ 2)) ((-2 * x) * exp (-x ^ 2)) x := by
        have hsq : HasDerivAt (fun t : ℝ => -t ^ 2) (-2 * x) x := by
          convert (hasDerivAt_pow 2 x).neg using 1; ring
        convert hsq.exp using 1; ring
      convert h1.fun_mul h2 using 1
      have hp : x ^ (2 * (k + 1)) = x ^ (2 * k + 1) * x := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]
      rw [hp]; ring
    have hlim : Tendsto (fun t : ℝ => -(1 / 2 : ℝ) * t ^ (2 * k + 1) * exp (-t ^ 2)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ => t ^ (2 * k + 1) * exp (-t ^ 2)) atTop (𝓝 0) := by
        have hpow := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * k + 1)
        -- For `t ≥ 1`, `t² ≥ t`, so `0 ≤ t^{2k+1} e^{-t²} ≤ t^{2k+1} e^{-t} → 0`:
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow ?_ ?_
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
          positivity
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
          apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) (by positivity)
      have h1 := h0.const_mul (-(1 / 2 : ℝ))
      simpa [mul_assoc] using h1
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      (hint_succ.sub (hint_k.const_mul _)) hlim
    simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, zero_mul, sub_zero] at hftc
    rw [integral_sub hint_succ (hint_k.const_mul _), integral_const_mul] at hftc
    have hstep : ∫ x in Ioi (0 : ℝ), x ^ (2 * (k + 1)) * exp (-x ^ 2) =
        ((2 * k + 1 : ℝ) / 2) * ∫ x in Ioi (0 : ℝ), x ^ (2 * k) * exp (-x ^ 2) := by linarith
    rw [hstep, ih]
    have hfac1 : ((2 * (k + 1)).factorial : ℝ) =
        (2 * (k + 1) : ℝ) * ((2 * k + 1 : ℝ) * ((2 * k).factorial : ℝ)) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hfac2 : ((k + 1).factorial : ℝ) = ((k + 1 : ℝ)) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hpow2 : (2 : ℝ) ^ (2 * (k + 1) + 1) = 4 * (2 : ℝ) ^ (2 * k + 1) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]; ring
    rw [hfac1, hfac2, hpow2]
    have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1_ne : (k + 1 : ℝ) ≠ 0 := by positivity
    have h2_ne : (2 : ℝ) ^ (2 * k + 1) ≠ 0 := by positivity
    field_simp [hk_ne, hk1_ne, h2_ne]; ring

/-- Central binomial ratio bound `(2k)! / (2^{2k} (k!)²) ≤ 3/8` for all `k ≥ 2`. -/
theorem central_binom_ratio_le {k : ℕ} (hk : 2 ≤ k) :
    ((2 * k).factorial : ℝ) / ((2 : ℝ) ^ (2 * k) * ((k.factorial : ℝ) ^ 2)) ≤ 3 / 8 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ k hk ih =>
    have hfac1 : ((2 * (k + 1)).factorial : ℝ) =
        (2 * (k + 1) : ℝ) * ((2 * k + 1 : ℝ) * ((2 * k).factorial : ℝ)) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hfac2 : ((k + 1).factorial : ℝ) = (k + 1 : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hpow2 : (2 : ℝ) ^ (2 * (k + 1)) = 4 * (2 : ℝ) ^ (2 * k) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
    rw [hfac1, hfac2, hpow2]
    have hstep :
        (2 * (k + 1) : ℝ) * ((2 * k + 1 : ℝ) * ((2 * k).factorial : ℝ)) /
          (4 * (2 : ℝ) ^ (2 * k) * (((k + 1 : ℝ) * (k.factorial : ℝ)) ^ 2)) =
        ((2 * k + 1 : ℝ) / (2 * (k + 1) : ℝ)) *
          (((2 * k).factorial : ℝ) / ((2 : ℝ) ^ (2 * k) * ((k.factorial : ℝ) ^ 2))) := by
      have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk1_ne : (k + 1 : ℝ) ≠ 0 := by positivity
      have h2_ne : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
      field_simp [hk_ne, hk1_ne, h2_ne]; ring
    rw [hstep]
    have hratio : (2 * k + 1 : ℝ) / (2 * (k + 1) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hnn : 0 ≤ ((2 * k).factorial : ℝ) / ((2 : ℝ) ^ (2 * k) * ((k.factorial : ℝ) ^ 2)) := by
      positivity
    nlinarith

/-! ### Section 2: Numerical Mode Bounds `S_0(ρ)`, `S_1(ρ)`, `S_{≥ 2}(ρ)` on `(0, 1/5]` -/

theorem wCoeff_one_gt : (13931 / 100000 : ℝ) < wCoeff 1 := by
  rw [wCoeff_one]
  have hpi_hi : π < (31416 / 10000 : ℝ) := by linarith [pi_lt_d4]
  have hsq : π ^ 2 < (31416 / 10000 : ℝ) ^ 2 := sq_lt_sq' (by linarith [pi_pos]) hpi_hi
  have h1 : 11 / (8 * (31416 / 10000 : ℝ) ^ 2) < 11 / (8 * π ^ 2) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
  linarith

/-- Mode `k = 0` bound: for `ρ ∈ (0, 1/5]`,
`1 / (2 W_1 ρ) * (1 / √(1 - 2ρ²) - 2 / √(1 - ρ²) + 1) ≤ 251 / 10000`. -/
theorem mode0_coeff_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 5) :
    (1 / (2 * wCoeff 1 * ρ)) * (1 / sqrt (1 - 2 * ρ ^ 2) - 2 / sqrt (1 - ρ ^ 2) + 1) ≤
      251 / 10000 := by
  set r := ρ ^ 2
  have hr0 : 0 < r := sq_pos_of_pos hρ0
  have hr1 : r ≤ 1 / 25 := by dsimp only [r]; nlinarith
  have h1m2r : 0 < 1 - 2 * r := by linarith
  have h1mr : 0 < 1 - r := by linarith
  -- Lower bound `1 + r/2 + (3/8) r² ≤ 1 / √(1 - r)`:
  have hlo : 1 + r / 2 + (3 / 8 : ℝ) * r ^ 2 ≤ 1 / sqrt (1 - r) := by
    rw [le_div_iff₀ (sqrt_pos.mpr h1mr)]
    have hsq_le : ((1 + r / 2 + (3 / 8 : ℝ) * r ^ 2) * sqrt (1 - r)) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, sq_sqrt h1mr.le]
      nlinarith [sq_nonneg r, pow_nonneg hr0.le 3, pow_nonneg hr0.le 4]
    nlinarith [mul_nonneg (by positivity : 0 ≤ 1 + r / 2 + (3 / 8 : ℝ) * r ^ 2) (sqrt_nonneg (1 - r))]
  -- Upper bound `1 / √(1 - 2r) ≤ 1 + r + (3/2) r² + 3 r³`:
  have hhi : 1 / sqrt (1 - 2 * r) ≤ 1 + r + (3 / 2 : ℝ) * r ^ 2 + 3 * r ^ 3 := by
    rw [div_le_iff₀ (sqrt_pos.mpr h1m2r)]
    have hsq_ge : 1 ^ 2 ≤ ((1 + r + (3 / 2 : ℝ) * r ^ 2 + 3 * r ^ 3) * sqrt (1 - 2 * r)) ^ 2 := by
      rw [mul_pow, sq_sqrt h1m2r.le]
      have hpoly : (1 + r + (3 / 2 : ℝ) * r ^ 2 + 3 * r ^ 3) ^ 2 * (1 - 2 * r) - 1 =
          r ^ 3 * (1 - (39 / 4 : ℝ) * r - (15 / 2 : ℝ) * r ^ 2 - 9 * r ^ 3 - 18 * r ^ 4) := by ring
      have hfac : 0 ≤ 1 - (39 / 4 : ℝ) * r - (15 / 2 : ℝ) * r ^ 2 - 9 * r ^ 3 - 18 * r ^ 4 := by
        have hr2 : r ^ 2 ≤ (1 / 25 : ℝ) ^ 2 := by nlinarith
        have hr3 : r ^ 3 ≤ (1 / 25 : ℝ) ^ 3 := by nlinarith
        have hr4 : r ^ 4 ≤ (1 / 25 : ℝ) ^ 4 := by nlinarith
        linarith
      have hnn_diff : 0 ≤ (1 + r + (3 / 2 : ℝ) * r ^ 2 + 3 * r ^ 3) ^ 2 * (1 - 2 * r) - 1 := by
        rw [hpoly]; exact mul_nonneg (pow_nonneg hr0.le 3) hfac
      linarith
    nlinarith [mul_nonneg (by positivity : 0 ≤ 1 + r + (3 / 2 : ℝ) * r ^ 2 + 3 * r ^ 3) (sqrt_nonneg (1 - 2 * r))]
  have hnum : 1 / sqrt (1 - 2 * r) - 2 / sqrt (1 - r) + 1 ≤ (87 / 100 : ℝ) * r ^ 2 := by
    have h2div : 2 / sqrt (1 - r) = 2 * (1 / sqrt (1 - r)) := by ring
    rw [h2div]
    nlinarith [sq_nonneg r]
  have hW1 : (13931 / 100000 : ℝ) < wCoeff 1 := wCoeff_one_gt
  have hden : 0 < 2 * wCoeff 1 * ρ := by positivity
  rw [one_div_mul_eq_div, div_le_iff₀ hden]
  have hr_cube : r ^ 2 ≤ (1 / 125 : ℝ) * ρ := by dsimp only [r]; nlinarith [sq_nonneg ρ]
  nlinarith

/-- Mode `k = 1` bound: for `ρ ∈ (0, 1/5]`,
`(2 τ_1 / W_1) * (1/4 - 1 / (π (1 - ρ²)) + 1 / (2 π √(1 - 2 ρ²))) ≤ 1652 / 10000`. -/
theorem mode1_coeff_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 5) :
    (2 * tauCoeff 1 / wCoeff 1) * (1 / 4 - 1 / (π * (1 - ρ ^ 2)) + 1 / (2 * π * sqrt (1 - 2 * ρ ^ 2))) ≤
      1652 / 10000 := by
  set r := ρ ^ 2
  have hr0 : 0 < r := sq_pos_of_pos hρ0
  have hr1 : r ≤ 1 / 25 := by dsimp only [r]; nlinarith
  have h1m2r : 0 < 1 - 2 * r := by linarith
  have h1mr : 0 < 1 - r := by linarith
  -- Key inequality: `1 / (2 √(1 - 2r)) - 1 / (1 - r) ≤ -1/2`:
  have hg : 1 / (2 * sqrt (1 - 2 * r)) - 1 / (1 - r) ≤ -(1 / 2 : ℝ) := by
    have hkey : 1 - r ≤ (1 + r) * sqrt (1 - 2 * r) := by
      have hsq : (1 - r) ^ 2 ≤ ((1 + r) * sqrt (1 - 2 * r)) ^ 2 := by
        rw [mul_pow, sq_sqrt h1m2r.le]
        nlinarith [sq_nonneg r]
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + r) (sqrt_nonneg (1 - 2 * r))]
    have h1 : 1 / (2 * sqrt (1 - 2 * r)) ≤ (1 + r) / (2 * (1 - r)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2 : (1 + r) / (2 * (1 - r)) - 1 / (1 - r) = -(1 / 2 : ℝ) := by
      field_simp [h1mr.ne']; ring
    linarith
  have hpi_pos : 0 < π := pi_pos
  have hratio : 2 * tauCoeff 1 / wCoeff 1 = 20 / 11 := by
    rw [tauCoeff_one, wCoeff_one]; field_simp [pi_ne_zero]; ring
  rw [hratio]
  have hinner : 1 / 4 - 1 / (π * (1 - r)) + 1 / (2 * π * sqrt (1 - 2 * r)) ≤ 1 / 4 - 1 / (2 * π) := by
    have hrew : -(1 / (π * (1 - r))) + 1 / (2 * π * sqrt (1 - 2 * r)) =
        (1 / π) * (1 / (2 * sqrt (1 - 2 * r)) - 1 / (1 - r)) := by
      field_simp [pi_ne_zero, h1mr.ne', (sqrt_pos.mpr h1m2r).ne']; ring
    have hmul : (1 / π) * (1 / (2 * sqrt (1 - 2 * r)) - 1 / (1 - r)) ≤ (1 / π) * (-(1 / 2)) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    have hneg : (1 / π) * (-(1 / 2 : ℝ)) = -(1 / (2 * π)) := by ring
    linarith
  have hpi_hi : π < (31416 / 10000 : ℝ) := by linarith [pi_lt_d4]
  have h2pi : 1 / (2 * (31416 / 10000 : ℝ)) < 1 / (2 * π) :=
    div_lt_div_of_pos_left one_pos (by positivity) (by linarith)
  linarith

/-- Mode `k ≥ 2` geometric bound: for `ρ ∈ (0, 1/5]`,
`(43/100) * 3 * ρ / (4 * W_1 * (1 - 2 ρ)) ≤ 7717 / 10000`. -/
theorem modege2_coeff_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 5) :
    (43 / 100 : ℝ) * 3 * ρ / (4 * wCoeff 1 * (1 - 2 * ρ)) ≤ 7717 / 10000 := by
  have hW1 : (13931 / 100000 : ℝ) < wCoeff 1 := wCoeff_one_gt
  have hden : 0 < 4 * wCoeff 1 * (1 - 2 * ρ) := by nlinarith
  rw [div_le_iff₀ hden]
  have h1 : (43 / 100 : ℝ) * 3 * ρ ≤ (43 / 100 : ℝ) * 3 * (1 / 5) := by linarith
  have h2 : (13931 / 100000 : ℝ) * (3 / 5 : ℝ) ≤ wCoeff 1 * (1 - 2 * ρ) := by nlinarith
  linarith

/-! ### Section 3: Theorem 2 (`thm:hand`) — Full Radial Quadratic Inequality on `(0, 1/5]` -/

/-- Cauchy-Schwarz helper on `(0, ∞)` with linear diagonal weight `2 √π W_1 ρ x`:
if `f` is bounded measurable and `g` is measurable with `∫_0^∞ g(x)² e^{-x²} dx < ∞`, then
`(∫_0^∞ g(x) f(x) (2 x e^{-x²}) dx)² ≤ (∫_0^∞ (2 √π W_1 ρ x) f(x)² (2 x e^{-x²}) dx) * ((1 / (√π W_1 ρ)) ∫_0^∞ g(x)² e^{-x²} dx)`. -/
private lemma radial_cauchy_schwarz_linear {ρ : ℝ} (hρ0 : 0 < ρ) {f g : ℝ → ℝ}
    (hf_int : IntegrableOn (fun x => (2 * sqrt π * wCoeff 1 * ρ * x) * (f x) ^ 2 * (2 * x * exp (-x ^ 2))) (Ioi 0) volume)
    (hgf_int : IntegrableOn (fun x => g x * f x * (2 * x * exp (-x ^ 2))) (Ioi 0) volume)
    (hg2_int : IntegrableOn (fun x => (g x) ^ 2 * exp (-x ^ 2)) (Ioi 0) volume) :
    (∫ x in Ioi (0 : ℝ), g x * f x * (2 * x * exp (-x ^ 2))) ^ 2 ≤
      (1 / (sqrt π * wCoeff 1 * ρ) * ∫ x in Ioi (0 : ℝ), (g x) ^ 2 * exp (-x ^ 2)) *
        ∫ x in Ioi (0 : ℝ), (2 * sqrt π * wCoeff 1 * ρ * x) * (f x) ^ 2 * (2 * x * exp (-x ^ 2)) := by
  set c := sqrt π * wCoeff 1 * ρ
  have hc_pos : 0 < c := by have := wCoeff_one_gt; positivity
  set A := ∫ x in Ioi (0 : ℝ), (2 * sqrt π * wCoeff 1 * ρ * x) * (f x) ^ 2 * (2 * x * exp (-x ^ 2))
  set B := ∫ x in Ioi (0 : ℝ), g x * f x * (2 * x * exp (-x ^ 2))
  set C := (1 / c) * ∫ x in Ioi (0 : ℝ), (g x) ^ 2 * exp (-x ^ 2)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    intro t
    have hnn : ∀ x ∈ Ioi (0 : ℝ),
        0 ≤ t ^ 2 * ((2 * sqrt π * wCoeff 1 * ρ * x) * (f x) ^ 2 * (2 * x * exp (-x ^ 2))) -
            2 * t * (g x * f x * (2 * x * exp (-x ^ 2))) +
            (1 / c) * ((g x) ^ 2 * exp (-x ^ 2)) := by
      intro x hx
      have hid : t ^ 2 * ((2 * sqrt π * wCoeff 1 * ρ * x) * (f x) ^ 2 * (2 * x * exp (-x ^ 2))) -
          2 * t * (g x * f x * (2 * x * exp (-x ^ 2))) +
          (1 / c) * ((g x) ^ 2 * exp (-x ^ 2)) =
          (2 * t * c * x * f x - g x) ^ 2 * (exp (-x ^ 2) / c) := by
        have hW1_ne : wCoeff 1 ≠ 0 := (by linarith [wCoeff_one_gt] : 0 < wCoeff 1).ne'
        have hspi_ne : sqrt π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
        dsimp only [c]; field_simp [hspi_ne, hW1_ne, hρ0.ne']; ring
      rw [hid]; positivity
    have hint1 : Integrable (fun x => t ^ 2 * ((2 * sqrt π * wCoeff 1 * ρ * x) * (f x) ^ 2 * (2 * x * exp (-x ^ 2))))
        (volume.restrict (Ioi 0)) := hf_int.const_mul _
    have hint2 : Integrable (fun x => 2 * t * (g x * f x * (2 * x * exp (-x ^ 2))))
        (volume.restrict (Ioi 0)) := hgf_int.const_mul _
    have hint3 : Integrable (fun x => (1 / c) * ((g x) ^ 2 * exp (-x ^ 2)))
        (volume.restrict (Ioi 0)) := hg2_int.const_mul _
    have h0 : 0 ≤ ∫ x in Ioi (0 : ℝ),
        (t ^ 2 * ((2 * sqrt π * wCoeff 1 * ρ * x) * (f x) ^ 2 * (2 * x * exp (-x ^ 2))) -
         2 * t * (g x * f x * (2 * x * exp (-x ^ 2))) +
         (1 / c) * ((g x) ^ 2 * exp (-x ^ 2))) :=
      setIntegral_nonneg measurableSet_Ioi hnn
    have hadd := integral_add
      (μ := volume.restrict (Ioi (0 : ℝ)))
      (f := fun x => t ^ 2 * ((2 * sqrt π * wCoeff 1 * ρ * x) * (f x) ^ 2 * (2 * x * exp (-x ^ 2))) -
        2 * t * (g x * f x * (2 * x * exp (-x ^ 2))))
      (g := fun x => (1 / c) * ((g x) ^ 2 * exp (-x ^ 2)))
      (hint1.sub hint2) hint3
    have hsub := integral_sub
      (μ := volume.restrict (Ioi (0 : ℝ)))
      (f := fun x => t ^ 2 * ((2 * sqrt π * wCoeff 1 * ρ * x) * (f x) ^ 2 * (2 * x * exp (-x ^ 2))))
      (g := fun x => 2 * t * (g x * f x * (2 * x * exp (-x ^ 2))))
      hint1 hint2
    rw [hadd, hsub, integral_const_mul, integral_const_mul, integral_const_mul] at h0
    exact h0
  have hA_nn : 0 ≤ A := setIntegral_nonneg measurableSet_Ioi fun x hx => by
    have hx' : 0 < x := hx
    have hW1 : 0 < wCoeff 1 := by linarith [wCoeff_one_gt]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sqrt_nonneg _)) hW1.le) hρ0.le) hx'.le) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) hx'.le) (exp_pos _).le)
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by
      by_contra hBne
      have h1 := hquad ((C + 1) / (2 * B))
      rw [hA0] at h1
      have : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hBne]
      linarith
    change B ^ 2 ≤ C * A
    rw [hB0, hA0]; norm_num
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have h1 := hquad (B / A)
    have hid : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
      field_simp [hA_pos.ne']; ring
    rw [hid] at h1
    have : B ^ 2 / A ≤ C := by linarith
    have hres := (div_le_iff₀ hA_pos).mp this
    change B ^ 2 ≤ C * A
    exact hres

/-- **Theorem 2 (`thm:hand`) — Purely Analytic Proof of `(eq:radial-goal)` on `(0, 1/5]`:**
for every `ρ ∈ (0, 1/5]` and every bounded measurable `f : ℝ → ℝ` with
`∫_0^∞ f(x) e^{ρ² x²} (2 x e^{-x²}) dx = 0`, the radial quadratic inequality `(eq:radial-goal)` holds! -/
theorem analytic_radial_quadratic_le_one_fifth {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 5)
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))))
    {M : ℝ} (hf_bdd : ∀ x ∈ Ioi (0 : ℝ), |f x| ≤ M)
    (hf_orth : ∫ x in Ioi (0 : ℝ), f x * exp (ρ ^ 2 * x ^ 2) * (2 * x * exp (-x ^ 2)) = 0)
    (hDf2_int : IntegrableOn (fun x => radialDiagWeight ρ x * (f x) ^ 2 * (2 * x * exp (-x ^ 2))) (Ioi 0) volume) :
    Summable (fun k : ℕ =>
      max (tauCoeff k) 0 * ((2 * ρ) ^ k / (k.factorial : ℝ)) *
        (∫ x in Ioi (0 : ℝ), x ^ k * f x * (2 * x * exp (-x ^ 2))) ^ 2) ∧
    ∑' k : ℕ, max (tauCoeff k) 0 * ((2 * ρ) ^ k / (k.factorial : ℝ)) *
        (∫ x in Ioi (0 : ℝ), x ^ k * f x * (2 * x * exp (-x ^ 2))) ^ 2 ≤
      ∫ x in Ioi (0 : ℝ), radialDiagWeight ρ x * (f x) ^ 2 * (2 * x * exp (-x ^ 2)) := by
  have hM0 : 0 ≤ M := (abs_nonneg (f 1)).trans (hf_bdd 1 (mem_Ioi.mpr one_pos))
  set Ilin := ∫ x in Ioi (0 : ℝ), (2 * sqrt π * wCoeff 1 * ρ * x) * (f x) ^ 2 * (2 * x * exp (-x ^ 2))
  set ID := ∫ x in Ioi (0 : ℝ), radialDiagWeight ρ x * (f x) ^ 2 * (2 * x * exp (-x ^ 2))
  have hlin_int : IntegrableOn (fun x => (2 * sqrt π * wCoeff 1 * ρ * x) * (f x) ^ 2 * (2 * x * exp (-x ^ 2))) (Ioi 0) volume := by
    have hdom : IntegrableOn (fun x : ℝ => (4 * sqrt π * wCoeff 1 * ρ * M ^ 2) * (x ^ 2 * exp (-x ^ 2))) (Ioi 0) volume := by
      have h0 := integrable_rpow_mul_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one (s := (2 : ℝ)) (by norm_num)
      exact ((by simpa [Real.rpow_two, neg_mul] using h0 :
        Integrable (fun x : ℝ => x ^ 2 * exp (-x ^ 2)) volume).const_mul _).integrableOn
    refine hdom.mono' ?_ ?_
    · exact (((continuous_const.mul continuous_id).aestronglyMeasurable.mul (hf_meas.pow 2)).mul
        ((continuous_const.mul continuous_id).mul (Real.continuous_exp.comp (continuous_id.pow 2).neg)).aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hx
      have hW1 : 0 < wCoeff 1 := by linarith [wCoeff_one_gt]
      have hnn : 0 ≤ (2 * sqrt π * wCoeff 1 * ρ * x) * (f x) ^ 2 * (2 * x * exp (-x ^ 2)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sqrt_nonneg _)) hW1.le) hρ0.le) hx0.le) (sq_nonneg _))
          (mul_nonneg (mul_nonneg (by norm_num) hx0.le) (exp_pos _).le)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have hfsq : (f x) ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs (f x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hf_bdd x hx) 2
      have hrew : (2 * sqrt π * wCoeff 1 * ρ * x) * (f x) ^ 2 * (2 * x * exp (-x ^ 2)) =
          (4 * sqrt π * wCoeff 1 * ρ * (f x) ^ 2) * (x ^ 2 * exp (-x ^ 2)) := by ring
      rw [hrew]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (sq_nonneg x) (exp_pos _).le)
      have hfac : 0 ≤ 4 * sqrt π * wCoeff 1 * ρ :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sqrt_nonneg _)) hW1.le) hρ0.le
      nlinarith
  have hIlin_le_ID : Ilin ≤ ID := by
    apply setIntegral_mono_on hlin_int hDf2_int measurableSet_Ioi
    intro x hx
    have hx' : 0 < x := hx
    have hle := radialDiagKernel_ge_linear (z := ρ * x) (mul_nonneg hρ0.le hx'.le)
    have : 2 * sqrt π * wCoeff 1 * (ρ * x) ≤ radialDiagWeight ρ x := hle
    have hfac : 0 ≤ (f x) ^ 2 * (2 * x * exp (-x ^ 2)) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hx'.le) (exp_pos _).le)
    nlinarith
  have hIlin_nn : 0 ≤ Ilin := setIntegral_nonneg measurableSet_Ioi fun x hx => by
    have hx' : 0 < x := hx
    have hW1 : 0 < wCoeff 1 := by linarith [wCoeff_one_gt]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sqrt_nonneg _)) hW1.le) hρ0.le) hx'.le) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) hx'.le) (exp_pos _).le)
  -- Helper: integrability of `x^k * f x * (2 x e^{-x²})` and `e^{ρ² x²} * f x * (2 x e^{-x²})`:
  have hxk_f_int : ∀ k : ℕ, IntegrableOn (fun x => x ^ k * f x * (2 * x * exp (-x ^ 2))) (Ioi 0) volume := by
    intro k
    have hdom : IntegrableOn (fun x : ℝ => (2 * M) * (x ^ (k + 1) * exp (-x ^ 2))) (Ioi 0) volume :=
      (by simpa using integrableOn_pow_mul_exp_neg_mul_sq zero_lt_one (k + 1) :
        IntegrableOn (fun x : ℝ => x ^ (k + 1) * exp (-x ^ 2)) (Ioi 0) volume).const_mul (2 * M)
    refine hdom.mono' ?_ ?_
    · exact (((continuous_id.pow k).aestronglyMeasurable.mul hf_meas).mul
        ((continuous_const.mul continuous_id).mul (Real.continuous_exp.comp (continuous_id.pow 2).neg)).aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx' : 0 < x := hx
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hx'.le k),
        abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hx'.le) (exp_pos _).le)]
      have hf := hf_bdd x hx
      have hp : x ^ (k + 1) = x ^ k * x := pow_succ x k
      calc x ^ k * |f x| * (2 * x * exp (-x ^ 2))
          = |f x| * (2 * (x ^ k * x * exp (-x ^ 2))) := by ring
        _ ≤ M * (2 * (x ^ k * x * exp (-x ^ 2))) :=
            mul_le_mul_of_nonneg_right hf (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (pow_nonneg hx'.le k) hx'.le) (exp_pos _).le))
        _ = 2 * M * (x ^ (k + 1) * exp (-x ^ 2)) := by rw [hp]; ring
  have hhf_int : IntegrableOn (fun x => f x * exp (ρ ^ 2 * x ^ 2) * (2 * x * exp (-x ^ 2))) (Ioi 0) volume := by
    have h1mr : 0 < 1 - ρ ^ 2 := by nlinarith
    have hdom : IntegrableOn (fun x : ℝ => (2 * M) * (x * exp (-(1 - ρ ^ 2) * x ^ 2))) (Ioi 0) volume :=
      ((integrable_mul_exp_neg_mul_sq h1mr).const_mul _).integrableOn
    refine hdom.mono' ?_ ?_
    · exact ((hf_meas.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))).aestronglyMeasurable).mul
        ((continuous_const.mul continuous_id).mul (Real.continuous_exp.comp (continuous_id.pow 2).neg)).aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx' : 0 < x := hx
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _),
        abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hx'.le) (exp_pos _).le)]
      have hexp : exp (ρ ^ 2 * x ^ 2) * exp (-x ^ 2) = exp (-(1 - ρ ^ 2) * x ^ 2) := by
        rw [← exp_add]; congr 1; ring
      have hf := hf_bdd x hx
      calc |f x| * exp (ρ ^ 2 * x ^ 2) * (2 * x * exp (-x ^ 2))
          = |f x| * (2 * x * (exp (ρ ^ 2 * x ^ 2) * exp (-x ^ 2))) := by ring
        _ = |f x| * (2 * x * exp (-(1 - ρ ^ 2) * x ^ 2)) := by rw [hexp]
        _ ≤ M * (2 * x * exp (-(1 - ρ ^ 2) * x ^ 2)) :=
            mul_le_mul_of_nonneg_right hf (mul_nonneg (mul_nonneg (by norm_num) hx'.le) (exp_pos _).le)
        _ = 2 * M * (x * exp (-(1 - ρ ^ 2) * x ^ 2)) := by ring
  -- Mode `k = 0`:
  have hmode0 : max (tauCoeff 0) 0 * ((2 * ρ) ^ 0 / ((0 : ℕ).factorial : ℝ)) *
      (∫ x in Ioi (0 : ℝ), x ^ 0 * f x * (2 * x * exp (-x ^ 2))) ^ 2 ≤
      (251 / 10000 : ℝ) * Ilin := by
    rw [tauCoeff_zero, max_eq_left zero_le_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, one_mul]
    have hshift : ∫ x in Ioi (0 : ℝ), (1 : ℝ) * f x * (2 * x * exp (-x ^ 2)) =
        ∫ x in Ioi (0 : ℝ), (1 - exp (ρ ^ 2 * x ^ 2)) * f x * (2 * x * exp (-x ^ 2)) := by
      have h0 := hxk_f_int 0
      simp only [pow_zero] at h0
      have hsub : (fun x => (1 - exp (ρ ^ 2 * x ^ 2)) * f x * (2 * x * exp (-x ^ 2))) =
          fun x => (1 : ℝ) * f x * (2 * x * exp (-x ^ 2)) - f x * exp (ρ ^ 2 * x ^ 2) * (2 * x * exp (-x ^ 2)) := by
        ext x; ring
      rw [hsub, integral_sub h0 hhf_int, hf_orth, sub_zero]
    simp only [pow_zero]
    rw [hshift]
    have h1m2r : 0 < 1 - 2 * ρ ^ 2 := by nlinarith
    have h1mr : 0 < 1 - ρ ^ 2 := by nlinarith
    have heq : (fun x => (1 - exp (ρ ^ 2 * x ^ 2)) ^ 2 * exp (-x ^ 2)) =
        fun x => exp (-(1 - 2 * ρ ^ 2) * x ^ 2) - 2 * exp (-(1 - ρ ^ 2) * x ^ 2) + exp (-x ^ 2) := by
      ext x
      have h1 : exp (ρ ^ 2 * x ^ 2) ^ 2 * exp (-x ^ 2) = exp (-(1 - 2 * ρ ^ 2) * x ^ 2) := by
        rw [sq, ← exp_add, ← exp_add]; congr 1; ring
      have h2 : exp (ρ ^ 2 * x ^ 2) * exp (-x ^ 2) = exp (-(1 - ρ ^ 2) * x ^ 2) := by
        rw [← exp_add]; congr 1; ring
      have hsub := sub_sq (1 : ℝ) (exp (ρ ^ 2 * x ^ 2))
      linear_combination exp (-x ^ 2) * hsub + h1 - 2 * h2
    have hi_a : Integrable (fun x : ℝ => exp (-(1 - 2 * ρ ^ 2) * x ^ 2)) (volume.restrict (Ioi 0)) :=
      (integrable_exp_neg_mul_sq h1m2r).integrableOn
    have hi_b : Integrable (fun x : ℝ => 2 * exp (-(1 - ρ ^ 2) * x ^ 2)) (volume.restrict (Ioi 0)) :=
      ((integrable_exp_neg_mul_sq h1mr).const_mul 2).integrableOn
    have hi_c : Integrable (fun x : ℝ => exp (-x ^ 2)) (volume.restrict (Ioi 0)) :=
      (by simpa [neg_mul] using integrable_exp_neg_mul_sq zero_lt_one : Integrable _ volume).integrableOn
    have hg0_int : IntegrableOn (fun x => (1 - exp (ρ ^ 2 * x ^ 2)) ^ 2 * exp (-x ^ 2)) (Ioi 0) volume := by
      rw [heq]; exact (hi_a.sub hi_b).add hi_c
    have hgf0_int : IntegrableOn (fun x => (1 - exp (ρ ^ 2 * x ^ 2)) * f x * (2 * x * exp (-x ^ 2))) (Ioi 0) volume := by
      have h0 := hxk_f_int 0; simp only [pow_zero] at h0
      have hsub : (fun x => (1 - exp (ρ ^ 2 * x ^ 2)) * f x * (2 * x * exp (-x ^ 2))) =
          fun x => (1 : ℝ) * f x * (2 * x * exp (-x ^ 2)) - f x * exp (ρ ^ 2 * x ^ 2) * (2 * x * exp (-x ^ 2)) := by
        ext x; ring
      rw [hsub]; exact h0.sub hhf_int
    have hcs := radial_cauchy_schwarz_linear hρ0 hlin_int hgf0_int hg0_int
    have heval0 : 1 / (sqrt π * wCoeff 1 * ρ) *
        ∫ x in Ioi (0 : ℝ), (1 - exp (ρ ^ 2 * x ^ 2)) ^ 2 * exp (-x ^ 2) =
        1 / (2 * wCoeff 1 * ρ) * (1 / sqrt (1 - 2 * ρ ^ 2) - 2 / sqrt (1 - ρ ^ 2) + 1) := by
      have hadd := integral_add (μ := volume.restrict (Ioi (0 : ℝ)))
        (f := fun x => exp (-(1 - 2 * ρ ^ 2) * x ^ 2) - 2 * exp (-(1 - ρ ^ 2) * x ^ 2))
        (g := fun x => exp (-x ^ 2)) (hi_a.sub hi_b) hi_c
      have hsub := integral_sub (μ := volume.restrict (Ioi (0 : ℝ)))
        (f := fun x => exp (-(1 - 2 * ρ ^ 2) * x ^ 2))
        (g := fun x => 2 * exp (-(1 - ρ ^ 2) * x ^ 2)) hi_a hi_b
      rw [heq, hadd, hsub, integral_const_mul,
        integral_exp_neg_mul_sq_Ioi h1m2r, integral_exp_neg_mul_sq_Ioi h1mr]
      have h1 : ∫ x in Ioi (0 : ℝ), exp (-x ^ 2) = sqrt π / 2 := by
        simpa using integral_exp_neg_mul_sq_Ioi zero_lt_one
      rw [h1]
      have hspi : sqrt π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
      have hW1 : wCoeff 1 ≠ 0 := (by linarith [wCoeff_one_gt] : 0 < wCoeff 1).ne'
      field_simp [hspi, hW1, hρ0.ne']
    rw [heval0] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right (mode0_coeff_le hρ0 hρ1) hIlin_nn)
  -- Mode `k = 1`:
  have hmode1 : max (tauCoeff 1) 0 * ((2 * ρ) ^ 1 / ((1 : ℕ).factorial : ℝ)) *
      (∫ x in Ioi (0 : ℝ), x ^ 1 * f x * (2 * x * exp (-x ^ 2))) ^ 2 ≤
      (1652 / 10000 : ℝ) * Ilin := by
    have htau1_pos : 0 < tauCoeff 1 := by rw [tauCoeff_one]; positivity
    rw [max_eq_left htau1_pos.le, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    have hshift : ∫ x in Ioi (0 : ℝ), x ^ 1 * f x * (2 * x * exp (-x ^ 2)) =
        ∫ x in Ioi (0 : ℝ), (x - exp (ρ ^ 2 * x ^ 2) / sqrt π) * f x * (2 * x * exp (-x ^ 2)) := by
      have h1 := hxk_f_int 1
      have hsub : (fun x => (x - exp (ρ ^ 2 * x ^ 2) / sqrt π) * f x * (2 * x * exp (-x ^ 2))) =
          fun x => x ^ 1 * f x * (2 * x * exp (-x ^ 2)) - (1 / sqrt π) * (f x * exp (ρ ^ 2 * x ^ 2) * (2 * x * exp (-x ^ 2))) := by
        ext x; ring
      rw [hsub, integral_sub h1 (hhf_int.const_mul _), integral_const_mul, hf_orth, mul_zero, sub_zero]
    rw [hshift]
    have hg1_int : IntegrableOn (fun x => (x - exp (ρ ^ 2 * x ^ 2) / sqrt π) ^ 2 * exp (-x ^ 2)) (Ioi 0) volume := by
      have h1m2r : 0 < 1 - 2 * ρ ^ 2 := by nlinarith
      have h1mr : 0 < 1 - ρ ^ 2 := by nlinarith
      have heq : (fun x => (x - exp (ρ ^ 2 * x ^ 2) / sqrt π) ^ 2 * exp (-x ^ 2)) =
          fun x => x ^ 2 * exp (-x ^ 2) - (2 / sqrt π) * (x * exp (-(1 - ρ ^ 2) * x ^ 2)) +
            (1 / π) * exp (-(1 - 2 * ρ ^ 2) * x ^ 2) := by
        ext x
        have h1 : exp (ρ ^ 2 * x ^ 2) ^ 2 * exp (-x ^ 2) = exp (-(1 - 2 * ρ ^ 2) * x ^ 2) := by
          rw [sq, ← exp_add, ← exp_add]; congr 1; ring
        have h2 : exp (ρ ^ 2 * x ^ 2) * exp (-x ^ 2) = exp (-(1 - ρ ^ 2) * x ^ 2) := by
          rw [← exp_add]; congr 1; ring
        have hsp : (sqrt π) ^ 2 = π := sq_sqrt pi_pos.le
        have hsub := sub_sq x (exp (ρ ^ 2 * x ^ 2) / sqrt π)
        rw [div_pow, hsp] at hsub
        linear_combination exp (-x ^ 2) * hsub + (1 / π) * h1 - (2 * x / sqrt π) * h2
      rw [heq]
      have hx2 : IntegrableOn (fun x : ℝ => x ^ 2 * exp (-x ^ 2)) (Ioi 0) volume := by
        simpa using integrableOn_pow_mul_exp_neg_mul_sq zero_lt_one 2
      exact (hx2.sub (((integrable_mul_exp_neg_mul_sq h1mr).const_mul _).integrableOn)).add
        (((integrable_exp_neg_mul_sq h1m2r).const_mul _).integrableOn)
    have hgf1_int : IntegrableOn (fun x => (x - exp (ρ ^ 2 * x ^ 2) / sqrt π) * f x * (2 * x * exp (-x ^ 2))) (Ioi 0) volume := by
      have hsub : (fun x => (x - exp (ρ ^ 2 * x ^ 2) / sqrt π) * f x * (2 * x * exp (-x ^ 2))) =
          fun x => x ^ 1 * f x * (2 * x * exp (-x ^ 2)) - (1 / sqrt π) * (f x * exp (ρ ^ 2 * x ^ 2) * (2 * x * exp (-x ^ 2))) := by
        ext x; ring
      rw [hsub]; exact (hxk_f_int 1).sub (hhf_int.const_mul _)
    have hcs := radial_cauchy_schwarz_linear hρ0 hlin_int hgf1_int hg1_int
    have heval1 : tauCoeff 1 * (2 * ρ) * (1 / (sqrt π * wCoeff 1 * ρ) *
        ∫ x in Ioi (0 : ℝ), (x - exp (ρ ^ 2 * x ^ 2) / sqrt π) ^ 2 * exp (-x ^ 2)) =
        (2 * tauCoeff 1 / wCoeff 1) * (1 / 4 - 1 / (π * (1 - ρ ^ 2)) + 1 / (2 * π * sqrt (1 - 2 * ρ ^ 2))) := by
      have h1m2r : 0 < 1 - 2 * ρ ^ 2 := by nlinarith
      have h1mr : 0 < 1 - ρ ^ 2 := by nlinarith
      have heq : (fun x => (x - exp (ρ ^ 2 * x ^ 2) / sqrt π) ^ 2 * exp (-x ^ 2)) =
          fun x => x ^ 2 * exp (-x ^ 2) - (2 / sqrt π) * (x * exp (-(1 - ρ ^ 2) * x ^ 2)) +
            (1 / π) * exp (-(1 - 2 * ρ ^ 2) * x ^ 2) := by
        ext x
        have h1 : exp (ρ ^ 2 * x ^ 2) ^ 2 * exp (-x ^ 2) = exp (-(1 - 2 * ρ ^ 2) * x ^ 2) := by
          rw [sq, ← exp_add, ← exp_add]; congr 1; ring
        have h2 : exp (ρ ^ 2 * x ^ 2) * exp (-x ^ 2) = exp (-(1 - ρ ^ 2) * x ^ 2) := by
          rw [← exp_add]; congr 1; ring
        have hsp : (sqrt π) ^ 2 = π := sq_sqrt pi_pos.le
        have hsub := sub_sq x (exp (ρ ^ 2 * x ^ 2) / sqrt π)
        rw [div_pow, hsp] at hsub
        linear_combination exp (-x ^ 2) * hsub + (1 / π) * h1 - (2 * x / sqrt π) * h2
      have hx2 : Integrable (fun x : ℝ => x ^ 2 * exp (-x ^ 2)) (volume.restrict (Ioi 0)) := by
        have h := integrableOn_pow_mul_exp_neg_mul_sq zero_lt_one 2
        rw [IntegrableOn] at h
        simpa [neg_mul] using h
      have hb1 : Integrable (fun x : ℝ => (2 / sqrt π) * (x * exp (-(1 - ρ ^ 2) * x ^ 2))) (volume.restrict (Ioi 0)) :=
        ((integrable_mul_exp_neg_mul_sq h1mr).const_mul _).integrableOn
      have hc1 : Integrable (fun x : ℝ => (1 / π) * exp (-(1 - 2 * ρ ^ 2) * x ^ 2)) (volume.restrict (Ioi 0)) :=
        ((integrable_exp_neg_mul_sq h1m2r).const_mul _).integrableOn
      have hadd := integral_add (μ := volume.restrict (Ioi (0 : ℝ)))
        (f := fun x => x ^ 2 * exp (-x ^ 2) - (2 / sqrt π) * (x * exp (-(1 - ρ ^ 2) * x ^ 2)))
        (g := fun x => (1 / π) * exp (-(1 - 2 * ρ ^ 2) * x ^ 2)) (hx2.sub hb1) hc1
      have hsub := integral_sub (μ := volume.restrict (Ioi (0 : ℝ)))
        (f := fun x => x ^ 2 * exp (-x ^ 2))
        (g := fun x => (2 / sqrt π) * (x * exp (-(1 - ρ ^ 2) * x ^ 2))) hx2 hb1
      rw [heq, hadd, hsub, integral_const_mul, integral_const_mul,
        integral_sq_mul_exp_neg_sq_Ioi, integral_mul_exp_neg_mul_sq_Ioi h1mr,
        integral_exp_neg_mul_sq_Ioi h1m2r]
      have hspi : sqrt π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
      have hsp2 : sqrt π * sqrt π = π := mul_self_sqrt pi_pos.le
      have hW1 : wCoeff 1 ≠ 0 := (by linarith [wCoeff_one_gt] : 0 < wCoeff 1).ne'
      field_simp [hspi, hW1, hρ0.ne', pi_ne_zero, h1mr.ne', (sqrt_pos.mpr h1m2r).ne']
      rw [sq_sqrt pi_pos.le]; ring
    have hmul : tauCoeff 1 * (2 * ρ) * (∫ x in Ioi (0 : ℝ), (x - exp (ρ ^ 2 * x ^ 2) / sqrt π) * f x * (2 * x * exp (-x ^ 2))) ^ 2 ≤
        (tauCoeff 1 * (2 * ρ) * (1 / (sqrt π * wCoeff 1 * ρ) *
          ∫ x in Ioi (0 : ℝ), (x - exp (ρ ^ 2 * x ^ 2) / sqrt π) ^ 2 * exp (-x ^ 2))) * Ilin := by
      have h1 := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ tauCoeff 1 * (2 * ρ))
      linarith
    rw [heval1] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_right (mode1_coeff_le hρ0 hρ1) hIlin_nn)
  -- Modes `k ≥ 2`:
  set a : ℕ → ℝ := fun k =>
    max (tauCoeff k) 0 * ((2 * ρ) ^ k / (k.factorial : ℝ)) *
      (∫ x in Ioi (0 : ℝ), x ^ k * f x * (2 * x * exp (-x ^ 2))) ^ 2
  set b : ℕ → ℝ := fun k =>
    ((43 / 100 : ℝ) * (3 / 8) / (2 * wCoeff 1 * ρ) * Ilin) * (2 * ρ) ^ k
  have hge2_le : ∀ k : ℕ, a (k + 2) ≤ b (k + 2) := by
    intro k
    dsimp only [a, b]
    have htau_le : max (tauCoeff (k + 2)) 0 ≤ 43 / 100 := by
      apply max_le _ (by norm_num)
      exact (tauCoeff_le_of_even (N := 2) (by decide) (by omega)).trans tauCoeff_two_lt.le
    have hgk_int : IntegrableOn (fun x : ℝ => (x ^ (k + 2)) ^ 2 * exp (-x ^ 2)) (Ioi 0) volume := by
      have heq : (fun x : ℝ => (x ^ (k + 2)) ^ 2 * exp (-x ^ 2)) = fun x => x ^ (2 * (k + 2)) * exp (-x ^ 2) := by
        ext x; rw [← pow_mul, mul_comm (k + 2) 2]
      rw [heq]
      simpa using integrableOn_pow_mul_exp_neg_mul_sq zero_lt_one (2 * (k + 2))
    have hcs := radial_cauchy_schwarz_linear hρ0 hlin_int (hxk_f_int (k + 2)) hgk_int
    have heq_sq : ∫ x in Ioi (0 : ℝ), (x ^ (k + 2)) ^ 2 * exp (-x ^ 2) =
        ∫ x in Ioi (0 : ℝ), x ^ (2 * (k + 2)) * exp (-x ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [← pow_mul, mul_comm (k + 2) 2]
    rw [heq_sq, integral_pow_two_mul_exp_neg_sq_Ioi (k + 2)] at hcs
    have hbinom := central_binom_ratio_le (k := k + 2) (by omega)
    have hcoeff_le :
        ((2 * ρ) ^ (k + 2) / ((k + 2).factorial : ℝ)) *
          (1 / (sqrt π * wCoeff 1 * ρ) *
            (sqrt π * ((2 * (k + 2)).factorial : ℝ) / ((2 : ℝ) ^ (2 * (k + 2) + 1) * ((k + 2).factorial : ℝ)))) ≤
        ((3 / 8 : ℝ) / (2 * wCoeff 1 * ρ)) * (2 * ρ) ^ (k + 2) := by
      have hid : ((2 * ρ) ^ (k + 2) / ((k + 2).factorial : ℝ)) *
          (1 / (sqrt π * wCoeff 1 * ρ) *
            (sqrt π * ((2 * (k + 2)).factorial : ℝ) / ((2 : ℝ) ^ (2 * (k + 2) + 1) * ((k + 2).factorial : ℝ)))) =
          (((2 * (k + 2)).factorial : ℝ) / ((2 : ℝ) ^ (2 * (k + 2)) * (((k + 2).factorial : ℝ) ^ 2))) /
            (2 * wCoeff 1 * ρ) * (2 * ρ) ^ (k + 2) := by
        have hspi : sqrt π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
        have hW1 : wCoeff 1 ≠ 0 := (by linarith [wCoeff_one_gt] : 0 < wCoeff 1).ne'
        have hfac : ((k + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h2p : (2 : ℝ) ^ (2 * (k + 2)) ≠ 0 := by positivity
        rw [pow_succ]
        field_simp [hspi, hW1, hρ0.ne', hfac, h2p]; ring
      rw [hid]
      have hW1 : 0 < wCoeff 1 := by linarith [wCoeff_one_gt]
      have hfac_nn : 0 ≤ (2 * ρ) ^ (k + 2) / (2 * wCoeff 1 * ρ) := by positivity
      have : (((2 * (k + 2)).factorial : ℝ) / ((2 : ℝ) ^ (2 * (k + 2)) * (((k + 2).factorial : ℝ) ^ 2))) /
          (2 * wCoeff 1 * ρ) * (2 * ρ) ^ (k + 2) =
          (((2 * (k + 2)).factorial : ℝ) / ((2 : ℝ) ^ (2 * (k + 2)) * (((k + 2).factorial : ℝ) ^ 2))) *
          ((2 * ρ) ^ (k + 2) / (2 * wCoeff 1 * ρ)) := by ring
      rw [this]
      calc _ ≤ (3 / 8 : ℝ) * ((2 * ρ) ^ (k + 2) / (2 * wCoeff 1 * ρ)) :=
            mul_le_mul_of_nonneg_right hbinom hfac_nn
        _ = (3 / 8 : ℝ) / (2 * wCoeff 1 * ρ) * (2 * ρ) ^ (k + 2) := by ring
    have ha_nn : 0 ≤ max (tauCoeff (k + 2)) 0 := le_max_right _ _
    have hp_nn : 0 ≤ (2 * ρ) ^ (k + 2) / ((k + 2).factorial : ℝ) := by positivity
    calc max (tauCoeff (k + 2)) 0 * ((2 * ρ) ^ (k + 2) / ((k + 2).factorial : ℝ)) *
            (∫ x in Ioi (0 : ℝ), x ^ (k + 2) * f x * (2 * x * exp (-x ^ 2))) ^ 2
        ≤ (43 / 100 : ℝ) * (((2 * ρ) ^ (k + 2) / ((k + 2).factorial : ℝ)) *
            ((1 / (sqrt π * wCoeff 1 * ρ) *
              (sqrt π * ((2 * (k + 2)).factorial : ℝ) / ((2 : ℝ) ^ (2 * (k + 2) + 1) * ((k + 2).factorial : ℝ)))) * Ilin)) := by
          rw [mul_assoc]
          exact mul_le_mul htau_le (mul_le_mul_of_nonneg_left hcs hp_nn) (by positivity) (by norm_num)
      _ = (43 / 100 : ℝ) * ((((2 * ρ) ^ (k + 2) / ((k + 2).factorial : ℝ)) *
            (1 / (sqrt π * wCoeff 1 * ρ) *
              (sqrt π * ((2 * (k + 2)).factorial : ℝ) / ((2 : ℝ) ^ (2 * (k + 2) + 1) * ((k + 2).factorial : ℝ))))) * Ilin) := by
          ring
      _ ≤ (43 / 100 : ℝ) * ((((3 / 8 : ℝ) / (2 * wCoeff 1 * ρ)) * (2 * ρ) ^ (k + 2)) * Ilin) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoeff_le hIlin_nn) (by norm_num)
      _ = (43 / 100 : ℝ) * (3 / 8) / (2 * wCoeff 1 * ρ) * Ilin * (2 * ρ) ^ (k + 2) := by ring
  have hb_sum : Summable (fun k : ℕ => b (k + 2)) := by
    have hgeom : Summable (fun k : ℕ => (2 * ρ) ^ k) :=
      summable_geometric_of_lt_one (by positivity) (by linarith)
    have hshift : (fun k : ℕ => b (k + 2)) =
        fun k => ((43 / 100 : ℝ) * (3 / 8) / (2 * wCoeff 1 * ρ) * Ilin * (2 * ρ) ^ 2) * (2 * ρ) ^ k := by
      ext k; dsimp only [b]; rw [pow_add]; ring
    rw [hshift]; exact hgeom.mul_left _
  have ha_ge2_sum : Summable (fun k : ℕ => a (k + 2)) :=
    Summable.of_nonneg_of_le (fun k => by dsimp only [a]; positivity) hge2_le hb_sum
  have ha_sum : Summable a := (summable_nat_add_iff 2).mp ha_ge2_sum
  refine ⟨ha_sum, ?_⟩
  rw [← ha_sum.sum_add_tsum_nat_add 2]
  have hsum01 : ∑ k ∈ Finset.range 2, a k = a 0 + a 1 := by
    simp [Finset.sum_range_succ]
  rw [hsum01]
  have htsum_le : ∑' k : ℕ, a (k + 2) ≤ (7717 / 10000 : ℝ) * Ilin := by
    have h1 : ∑' k : ℕ, a (k + 2) ≤ ∑' k : ℕ, b (k + 2) :=
      Summable.tsum_le_tsum hge2_le ha_ge2_sum hb_sum
    have hb_eval : ∑' k : ℕ, b (k + 2) =
        ((43 / 100 : ℝ) * 3 * ρ / (4 * wCoeff 1 * (1 - 2 * ρ))) * Ilin := by
      have hshift : (fun k : ℕ => b (k + 2)) =
          fun k => ((43 / 100 : ℝ) * (3 / 8) / (2 * wCoeff 1 * ρ) * Ilin * (2 * ρ) ^ 2) * (2 * ρ) ^ k := by
        ext k; dsimp only [b]; rw [pow_add]; ring
      rw [hshift, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)]
      have hW1 : wCoeff 1 ≠ 0 := (by linarith [wCoeff_one_gt] : 0 < wCoeff 1).ne'
      have h1m : 1 - 2 * ρ ≠ 0 := by linarith
      field_simp [hW1, hρ0.ne', h1m]; ring
    rw [hb_eval] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (modege2_coeff_le hρ0 hρ1) hIlin_nn)
  -- Sum the three bounds: `(0.0251 + 0.1652 + 0.7717) * Ilin = 0.9620 * Ilin ≤ Ilin ≤ ID`!
  change a 0 ≤ (251 / 10000 : ℝ) * Ilin at hmode0
  change a 1 ≤ (1652 / 10000 : ℝ) * Ilin at hmode1
  linarith

end InfoTheory.PaperProofs.StandardSimplexDecoupledSecant
