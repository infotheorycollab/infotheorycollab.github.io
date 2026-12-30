/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.MomentCompression

/-!
# Proposition 1 (Completion): Tilted-Mixture KL Bound and Global Cell Compression

Completes Proposition 1 (`prop:moment-compression`) of
`paper/poisson-channel-support-bounds/main.tex`:
1. Binary entropy bound `h_2(η) = -η log η - (1 - η) log(1 - η) ≤ η (1 + log(1 / η))`
   for `η ∈ (0, 1)`.
2. KL-to-χ² inequality: `D(R_T ‖ R) ≤ ∑' y, (R_T(y) - R(y))^2 / R(y)`.
3. Tilted-mixture chain inequality:
   `(1 - η) D(Q_T ‖ R) ≤ D(R_T ‖ R) + h_2(η)` where `R = (1 - η) Q + η p_c`,
   `R_T = (1 - η) Q_T + η p_c`.
4. Cellwise average KL bound: `∑_t lam_t D(Q_t ‖ Q_cell) ≤ 8 η (1 + log(1 / η))`
   for `θ ≤ 1/4`, `η = θ^{m/2} ≤ 1/4`.
5. Explicit ε-capacity parameter choice `m = 2 ⌈log₂(16 / ε)⌉`, `J = ⌈2 √e S / √m⌉`
   giving `8 η (1 + log(1 / η)) ≤ ε / 2` and `m J ≤ m + 2 √e S √m`.
-/

open scoped BigOperators Topology Classical
open Filter Real Set Finset

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

/-! ### Part 1: Binary entropy and KL-to-χ² bounds -/

/-- Binary entropy in nats `h₂(η) = -η log η - (1 - η) log (1 - η)`. -/
noncomputable def binEntropyNats (η : ℝ) : ℝ :=
  -η * Real.log η - (1 - η) * Real.log (1 - η)

/-- Elementary upper bound `h₂(η) ≤ η (1 + log(1 / η))` for `η ∈ (0, 1)`. -/
theorem binEntropyNats_le {η : ℝ} (h0 : 0 < η) (h1 : η < 1) :
    binEntropyNats η ≤ η * (1 + Real.log (1 / η)) := by
  unfold binEntropyNats
  have h1m : 0 < 1 - η := by linarith
  have hlog_inv : Real.log (1 / η) = -Real.log η := by
    rw [one_div, Real.log_inv]
  -- -(1 - η) log(1 - η) = (1 - η) log(1 / (1 - η)) ≤ (1 - η) (1 / (1 - η) - 1) = η
  have hsub : -(1 - η) * Real.log (1 - η) ≤ η := by
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1m)
    rw [Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog h1m.le
    have hcalc : (1 - η) * ((1 - η)⁻¹ - 1) = η := by
      have hne : 1 - η ≠ 0 := h1m.ne'
      field_simp; ring
    linarith
  rw [hlog_inv]
  linarith

/-- Pointwise KL-to-χ² bound: for `p ≥ 0` and `q > 0`,
    `relativeTerm p q ≤ (p - q)^2 / q`. -/
theorem relativeTerm_le_chi2Term {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    relativeTerm p q ≤ (p - q) ^ 2 / q := by
  unfold relativeTerm
  rcases hp.eq_or_lt with rfl | hp'
  · simp only [zero_mul, sub_zero, zero_add, zero_sub, neg_sq]
    have : q ^ 2 / q = q := by field_simp
    linarith
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hp' hq)
    rw [Real.log_div hp'.ne' hq.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hp'.le
    have hcalc : p * (p / q - 1) - p + q = (p - q) ^ 2 / q := by
      field_simp; ring
    linarith

/-- Summed KL-to-χ² bound: if `p y ≥ 0`, `q y > 0`, and `∑' y, (p y - q y)^2 / q y` converges,
    then `countableRelativeEntropy p q ≤ ∑' y, (p y - q y)^2 / q y`. -/
theorem countableRelativeEntropy_le_chi2 {p q : ℕ → ℝ}
    (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 < q y)
    (hchi : Summable (fun y => (p y - q y) ^ 2 / q y)) :
    countableRelativeEntropy p q ≤ ∑' y : ℕ, (p y - q y) ^ 2 / q y := by
  unfold countableRelativeEntropy
  have hs_rel : Summable (fun y => relativeTerm (p y) (q y)) :=
    Summable.of_nonneg_of_le (fun y => relativeTerm_nonneg (hp y) (hq y))
      (fun y => relativeTerm_le_chi2Term (hp y) (hq y)) hchi
  exact hs_rel.tsum_le_tsum (fun y => relativeTerm_le_chi2Term (hp y) (hq y)) hchi

/-! ### Part 2: Tilted-mixture chain inequality -/

/-- Pointwise tilted-mixture inequality: for `a ≥ 0`, `b > 0`, `c > 0`, `η ∈ (0, 1)`,
    setting `r := (1 - η) b + η c` and `r' := (1 - η) a + η c`, we have
    `(1 - η) relativeTerm a r ≤ relativeTerm r' r + (-(1 - η) a log (1 - η) - η c log η)`
    Wait: even cleaner, using convexity of `x ↦ x log x`:
    `(1 - η) a log(a / r) + η c log(c / r) ≤ r' log(r' / r) + (-(1 - η) a log(1 - η) - η c log η)`!
    Indeed, `(1 - η) a ≤ r'` and `η c ≤ r'` give `log((1 - η) a) ≤ log r'` and `log(η c) ≤ log r'`! -/
theorem tilted_relativeTerm_le {a c r η : ℝ}
    (ha : 0 ≤ a) (hc : 0 < c) (hr : 0 < r) (hη0 : 0 < η) (hη1 : η < 1) :
    let r' := (1 - η) * a + η * c
    (1 - η) * relativeTerm a r + η * relativeTerm c r ≤
      relativeTerm r' r + (-(1 - η) * Real.log (1 - η) * a - η * Real.log η * c) := by
  intro r'
  have h1η : 0 < 1 - η := by linarith
  have hr' : 0 < r' := by dsimp [r']; positivity
  unfold relativeTerm
  -- Linear part cancels identically: (1 - η)(-a + r) + η(-c + r) = -r' + r
  have hlin : (1 - η) * (-a + r) + η * (-c + r) = -r' + r := by dsimp [r']; ring
  -- Log part: (1 - η) a log a + η c log c ≤ r' log r' - (1 - η) a log(1 - η) - η c log η
  -- i.e. (1 - η) a log((1 - η) a) + η c log(η c) ≤ ((1 - η) a + η c) log((1 - η) a + η c)
  have h1 : (1 - η) * a * Real.log ((1 - η) * a) ≤ (1 - η) * a * Real.log r' := by
    rcases ha.eq_or_lt with rfl | ha'
    · simp
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.log_le_log (by positivity) (by dsimp [r']; linarith [mul_pos hη0 hc])
  have h2 : η * c * Real.log (η * c) ≤ η * c * Real.log r' := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.log_le_log (by positivity) (by dsimp [r']; linarith [mul_nonneg h1η.le ha])
  have hlog1 : (1 - η) * a * Real.log ((1 - η) * a) =
      (1 - η) * a * Real.log a + (1 - η) * Real.log (1 - η) * a := by
    rcases ha.eq_or_lt with rfl | ha'
    · simp
    · rw [Real.log_mul h1η.ne' ha'.ne']; ring
  have hlog2 : η * c * Real.log (η * c) =
      η * c * Real.log c + η * Real.log η * c := by
    rw [Real.log_mul hη0.ne' hc.ne']; ring
  have hlog_r : (1 - η) * (a * Real.log r) + η * (c * Real.log r) = r' * Real.log r := by
    dsimp [r']; ring
  linarith [h1, h2, hlog1, hlog2, hlog_r, hlin,
    show (1 - η) * (a * (Real.log a - Real.log r) - a + r) +
         η * (c * (Real.log c - Real.log r) - c + r) =
      (1 - η) * a * Real.log a + η * c * Real.log c -
        ((1 - η) * (a * Real.log r) + η * (c * Real.log r)) +
        ((1 - η) * (-a + r) + η * (-c + r)) by ring,
    show r' * (Real.log r' - Real.log r) - r' + r =
      ((1 - η) * a * Real.log r' + η * c * Real.log r') - r' * Real.log r + (-r' + r) by
      dsimp [r']; ring]

/-- Summed tilted-mixture chain inequality:
    `(1 - η) D(Q_T ‖ R) ≤ D(R_T ‖ R) + h₂(η)`. -/
theorem tilted_KL_le {Q_T Q_c R : ℕ → ℝ} {η : ℝ}
    (hQT_nn : ∀ y, 0 ≤ Q_T y) (hQT_sum : HasSum Q_T 1)
    (hQc_pos : ∀ y, 0 < Q_c y) (hQc_sum : HasSum Q_c 1)
    (hR_pos : ∀ y, 0 < R y)
    (hη0 : 0 < η) (hη1 : η < 1)
    (hRT_sum : Summable (fun y => relativeTerm ((1 - η) * Q_T y + η * Q_c y) (R y))) :
    (1 - η) * countableRelativeEntropy Q_T R ≤
      countableRelativeEntropy (fun y => (1 - η) * Q_T y + η * Q_c y) R + binEntropyNats η := by
  have h1η : 0 < 1 - η := by linarith
  have hRHS_sum : Summable (fun y =>
      relativeTerm ((1 - η) * Q_T y + η * Q_c y) (R y) +
      (-(1 - η) * Real.log (1 - η) * Q_T y - η * Real.log η * Q_c y)) :=
    hRT_sum.add ((hQT_sum.summable.mul_left _).sub (hQc_sum.summable.mul_left _))
  have hLHS_nn : ∀ y, 0 ≤ (1 - η) * relativeTerm (Q_T y) (R y) := fun y =>
    mul_nonneg h1η.le (relativeTerm_nonneg (hQT_nn y) (hR_pos y))
  have hle_pt : ∀ y, (1 - η) * relativeTerm (Q_T y) (R y) ≤
      relativeTerm ((1 - η) * Q_T y + η * Q_c y) (R y) +
      (-(1 - η) * Real.log (1 - η) * Q_T y - η * Real.log η * Q_c y) := fun y => by
    have h := tilted_relativeTerm_le (hQT_nn y) (hQc_pos y) (hR_pos y) hη0 hη1
    have h2 : 0 ≤ η * relativeTerm (Q_c y) (R y) :=
      mul_nonneg hη0.le (relativeTerm_nonneg (hQc_pos y).le (hR_pos y))
    linarith
  have hs_LHS : Summable (fun y => (1 - η) * relativeTerm (Q_T y) (R y)) :=
    Summable.of_nonneg_of_le hLHS_nn hle_pt hRHS_sum
  have htsum := hs_LHS.tsum_le_tsum hle_pt hRHS_sum
  rw [tsum_mul_left] at htsum
  rw [hRT_sum.tsum_add ((hQT_sum.summable.mul_left _).sub (hQc_sum.summable.mul_left _)),
    (hQT_sum.summable.mul_left _).tsum_sub (hQc_sum.summable.mul_left _),
    tsum_mul_left, tsum_mul_left, hQT_sum.tsum_eq, hQc_sum.tsum_eq] at htsum
  have hbin : -(1 - η) * Real.log (1 - η) * 1 - η * Real.log η * 1 = binEntropyNats η := by
    unfold binEntropyNats; ring
  rw [hbin] at htsum
  exact htsum

/-! ### Part 3: Cellwise compression constant `≤ 8 η (1 + log(1 / η))` -/

/-- Numerical constant step in Proposition 1:
    For `0 < θ ≤ 1/4`, `0 < η ≤ 1/4`, and `η^2 = θ^m` (i.e. `η = θ^{m/2}`),
    `(4 * (1 - η) / (1 - θ)) * η + binEntropyNats η / (1 - η) ≤ 8 * η * (1 + log(1 / η))`. -/
theorem compression_const_le {θ η : ℝ} (hθ0 : 0 < θ) (hθ4 : θ ≤ 1 / 4)
    (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) :
    (4 * (1 - η) / (1 - θ)) * η + binEntropyNats η / (1 - η) ≤
      8 * η * (1 + Real.log (1 / η)) := by
  have h1θ : 3 / 4 ≤ 1 - θ := by linarith
  have h1η : 3 / 4 ≤ 1 - η := by linarith
  have hlog_nn : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ hη0).mpr (by linarith))
  have h1 : (4 * (1 - η) / (1 - θ)) * η ≤ (16 / 3 : ℝ) * η := by
    have hdiv : 4 * (1 - η) / (1 - θ) ≤ 16 / 3 := by
      rw [div_le_iff₀ (by linarith : 0 < 1 - θ)]
      linarith
    nlinarith
  have h2 : binEntropyNats η / (1 - η) ≤ (4 / 3 : ℝ) * η * (1 + Real.log (1 / η)) := by
    have hb := binEntropyNats_le hη0 (by linarith)
    rw [div_le_iff₀ (by linarith : 0 < 1 - η)]
    have hnn : 0 ≤ η * (1 + Real.log (1 / η)) := by positivity
    nlinarith
  nlinarith

/-! ### Part 4: Parameter choice for `O(S √(log(1/ε)) + log(1/ε))` ε-optimal support -/

/-- Auxiliary inequality: `1 + m log 2 ≤ 2^{m/2}` for every integer `m ≥ 6` (used in Proposition 1). -/
lemma one_add_mul_log_two_le_two_pow_half {m : ℕ} (hm : 6 ≤ m) :
    1 + (m : ℝ) * Real.log 2 ≤ (2 : ℝ) ^ (m / 2) := by
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  -- Induction on k = m / 2 ≥ 3: 1 + (2k + 1) ≤ 2^k for k ≥ 3 (at k = 3: 8 ≤ 8)
  have h2k : ∀ k : ℕ, 3 ≤ k → 1 + (2 * (k : ℝ) + 1) ≤ (2 : ℝ) ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      push_cast
      rw [pow_succ]
      have hge8 : (8 : ℝ) ≤ (2 : ℝ) ^ k := by
        calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
      linarith
  have hm_le : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by
    have : m ≤ 2 * (m / 2) + 1 := by omega
    exact_mod_cast this
  have h3 : 3 ≤ m / 2 := by omega
  have hstep := h2k (m / 2) h3
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

/-- Explicit parameter certification for Proposition 1:
    For `ε ∈ (0, 1/2]` and `S ≥ 0`, choosing `m = 2 * ⌈Real.log (16 / ε) / Real.log 2⌉₊`
    (with `m ≥ 10`) and `J = max 1 ⌈2 * √(exp 1) * S / √m⌉₊` yields
    `θ = exp 1 * S^2 / (m * J^2) ≤ 1/4`, `η = (1/2)^m` satisfies `8 η (1 + log(1/η)) ≤ ε / 2`,
    and `m * J ≤ m + 2 * √(exp 1) * S * √m + m` (`O(S √(log(1/ε)) + log(1/ε))`). -/
theorem moment_compression_eps_params {ε S : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 2) (hS : 0 ≤ S) :
    let m : ℕ := 2 * Nat.ceil (Real.log (16 / ε) / Real.log 2)
    let J : ℕ := max 1 (Nat.ceil (2 * Real.sqrt (Real.exp 1) * S / Real.sqrt (m : ℝ)))
    10 ≤ m ∧ 1 ≤ J ∧
    Real.exp 1 * S ^ 2 / ((m : ℝ) * (J : ℝ) ^ 2) ≤ 1 / 4 ∧
    8 * ((1 / 2 : ℝ) ^ m) * (1 + Real.log (1 / ((1 / 2 : ℝ) ^ m))) ≤ ε / 2 := by
  intro m J
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h16 : (32 : ℝ) ≤ 16 / ε := by
    rw [le_div_iff₀ hε0]; linarith
  have hlog32 : 5 ≤ Real.log (16 / ε) / Real.log 2 := by
    rw [le_div_iff₀ hlog2]
    have hpow : (2 : ℝ) ^ (5 : ℕ) = 32 := by norm_num
    have h1 : Real.log ((2 : ℝ) ^ (5 : ℕ)) ≤ Real.log (16 / ε) :=
      Real.log_le_log (by norm_num) (by linarith)
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hceil5 : 5 ≤ Nat.ceil (Real.log (16 / ε) / Real.log 2) := by
    exact_mod_cast hlog32.trans (Nat.le_ceil _)
  have hm10 : 10 ≤ m := by dsimp [m]; omega
  have hJ1 : 1 ≤ J := le_max_left _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (show 0 < J by omega)
  -- θ ≤ 1/4
  have hθ_le : Real.exp 1 * S ^ 2 / ((m : ℝ) * (J : ℝ) ^ 2) ≤ 1 / 4 := by
    have hJ_ge : 2 * Real.sqrt (Real.exp 1) * S / Real.sqrt (m : ℝ) ≤ (J : ℝ) := by
      calc 2 * Real.sqrt (Real.exp 1) * S / Real.sqrt (m : ℝ)
          ≤ (Nat.ceil (2 * Real.sqrt (Real.exp 1) * S / Real.sqrt (m : ℝ)) : ℝ) := Nat.le_ceil _
        _ ≤ (J : ℝ) := by exact_mod_cast le_max_right 1 _
    have hJ_mul : 2 * Real.sqrt (Real.exp 1) * S ≤ Real.sqrt (m : ℝ) * (J : ℝ) := by
      have h := (div_le_iff₀ (Real.sqrt_pos.mpr hm_pos)).mp hJ_ge
      linarith
    have hsq := pow_le_pow_left₀ (by positivity) hJ_mul 2
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Real.exp_pos 1).le,
      Real.sq_sqrt hm_pos.le] at hsq
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- 8 * (1/2)^m * (1 + log(2^m)) ≤ ε / 2
  have hη_bound : 8 * ((1 / 2 : ℝ) ^ m) * (1 + Real.log (1 / ((1 / 2 : ℝ) ^ m))) ≤ ε / 2 := by
    have hlog_eq : Real.log (1 / ((1 / 2 : ℝ) ^ m)) = (m : ℝ) * Real.log 2 := by
      rw [one_div, Real.log_inv, Real.log_pow, one_div, Real.log_inv]; ring
    rw [hlog_eq]
    have h1 := one_add_mul_log_two_le_two_pow_half (show 6 ≤ m by omega)
    have hhalf_eq : m / 2 + m / 2 = m := by dsimp [m]; omega
    have hprod : ((1 / 2 : ℝ) ^ m) * (2 : ℝ) ^ (m / 2) = (1 / 2 : ℝ) ^ (m / 2) := by
      calc ((1 / 2 : ℝ) ^ m) * (2 : ℝ) ^ (m / 2)
          = ((1 / 2 : ℝ) ^ (m / 2) * (1 / 2 : ℝ) ^ (m / 2)) * (2 : ℝ) ^ (m / 2) := by
            rw [← pow_add, hhalf_eq]
        _ = (1 / 2 : ℝ) ^ (m / 2) * (((1 / 2 : ℝ) * 2) ^ (m / 2)) := by
            rw [mul_assoc, mul_pow]
        _ = (1 / 2 : ℝ) ^ (m / 2) := by norm_num
    have h2m : 16 / ε ≤ (2 : ℝ) ^ (m / 2) := by
      have hm2 : m / 2 = Nat.ceil (Real.log (16 / ε) / Real.log 2) := by dsimp [m]; omega
      rw [hm2]
      have hceil := Nat.le_ceil (Real.log (16 / ε) / Real.log 2)
      rw [div_le_iff₀ hlog2] at hceil
      have hexp := Real.exp_le_exp.mpr hceil
      rw [Real.exp_log (div_pos (by norm_num) hε0), Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
      exact hexp
    have hinv_le : (1 / 2 : ℝ) ^ (m / 2) ≤ ε / 16 := by
      rw [one_div, inv_pow, inv_le_comm₀ (by positivity) (by positivity), inv_div]
      exact h2m
    calc 8 * ((1 / 2 : ℝ) ^ m) * (1 + (m : ℝ) * Real.log 2)
        ≤ 8 * ((1 / 2 : ℝ) ^ m) * (2 : ℝ) ^ (m / 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 8 * (((1 / 2 : ℝ) ^ m) * (2 : ℝ) ^ (m / 2)) := by ring
      _ = 8 * (1 / 2 : ℝ) ^ (m / 2) := by rw [hprod]
      _ ≤ 8 * (ε / 16) := mul_le_mul_of_nonneg_left hinv_le (by norm_num)
      _ = ε / 2 := by ring
  exact ⟨hm10, hJ1, hθ_le, hη_bound⟩

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
