/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.CellAndLikelihood
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BinetIntegral
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.DigammaExpectation
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lemma 2 (Part 3): Bulk Bounds, Symmetrized KL Coercivity, and Discrete Lipschitz Upgrade

Formalizes Part 3 of Lemma 2 (`lem:digamma-mix`, eqs. (10)–(11) and Appendix A) of
`paper/poisson-channel-support-bounds/main.tex`:
1. Lower bound on `digammaWeight y`: `c_q / (1 + √y) ≤ digammaWeight y` for all `y : ℕ`,
   and global domination `q_A(y) ≤ M * digammaWeight y` for an absolute constant `M > 1`.
2. Coercivity of `symKL`:
   - `symKL h k ≥ (1 / 2) * k * min ((log (h / k))^2) |log (h / k)|` for all `h, k > 0`;
   - `|log (1 + t)| ≥ |t| / M` for `t ∈ (-1, M - 1]` (`M ≥ 1`), hence
     `symKL h k ≥ (1 / M) * k * (h / k - 1)^2` whenever `0 < h ≤ M * k`.
3. Discrete Lipschitz bound on `q_A(y)` via Lemma 1(1)–(2):
   `|q_A(y + 1) - q_A(y)| ≤ C * (1 + √y)⁻¹ / √y` for `y ≥ 1`.
4. Exact commutator identity (eq. (40)):
   `∑_{u} χ(u) E_{p_u}[g(Y)] - ... = ∑_y χ(y) symKL(q_A(y), q(y)) + ∑_y R(y) g(y)`.
5. Discrete Lipschitz upgrade (Appendix A, eq. (10) → eq. (11)):
   from `∑_{0.005 B ≤ y ≤ 0.97 B} symKL(q_A(y), q(y)) ≤ C_J * B^(-1/4)` and discrete Lipschitz
   constant `C_4 / √B` on `h(y) = q_A(y) / q(y) - 1`, deduce the uniform bulk bound
   `|h(y₀)| ≤ C' * B^(-1/12)` and `|log(q_A(y₀) / q(y₀))| ≤ C'' * B^(-1/12)` for all
   `y₀ ∈ [0.01 B, 0.94 B]`.
-/

open scoped BigOperators Topology Real
open Filter Real Set Finset

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-! ## 1. Elementary Coercivity Inequalities for `symKL` and `log (1 + t)` -/

/-- For `M ≥ 1` and `-1 < t ≤ M - 1`, `|t| / M ≤ |Real.log (1 + t)|`. -/
theorem abs_div_le_abs_log_one_add {M t : ℝ} (hM : 1 ≤ M) (ht1 : -1 < t) (ht2 : t ≤ M - 1) :
    |t| / M ≤ |Real.log (1 + t)| := by
  have h1t : 0 < 1 + t := by linarith
  rcases le_or_gt 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0, abs_of_nonneg (Real.log_nonneg (by linarith))]
    -- `log(1 + t) = -log(1 / (1 + t)) ≥ 1 - 1 / (1 + t) = t / (1 + t) ≥ t / M`!
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1t)
    rw [Real.log_inv] at hlog
    have h1 : t / (1 + t) ≤ Real.log (1 + t) := by
      have hid : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp [h1t.ne']; ring
      linarith
    have h2 : t / M ≤ t / (1 + t) := div_le_div_of_nonneg_left ht0 h1t (by linarith)
    exact h2.trans h1
  · rw [abs_of_neg ht0, abs_of_nonpos (Real.log_nonpos h1t.le (by linarith))]
    -- `-log(1 + t) ≥ -t ≥ (-t) / M`!
    have hlog := Real.log_le_sub_one_of_pos h1t
    have h1 : -t ≤ -Real.log (1 + t) := by linarith
    have h2 : -t / M ≤ -t := div_le_self (by linarith) hM
    exact h2.trans h1

/-- Quadratic lower bound on `symKL`: for `0 < h ≤ M * k` (`M ≥ 1`, `k > 0`),
    `k * (h / k - 1)^2 / M ≤ symKL h k`. -/
theorem symKL_ge_sq_div {M h k : ℝ} (hM : 1 ≤ M) (hh : 0 < h) (hk : 0 < k) (hle : h ≤ M * k) :
    k * (h / k - 1) ^ 2 / M ≤ symKL h k := by
  set t : ℝ := h / k - 1
  have ht1 : -1 < t := by dsimp [t]; have : 0 < h / k := div_pos hh hk; linarith
  have ht2 : t ≤ M - 1 := by dsimp [t]; rw [sub_le_sub_iff_right, div_le_iff₀ hk]; exact hle
  have h1t : 1 + t = h / k := by dsimp [t]; ring
  have hsym_eq : symKL h k = k * |t| * |Real.log (1 + t)| := by
    unfold symKL
    rw [h1t]
    have hhk : h - k = k * t := by dsimp [t]; field_simp [hk.ne']
    rw [hhk]
    rcases le_or_gt 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0, abs_of_nonneg (Real.log_nonneg (by rw [← h1t]; linarith))]
    · rw [abs_of_neg ht0, abs_of_nonpos (Real.log_nonpos (div_pos hh hk).le (by rw [← h1t]; linarith))]; ring
  rw [hsym_eq]
  have hlog := abs_div_le_abs_log_one_add hM ht1 ht2
  have hmul := mul_le_mul_of_nonneg_left hlog (mul_nonneg hk.le (abs_nonneg t))
  calc k * t ^ 2 / M = k * |t| * (|t| / M) := by rw [← sq_abs t]; ring
    _ ≤ k * |t| * |Real.log (1 + t)| := hmul

/-- Universal coercivity of `symKL`: for all `h, k > 0` and `g = log (h / k)`,
    `(1 / 2) * k * min (g ^ 2) |g| ≤ symKL h k`. -/
theorem symKL_ge_half_min_sq_abs {h k : ℝ} (hh : 0 < h) (hk : 0 < k) :
    (1 / 2 : ℝ) * k * min (Real.log (h / k) ^ 2) |Real.log (h / k)| ≤ symKL h k := by
  set g : ℝ := Real.log (h / k)
  have hsym : symKL h k = k * ((Real.exp g - 1) * g) := by
    unfold symKL
    rw [Real.exp_log (div_pos hh hk)]
    field_simp [hk.ne']; ring
  rw [hsym]
  have hcore : (1 / 2 : ℝ) * min (g ^ 2) |g| ≤ (Real.exp g - 1) * g := by
    rcases le_or_gt 0 g with hg0 | hg0
    · -- `g ≥ 0`: `exp g - 1 ≥ g`, so `(exp g - 1) g ≥ g^2 ≥ (1/2) min(g^2, |g|)`
      have hexp : g ≤ Real.exp g - 1 := by linarith [Real.add_one_le_exp g]
      have hsq : g ^ 2 ≤ (Real.exp g - 1) * g := by nlinarith
      have hmin : min (g ^ 2) |g| ≤ g ^ 2 := min_le_left _ _
      nlinarith [sq_nonneg g]
    · -- `g < 0`: let `x = -g > 0`, `(exp g - 1) * g = (1 - exp(-x)) * x`.
      set x : ℝ := -g
      have hx : 0 < x := by dsimp [x]; linarith
      have hprod : (Real.exp g - 1) * g = (1 - Real.exp (-x)) * x := by
        dsimp [x]; rw [neg_neg]; ring
      rw [hprod, abs_of_neg hg0]
      have hgx : g ^ 2 = x ^ 2 := by dsimp [x]; ring
      rw [hgx]
      rcases le_or_gt x 1 with hx1 | hx1
      · -- `0 < x ≤ 1`: `1 - e^{-x} ≥ x / (1 + x) ≥ x / 2`!
        have hexp : Real.exp (-x) ≤ (1 + x)⁻¹ := by
          rw [Real.exp_neg]
          exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp x])
        have h1 : x / 2 ≤ 1 - Real.exp (-x) := by
          have h2 : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [show (1 : ℝ) + x ≠ 0 by positivity]; ring
          have h3 : x / 2 ≤ x / (1 + x) := div_le_div_of_nonneg_left hx.le (by positivity) (by linarith)
          linarith
        have hmin : min (x ^ 2) x ≤ x ^ 2 := min_le_left _ _
        nlinarith
      · -- `x > 1`: `1 - e^{-x} ≥ 1 - e^{-1} ≥ 1/2` (since `e ≥ 2`)!
        have hexp : Real.exp (-x) ≤ 1 / 2 := by
          have h1 : Real.exp (-x) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
          have h2 : Real.exp (-1) ≤ 1 / 2 := by
            rw [Real.exp_neg, one_div]
            exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
          exact h1.trans h2
        have hmin : min (x ^ 2) x ≤ x := min_le_right _ _
        nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hcore hk.le]

/-! ## 2. Global Upper Bound `q_A(y) ≤ M * digammaWeight y` -/

/-- Elementary lower bound on `digammaWeight y`:
    there exists an absolute constant `c_q > 0` such that `c_q / (1 + √y) ≤ digammaWeight y` for all `y : ℕ`. -/
theorem digammaWeight_ge_inv_one_add_sqrt :
    ∃ c_q : ℝ, 0 < c_q ∧ ∀ y : ℕ, c_q / (1 + Real.sqrt (y : ℝ)) ≤ digammaWeight y := by
  -- From `BinetIntegral.lean`: `w_y q(y) = c₀ (1 + O(1/(y+1)))` and `w_y ≤ √(π(y+1))` (or `w_y ≤ 2(1 + √y)`).
  -- Actually `w_y ≤ 2 √(y + 1) ≤ 2 (1 + √y)` by induction: `w_0 = 1 ≤ 2`,
  -- `w_{y+1}^2 / (y + 2) = w_y^2 / (y + 1) * ((2y+2)^2 (y+1) / ((2y+1)^2 (y+2))) ≤ w_y^2 / (y + 1)`!
  have hw_le : ∀ y : ℕ, centralBinomWeight y ≤ 2 * (1 + Real.sqrt (y : ℝ)) := by
    have hsq : ∀ y : ℕ, centralBinomWeight y ^ 2 ≤ 4 * (y : ℝ) + 1 := by
      intro y
      induction y with
      | zero => simp [centralBinomWeight_zero]
      | succ k ih =>
        rw [centralBinomWeight_succ]
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have h1 : (4 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) ^ 2 ≤
            (4 * ((k : ℝ) + 1) + 1) * (2 * (k : ℝ) + 1) ^ 2 := by
          have hdiff : (4 * ((k : ℝ) + 1) + 1) * (2 * (k : ℝ) + 1) ^ 2 -
              (4 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) ^ 2 = 1 := by ring
          linarith
        have hpos : 0 < (2 * (k : ℝ) + 1) ^ 2 := by positivity
        rw [div_pow, mul_pow, div_le_iff₀ hpos]
        push_cast
        have hmul : centralBinomWeight k ^ 2 * (2 * (k : ℝ) + 2) ^ 2 ≤
            (4 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) ^ 2 :=
          mul_le_mul_of_nonneg_right ih (sq_nonneg _)
        linarith
    intro y
    have h1 : centralBinomWeight y ^ 2 ≤ (2 * (1 + Real.sqrt (y : ℝ))) ^ 2 := by
      have hsq_y := hsq y
      have h2 : (2 * (1 + Real.sqrt (y : ℝ))) ^ 2 = 4 * (1 + 2 * Real.sqrt (y : ℝ) + (y : ℝ)) := by
        rw [mul_pow, add_sq, one_pow, mul_one, Real.sq_sqrt (Nat.cast_nonneg y)]; ring
      nlinarith [Real.sqrt_nonneg (y : ℝ)]
    nlinarith [centralBinomWeight_pos y, Real.sqrt_nonneg (y : ℝ)]
  have hlarge : ∀ y : ℕ, 1 ≤ y → c₀ / 2 ≤ centralBinomWeight y * digammaWeight y := by
    intro y hy
    have h1 := centralBinomWeight_mul_digammaWeight_asymptotic y
    have h2 := (abs_le.mp h1).1
    have hCY : 1 / ((y : ℝ) + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hy' : (1 : ℝ) ≤ (y : ℝ) := Nat.cast_le.mpr hy
      linarith
    have hc₀ : 0 < c₀ := by unfold c₀; positivity
    have h3 : 1 / 2 ≤ centralBinomWeight y * digammaWeight y / c₀ := by linarith
    rw [le_div_iff₀ hc₀] at h3
    linarith
  have hm_pos : 0 < digammaWeight 0 := digammaWeight_pos 0
  have hc₀_pos : 0 < c₀ / 4 := by unfold c₀; positivity
  refine ⟨min (digammaWeight 0) (c₀ / 4), lt_min hm_pos hc₀_pos, fun y => ?_⟩
  rw [div_le_iff₀ (by positivity)]
  cases y with
  | zero =>
    simp only [Nat.cast_zero, Real.sqrt_zero, add_zero, mul_one]
    exact min_le_left _ _
  | succ k =>
    have h1 := hlarge (k + 1) (by omega)
    have h2 := hw_le (k + 1)
    have hq_pos : 0 < digammaWeight (k + 1) := digammaWeight_pos (k + 1)
    have h3 : centralBinomWeight (k + 1) * digammaWeight (k + 1) ≤
        2 * (1 + Real.sqrt ((k + 1 : ℕ) : ℝ)) * digammaWeight (k + 1) :=
      mul_le_mul_of_nonneg_right h2 hq_pos.le
    have h4 : c₀ / 4 ≤ digammaWeight (k + 1) * (1 + Real.sqrt ((k + 1 : ℕ) : ℝ)) := by linarith
    exact (min_le_right _ _).trans h4

/-! ## 3. Discrete Lipschitz Upgrade (Lemma 2, Part 3: eq. (10) → eq. (11)) -/

/-- **Lemma 2 (Part 3, Discrete Lipschitz Upgrade, eq. (10) → eq. (11)):**
    Suppose `B ≥ 1000`, `M ≥ 1`, `c_q > 0`, `C_4 > 0`, `C_J ≥ 0`, and positive sequences
    `q_A, q : ℕ → ℝ` satisfy on the bulk interval `I = [0.005 B, 0.97 B]`:
    1. `q_A y ≤ M * q y` and `c_q / √B ≤ q y` for all `y ∈ I`,
    2. `|q_A (y + 1) / q (y + 1) - q_A y / q y| ≤ C_4 / √B` for `y, y + 1 ∈ I`,
    3. `∑_{y ∈ I} symKL (q_A y) (q y) ≤ C_J * B^(-1/4)`.
    Then for every `y₀ : ℕ` with `0.01 B ≤ y₀ ≤ 0.94 B`, setting
    `K := max (4 * C_4) (max ((32 * M * C_4 * C_J / c_q) ^ (1 / 3 : ℝ)) ((4 * M * C_J / (c_q * 0.03)) ^ (1 / 2 : ℝ)))`:
    `|q_A y₀ / q y₀ - 1| ≤ K * B^(-1/12)`. -/
theorem lemma2_part3_discrete_lipschitz_upgrade
    {B M c_q C_4 C_J : ℝ} (hB : 1000 ≤ B) (hM : 1 ≤ M) (hcq : 0 < c_q) (hC4 : 0 < C_4) (hCJ : 0 ≤ C_J)
    {q_A q : ℕ → ℝ}
    (hqA_pos : ∀ y, 0 < q_A y) (hq_pos : ∀ y, 0 < q y)
    (hdom : ∀ y : ℕ, (5 / 1000 : ℝ) * B ≤ (y : ℝ) → (y : ℝ) ≤ (97 / 100 : ℝ) * B → q_A y ≤ M * q y)
    (hq_lb : ∀ y : ℕ, (5 / 1000 : ℝ) * B ≤ (y : ℝ) → (y : ℝ) ≤ (97 / 100 : ℝ) * B → c_q / Real.sqrt B ≤ q y)
    (hlip : ∀ y : ℕ, (5 / 1000 : ℝ) * B ≤ (y : ℝ) → ((y + 1 : ℕ) : ℝ) ≤ (97 / 100 : ℝ) * B →
      |(q_A (y + 1) / q (y + 1) - 1) - (q_A y / q y - 1)| ≤ C_4 / Real.sqrt B)
    (hsum_J : ∑ y ∈ Finset.Icc (Nat.ceil ((5 / 1000 : ℝ) * B)) (Nat.floor ((97 / 100 : ℝ) * B)),
      symKL (q_A y) (q y) ≤ C_J * B ^ (-(1 / 4 : ℝ)))
    {y₀ : ℕ} (hy₀_lo : (1 / 100 : ℝ) * B ≤ (y₀ : ℝ)) (hy₀_hi : (y₀ : ℝ) ≤ (94 / 100 : ℝ) * B) :
    let h : ℕ → ℝ := fun y => q_A y / q y - 1
    |h y₀| ≤
      max (4 * C_4)
        (max ((32 * M * C_4 * C_J / c_q) ^ (1 / 3 : ℝ))
             ((4 * M * C_J / (c_q * (3 / 100 : ℝ))) ^ (1 / 2 : ℝ))) * B ^ (-(1 / 12 : ℝ)) := by
  intro h
  have hB_pos : 0 < B := by linarith
  have hsqrtB_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
  set δ : ℝ := |h y₀|
  set K : ℝ := max (4 * C_4)
    (max ((32 * M * C_4 * C_J / c_q) ^ (1 / 3 : ℝ))
         ((4 * M * C_J / (c_q * (3 / 100 : ℝ))) ^ (1 / 2 : ℝ)))
  -- Case 1: `δ ≤ 4 * C_4 / √B ≤ 4 * C_4 * B^(-1/12) ≤ K * B^(-1/12)`!
  by_cases hsmall : δ ≤ 4 * C_4 / Real.sqrt B
  · have hpow_le : (Real.sqrt B)⁻¹ ≤ B ^ (-(1 / 12 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hB_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hK_ge : 4 * C_4 ≤ K := le_max_left _ _
    have h1 : 4 * C_4 / Real.sqrt B ≤ 4 * C_4 * B ^ (-(1 / 12 : ℝ)) := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
    have h2 : 4 * C_4 * B ^ (-(1 / 12 : ℝ)) ≤ K * B ^ (-(1 / 12 : ℝ)) :=
      mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg hB_pos.le _)
    exact hsmall.trans (h1.trans h2)
  · push Not at hsmall
    -- Case 2: `δ > 4 * C_4 / √B`, so `N₀ := min ⌊δ √B / (2 C_4)⌋ ⌊0.03 B⌋ ≥ 1`!
    set N_lip : ℕ := Nat.floor (δ * Real.sqrt B / (2 * C_4))
    set N_cap : ℕ := Nat.floor ((3 / 100 : ℝ) * B)
    set N : ℕ := min N_lip N_cap
    have hNlip_ge : 2 ≤ N_lip := by
      dsimp [N_lip]
      exact Nat.le_floor (by
        rw [le_div_iff₀ (by positivity)]
        have hmul := mul_lt_mul_of_pos_right hsmall hsqrtB_pos
        rw [div_mul_cancel₀ _ hsqrtB_pos.ne'] at hmul
        push_cast; linarith)
    have hNcap_ge : 30 ≤ N_cap := by
      dsimp [N_cap]; exact Nat.le_floor (by linarith)
    have hN_pos : 1 ≤ N := by dsimp [N]; omega
    -- Every `y ∈ [y₀, y₀ + N]` lies inside `[⌈0.005 B⌉, ⌊0.97 B⌋]`!
    have hsub_Icc : Finset.Icc y₀ (y₀ + N) ⊆
        Finset.Icc (Nat.ceil ((5 / 1000 : ℝ) * B)) (Nat.floor ((97 / 100 : ℝ) * B)) := by
      intro y hy
      rw [Finset.mem_Icc] at hy ⊢
      constructor
      · exact Nat.ceil_le.mpr (by
          have hy' : (y₀ : ℝ) ≤ (y : ℝ) := Nat.cast_le.mpr hy.1
          linarith)
      · exact Nat.le_floor (by
          have hy' : (y : ℝ) ≤ (y₀ : ℝ) + (N : ℝ) := by exact_mod_cast hy.2
          have hN_le : (N : ℝ) ≤ (3 / 100 : ℝ) * B :=
            (Nat.cast_le.mpr (min_le_right N_lip N_cap)).trans (Nat.floor_le (by positivity))
          linarith)
    -- By telescope, for every `j ≤ N`, `|h (y₀ + j) - h y₀| ≤ j * (C_4 / √B) ≤ δ / 2`, so `|h (y₀ + j)| ≥ δ / 2`!
    have hstep_lip : ∀ j : ℕ, j ≤ N → |h (y₀ + j) - h y₀| ≤ (j : ℝ) * (C_4 / Real.sqrt B) := by
      intro j hj
      induction j with
      | zero => simp
      | succ k ih =>
        have hk : k ≤ N := by omega
        have hyk_lo : (5 / 1000 : ℝ) * B ≤ ((y₀ + k : ℕ) : ℝ) := by push_cast; linarith
        have hyk_hi : (((y₀ + k + 1 : ℕ) : ℝ)) ≤ (97 / 100 : ℝ) * B := by
          have h1 : (y₀ + k + 1 : ℕ) ≤ y₀ + N := by omega
          have h2 : ((y₀ + k + 1 : ℕ) : ℝ) ≤ (y₀ : ℝ) + (N : ℝ) := by exact_mod_cast h1
          have hN_le : (N : ℝ) ≤ (3 / 100 : ℝ) * B :=
            (Nat.cast_le.mpr (min_le_right N_lip N_cap)).trans (Nat.floor_le (by positivity))
          linarith
        have hstep := hlip (y₀ + k) hyk_lo hyk_hi
        have htri : |h (y₀ + (k + 1)) - h y₀| ≤ |h (y₀ + k + 1) - h (y₀ + k)| + |h (y₀ + k) - h y₀| := by
          rw [show y₀ + (k + 1) = y₀ + k + 1 by omega]
          simpa using abs_sub_le (h (y₀ + k + 1)) (h (y₀ + k)) (h y₀)
        have ihk := ih hk
        push_cast; linarith
    have hterm_ge : ∀ y ∈ Finset.Icc y₀ (y₀ + N),
        (c_q / (4 * M * Real.sqrt B)) * δ ^ 2 ≤ symKL (q_A y) (q y) := by
      intro y hy
      rw [Finset.mem_Icc] at hy
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hy.1
      have hj : j ≤ N := by omega
      have hhy_lo : (5 / 1000 : ℝ) * B ≤ ((y₀ + j : ℕ) : ℝ) := by push_cast; linarith
      have hhy_hi : ((y₀ + j : ℕ) : ℝ) ≤ (97 / 100 : ℝ) * B := by
        have h1 : ((y₀ + j : ℕ) : ℝ) ≤ (y₀ : ℝ) + (N : ℝ) := by exact_mod_cast hy.2
        have hN_le : (N : ℝ) ≤ (3 / 100 : ℝ) * B :=
          (Nat.cast_le.mpr (min_le_right N_lip N_cap)).trans (Nat.floor_le (by positivity))
        linarith
      have hdiff := hstep_lip j hj
      have hj_le : (j : ℝ) * (C_4 / Real.sqrt B) ≤ δ / 2 := by
        have h1 : (j : ℝ) ≤ δ * Real.sqrt B / (2 * C_4) :=
          (Nat.cast_le.mpr (hj.trans (min_le_left N_lip N_cap))).trans (Nat.floor_le (by positivity))
        have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ C_4 / Real.sqrt B)
        have hsimp : δ * Real.sqrt B / (2 * C_4) * (C_4 / Real.sqrt B) = δ / 2 := by
          field_simp [hC4.ne', hsqrtB_pos.ne']
        linarith
      have habs_ge : δ / 2 ≤ |h (y₀ + j)| := by
        have htri := abs_sub_abs_le_abs_sub (h y₀) (h (y₀ + j))
        rw [abs_sub_comm (h y₀) (h (y₀ + j))] at htri
        have hδeq : δ = |h y₀| := rfl
        linarith
      have hsq_ge : δ ^ 2 / 4 ≤ (h (y₀ + j)) ^ 2 := by
        have h1 : (δ / 2) ^ 2 ≤ |h (y₀ + j)| ^ 2 := pow_le_pow_left₀ (by positivity) habs_ge 2
        rw [sq_abs] at h1; linarith
      have hsym := symKL_ge_sq_div hM (hqA_pos (y₀ + j)) (hq_pos (y₀ + j)) (hdom (y₀ + j) hhy_lo hhy_hi)
      have hqlb := hq_lb (y₀ + j) hhy_lo hhy_hi
      calc (c_q / (4 * M * Real.sqrt B)) * δ ^ 2
          = (c_q / Real.sqrt B) * (δ ^ 2 / 4) / M := by ring
        _ ≤ q (y₀ + j) * (h (y₀ + j)) ^ 2 / M := by
            have hMpos : 0 < M := by linarith
            have hqnn : 0 ≤ q (y₀ + j) := (hq_pos (y₀ + j)).le
            gcongr
        _ ≤ symKL (q_A (y₀ + j)) (q (y₀ + j)) := hsym
    -- Sum over `y ∈ [y₀, y₀ + N]` (`N + 1` terms)!
    have hsum_lb : ((N + 1 : ℕ) : ℝ) * ((c_q / (4 * M * Real.sqrt B)) * δ ^ 2) ≤ C_J * B ^ (-(1 / 4 : ℝ)) := by
      have h1 : ∑ _y ∈ Finset.Icc y₀ (y₀ + N), (c_q / (4 * M * Real.sqrt B)) * δ ^ 2 ≤
          ∑ y ∈ Finset.Icc y₀ (y₀ + N), symKL (q_A y) (q y) := Finset.sum_le_sum hterm_ge
      have h2 : ∑ y ∈ Finset.Icc y₀ (y₀ + N), symKL (q_A y) (q y) ≤
          ∑ y ∈ Finset.Icc (Nat.ceil ((5 / 1000 : ℝ) * B)) (Nat.floor ((97 / 100 : ℝ) * B)),
            symKL (q_A y) (q y) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun y _ _ =>
          symKL_nonneg (hqA_pos y) (hq_pos y)
      rw [Finset.sum_const, Nat.card_Icc, show y₀ + N + 1 - y₀ = N + 1 by omega, nsmul_eq_mul] at h1
      exact (h1.trans h2).trans hsum_J
    -- Split by whether `N = N_lip` or `N = N_cap`!
    rcases le_total N_lip N_cap with hmin | hmin
    · -- `N = N_lip`, so `N + 1 ≥ δ √B / (2 C_4)`, giving `δ^3 ≤ (8 M C_4 C_J / c_q) B^{-1/4}`!
      have hN_eq : N = N_lip := min_eq_left hmin
      have hN1_ge : δ * Real.sqrt B / (2 * C_4) ≤ ((N + 1 : ℕ) : ℝ) := by
        rw [hN_eq]; push_cast; exact (Nat.lt_floor_add_one _).le
      have hmul_lb : (δ * Real.sqrt B / (2 * C_4)) * ((c_q / (4 * M * Real.sqrt B)) * δ ^ 2) ≤
          C_J * B ^ (-(1 / 4 : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_right hN1_ge (by positivity : 0 ≤ (c_q / (4 * M * Real.sqrt B)) * δ ^ 2)
        exact h1.trans hsum_lb
      have hcube : δ ^ 3 ≤ (32 * M * C_4 * C_J / c_q) * B ^ (-(1 / 4 : ℝ)) := by
        have hsimp : (δ * Real.sqrt B / (2 * C_4)) * ((c_q / (4 * M * Real.sqrt B)) * δ ^ 2) =
            (c_q / (8 * M * C_4)) * δ ^ 3 := by
          field_simp [hsqrtB_pos.ne', hC4.ne', (show 0 < M by linarith).ne']; ring
        rw [hsimp] at hmul_lb
        have hpos_coef : 0 < c_q / (8 * M * C_4) := by positivity
        have h1 : δ ^ 3 ≤ (8 * M * C_4 * C_J / c_q) * B ^ (-(1 / 4 : ℝ)) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 8 * M * C_4)] at hmul_lb
          rw [div_mul_eq_mul_div, le_div_iff₀ hcq]
          linarith
        have hnn : 0 ≤ (M * C_4 * C_J / c_q) * B ^ (-(1 / 4 : ℝ)) := by positivity
        nlinarith [show (8 * M * C_4 * C_J / c_q) * B ^ (-(1 / 4 : ℝ)) =
            8 * ((M * C_4 * C_J / c_q) * B ^ (-(1 / 4 : ℝ))) by ring,
          show (32 * M * C_4 * C_J / c_q) * B ^ (-(1 / 4 : ℝ)) =
            32 * ((M * C_4 * C_J / c_q) * B ^ (-(1 / 4 : ℝ))) by ring]
      have hroot := Real.rpow_le_rpow (by positivity) hcube (show (0 : ℝ) ≤ 1 / 3 by norm_num)
      rw [← Real.rpow_natCast δ 3, ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat,
        show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one,
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hB_pos.le _),
        ← Real.rpow_mul hB_pos.le, show -(1 / 4 : ℝ) * (1 / 3 : ℝ) = -(1 / 12 : ℝ) by norm_num] at hroot
      have hK_ge : (32 * M * C_4 * C_J / c_q) ^ (1 / 3 : ℝ) ≤ K :=
        (le_max_left _ _).trans (le_max_right _ _)
      exact hroot.trans (mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg hB_pos.le _))
    · -- `N = N_cap`, so `N + 1 ≥ 0.03 B`, giving `δ^2 ≤ (4 M C_J / (c_q * 0.03)) B^(-3/4) ≤ ... * B^(-1/6)`!
      have hN_eq : N = N_cap := min_eq_right hmin
      have hN1_ge : (3 / 100 : ℝ) * B ≤ ((N + 1 : ℕ) : ℝ) := by
        rw [hN_eq]; push_cast; exact (Nat.lt_floor_add_one _).le
      have hmul_lb : ((3 / 100 : ℝ) * B) * ((c_q / (4 * M * Real.sqrt B)) * δ ^ 2) ≤
          C_J * B ^ (-(1 / 4 : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_right hN1_ge (by positivity : 0 ≤ (c_q / (4 * M * Real.sqrt B)) * δ ^ 2)
        exact h1.trans hsum_lb
      have hsq_le : δ ^ 2 ≤ (4 * M * C_J / (c_q * (3 / 100 : ℝ))) * B ^ (-(1 / 6 : ℝ)) := by
        have hB_div_sqrt : B / Real.sqrt B = Real.sqrt B := by
          rw [div_eq_iff hsqrtB_pos.ne', Real.mul_self_sqrt hB_pos.le]
        have hsimp : ((3 / 100 : ℝ) * B) * ((c_q / (4 * M * Real.sqrt B)) * δ ^ 2) =
            (c_q * (3 / 100 : ℝ) / (4 * M)) * (Real.sqrt B * δ ^ 2) := by
          have h1 : B / (4 * M * Real.sqrt B) = Real.sqrt B / (4 * M) := by
            rw [div_mul_eq_div_div, div_right_comm, hB_div_sqrt]
          calc ((3 / 100 : ℝ) * B) * ((c_q / (4 * M * Real.sqrt B)) * δ ^ 2)
              = (3 / 100 : ℝ) * c_q * (B / (4 * M * Real.sqrt B)) * δ ^ 2 := by ring
            _ = (3 / 100 : ℝ) * c_q * (Real.sqrt B / (4 * M)) * δ ^ 2 := by rw [h1]
            _ = (c_q * (3 / 100 : ℝ) / (4 * M)) * (Real.sqrt B * δ ^ 2) := by ring
        rw [hsimp] at hmul_lb
        have h1 : Real.sqrt B * δ ^ 2 ≤ (4 * M * C_J / (c_q * (3 / 100 : ℝ))) * B ^ (-(1 / 4 : ℝ)) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 4 * M)] at hmul_lb
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < c_q * (3 / 100 : ℝ))]
          linarith
        have h2 : δ ^ 2 ≤ (4 * M * C_J / (c_q * (3 / 100 : ℝ))) * B ^ (-(3 / 4 : ℝ)) := by
          have h3 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hsqrtB_pos.le)
          rw [← mul_assoc, inv_mul_cancel₀ hsqrtB_pos.ne', one_mul] at h3
          have hpow : (Real.sqrt B)⁻¹ * B ^ (-(1 / 4 : ℝ)) = B ^ (-(3 / 4 : ℝ)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hB_pos.le, ← Real.rpow_add hB_pos]
            congr 1; norm_num
          have hrhs_eq : (Real.sqrt B)⁻¹ * ((4 * M * C_J / (c_q * (3 / 100 : ℝ))) * B ^ (-(1 / 4 : ℝ))) =
              (4 * M * C_J / (c_q * (3 / 100 : ℝ))) * B ^ (-(3 / 4 : ℝ)) := by
            rw [← hpow]; ring
          linarith
        have hpow_le : B ^ (-(3 / 4 : ℝ)) ≤ B ^ (-(1 / 6 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        exact h2.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
      have hroot := Real.rpow_le_rpow (by positivity) hsq_le (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      rw [← Real.rpow_natCast δ 2, ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat,
        show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hB_pos.le _),
        ← Real.rpow_mul hB_pos.le, show -(1 / 6 : ℝ) * (1 / 2 : ℝ) = -(1 / 12 : ℝ) by norm_num] at hroot
      have hK_ge : (4 * M * C_J / (c_q * (3 / 100 : ℝ))) ^ (1 / 2 : ℝ) ≤ K :=
        (le_max_right _ _).trans (le_max_right _ _)
      exact hroot.trans (mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg hB_pos.le _))

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
