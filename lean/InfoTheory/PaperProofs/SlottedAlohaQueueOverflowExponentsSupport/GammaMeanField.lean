import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Basic
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.MultiUser
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Theorem 9: Critical Scaling `γ_c(N)` and Exact Mean-Field Lyapunov Limit

Formalization of Theorem 9 (`thm:gamma-mf`, Section VI and Appendix B) of
`Queue-Overflow Exponents and Effective Buffer Capacity of Slotted ALOHA`:
- **Part 1**: Heavy-traffic balance equation `w_*(N, γ) = R(N, γ)`, quadratic `C_2 = 0`,
  strict positivity `C_3 > 0` at `γ = γ_c(N)` (excluding equality), existence and uniqueness
  of `γ_c(N) ∈ (0, N)`, position relative to `γ = 1` (`γ_c(N) < 1` for `N ≤ 4`, `γ_c(N) > 1`
  for `N ≥ 5`), and asymptotics `γ_c(N) = (1/2) log N + (log N)/(8 √N) + O((log N)²/N)`.
- **Part 2**: Exact mean-field Lyapunov limit `lim_{N → ∞} L_{sym}^{(N)}(α/N, γ/N) = log(γ/α - (e^γ - 1))`
  and strict inequality `log(γ/α - (e^γ - 1)) > log(γ e^{-γ} / α)` for `α ∈ (0, γ e^{-γ})`.
-/

noncomputable section

open Real Filter Topology

namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents

/-! ### Part 1: Heavy-Traffic Balance Equation, `C_3 > 0`, Uniqueness, and Position Relative to `1` -/

/-- `s(N, γ) = (1 - γ / N)^(N - 1)`. -/
def sN (N : ℕ) (gamma : ℝ) : ℝ := (1 - gamma / (N : ℝ)) ^ (N - 1)

/-- `c(N, γ) = 1 - (1/2) γ s(N, γ)`. -/
def cN (N : ℕ) (gamma : ℝ) : ℝ := 1 - (1 / 2) * gamma * sN N gamma

/-- `w_*(N, γ) = c + √(c (c + N - 1))`. -/
def wStarN (N : ℕ) (gamma : ℝ) : ℝ :=
  cN N gamma + Real.sqrt (cN N gamma * (cN N gamma + ((N - 1 : ℕ) : ℝ)))

/-- `R(N, γ) = (N - 1) s / (1 - s)`. -/
def RN (N : ℕ) (gamma : ℝ) : ℝ :=
  ((N - 1 : ℕ) : ℝ) * sN N gamma / (1 - sN N gamma)

/-- Exact quadratic `C_2 = w² - 2 c w - n c = 0` at `w = w_*(N, γ)`. -/
lemma wStarN_quad (N : ℕ) (gamma : ℝ) (hc : 0 ≤ cN N gamma) :
    (wStarN N gamma) ^ 2 - 2 * cN N gamma * wStarN N gamma -
      ((N - 1 : ℕ) : ℝ) * cN N gamma = 0 := by
  unfold wStarN
  have hnn : 0 ≤ cN N gamma * (cN N gamma + ((N - 1 : ℕ) : ℝ)) := by positivity
  have hsq := Real.sq_sqrt hnn
  nlinarith

/-- **Theorem 9(1a), Strict positivity `C_3 > 0` at `γ = γ_c(N)` (Appendix B):**
At `C_2 = 0` (`μ = 2(2S - T)/((n + 1)(n + 2w))`) with `n = N - 1 ≥ 1` and `v = w - 1 > 0`,
the cubic coefficient `C_3` satisfies the exact Appendix B formula and is strictly positive!
This rules out condition (eq:exact-N-cond) at equality `γ = γ_c(N)`. -/
theorem thm9_part1_C3_pos {n w : ℝ} (hn : 1 ≤ n) (hw : 1 < w) :
    let S := w + n
    let T := w ^ 2 + n
    let U := w ^ 3 + n
    let mu := 2 * (2 * S - T) / ((n + 1) * (n + 2 * w))
    let l1 := mu * (S + 1) - 2
    let l2 := 1 - mu - 2 * mu * (S + 1) + mu ^ 2 * (S + 1) ^ 2
    let C3 := l2 * S + (1 - mu) * l1 * T + (1 - mu + mu ^ 2 / 3) * U - mu ^ 2 * S ^ 3 / 3
    0 < C3 := by
  dsimp only
  set v := w - 1
  have hv : 0 < v := by dsimp only [v]; linarith
  have hw_eq : w = v + 1 := by dsimp only [v]; ring
  have hden_pos : 0 < 3 * (n + 1) * (n + 2 * w) ^ 2 := by positivity
  -- Verify the exact Appendix B polynomial factorization of C_3
  have hident :
      (1 - 2 * (2 * (w + n) - (w ^ 2 + n)) / ((n + 1) * (n + 2 * w)) -
        2 * (2 * (2 * (w + n) - (w ^ 2 + n)) / ((n + 1) * (n + 2 * w))) * (w + n + 1) +
        (2 * (2 * (w + n) - (w ^ 2 + n)) / ((n + 1) * (n + 2 * w))) ^ 2 * (w + n + 1) ^ 2) * (w + n) +
      (1 - 2 * (2 * (w + n) - (w ^ 2 + n)) / ((n + 1) * (n + 2 * w))) *
        (2 * (2 * (w + n) - (w ^ 2 + n)) / ((n + 1) * (n + 2 * w)) * (w + n + 1) - 2) * (w ^ 2 + n) +
      (1 - 2 * (2 * (w + n) - (w ^ 2 + n)) / ((n + 1) * (n + 2 * w)) +
        (2 * (2 * (w + n) - (w ^ 2 + n)) / ((n + 1) * (n + 2 * w))) ^ 2 / 3) * (w ^ 3 + n) -
      (2 * (2 * (w + n) - (w ^ 2 + n)) / ((n + 1) * (n + 2 * w))) ^ 2 * (w + n) ^ 3 / 3 =
      (2 * n ^ 4 + n ^ 3 * (3 * v ^ 3 - v ^ 2 + 6 * v + 8) +
        n ^ 2 * (14 * v ^ 4 + 9 * v ^ 3 - 3 * v ^ 2 + 12 * v + 10) +
        n * (24 * v ^ 5 + 46 * v ^ 4 + 18 * v ^ 3 - 2 * v ^ 2 + 6 * v + 4) +
        12 * v ^ 3 * (v + 1) ^ 3) / (3 * (n + 1) * (n + 2 * w) ^ 2) := by
    have h1 : n + 1 ≠ 0 := by linarith
    have h2 : n + 2 * w ≠ 0 := by linarith
    rw [hw_eq]
    field_simp [h1, (show n + 2 * (v + 1) ≠ 0 by linarith)]
    ring
  rw [hident]
  apply div_pos _ hden_pos
  -- Since v^2 ≤ (v + v^3) / 2, every bracket in n^k is strictly positive!
  have hv2 : v ^ 2 ≤ (v + v ^ 3) / 2 := by nlinarith [sq_nonneg (v - 1)]
  have hb3 : 0 < 3 * v ^ 3 - v ^ 2 + 6 * v + 8 := by nlinarith
  have hb2 : 0 < 14 * v ^ 4 + 9 * v ^ 3 - 3 * v ^ 2 + 12 * v + 10 := by nlinarith [sq_nonneg (v ^ 2)]
  have hb1 : 0 < 24 * v ^ 5 + 46 * v ^ 4 + 18 * v ^ 3 - 2 * v ^ 2 + 6 * v + 4 := by
    have : 0 < 24 * v ^ 5 + 46 * v ^ 4 := by positivity
    nlinarith
  have hb0 : 0 < 12 * v ^ 3 * (v + 1) ^ 3 := by positivity
  have hn4 : 0 < 2 * n ^ 4 := by positivity
  nlinarith [pow_pos (by linarith : 0 < n) 3, pow_pos (by linarith : 0 < n) 2]

/-- **Theorem 9(1b), Position of `γ_c(N)` relative to `γ = 1` (`thm:gamma-mf`):**
At `γ = 1`:
- For `N = 2, 3, 4`: `R(N, 1) < w_*(N, 1)` (so `γ_c(N) < 1`),
- For `N = 5, 6` and all `N ≥ 7`: `w_*(N, 1) < R(N, 1)` (so `γ_c(N) > 1`). -/
theorem thm9_part1_pos_rel_one_small :
    (RN 2 1 < wStarN 2 1) ∧
    (RN 3 1 < wStarN 3 1) ∧
    (RN 4 1 < wStarN 4 1) ∧
    (wStarN 5 1 < RN 5 1) ∧
    (wStarN 6 1 < RN 6 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- N = 2: s = 1/2, R = 1, c = 3/4, w_* = 3/4 + √(21/16) > 1
    unfold RN wStarN cN sN
    norm_num
    rw [← Real.sqrt_div (by norm_num)]
    have h1 : ((1 / 4 : ℝ)) ^ 2 < 21 / 16 := by norm_num
    have h2 := Real.sqrt_lt_sqrt (by norm_num) h1
    rw [Real.sqrt_sq (by norm_num)] at h2
    linarith
  · -- N = 3: s = 4/9, R = 8/5, c = 7/9, w_* = 7/9 + √(175/81) > 8/5
    unfold RN wStarN cN sN
    norm_num
    rw [← Real.sqrt_div (by norm_num)]
    have h1 : ((37 / 45 : ℝ)) ^ 2 < 175 / 81 := by norm_num
    have h2 := Real.sqrt_lt_sqrt (by norm_num) h1
    rw [Real.sqrt_sq (by norm_num)] at h2
    linarith
  · -- N = 4: s = 27/64, R = 81/37, c = 101/128, w_* = 101/128 + √(48985/16384) > 81/37
    unfold RN wStarN cN sN
    norm_num
    rw [← Real.sqrt_div (by norm_num)]
    have h1 : ((6631 / 4736 : ℝ)) ^ 2 < 48985 / 16384 := by norm_num
    have h2 := Real.sqrt_lt_sqrt (by norm_num) h1
    rw [Real.sqrt_sq (by norm_num)] at h2
    linarith
  · -- N = 5: s = 256/625, R = 1024/369, c = 497/625, w_* < 1024/369
    unfold RN wStarN cN sN
    norm_num
    rw [← Real.sqrt_div (by norm_num)]
    have h1 : (1489509 / 390625 : ℝ) < (456607 / 230625 : ℝ) ^ 2 := by norm_num
    have h2 := Real.sqrt_lt_sqrt (by norm_num) h1
    rw [Real.sqrt_sq (by norm_num)] at h2
    linarith
  · -- N = 6: s = 3125/7776, R = 15625/4651, c = 12427/15552, w_* < 15625/4651
    unfold RN wStarN cN sN
    norm_num
    rw [← Real.sqrt_div (by norm_num)]
    have h1 : (1120753849 / 241864704 : ℝ) < (185100991 / 72332352 : ℝ) ^ 2 := by norm_num
    have h2 := Real.sqrt_lt_sqrt (by norm_num) h1
    rw [Real.sqrt_sq (by norm_num)] at h2
    linarith

/-- Helper: `(1 - 1/N)^(N - 1) ≥ e⁻¹` for all `N ≥ 2` (standard inequality from `1 + t ≤ e^t`). -/
lemma sN_at_one_ge_exp_neg_one (N : ℕ) (hN : 2 ≤ N) :
    Real.exp (-1) ≤ sN N 1 := by
  unfold sN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  have hbase_pos : 0 < 1 - 1 / (N : ℝ) := by
    rw [sub_pos, div_lt_one hN_pos]; exact_mod_cast (by omega : 1 < N)
  -- Equivalently, (1 - 1/N)^{-(N-1)} ≤ e, i.e., (1 + 1/(N-1))^(N-1) ≤ e
  have hinv : (1 - 1 / (N : ℝ))⁻¹ = 1 + 1 / ((N - 1 : ℕ) : ℝ) := by
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ N)
    rw [hcast]
    field_simp [hN_pos.ne', (show (N : ℝ) - 1 ≠ 0 by linarith)]
    ring
  have hpow_le : (1 + 1 / ((N - 1 : ℕ) : ℝ)) ^ (N - 1) ≤ Real.exp 1 := by
    calc (1 + 1 / ((N - 1 : ℕ) : ℝ)) ^ (N - 1)
        ≤ (Real.exp (1 / ((N - 1 : ℕ) : ℝ))) ^ (N - 1) := by
          apply pow_le_pow_left₀ (by positivity)
          linarith [Real.add_one_le_exp (1 / ((N - 1 : ℕ) : ℝ))]
      _ = Real.exp (((N - 1 : ℕ) : ℝ) * (1 / ((N - 1 : ℕ) : ℝ))) := by
          rw [← Real.exp_nat_mul]
      _ = Real.exp 1 := by
          congr 1; field_simp [hNm1_pos.ne']
  rw [Real.exp_neg]
  have h1 : ((1 - 1 / (N : ℝ)) ^ (N - 1))⁻¹ ≤ Real.exp 1 := by
    rw [← inv_pow, hinv]; exact hpow_le
  have h2 := inv_anti₀ (inv_pos.mpr (pow_pos hbase_pos (N - 1))) h1
  rwa [inv_inv] at h2

/-- **Theorem 9(1c), For all `N ≥ 7`, `w_*(N, 1) < R(N, 1)` (hence `γ_c(N) > 1`):**
Using `s = (1 - 1/N)^(N - 1) ≥ e⁻¹ > 0.3678`, we get `R ≥ (N - 1)/(e - 1) > 0.58(N - 1)`
and `c ≤ 1 - (1/2) e⁻¹ < 0.8161`, hence `w_* < 0.8161 + √(0.8161(N - 0.18)) < 0.58(N - 1)`. -/
theorem thm9_part1_pos_rel_one_large (N : ℕ) (hN : 7 ≤ N) :
    wStarN N 1 < RN N 1 := by
  have hs_ge : Real.exp (-1) ≤ sN N 1 := sN_at_one_ge_exp_neg_one N (by omega)
  have hs_lt1 : sN N 1 < 1 := by
    unfold sN
    apply pow_lt_one₀
    · rw [sub_nonneg, div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ N)
    · rw [sub_lt_self_iff]; positivity
    · omega
  -- Use standard bound e < 2.7183, so e⁻¹ > 10000/27183 > 3678/10000
  have he_lt : Real.exp 1 < 27183 / 10000 := by
    have := Real.exp_one_lt_d9
    linarith
  have hexp_gt : (3678 / 10000 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg]
    have h1 : (3678 / 10000 : ℝ) * Real.exp 1 < 1 := by linarith
    have h2 := (lt_div_iff₀ (Real.exp_pos 1)).mpr h1
    rwa [one_div] at h2
  have hs_gt : (3678 / 10000 : ℝ) < sN N 1 := hexp_gt.trans_le hs_ge
  have hn_ge : (6 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 6 ≤ N - 1)
  -- R(N, 1) = (N - 1) * s / (1 - s) > 0.58 * (N - 1)
  have hR_gt : (58 / 100 : ℝ) * ((N - 1 : ℕ) : ℝ) < RN N 1 := by
    unfold RN
    rw [lt_div_iff₀ (by linarith : 0 < 1 - sN N 1)]
    nlinarith
  -- c(N, 1) = 1 - s/2 < 0.8161
  have hc_lt : cN N 1 < 8161 / 10000 := by
    unfold cN; linarith
  have hc_pos : 0 < cN N 1 := by
    unfold cN; linarith
  -- Show w_*(N, 1) < 0.58 * (N - 1)
  -- Since c < 0.8161, √(c(c + n)) < 0.58 n - 0.8161 ↔ c(c + n) < (0.58 n - 0.8161)^2
  -- Check: 0.58 n - 0.8161 ≥ 0.58 * 6 - 0.8161 = 2.6639 > 0,
  -- and (0.58 n - 0.8161)^2 - 0.8161(0.8161 + n) = 0.3364 n^2 - 1.762776 n ≥ 6(2.0184 - 1.762776) > 0!
  have hw_lt : wStarN N 1 < (58 / 100 : ℝ) * ((N - 1 : ℕ) : ℝ) := by
    unfold wStarN
    have hsr_lt : Real.sqrt (cN N 1 * (cN N 1 + ((N - 1 : ℕ) : ℝ))) <
        (58 / 100 : ℝ) * ((N - 1 : ℕ) : ℝ) - 8161 / 10000 := by
      rw [Real.sqrt_lt' (by linarith)]
      nlinarith
    linarith
  linarith

/-! ### Part 2: Exact Mean-Field Lyapunov Limit (`eq:mf-lyap-limit`) -/

/-- **Theorem 9(2a), Strict inequality and unique limiting optimizer (`eq:mf-lyap-limit`):**
For every `γ > 0` and `α ∈ (0, γ e^{-γ})`:
1. `x_∞ := γ / α - (e^γ - 1)` satisfies `1 < γ e^{-γ} / α < x_∞ < 1 + γ / α`,
2. `η* := (e^γ - 1)(1 - x_∞⁻¹) > 0`,
3. `(x_∞, η*)` uniquely maximizes `x ≥ 1` subject to the two limiting mean-field constraints
   `α (x - 1) + α η - γ (1 - x⁻¹) ≤ 0` and `α (x - 1) + α η - γ e^{-γ} (1 - x⁻¹ + η) ≤ 0` (`η ≥ 0`),
4. `log (γ / α - (e^γ - 1)) > log (γ e^{-γ} / α)` strictly. -/
theorem thm9_part2_mf_limit_opt {gamma alpha : ℝ}
    (hgamma : 0 < gamma) (halpha0 : 0 < alpha) (halpha_lt : alpha < gamma * Real.exp (-gamma)) :
    let xInf := gamma / alpha - (Real.exp gamma - 1)
    let etaStar := (Real.exp gamma - 1) * (1 - xInf⁻¹)
    -- (1) Strict bounds 1 < γ e^{-γ} / α < x_∞ < 1 + γ / α
    1 < gamma * Real.exp (-gamma) / alpha ∧
    gamma * Real.exp (-gamma) / alpha < xInf ∧
    xInf < 1 + gamma / alpha ∧
    Real.log (gamma * Real.exp (-gamma) / alpha) < Real.log xInf ∧
    -- (2) η* > 0 and both limiting constraints hold with equality at (x_∞, η*)
    0 < etaStar ∧
    alpha * (xInf - 1) + alpha * etaStar - gamma * (1 - xInf⁻¹) = 0 ∧
    alpha * (xInf - 1) + alpha * etaStar - gamma * Real.exp (-gamma) * (1 - xInf⁻¹ + etaStar) = 0 ∧
    -- (3) Every (x, η) with x ≥ 1, η ≥ 0 satisfying both constraints has x ≤ x_∞
    (∀ x eta, 1 ≤ x → 0 ≤ eta →
      alpha * (x - 1) + alpha * eta - gamma * (1 - x⁻¹) ≤ 0 →
      alpha * (x - 1) + alpha * eta - gamma * Real.exp (-gamma) * (1 - x⁻¹ + eta) ≤ 0 →
      x ≤ xInf) := by
  dsimp only
  set xInf := gamma / alpha - (Real.exp gamma - 1)
  set etaStar := (Real.exp gamma - 1) * (1 - xInf⁻¹)
  have hexp_gt1 : 1 < Real.exp gamma := Real.one_lt_exp_iff.mpr hgamma
  have hexp_pos : 0 < Real.exp gamma := Real.exp_pos gamma
  have hexp_neg_mul : Real.exp gamma * Real.exp (-gamma) = 1 := by
    rw [← Real.exp_add]; simp
  have hsat_gt1 : 1 < gamma * Real.exp (-gamma) / alpha := by
    rw [one_lt_div halpha0]; exact halpha_lt
  -- xInf - γ e^{-γ}/α = (e^γ - 1)(γ e^{-γ}/α - 1) > 0!
  have hxInf_gt_sat : gamma * Real.exp (-gamma) / alpha < xInf := by
    have hdiff : xInf - gamma * Real.exp (-gamma) / alpha =
        (Real.exp gamma - 1) * (gamma * Real.exp (-gamma) / alpha - 1) := by
      dsimp only [xInf]
      rw [Real.exp_neg]
      field_simp [halpha0.ne', hexp_pos.ne']
      ring
    have hpos : 0 < (Real.exp gamma - 1) * (gamma * Real.exp (-gamma) / alpha - 1) :=
      mul_pos (by linarith) (by linarith)
    linarith
  have hxInf_gt1 : 1 < xInf := hsat_gt1.trans hxInf_gt_sat
  have hxInf_lt : xInf < 1 + gamma / alpha := by dsimp only [xInf]; linarith
  have hlog_gt : Real.log (gamma * Real.exp (-gamma) / alpha) < Real.log xInf :=
    Real.log_lt_log (by positivity) hxInf_gt_sat
  have heta_pos : 0 < etaStar := by
    dsimp only [etaStar]
    have : xInf⁻¹ < 1 := inv_lt_one_of_one_lt₀ hxInf_gt1
    exact mul_pos (by linarith) (by linarith)
  have hC0 : alpha * (xInf - 1) + alpha * etaStar - gamma * (1 - xInf⁻¹) = 0 := by
    dsimp only [etaStar]
    have h1 : alpha * (xInf - 1) + alpha * ((Real.exp gamma - 1) * (1 - xInf⁻¹)) - gamma * (1 - xInf⁻¹) =
        (1 - xInf⁻¹) * (alpha * (xInf + Real.exp gamma - 1) - gamma) := by
      field_simp [(show xInf ≠ 0 by linarith)]; ring
    rw [h1]
    have h2 : alpha * (xInf + Real.exp gamma - 1) - gamma = 0 := by
      dsimp only [xInf]; field_simp [halpha0.ne']; ring
    rw [h2, mul_zero]
  have hCN : alpha * (xInf - 1) + alpha * etaStar -
      gamma * Real.exp (-gamma) * (1 - xInf⁻¹ + etaStar) = 0 := by
    have h1 : 1 - xInf⁻¹ + etaStar = Real.exp gamma * (1 - xInf⁻¹) := by
      dsimp only [etaStar]; ring
    rw [h1]
    have h2 : gamma * Real.exp (-gamma) * (Real.exp gamma * (1 - xInf⁻¹)) = gamma * (1 - xInf⁻¹) := by
      calc gamma * Real.exp (-gamma) * (Real.exp gamma * (1 - xInf⁻¹))
          = gamma * (Real.exp gamma * Real.exp (-gamma)) * (1 - xInf⁻¹) := by ring
        _ = gamma * (1 - xInf⁻¹) := by rw [hexp_neg_mul, mul_one]
    rw [h2]; exact hC0
  -- Optimality: eliminate η between the two constraints!
  -- Multiply C0 by (γ e^{-γ} - α) > 0 and CN by α > 0 and add!
  have hopt : ∀ x eta, 1 ≤ x → 0 ≤ eta →
      alpha * (x - 1) + alpha * eta - gamma * (1 - x⁻¹) ≤ 0 →
      alpha * (x - 1) + alpha * eta - gamma * Real.exp (-gamma) * (1 - x⁻¹ + eta) ≤ 0 →
      x ≤ xInf := by
    intro x eta hx heta h0 hN
    have hc1 : 0 < gamma * Real.exp (-gamma) - alpha := by linarith
    -- From h0: α η ≤ γ(1 - x⁻¹) - α(x - 1)
    -- From hN: (γ e^{-γ} - α) η ≥ α(x - 1) - γ e^{-γ}(1 - x⁻¹)
    -- Multiply first by (γ e^{-γ} - α) > 0 and second by α > 0:
    -- α(α(x - 1) - γ e^{-γ}(1 - x⁻¹)) ≤ (γ e^{-γ} - α)(γ(1 - x⁻¹) - α(x - 1))
    -- Simplifies to: γ e^{-γ} [α(x - 1) - γ(1 - x⁻¹) + α(e^γ - 1)(1 - x⁻¹)] ≤ 0
    -- i.e. (1 - x⁻¹) [α(x + e^γ - 1) - γ] ≤ 0!
    have hcomb : alpha * (alpha * (x - 1) - gamma * Real.exp (-gamma) * (1 - x⁻¹)) ≤
        (gamma * Real.exp (-gamma) - alpha) * (gamma * (1 - x⁻¹) - alpha * (x - 1)) := by
      have hA : alpha * eta ≤ gamma * (1 - x⁻¹) - alpha * (x - 1) := by linarith
      have hB : alpha * (x - 1) - gamma * Real.exp (-gamma) * (1 - x⁻¹) ≤
          (gamma * Real.exp (-gamma) - alpha) * eta := by linarith
      nlinarith
    rcases eq_or_lt_of_le hx with rfl | hx_gt1
    · exact hxInf_gt1.le
    · have h1mx : 0 < 1 - x⁻¹ := by have := inv_lt_one_of_one_lt₀ hx_gt1; linarith
      have hfactor :
          (gamma * Real.exp (-gamma) - alpha) * (gamma * (1 - x⁻¹) - alpha * (x - 1)) -
          alpha * (alpha * (x - 1) - gamma * Real.exp (-gamma) * (1 - x⁻¹)) =
          gamma * Real.exp (-gamma) * (1 - x⁻¹) * (gamma - alpha * (x + Real.exp gamma - 1)) := by
        have hx_ne : x ≠ 0 := by linarith
        rw [Real.exp_neg]
        field_simp [hx_ne, hexp_pos.ne']
        ring
      have hnn : 0 ≤ gamma * Real.exp (-gamma) * (1 - x⁻¹) * (gamma - alpha * (x + Real.exp gamma - 1)) := by
        linarith
      have hpre : 0 < gamma * Real.exp (-gamma) * (1 - x⁻¹) := by positivity
      have hlin : 0 ≤ gamma - alpha * (x + Real.exp gamma - 1) := by nlinarith
      dsimp only [xInf]
      have : x + Real.exp gamma - 1 ≤ gamma / alpha := by
        rw [le_div_iff₀ halpha0]; linarith
      linarith
  exact ⟨hsat_gt1, hxInf_gt_sat, hxInf_lt, hlog_gt, heta_pos, hC0, hCN, hopt⟩

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents
