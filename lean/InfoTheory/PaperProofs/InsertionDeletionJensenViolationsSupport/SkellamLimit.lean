import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.SkellamCrossover
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.BlockPartition
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.SparseEditConverse

/-!
# Theorem 2 (`thm:skellam`): Poisson--Skellam Scaling Limit and Sign-Reversal Crossover

This module completes the proof of Theorem 2 (`thm:skellam`) of the manuscript by assembling:
1. `SkellamEntropy.lean` (`lengthEntropy_tendsto_skellamEntropy_uniform`, `F_skellam`, `G_skellam`),
2. `BlockPartition.lean` (`condEditEntropy_uniform_block_ge`),
3. `SparseEditConverse.lean` (`condEditEntropy_le_general`),
4. `SkellamCrossover.lean` (`G_skellam_small_r`, `G_skellam_large_r`).

Main results:
* `thm2_uniform_limit_uniformInput`: Uniform convergence on compact `[0, R]^2` of
  `I_{U_n}(X^n; Y) - (n - (α + β) log₂ n + F(α, β)) → 0`.
* `thm2_skellam_limit`: Uniform convergence on compact `[0, R]^2` of
  `J_n(α/n, β/n) - (n - (α + β) log₂ n + F(α, β)) → 0`.
* `thm2_jensen_gap_tendsto`: Convergence of the finite-block Jensen gap on chords
  `(0, 0)` to `(r d / n, r i / n)` to `G(r)`.
* `thm2_sign_reversal_crossover`: Strict finite-block Jensen violation for small `r > 0`
  and large `n`, and strict positive Jensen sign for large `r` and large `n`.
-/

namespace InfoTheory.PaperProofs.InsertionDeletionJensenViolations

open scoped BigOperators Classical
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.InsertionDeletionChannel

/-! ### Elementary analytic helpers -/

lemma negPLogP_div_nat {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : 0 < n) :
    negPLogP (α / (n : ℝ)) = (negPLogP α + α * log2 (n : ℝ)) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · simp [negPLogP]
  · have hdiv_pos : 0 < α / (n : ℝ) := div_pos hα_pos hn_pos
    unfold negPLogP log2
    rw [if_neg (not_le.mpr hdiv_pos), if_neg (not_le.mpr hα_pos), Real.log_div (ne_of_gt hα_pos) hn_ne]
    field_simp
    ring

lemma negPLogP_le_one_of_nonneg {x : ℝ} (hx : 0 ≤ x) : negPLogP x ≤ 1 := by
  by_cases h1 : x ≤ 1
  · rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simp [negPLogP]
    · unfold negPLogP log2
      rw [if_neg (not_le.mpr hx_pos)]
      have hlog2 := half_le_log_two
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have h1' := mul_neg_log_le_inv_exp hx_pos
      have hexp : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 1 / 2)]
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      have h2 : -x * (Real.log x / Real.log 2) = -(x * Real.log x) / Real.log 2 := by ring
      rw [h2, div_le_iff₀ hlog2_pos]
      have : -(x * Real.log x) ≤ 1 / 2 := le_trans h1' hexp
      nlinarith
  · push_neg at h1
    have hx_pos : 0 < x := by linarith
    unfold negPLogP log2
    rw [if_neg (not_le.mpr hx_pos)]
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (le_of_lt h1)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have : 0 ≤ x * (Real.log x / Real.log 2) := by positivity
    linarith

lemma F_skellam_ge_neg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    -(2 + 3 * (α + β)) ≤ F_skellam α β := by
  unfold F_skellam
  have hsk : 0 ≤ skellamEntropy α β := skellamEntropy_nonneg hα hβ
  have h1 : negPLogP α ≤ 1 := negPLogP_le_one_of_nonneg hα
  have h2 : negPLogP β ≤ 1 := negPLogP_le_one_of_nonneg hβ
  have hc_nn : 0 ≤ c_const := tsum_nonneg cTerm_nonneg
  have hloge : Real.logb 2 (Real.exp 1) ≤ 2 := by
    rw [Real.logb, Real.log_exp]
    have hlog2 := half_le_log_two
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [div_le_iff₀ hlog2_pos]
    linarith
  nlinarith

/-- Scaled ternary entropy approximation:
`|n * (1 - H_3(α/n, 1 - (α+β)/n, β/n) - (α+β)/n) + (α+β)*c - (n - (α+β)*log₂ n + F(α,β) - H(N_I - N_D))|
  ≤ 4 * (α + β)^2 / n` whenever `(α + β) / n ≤ 1 / 2`. -/
lemma ternaryEntropy_scaled_approx {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) {n : ℕ} (hn : 0 < n)
    (ha_half : (α + β) / (n : ℝ) ≤ 1 / 2) :
    |(n : ℝ) * (1 - ternaryEntropy (α / (n : ℝ)) (β / (n : ℝ)) - (α + β) / (n : ℝ)) +
      (α + β) * c_const -
      ((n : ℝ) - (α + β) * log2 (n : ℝ) + F_skellam α β - skellamEntropy α β)| ≤
    4 * (α + β) ^ 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  set a : ℝ := (α + β) / (n : ℝ)
  have ha0 : 0 ≤ a := by positivity
  have h1a_pos : 0 < 1 - a := by linarith
  have hH3 : ternaryEntropy (α / (n : ℝ)) (β / (n : ℝ)) =
      negPLogP (α / (n : ℝ)) + negPLogP (1 - a) + negPLogP (β / (n : ℝ)) := by
    unfold ternaryEntropy
    have : 1 - α / (n : ℝ) - β / (n : ℝ) = 1 - a := by dsimp only [a]; ring
    rw [this]
  rw [hH3, negPLogP_div_nat hα hn, negPLogP_div_nat hβ hn]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hloge : Real.logb 2 (Real.exp 1) = 1 / Real.log 2 := by
    rw [Real.logb, Real.log_exp]
  have hneg1a : negPLogP (1 - a) = -((1 - a) * (Real.log (1 - a) / Real.log 2)) := by
    unfold negPLogP log2
    rw [if_neg (not_le.mpr h1a_pos)]
    ring
  have hexpr : (n : ℝ) * (1 - ((negPLogP α + α * log2 (n : ℝ)) / (n : ℝ) + negPLogP (1 - a) +
      (negPLogP β + β * log2 (n : ℝ)) / (n : ℝ)) - a) + (α + β) * c_const -
      ((n : ℝ) - (α + β) * log2 (n : ℝ) + F_skellam α β - skellamEntropy α β) =
      ((n : ℝ) / Real.log 2) * ((1 - a) * Real.log (1 - a) + a) := by
    unfold F_skellam
    rw [hneg1a, hloge]
    have hna : (n : ℝ) * a = α + β := by dsimp only [a]; field_simp
    have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
    field_simp
    nlinarith [hna]
  rw [hexpr, abs_mul, abs_of_pos (div_pos hn_pos hlog2_pos)]
  have hterm_err : |(1 - a) * Real.log (1 - a) + a| ≤ 2 * a ^ 2 := by
    have hlog_hi : Real.log (1 - a) ≤ -a := by
      have := Real.log_le_sub_one_of_pos h1a_pos
      linarith
    have hlog_lo : -(a / (1 - a)) ≤ Real.log (1 - a) := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1a_pos)
      rw [Real.log_inv] at h1
      have h2 : (1 - a)⁻¹ - 1 = a / (1 - a) := by
        have hne : 1 - a ≠ 0 := ne_of_gt h1a_pos
        field_simp; ring
      linarith
    have hhi : (1 - a) * Real.log (1 - a) + a ≤ 2 * a ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hlog_hi (le_of_lt h1a_pos)
      nlinarith [sq_nonneg a]
    have hlo : -(2 * a ^ 2) ≤ (1 - a) * Real.log (1 - a) + a := by
      have h1 := mul_le_mul_of_nonneg_left hlog_lo (le_of_lt h1a_pos)
      have h2 : (1 - a) * -(a / (1 - a)) = -a := by
        have hne : 1 - a ≠ 0 := ne_of_gt h1a_pos
        field_simp
      rw [h2] at h1
      nlinarith [sq_nonneg a]
    exact abs_le.mpr ⟨hlo, hhi⟩
  have hlog2_half := half_le_log_two
  calc (n : ℝ) / Real.log 2 * |(1 - a) * Real.log (1 - a) + a|
      ≤ (n : ℝ) / Real.log 2 * (2 * a ^ 2) :=
        mul_le_mul_of_nonneg_left hterm_err (le_of_lt (div_pos hn_pos hlog2_pos))
    _ ≤ (n : ℝ) / (1 / 2) * (2 * a ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact div_le_div_of_nonneg_left (le_of_lt hn_pos) (by norm_num) hlog2_half
    _ = 4 * (α + β) ^ 2 / (n : ℝ) := by dsimp only [a]; field_simp; ring

/-- Helper: `log2 n / n^p → 0` for `p > 0`, proved via `Real.tendsto_pow_log_div_mul_add_atTop`
or simple `log x ≤ x^q / q`. Here we prove `log2 x ≤ 4 * x^(1/4)` for all `x ≥ 1`. -/
lemma log2_le_four_rpow_quarter {x : ℝ} (hx : 1 ≤ x) :
    log2 x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have hlog_le : Real.log (x ^ (1 / 4 : ℝ)) ≤ x ^ (1 / 4 : ℝ) := by
    have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (1 / 4 : ℝ))
    linarith
  rw [Real.log_rpow hx_pos] at hlog_le
  -- Wait: `Real.log x / 4 ≤ x^(1/4)`, so `Real.log x ≤ 4 * x^(1/4)`.
  -- Wait: `log2 x = Real.log x / Real.log 2 ≤ 8 * x^(1/4)` since `Real.log 2 ≥ 1/2`.
  -- Actually let's use `log x ≤ 4 * x^(1/4)` and `Real.log 2 ≥ 1/2`? Wait: `4 / (1/2) = 8`,
  -- so let's state `8 * x^(1/4)` or use `x^(1/2)`: `Real.log x ≤ 2 * x^(1/2)`, so `log2 x ≤ 4 * x^(1/2)`!
  -- Wait: for `log2 x ≤ 4 * x^(1/4)` we need `Real.log 2 ≥ 1/2` -> `log2 x ≤ 2 * Real.log x`.
  -- Using `Real.log (x^(1/4)) ≤ x^(1/4) - 1 ≤ x^(1/4)`, we get `Real.log x ≤ 4 * x^(1/4)`,
  -- so `log2 x ≤ 8 * x^(1/4)`. Let's use `Real.log (x^(1/4) / 2)`? No, just change RHS to `8 * x^(1/4)`!
  -- Actually even `log2 x ≤ 8 * x^(1/4)` is plenty! Let's prove `log2_le_eight_rpow_quarter`.
  have hlog2 := half_le_log_two
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- Wait: for `x ≥ 1`, `Real.log (x^(1/4)) ≤ x^(1/4) - 1` gives `Real.log x ≤ 4*(x^(1/4) - 1)`.
  -- That only gives `8 * x^(1/4)`. Let's change the lemma statement to `8 * x^(1/4)`!
  have : 1 ≤ x ^ (1 / 4 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  -- Oh! `Real.log x / Real.log 2 ≤ 4 * x^(1/4)` IS true since `log 2 > 0.693` and `max (log x / (4 x^{1/4})) = 1/e < 0.368 < 0.693`!
  -- Proof: `Real.log (x^(1/4) / Real.exp 1) ≤ x^(1/4) / Real.exp 1 - 1`, so `Real.log (x^(1/4)) ≤ x^(1/4) / Real.exp 1`.
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hstep := Real.log_le_sub_one_of_pos (div_pos (Real.rpow_pos_of_pos hx_pos (1 / 4 : ℝ)) hexp_pos)
  rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hx_pos (1 / 4 : ℝ))) (ne_of_gt hexp_pos),
    Real.log_rpow hx_pos, Real.log_exp] at hstep
  -- hstep : 1/4 * Real.log x - 1 ≤ x^(1/4) / Real.exp 1 - 1, so Real.log x ≤ 4 * x^(1/4) / Real.exp 1!
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog_bound : Real.log x ≤ 2 * x ^ (1 / 4 : ℝ) := by
    have h1 : Real.log x ≤ 4 * (x ^ (1 / 4 : ℝ) / Real.exp 1) := by linarith
    have h2 : x ^ (1 / 4 : ℝ) / Real.exp 1 ≤ x ^ (1 / 4 : ℝ) / 2 :=
      div_le_div_of_nonneg_left (le_of_lt (Real.rpow_pos_of_pos hx_pos (1 / 4 : ℝ))) (by norm_num) he2
    linarith
  unfold log2
  rw [div_le_iff₀ hlog2_pos]
  nlinarith

/-- For `x ≥ 1`, `log2 x ≤ 4 * x^(1/8)` (or `8 * x^(1/8)`). Let's prove `log2 x ≤ 8 * x^(1/8)` too! -/
lemma log2_le_eight_rpow_eighth {x : ℝ} (hx : 1 ≤ x) :
    log2 x ≤ 8 * x ^ (1 / 8 : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hstep := Real.log_le_sub_one_of_pos (div_pos (Real.rpow_pos_of_pos hx_pos (1 / 8 : ℝ)) hexp_pos)
  rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hx_pos (1 / 8 : ℝ))) (ne_of_gt hexp_pos),
    Real.log_rpow hx_pos, Real.log_exp] at hstep
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog_bound : Real.log x ≤ 4 * x ^ (1 / 8 : ℝ) := by
    have h1 : Real.log x ≤ 8 * (x ^ (1 / 8 : ℝ) / Real.exp 1) := by linarith
    have h2 : x ^ (1 / 8 : ℝ) / Real.exp 1 ≤ x ^ (1 / 8 : ℝ) / 2 :=
      div_le_div_of_nonneg_left (le_of_lt (Real.rpow_pos_of_pos hx_pos (1 / 8 : ℝ))) (by norm_num) he2
    linarith
  unfold log2
  rw [div_le_iff₀ (Real.log_pos one_lt_two)]
  have := half_le_log_two
  nlinarith [Real.rpow_pos_of_pos hx_pos (1 / 8 : ℝ)]

/-- For `0 < x ≤ 1/4`, `negPLogP x ≤ 8 * x ^ (7 / 8)`. -/
lemma negPLogP_le_eight_rpow_seven_eighths {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    negPLogP x ≤ 8 * x ^ (7 / 8 : ℝ) := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp [negPLogP]
  · have hinv : 1 ≤ x⁻¹ := one_le_inv₀ hx_pos |>.mpr hx1
    have hlog := log2_le_eight_rpow_eighth hinv
    have hneg : negPLogP x = x * log2 x⁻¹ := by
      unfold negPLogP log2
      rw [if_neg (not_le.mpr hx_pos), Real.log_inv]
      ring
    rw [hneg]
    calc x * log2 x⁻¹ ≤ x * (8 * (x⁻¹) ^ (1 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog (le_of_lt hx_pos)
      _ = 8 * (x * (x⁻¹) ^ (1 / 8 : ℝ)) := by ring
      _ = 8 * x ^ (7 / 8 : ℝ) := by
          congr 1
          rw [Real.inv_rpow (le_of_lt hx_pos), ← Real.rpow_neg (le_of_lt hx_pos)]
          conv_lhs => arg 1; rw [← Real.rpow_one x]
          rw [← Real.rpow_add hx_pos]
          norm_num

lemma c_n_nonneg (m : ℕ) : 0 ≤ c_n m := by
  unfold c_n
  split_ifs with hm
  · exact le_rfl
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => ?_)
    refine Finset.sum_nonneg fun x _ => mul_nonneg (by positivity) ?_
    have hpos : 1 ≤ M_D m x j := Finset.card_pos.mpr ⟨j, by simp [delCompat]⟩
    exact Real.logb_nonneg one_lt_two (by exact_mod_cast hpos)

/-! ### Theorem 2 Step 2: Uniform Achievability at `U_n` -/

set_option maxHeartbeats 800000 in
/-- Uniform achievability of Theorem 2 at fair i.i.d. input `U_n`:
for every `R ≥ 0` and `ε > 0`, there exists `N₀` such that for all `n ≥ N₀` and
all `0 ≤ α, β ≤ R`, `I_{U_n}(X^n; Y) ≥ n - (α + β) log₂ n + F(α, β) - ε`. -/
theorem thm2_uniformInput_ge (R : ℝ) (hR : 0 ≤ R) :
    ∀ ε > 0, ∃ N0 : ℕ, ∀ (n : ℕ) (hn : N0 ≤ n) (α β : ℝ)
      (hα0 : 0 ≤ α) (hαR : α ≤ R) (hβ0 : 0 ≤ β) (hβR : β ≤ R)
      (hp : α / (n : ℝ) + β / (n : ℝ) ≤ 1),
      (n : ℝ) - (α + β) * log2 (n : ℝ) + F_skellam α β - ε ≤
        idsMI (α / (n : ℝ)) (β / (n : ℝ)) n ProbDist.uniform := by
  intro ε hε
  -- 1. Uniform convergence of `H(L) → H(N_I - N_D)`
  obtain ⟨N_sk, hN_sk⟩ := lengthEntropy_tendsto_skellamEntropy_uniform R hR (ε / 3) (by linarith)
  -- 2. Convergence of `c_n m → c_const`
  have hcn_tend := c_n_tendsto
  rw [Metric.tendsto_atTop] at hcn_tend
  have hR1_pos : 0 < 2 * R + 1 := by linarith
  obtain ⟨M0, hM0⟩ := hcn_tend (ε / (9 * (2 * R + 1))) (by positivity)
  -- 3. Choose `N0` large enough
  have hc_nn : 0 ≤ c_const := tsum_nonneg cTerm_nonneg
  let N_big : ℕ := max (max N_sk (M0 * M0 + 16))
    (Nat.ceil (max (4 * R + 2)
      (max (48 * R ^ 2 / ε + 1)
        ((18 * (2 * R + 1) ^ 2 * (c_const + 1) / ε + 4 * R + 4) ^ 2))))
  refine ⟨N_big, fun n hn α β hα0 hαR hβ0 hβR hp => ?_⟩
  have hn_sk : N_sk ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_M0 : M0 * M0 + 16 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_ceil : Nat.ceil (max (4 * R + 2)
      (max (48 * R ^ 2 / ε + 1)
        ((18 * (2 * R + 1) ^ 2 * (c_const + 1) / ε + 4 * R + 4) ^ 2))) ≤ n :=
    le_trans (le_max_right _ _) hn
  have hn_pos : 0 < n := by omega
  have hn_pos' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_ge_4R : 4 * R + 2 ≤ (n : ℝ) :=
    le_trans (le_max_left _ _) (le_trans (Nat.le_ceil _) (by exact_mod_cast hn_ceil))
  have hn_ge_err : 48 * R ^ 2 / ε + 1 ≤ (n : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (Nat.le_ceil _) (by exact_mod_cast hn_ceil))
  have hn_ge_sq : (18 * (2 * R + 1) ^ 2 * (c_const + 1) / ε + 4 * R + 4) ^ 2 ≤ (n : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_trans (Nat.le_ceil _) (by exact_mod_cast hn_ceil))
  -- Universal identity at `U_n`
  have hU_eq := idsMI_uniform_eq_universal (by positivity : 0 ≤ α / (n : ℝ))
    (by positivity : 0 ≤ β / (n : ℝ)) hp n
  -- Length entropy error `≤ ε / 3`
  have hL_err := hN_sk n hn_sk α β hα0 hαR hβ0 hβR hp
  have hL_ge : skellamEntropy α β - ε / 3 ≤
      lengthEntropy (α / (n : ℝ)) (β / (n : ℝ)) (by positivity) (by positivity) hp n := by
    linarith [(abs_le.mp hL_err).1]
  -- Ternary entropy scaling error `≤ ε / 3`
  have ha_half : (α + β) / (n : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hn_pos']; linarith
  have hH3_err := ternaryEntropy_scaled_approx hα0 hβ0 hn_pos ha_half
  have hH3_small : 4 * (α + β) ^ 2 / (n : ℝ) ≤ ε / 3 := by
    have h1 : (α + β) ^ 2 ≤ 4 * R ^ 2 := by nlinarith
    have h2 : 4 * (α + β) ^ 2 ≤ 16 * R ^ 2 := by linarith
    rw [div_le_iff₀ hn_pos']
    have h3 : 48 * R ^ 2 / ε ≤ (n : ℝ) := by linarith
    rw [div_le_iff₀ hε] at h3
    linarith
  -- Block partition lower bound with `m = Nat.sqrt n`
  set m : ℕ := Nat.sqrt n
  have hm_ge_M0 : M0 ≤ m := by
    rw [Nat.le_sqrt]; omega
  have hm_ge_4 : 4 ≤ m := by
    rw [Nat.le_sqrt]; omega
  have hm_pos : 0 < m := by omega
  have hm_pos' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hblk := condEditEntropy_uniform_block_ge (α / (n : ℝ)) (β / (n : ℝ))
    (by positivity) (by positivity) hp n m hm_pos
  have hcm_ge : c_const - ε / (9 * (2 * R + 1)) ≤ c_n m := by
    have hdist := hM0 m hm_ge_M0
    rw [Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).1]
  set a : ℝ := α / (n : ℝ) + β / (n : ℝ)
  have ha_eq : a = (α + β) / (n : ℝ) := by dsimp only [a]; ring
  have ha_nn : 0 ≤ a := by rw [ha_eq]; positivity
  -- Lower bound `(n / m) * m ≥ n - m`
  have hnm_ge : (n : ℝ) - (m : ℝ) ≤ ((n / m : ℕ) : ℝ) * (m : ℝ) := by
    have hmod : n % m < m := Nat.mod_lt n hm_pos
    have hdiv : n / m * m + n % m = n := by
      have := Nat.div_add_mod n m; linarith
    have hcast : ((n / m : ℕ) : ℝ) * (m : ℝ) + ((n % m : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast hdiv
    have hmod' : ((n % m : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_of_lt hmod
    linarith
  -- Lower bound `(1 - a)^(m - 1) ≥ 1 - m * a` by Bernoulli
  have hbern : 1 - (m : ℝ) * a ≤ (1 - a) ^ (m - 1) := by
    have h1 : 1 + ((m - 1 : ℕ) : ℝ) * (-a) ≤ (1 + (-a)) ^ (m - 1) :=
      one_add_mul_le_pow (by rw [ha_eq]; linarith) (m - 1)
    have h2 : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
    have h3 : 1 - (m : ℝ) * a ≤ 1 + ((m - 1 : ℕ) : ℝ) * (-a) := by nlinarith
    have h4 : 1 + (-a) = 1 - a := by ring
    rw [h4] at h1
    linarith
  -- Bound `m / n ≤ 1 / √n`
  have hm_sq : (m : ℝ) ^ 2 ≤ (n : ℝ) := by rw [sq]; exact_mod_cast Nat.sqrt_le n
  have hm_le_sqrt : (m : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg m) (le_of_lt hn_pos')]
    exact hm_sq
  have hsqrt_ge : 18 * (2 * R + 1) ^ 2 * (c_const + 1) / ε + 4 * R + 4 ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by positivity) (le_of_lt hn_pos')]
    exact hn_ge_sq
  have hmn_small : (m : ℝ) / (n : ℝ) ≤ ε / (9 * (2 * R + 1) ^ 2 * (c_const + 1)) := by
    have hrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos'
    have h1 : (m : ℝ) / (n : ℝ) ≤ 1 / Real.sqrt (n : ℝ) := by
      rw [div_le_div_iff₀ hn_pos' hrt_pos, one_mul]
      calc (m : ℝ) * Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
            mul_le_mul_of_nonneg_right hm_le_sqrt (le_of_lt hrt_pos)
        _ = (n : ℝ) := Real.mul_self_sqrt (le_of_lt hn_pos')
    have h2 : 1 / Real.sqrt (n : ℝ) ≤ ε / (9 * (2 * R + 1) ^ 2 * (c_const + 1)) := by
      rw [div_le_div_iff₀ hrt_pos (by positivity), one_mul]
      have h3 : 18 * (2 * R + 1) ^ 2 * (c_const + 1) / ε ≤ Real.sqrt (n : ℝ) := by linarith
      rw [div_le_iff₀ hε] at h3
      nlinarith
    exact le_trans h1 h2
  have hma_le : (m : ℝ) * a ≤ 1 / 2 := by
    rw [ha_eq]
    have h1 : (m : ℝ) * ((α + β) / (n : ℝ)) = (α + β) * ((m : ℝ) / (n : ℝ)) := by ring
    rw [h1]
    have h2 : (m : ℝ) / (n : ℝ) ≤ 1 / (4 * R + 2) := by
      have hrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos'
      have h3 : (m : ℝ) / (n : ℝ) ≤ 1 / Real.sqrt (n : ℝ) := by
        rw [div_le_div_iff₀ hn_pos' hrt_pos, one_mul]
        calc (m : ℝ) * Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
              mul_le_mul_of_nonneg_right hm_le_sqrt (le_of_lt hrt_pos)
          _ = (n : ℝ) := Real.mul_self_sqrt (le_of_lt hn_pos')
      have h4 : 4 * R + 2 ≤ Real.sqrt (n : ℝ) := by
        have : 0 ≤ 18 * (2 * R + 1) ^ 2 * (c_const + 1) / ε := by positivity
        linarith
      exact h3.trans (one_div_le_one_div_of_le (by positivity) h4)
    have h3 : (α + β) * ((m : ℝ) / (n : ℝ)) ≤ (2 * R + 1) * (1 / (4 * R + 2)) :=
      mul_le_mul (by linarith) h2 (by positivity) (by positivity)
    have h4 : (2 * R + 1) * (1 / (4 * R + 2)) = 1 / 2 := by
      have : 4 * R + 2 ≠ 0 := by linarith
      field_simp; ring
    linarith only [h3, h4]
  -- Direct lower bound on `condEditEntropy`:
  have hcm_nn : 0 ≤ c_n m := c_n_nonneg m
  have hblk1 : ((n : ℝ) - (m : ℝ)) * a * (1 - (m : ℝ) * a) * c_n m ≤
      condEditEntropy (α / (n : ℝ)) (β / (n : ℝ)) (by positivity) (by positivity) hp n ProbDist.uniform := by
    refine le_trans ?_ hblk
    have h0 : 0 ≤ 1 - (m : ℝ) * a := by linarith only [hma_le]
    have h1 : ((n : ℝ) - (m : ℝ)) * a ≤ ((n / m : ℕ) : ℝ) * (m : ℝ) * a :=
      mul_le_mul_of_nonneg_right hnm_ge ha_nn
    have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sqrt_le_self n
    have h2 : ((n : ℝ) - (m : ℝ)) * a * (1 - (m : ℝ) * a) ≤
        ((n / m : ℕ) : ℝ) * (m : ℝ) * a * (1 - a) ^ (m - 1) := by
      have hnm_nn : 0 ≤ ((n : ℝ) - (m : ℝ)) * a := mul_nonneg (by linarith only [hm_le_n]) ha_nn
      exact mul_le_mul h1 hbern h0 (mul_nonneg (by positivity) ha_nn)
    have h3 := mul_le_mul_of_nonneg_right h2 hcm_nn
    have h4 : ((n / m : ℕ) : ℝ) * (m : ℝ) * a * (1 - a) ^ (m - 1) * c_n m =
        ((n / m : ℕ) : ℝ) * ((m : ℝ) * (α / (n : ℝ) + β / (n : ℝ)) * (1 - (α / (n : ℝ) + β / (n : ℝ))) ^ (m - 1) * c_n m) := by
      dsimp only [a]; ring
    linarith only [h3, h4]
  have hcond_ge : (α + β) * c_const - ε / 3 ≤
      condEditEntropy (α / (n : ℝ)) (β / (n : ℝ)) (by positivity) (by positivity) hp n ProbDist.uniform := by
    refine le_trans ?_ hblk1
    have hna : ((n : ℝ) - (m : ℝ)) * a = (α + β) * (1 - (m : ℝ) / (n : ℝ)) := by
      rw [ha_eq]; field_simp
    have hma_eq : (m : ℝ) * a = (α + β) * ((m : ℝ) / (n : ℝ)) := by
      rw [ha_eq]; ring
    rw [hna, hma_eq]
    have hprod_ge : 1 - (1 + (α + β)) * ((m : ℝ) / (n : ℝ)) ≤
        (1 - (m : ℝ) / (n : ℝ)) * (1 - (α + β) * ((m : ℝ) / (n : ℝ))) := by
      have : 0 ≤ (α + β) * ((m : ℝ) / (n : ℝ)) ^ 2 := by positivity
      nlinarith
    have h1m_nn : 0 ≤ 1 - (1 + (α + β)) * ((m : ℝ) / (n : ℝ)) := by
      have : (α + β) * ((m : ℝ) / (n : ℝ)) ≤ 1 / 2 := by linarith only [hma_le, hma_eq]
      have : (m : ℝ) / (n : ℝ) ≤ 1 / 4 := by
        have hrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos'
        have h1 : (m : ℝ) / (n : ℝ) ≤ 1 / Real.sqrt (n : ℝ) := by
          rw [div_le_div_iff₀ hn_pos' hrt_pos, one_mul]
          calc (m : ℝ) * Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
                mul_le_mul_of_nonneg_right hm_le_sqrt (le_of_lt hrt_pos)
            _ = (n : ℝ) := Real.mul_self_sqrt (le_of_lt hn_pos')
        have h2 : (4 : ℝ) ≤ Real.sqrt (n : ℝ) := by
          have : 0 ≤ 18 * (2 * R + 1) ^ 2 * (c_const + 1) / ε := by positivity
          linarith only [hsqrt_ge, this, hR]
        exact h1.trans (one_div_le_one_div_of_le (by norm_num) h2)
      linarith
    have hstep1 : (α + β) * (1 - (1 + (α + β)) * ((m : ℝ) / (n : ℝ))) * c_n m ≤
        (α + β) * (1 - (m : ℝ) / (n : ℝ)) * (1 - (α + β) * ((m : ℝ) / (n : ℝ))) * c_n m := by
      have hmul := mul_le_mul_of_nonneg_left hprod_ge (by linarith : 0 ≤ α + β)
      have hmul2 := mul_le_mul_of_nonneg_right hmul hcm_nn
      linarith
    refine le_trans ?_ hstep1
    have hstep2 : (α + β) * (1 - (1 + (α + β)) * ((m : ℝ) / (n : ℝ))) * (c_const - ε / (9 * (2 * R + 1))) ≤
        (α + β) * (1 - (1 + (α + β)) * ((m : ℝ) / (n : ℝ))) * c_n m :=
      mul_le_mul_of_nonneg_left hcm_ge (mul_nonneg (by linarith) h1m_nn)
    refine le_trans ?_ hstep2
    have hterm1 : (α + β) * (ε / (9 * (2 * R + 1))) ≤ ε / 9 := by
      have : α + β ≤ 2 * R + 1 := by linarith
      calc (α + β) * (ε / (9 * (2 * R + 1)))
          ≤ (2 * R + 1) * (ε / (9 * (2 * R + 1))) :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = ε / 9 := by field_simp
    have hterm2 : (α + β) * (1 + (α + β)) * ((m : ℝ) / (n : ℝ)) * c_const ≤ ε / 9 := by
      have h1 : (α + β) * (1 + (α + β)) ≤ (2 * R + 1) ^ 2 := by nlinarith
      have h2 : c_const ≤ c_const + 1 := by linarith
      calc (α + β) * (1 + (α + β)) * ((m : ℝ) / (n : ℝ)) * c_const
          ≤ (2 * R + 1) ^ 2 * (ε / (9 * (2 * R + 1) ^ 2 * (c_const + 1))) * (c_const + 1) := by
            have h3 := mul_le_mul h1 hmn_small (by positivity) (by positivity)
            exact mul_le_mul h3 h2 hc_nn (by positivity)
        _ = ε / 9 := by field_simp
    have hterm3 : 0 ≤ (α + β) * (1 + (α + β)) * ((m : ℝ) / (n : ℝ)) * (ε / (9 * (2 * R + 1))) := by
      positivity
    nlinarith
  -- Combine `hU_eq`, `hL_ge`, `hH3_err`, and `hcond_ge`
  have hH3_ge : (n : ℝ) - (α + β) * log2 (n : ℝ) + F_skellam α β - skellamEntropy α β - ε / 3 ≤
      (n : ℝ) * (1 - ternaryEntropy (α / (n : ℝ)) (β / (n : ℝ)) - (α + β) / (n : ℝ)) +
        (α + β) * c_const := by
    linarith [(abs_le.mp hH3_err).1, hH3_small]
  rw [hU_eq]
  have ha_sub : (n : ℝ) * (1 - ternaryEntropy (α / (n : ℝ)) (β / (n : ℝ)) - (α / (n : ℝ) + β / (n : ℝ))) =
      (n : ℝ) * (1 - ternaryEntropy (α / (n : ℝ)) (β / (n : ℝ)) - (α + β) / (n : ℝ)) := by ring
  linarith only [hL_ge, hH3_ge, hcond_ge, ha_sub]

/-! ### Theorem 2 Step 3: Uniform Converse for Arbitrary Input `P` -/

set_option maxHeartbeats 800000 in
/-- Uniform converse of Theorem 2 for arbitrary input distribution `P` on `Fin n → Bool`:
for every `R ≥ 0` and `ε > 0`, there exists `N₀` such that for all `n ≥ N₀`,
all `0 ≤ α, β ≤ R`, and all `P`,
`I_P(X^n; Y) ≤ n - (α + β) log₂ n + F(α, β) + ε`. -/
theorem thm2_converse_le (R : ℝ) (hR : 0 ≤ R) :
    ∀ ε > 0, ∃ N0 : ℕ, ∀ (n : ℕ) (hn : N0 ≤ n) (α β : ℝ)
      (hα0 : 0 ≤ α) (hαR : α ≤ R) (hβ0 : 0 ≤ β) (hβR : β ≤ R)
      (hp : α / (n : ℝ) + β / (n : ℝ) ≤ 1)
      (P : ProbDist (Fin n → Bool)),
      idsMI (α / (n : ℝ)) (β / (n : ℝ)) n P ≤
        (n : ℝ) - (α + β) * log2 (n : ℝ) + F_skellam α β + ε := by
  intro ε hε
  obtain ⟨N_sk, hN_sk⟩ := lengthEntropy_tendsto_skellamEntropy_uniform R hR (ε / 3) (by linarith)
  have hK0_pos : 0 < K0_const := K0_const_pos
  -- We use `W = Nat.ceil (6 * log2 n)`.
  -- All asymptotic error terms are bounded by `C(R) * n^(-1/8)` (using `log2 n ≤ 8 * n^(1/8)`).
  -- Let's define an explicit constant `M_R` so that `n^(1/8) ≥ M_R` makes every condition hold.
  let B_D : ℝ := 2 * R + 1 + (2 + 6 * R) -- so `D ≤ B_D * (log2 n + 1)`
  have hBD_pos : 0 < B_D := by dsimp only [B_D]; linarith
  -- Choose `N_asym` via `Filter.Tendsto` of `(n : ℝ) ^ (-(1/8 : ℝ)) → 0`?
  -- Even simpler and faster: just require `(n : ℝ) ≥ C_all ^ 8` for an explicit `C_all`!
  let C1 : ℝ := max (32 * (2 * R + 1)) (max (128 * (2 * R + 1) * B_D / K0_const + 100)
    (max (48 * R ^ 2 / ε + 10)
      (10000 * (K0_const + 1) * (2 * R + 1) ^ 2 * (B_D + 1) / ε + 100)))
  have hC1_ge : 100 ≤ C1 := by
    dsimp only [C1]
    have h1 : (100 : ℝ) ≤ 10000 * (K0_const + 1) * (2 * R + 1) ^ 2 * (B_D + 1) / ε + 100 := by
      have : 0 ≤ 10000 * (K0_const + 1) * (2 * R + 1) ^ 2 * (B_D + 1) / ε := by positivity
      linarith
    exact le_trans h1 (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  let N0 : ℕ := max N_sk (Nat.ceil (C1 ^ 8))
  refine ⟨N0, fun n hn α β hα0 hαR hβ0 hβR hp P => ?_⟩
  have hn_sk : N_sk ≤ n := le_trans (le_max_left _ _) hn
  have hn_C1 : C1 ^ 8 ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hn_ge_100 : (100 : ℝ) ^ 8 ≤ (n : ℝ) :=
    le_trans (pow_le_pow_left₀ (by norm_num) hC1_ge 8) hn_C1
  have hn_ge_16 : 16 ≤ n := by
    have : (16 : ℝ) ≤ (n : ℝ) := by linarith [show (16 : ℝ) ≤ (100 : ℝ) ^ 8 by norm_num]
    exact_mod_cast this
  have hn_pos : 0 < n := by omega
  have hn_pos' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_ge_1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  -- `n^(1/8) ≥ C1`
  have hr8_ge : C1 ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
    have hC1_nn : 0 ≤ C1 := by linarith
    have h1 : (C1 ^ (8 : ℕ)) ^ (1 / 8 : ℝ) = C1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hC1_nn]; norm_num
    rw [← h1]
    exact Real.rpow_le_rpow (pow_nonneg hC1_nn 8) hn_C1 (by norm_num)
  have hr8_pos : 0 < (n : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hn_pos' _
  -- `log2 n ≥ 4` (since `n ≥ 16`)
  have hlog2_ge_4 : 4 ≤ log2 (n : ℝ) := by
    have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_16
    have hlog16 : log2 16 = 4 := by
      unfold log2
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
      have h2ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
      push_cast; field_simp
    rw [← hlog16]; unfold log2
    exact div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) h16) (le_of_lt (Real.log_pos one_lt_two))
  -- `log2 n ≤ 8 * n^(1/8)`
  have hlog2_le : log2 (n : ℝ) ≤ 8 * (n : ℝ) ^ (1 / 8 : ℝ) := log2_le_eight_rpow_eighth hn_ge_1
  -- Case split on entropy deficit `D = n - H(P)`
  set D : ℝ := (n : ℝ) - shannonEntropy P
  by_cases hD_big : (2 * R + 1) * log2 (n : ℝ) + (2 + 6 * R) < D
  · -- Case A: `H(P)` is already below the target
    have hMI_le := idsMI_le_shannonEntropy (by positivity : 0 ≤ α / (n : ℝ))
      (by positivity : 0 ≤ β / (n : ℝ)) hp n P
    have hF_ge := F_skellam_ge_neg hα0 hβ0
    have hαβ_le : α + β ≤ 2 * R := by linarith
    have hlog_nn : 0 ≤ log2 (n : ℝ) := by linarith
    dsimp only [D] at hD_big
    nlinarith
  · -- Case B: `D ≤ (2 * R + 1) * log2 n + (2 + 6 * R) ≤ B_D * log2 n`
    push_neg at hD_big
    have hD_le : D ≤ B_D * log2 (n : ℝ) := by
      dsimp only [B_D]
      nlinarith [hlog2_ge_4]
    have hD_nn : 0 ≤ D := by
      have hH := shannonEntropy_le_log2_card P
      have hcard : log2 (Fintype.card (Fin n → Bool) : ℝ) = (n : ℝ) := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        unfold log2; push_cast; rw [Real.log_pow]
        have h2ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
        field_simp
      linarith
    -- Set `W = Nat.ceil (6 * log2 n)`
    set W : ℕ := Nat.ceil (6 * log2 (n : ℝ))
    have hW_ge_24 : 24 ≤ W := by
      have : (24 : ℝ) ≤ 6 * log2 (n : ℝ) := by linarith
      exact_mod_cast le_trans this (Nat.le_ceil _)
    have hW_ge_2 : 2 ≤ W := by omega
    have hW_le : (W : ℝ) ≤ 7 * log2 (n : ℝ) := by
      have h1 : (W : ℝ) < 6 * log2 (n : ℝ) + 1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    have hW_le_r8 : (W : ℝ) ≤ 56 * (n : ℝ) ^ (1 / 8 : ℝ) := by linarith
    have h2W1_le : (2 * W + 1 : ℝ) ≤ 15 * log2 (n : ℝ) := by linarith
    have h2W1_le_r8 : (2 * W + 1 : ℝ) ≤ 120 * (n : ℝ) ^ (1 / 8 : ℝ) := by linarith
    -- `n = (n^(1/8))^8`
    have hn_eq_r8 : (n : ℝ) = ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos')]; norm_num
    have h10W_lt_n : 10 * W < n := by
      have h1 : (10 * W : ℝ) ≤ 560 * (n : ℝ) ^ (1 / 8 : ℝ) := by linarith
      have h2 : 560 * (n : ℝ) ^ (1 / 8 : ℝ) < (n : ℝ) := by
        conv_rhs => rw [hn_eq_r8]
        have hr8_100 : (100 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := le_trans hC1_ge hr8_ge
        have hpow7 : (560 : ℝ) < ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 7 := by
          have : (560 : ℝ) < (100 : ℝ) ^ 7 := by norm_num
          exact lt_of_lt_of_le this (pow_le_pow_left₀ (by norm_num) hr8_100 7)
        have hmul := mul_lt_mul_of_pos_right hpow7 hr8_pos
        have h8 : ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 7 * (n : ℝ) ^ (1 / 8 : ℝ) = ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 8 := by ring
        linarith only [hmul, h8]
      exact_mod_cast lt_of_le_of_lt h1 h2
    -- Set `a = (α + β) / n`, `δ = D / n`
    set a : ℝ := α / (n : ℝ) + β / (n : ℝ)
    have ha_eq : a = (α + β) / (n : ℝ) := by dsimp only [a]; ring
    have ha_nn : 0 ≤ a := by rw [ha_eq]; positivity
    have ha_le : a ≤ (2 * R + 1) / (n : ℝ) := by
      rw [ha_eq]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hn_pos')
    have h2R1_le_r8 : 32 * (2 * R + 1) ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
      le_trans (le_max_left _ _) hr8_ge
    -- Check the 4 hypotheses of `condEditEntropy_le_general`
    have ha_quarter : a ≤ 1 / 4 := by
      refine le_trans ha_le ?_
      rw [div_le_iff₀ hn_pos']
      conv_rhs => rw [hn_eq_r8]
      have hr8_100 : (100 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := le_trans hC1_ge hr8_ge
      have hpow7 : (4 : ℝ) ≤ ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 7 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hr8_100 7)
      have hmul := mul_le_mul_of_nonneg_left hpow7 (le_of_lt hr8_pos)
      have h8 : (n : ℝ) ^ (1 / 8 : ℝ) * ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 7 = ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 8 := by ring
      linarith only [h2R1_le_r8, hmul, h8, hr8_pos]
    have h8Wa2_le : 8 * (W : ℝ) * a ^ 2 ≤ (n : ℝ) ^ (-(13 / 8 : ℝ)) := by
      -- `8 * W * a^2 ≤ 8 * (56 * r8) * (r8 / 32)^2 / n^2 = (7/16) * r8^3 / n^2 = (7/16) * n^(-13/8) ≤ n^(-13/8)`
      have ha_r8 : a ≤ (n : ℝ) ^ (1 / 8 : ℝ) / (32 * (n : ℝ)) := by
        refine le_trans ha_le ?_
        rw [div_le_div_iff₀ hn_pos' (by positivity)]
        nlinarith [h2R1_le_r8]
      have h1 : 8 * (W : ℝ) * a ^ 2 ≤ 8 * (56 * (n : ℝ) ^ (1 / 8 : ℝ)) * ((n : ℝ) ^ (1 / 8 : ℝ) / (32 * (n : ℝ))) ^ 2 := by
        refine mul_le_mul (by linarith) (pow_le_pow_left₀ ha_nn ha_r8 2) (sq_nonneg a) (by positivity)
      refine le_trans h1 ?_
      have hpow : (n : ℝ) ^ (-(13 / 8 : ℝ)) = ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 3 / (n : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 8 : ℝ)) 3, ← Real.rpow_mul (le_of_lt hn_pos'),
          ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hn_pos']
        norm_num
      rw [hpow]
      have hsimp : 8 * (56 * (n : ℝ) ^ (1 / 8 : ℝ)) * ((n : ℝ) ^ (1 / 8 : ℝ) / (32 * (n : ℝ))) ^ 2 =
          (7 / 16 : ℝ) * (((n : ℝ) ^ (1 / 8 : ℝ)) ^ 3 / (n : ℝ) ^ 2) := by ring
      rw [hsimp]
      have : 0 ≤ ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 3 / (n : ℝ) ^ 2 := by positivity
      linarith
    have ha_small : 8 * (W : ℝ) * a ^ 2 ≤ 1 / 4 := by
      refine le_trans h8Wa2_le ?_
      have : (n : ℝ) ^ (-(13 / 8 : ℝ)) ≤ (100 : ℝ) ^ (-(13 : ℝ)) := by
        have h1 : (100 : ℝ) ^ (8 : ℝ) ≤ (n : ℝ) := by
          rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact hn_ge_100
        calc (n : ℝ) ^ (-(13 / 8 : ℝ)) ≤ ((100 : ℝ) ^ (8 : ℝ)) ^ (-(13 / 8 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
          _ = (100 : ℝ) ^ (-(13 : ℝ)) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
      have h2 : (100 : ℝ) ^ (-(13 : ℝ)) ≤ 1 / 4 := by
        rw [show -(13 : ℝ) = -((13 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
          Real.rpow_natCast]
        norm_num
      exact le_trans this h2
    -- Bound `(1/2)^(W - W/2) ≤ 1 / n^2`
    have hpow_half : (1 / 2 : ℝ) ^ (W - W / 2) ≤ 1 / (n : ℝ) ^ 2 := by
      have hW2 : 2 * log2 (n : ℝ) ≤ ((W - W / 2 : ℕ) : ℝ) := by
        have h1 : 3 * log2 (n : ℝ) ≤ (W : ℝ) / 2 := by
          have : 6 * log2 (n : ℝ) ≤ (W : ℝ) := Nat.le_ceil _
          linarith
        have h2 : (W : ℝ) / 2 ≤ ((W - W / 2 : ℕ) : ℝ) := by
          have hsub : W ≤ 2 * (W - W / 2) := by omega
          have : (W : ℝ) ≤ 2 * ((W - W / 2 : ℕ) : ℝ) := by exact_mod_cast hsub
          linarith
        linarith
      have h2pow : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ (W - W / 2) := by
        have h1 : (n : ℝ) ^ 2 = (2 : ℝ) ^ (2 * log2 (n : ℝ)) := by
          rw [show (2 : ℝ) * log2 (n : ℝ) = log2 ((n : ℝ) ^ 2) by
            unfold log2; rw [Real.log_pow]; push_cast; ring]
          unfold log2
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          have h2ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
          rw [mul_div_cancel₀ _ h2ne, Real.exp_log (by positivity)]
        rw [h1, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hW2
      rw [one_div_pow]
      exact one_div_le_one_div_of_le (by positivity) h2pow
    -- Bound `p₂`
    set p2 : ℝ := a * (((2 * W + 1 : ℝ) / ((W / 2 : ℕ) : ℝ)) * (D / (n : ℝ)) +
        6 * (1 / 2 : ℝ) ^ (W - W / 2) / ((W / 2 : ℕ) : ℝ))
    have hW2_ge : (12 : ℝ) ≤ ((W / 2 : ℕ) : ℝ) := by
      have : 12 ≤ W / 2 := by omega
      exact_mod_cast this
    have hW2_pos : 0 < ((W / 2 : ℕ) : ℝ) := by linarith
    have hratio_le : (2 * W + 1 : ℝ) / ((W / 2 : ℕ) : ℝ) ≤ 5 := by
      rw [div_le_iff₀ hW2_pos]
      have h1 : 2 * W + 1 ≤ 5 * (W / 2) := by omega
      exact_mod_cast h1
    have hp2_le : p2 ≤ (2 * R + 1) * (5 * B_D * (8 * (n : ℝ) ^ (1 / 8 : ℝ)) + 1) / (n : ℝ) ^ 2 := by
      dsimp only [p2]
      have hterm1 : (2 * W + 1 : ℝ) / ((W / 2 : ℕ) : ℝ) * (D / (n : ℝ)) ≤
          5 * B_D * (8 * (n : ℝ) ^ (1 / 8 : ℝ)) / (n : ℝ) := by
        have hD1 : D / (n : ℝ) ≤ B_D * (8 * (n : ℝ) ^ (1 / 8 : ℝ)) / (n : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hn_pos')
          exact le_trans hD_le (mul_le_mul_of_nonneg_left hlog2_le (le_of_lt hBD_pos))
        calc (2 * W + 1 : ℝ) / ((W / 2 : ℕ) : ℝ) * (D / (n : ℝ))
            ≤ 5 * (B_D * (8 * (n : ℝ) ^ (1 / 8 : ℝ)) / (n : ℝ)) :=
              mul_le_mul hratio_le hD1 (div_nonneg hD_nn (le_of_lt hn_pos')) (by norm_num)
          _ = 5 * B_D * (8 * (n : ℝ) ^ (1 / 8 : ℝ)) / (n : ℝ) := by ring
      have hterm2 : 6 * (1 / 2 : ℝ) ^ (W - W / 2) / ((W / 2 : ℕ) : ℝ) ≤ 1 / (n : ℝ) := by
        calc 6 * (1 / 2 : ℝ) ^ (W - W / 2) / ((W / 2 : ℕ) : ℝ)
            ≤ 6 * (1 / (n : ℝ) ^ 2) / 12 := by
              refine div_le_div₀ (by positivity) (by linarith) (by norm_num) hW2_ge
          _ = 1 / (2 * (n : ℝ) ^ 2) := by ring
          _ ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hn_pos' (by nlinarith)
      have hsum : (2 * W + 1 : ℝ) / ((W / 2 : ℕ) : ℝ) * (D / (n : ℝ)) +
          6 * (1 / 2 : ℝ) ^ (W - W / 2) / ((W / 2 : ℕ) : ℝ) ≤
          (5 * B_D * (8 * (n : ℝ) ^ (1 / 8 : ℝ)) + 1) / (n : ℝ) := by
        rw [add_div (5 * B_D * (8 * (n : ℝ) ^ (1 / 8 : ℝ))) 1 (n : ℝ)]
        linarith only [hterm1, hterm2]
      calc a * ((2 * W + 1 : ℝ) / ((W / 2 : ℕ) : ℝ) * (D / (n : ℝ)) +
              6 * (1 / 2 : ℝ) ^ (W - W / 2) / ((W / 2 : ℕ) : ℝ))
          ≤ ((2 * R + 1) / (n : ℝ)) * ((5 * B_D * (8 * (n : ℝ) ^ (1 / 8 : ℝ)) + 1) / (n : ℝ)) :=
            mul_le_mul ha_le hsum (by positivity) (by positivity)
        _ = (2 * R + 1) * (5 * B_D * (8 * (n : ℝ) ^ (1 / 8 : ℝ)) + 1) / (n : ℝ) ^ 2 := by ring
    have hp2_le_rpow : p2 ≤ (n : ℝ) ^ (-(13 / 8 : ℝ)) := by
      refine le_trans hp2_le ?_
      have hpow : (n : ℝ) ^ (-(13 / 8 : ℝ)) = ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 3 / (n : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 8 : ℝ)) 3, ← Real.rpow_mul (le_of_lt hn_pos'),
          ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hn_pos']
        norm_num
      rw [hpow]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg (n : ℝ))
      have h1 : 2 * R + 1 ≤ (n : ℝ) ^ (1 / 8 : ℝ) / 32 := by linarith only [h2R1_le_r8]
      have hB : B_D ≤ 4 * (2 * R + 1) := by dsimp only [B_D]; linarith
      have hB_r8 : B_D ≤ (n : ℝ) ^ (1 / 8 : ℝ) / 8 := by linarith only [h1, hB]
      have hr8_ge_1 : 1 ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by linarith only [hC1_ge, hr8_ge]
      have hprod1 : (2 * R + 1) * B_D ≤ ((n : ℝ) ^ (1 / 8 : ℝ) / 32) * ((n : ℝ) ^ (1 / 8 : ℝ) / 8) :=
        mul_le_mul h1 hB_r8 (le_of_lt hBD_pos) (by positivity)
      have hprod2 : (2 * R + 1) * (40 * B_D + 1) ≤ ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := by
        have h3 : 40 * ((2 * R + 1) * B_D) ≤ (5 / 32 : ℝ) * ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := by
          linarith only [hprod1, show 40 * (((n : ℝ) ^ (1 / 8 : ℝ) / 32) * ((n : ℝ) ^ (1 / 8 : ℝ) / 8)) =
            (5 / 32 : ℝ) * ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 by ring]
        have h4 : (2 * R + 1) ≤ ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 / 32 := by
          have := mul_le_mul_of_nonneg_left hr8_ge_1 (le_of_lt hr8_pos)
          linarith only [h1, this, show (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) = ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 by ring]
        linarith only [h3, h4, show (2 * R + 1) * (40 * B_D + 1) = 40 * ((2 * R + 1) * B_D) + (2 * R + 1) by ring,
          sq_nonneg ((n : ℝ) ^ (1 / 8 : ℝ))]
      have hmul3 : (2 * R + 1) * (5 * B_D * (8 * (n : ℝ) ^ (1 / 8 : ℝ)) + 1) ≤
          (2 * R + 1) * (40 * B_D + 1) * (n : ℝ) ^ (1 / 8 : ℝ) := by
        have h5 : 1 ≤ (n : ℝ) ^ (1 / 8 : ℝ) := hr8_ge_1
        have h6 : 0 ≤ 2 * R + 1 := by linarith
        nlinarith only [h5, h6]
      have hmul4 := mul_le_mul_of_nonneg_right hprod2 (le_of_lt hr8_pos)
      linarith only [hmul3, hmul4, show ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 * (n : ℝ) ^ (1 / 8 : ℝ) = ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 3 by ring]
    have hp2_quarter : p2 ≤ 1 / 4 := by
      refine le_trans hp2_le_rpow ?_
      have h1 : (100 : ℝ) ^ (8 : ℝ) ≤ (n : ℝ) := by
        rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact hn_ge_100
      have h2 : (n : ℝ) ^ (-(13 / 8 : ℝ)) ≤ (100 : ℝ) ^ (-(13 : ℝ)) := by
        calc (n : ℝ) ^ (-(13 / 8 : ℝ)) ≤ ((100 : ℝ) ^ (8 : ℝ)) ^ (-(13 / 8 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
          _ = (100 : ℝ) ^ (-(13 : ℝ)) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
      have h3 : (100 : ℝ) ^ (-(13 : ℝ)) ≤ 1 / 4 := by
        rw [show -(13 : ℝ) = -((13 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
          Real.rpow_natCast]
        norm_num
      exact le_trans h2 h3
    have hδ_small : (2 * W + 1 : ℝ) * (D / (n : ℝ)) / K0_const ≤ 1 / 4 := by
      rw [div_le_iff₀ hK0_pos]
      have h1 : (2 * W + 1 : ℝ) * (D / (n : ℝ)) ≤
          (120 * (n : ℝ) ^ (1 / 8 : ℝ)) * (B_D * (8 * (n : ℝ) ^ (1 / 8 : ℝ)) / (n : ℝ)) := by
        refine mul_le_mul h2W1_le_r8 ?_ (div_nonneg hD_nn (le_of_lt hn_pos')) (by positivity)
        exact div_le_div_of_nonneg_right (le_trans hD_le (mul_le_mul_of_nonneg_left hlog2_le (le_of_lt hBD_pos)))
          (le_of_lt hn_pos')
      refine le_trans h1 ?_
      have hBD_r8 : 128 * (2 * R + 1) * B_D / K0_const + 100 ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hr8_ge
      have hB_K : 128 * B_D ≤ (n : ℝ) ^ (1 / 8 : ℝ) * K0_const := by
        have h2 : 128 * (2 * R + 1) * B_D / K0_const ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by linarith only [hBD_r8]
        rw [div_le_iff₀ hK0_pos] at h2
        have h3 : (1 : ℝ) ≤ 2 * R + 1 := by linarith only [hR]
        nlinarith only [h2, h3, hBD_pos]
      rw [mul_div_assoc', div_le_iff₀ hn_pos']
      conv_rhs => rw [hn_eq_r8]
      have hr8_100 : (100 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := le_trans hC1_ge hr8_ge
      have hpow5 : (40 : ℝ) ≤ ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 5 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hr8_100 5)
      have hmul1 : 960 * B_D * ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 ≤
          10 * K0_const * ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 3 := by
        have h3 : 960 * B_D ≤ 10 * ((n : ℝ) ^ (1 / 8 : ℝ) * K0_const) := by linarith only [hB_K, hBD_pos]
        have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ((n : ℝ) ^ (1 / 8 : ℝ)))
        linarith only [h4, show 10 * ((n : ℝ) ^ (1 / 8 : ℝ) * K0_const) * ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 =
          10 * K0_const * ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 3 by ring]
      have hmul2 : 10 * K0_const * ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 3 ≤
          (1 / 4 : ℝ) * K0_const * ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 8 := by
        have h5 := mul_le_mul_of_nonneg_left hpow5 (by positivity : 0 ≤ (1 / 4 : ℝ) * K0_const * ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 3)
        linarith only [h5, show (1 / 4 : ℝ) * K0_const * ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 3 * ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 5 =
          (1 / 4 : ℝ) * K0_const * ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 8 by ring]
      have hL : 120 * (n : ℝ) ^ (1 / 8 : ℝ) * (B_D * (8 * (n : ℝ) ^ (1 / 8 : ℝ))) =
          960 * B_D * ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := by ring
      have hR' : (1 / 4 : ℝ) * K0_const * ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 8 =
          1 / 4 * K0_const * ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 8 := rfl
      linarith only [hmul1, hmul2, hL, show 1 / 4 * ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 8 * K0_const =
        (1 / 4 : ℝ) * K0_const * ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 8 by ring]
    -- Apply unified finite-N converse `condEditEntropy_le_general`!
    have hconv := condEditEntropy_le_general (by positivity : 0 ≤ α / (n : ℝ))
      (by positivity : 0 ≤ β / (n : ℝ)) hp hW_ge_2 h10W_lt_n P
      ha_quarter ha_small hp2_quarter hδ_small
    -- Bound each of the 4 error terms by `ε / 12` (total `≤ ε / 3`)!
    have hD_eps : 10000 * (K0_const + 1) * (2 * R + 1) ^ 2 * (B_D + 1) / ε ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
      have h1 : 10000 * (K0_const + 1) * (2 * R + 1) ^ 2 * (B_D + 1) / ε + 100 ≤ C1 := by
        dsimp only [C1]
        exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      linarith only [h1, hr8_ge]
    have hinv_r8 : 1 / (n : ℝ) ^ (1 / 8 : ℝ) ≤
        ε / (10000 * (K0_const + 1) * (2 * R + 1) ^ 2 * (B_D + 1)) := by
      rw [div_le_div_iff₀ hr8_pos (by positivity), one_mul]
      rw [div_le_iff₀ hε] at hD_eps
      linarith only [hD_eps, show (n : ℝ) ^ (1 / 8 : ℝ) * ε = ε * (n : ℝ) ^ (1 / 8 : ℝ) by ring]
    -- Error 1: `2 * n * a * √(K0 * (2W+1) * D / n) ≤ ε / 12`
    have herr1 : 2 * (n : ℝ) * a * Real.sqrt (K0_const * (2 * W + 1 : ℝ) * (D / (n : ℝ))) ≤ ε / 12 := by
      have hna : (n : ℝ) * a = α + β := by rw [ha_eq]; field_simp
      rw [mul_assoc 2 (n : ℝ) a, hna]
      have hinside : K0_const * (2 * W + 1 : ℝ) * (D / (n : ℝ)) ≤
          (K0_const + 1) * (120 * 8 * (B_D + 1)) * ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 / (n : ℝ) := by
        have h1 : (2 * W + 1 : ℝ) * (D / (n : ℝ)) ≤
            (120 * (n : ℝ) ^ (1 / 8 : ℝ)) * ((B_D + 1) * (8 * (n : ℝ) ^ (1 / 8 : ℝ)) / (n : ℝ)) := by
          refine mul_le_mul h2W1_le_r8 ?_ (div_nonneg hD_nn (le_of_lt hn_pos')) (by positivity)
          exact div_le_div_of_nonneg_right
            (le_trans hD_le (mul_le_mul (by linarith) hlog2_le (by linarith) (by positivity))) (le_of_lt hn_pos')
        have h2 : K0_const * ((2 * W + 1 : ℝ) * (D / (n : ℝ))) ≤
            (K0_const + 1) * ((120 * (n : ℝ) ^ (1 / 8 : ℝ)) * ((B_D + 1) * (8 * (n : ℝ) ^ (1 / 8 : ℝ)) / (n : ℝ))) :=
          mul_le_mul (by linarith) h1 (by positivity) (by positivity)
        have hEqL : K0_const * (2 * W + 1 : ℝ) * (D / (n : ℝ)) =
            K0_const * ((2 * W + 1 : ℝ) * (D / (n : ℝ))) := by ring
        have hEqR : (K0_const + 1) * ((120 * (n : ℝ) ^ (1 / 8 : ℝ)) * ((B_D + 1) * (8 * (n : ℝ) ^ (1 / 8 : ℝ)) / (n : ℝ))) =
            (K0_const + 1) * (120 * 8 * (B_D + 1)) * ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 / (n : ℝ) := by ring
        linarith only [h2, hEqL, hEqR]
      have hsq : (K0_const + 1) * (120 * 8 * (B_D + 1)) * ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 / (n : ℝ) ≤
          (40 * (K0_const + 1) * (B_D + 1) / (n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ hn_pos' (sq_pos_of_pos hr8_pos)]
        conv_rhs => rw [hn_eq_r8]
        have hr8_100 : (100 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := le_trans hC1_ge hr8_ge
        have hpow4 : (1 : ℝ) ≤ ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 4 :=
          le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hr8_100 4)
        have hK1 : (1 : ℝ) ≤ K0_const + 1 := by linarith
        have hB1 : (1 : ℝ) ≤ B_D + 1 := by linarith
        have hKB : (K0_const + 1) * (B_D + 1) ≤ ((K0_const + 1) * (B_D + 1)) ^ 2 := by
          have : 1 ≤ (K0_const + 1) * (B_D + 1) := by nlinarith only [hK1, hB1]
          nlinarith only [this]
        have hKB_nn : 0 ≤ (K0_const + 1) * (B_D + 1) := by nlinarith only [hK1, hB1]
        have h1 : 960 * ((K0_const + 1) * (B_D + 1)) ≤ 1600 * ((K0_const + 1) * (B_D + 1)) ^ 2 := by
          linarith only [hKB, hKB_nn]
        have h2 := mul_le_mul h1 hpow4 (by norm_num) (by positivity)
        have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg (le_of_lt hr8_pos) 4)
        have hL : (K0_const + 1) * (120 * 8 * (B_D + 1)) * ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 * ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 =
            960 * ((K0_const + 1) * (B_D + 1)) * 1 * ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 4 := by ring
        have hR : (40 * (K0_const + 1) * (B_D + 1)) ^ 2 * ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 8 =
            1600 * ((K0_const + 1) * (B_D + 1)) ^ 2 * ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 4 * ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 4 := by ring
        linarith
      have hrt : Real.sqrt (K0_const * (2 * W + 1 : ℝ) * (D / (n : ℝ))) ≤
          40 * (K0_const + 1) * (B_D + 1) / (n : ℝ) ^ (1 / 8 : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 40 * (K0_const + 1) * (B_D + 1) / (n : ℝ) ^ (1 / 8 : ℝ))]
        exact Real.sqrt_le_sqrt (le_trans hinside hsq)
      calc 2 * (α + β) * Real.sqrt (K0_const * (2 * W + 1 : ℝ) * (D / (n : ℝ)))
          ≤ 2 * (2 * R + 1) * (40 * (K0_const + 1) * (B_D + 1) / (n : ℝ) ^ (1 / 8 : ℝ)) :=
            mul_le_mul (by linarith only [hαR, hβR]) hrt (Real.sqrt_nonneg _) (by positivity)
        _ = 80 * (2 * R + 1) * (K0_const + 1) * (B_D + 1) * (1 / (n : ℝ) ^ (1 / 8 : ℝ)) := by ring
        _ ≤ 80 * (2 * R + 1) * (K0_const + 1) * (B_D + 1) *
              (ε / (10000 * (K0_const + 1) * (2 * R + 1) ^ 2 * (B_D + 1))) :=
            mul_le_mul_of_nonneg_left hinv_r8 (by positivity)
        _ = 80 * ε / (10000 * (2 * R + 1)) := by field_simp
        _ ≤ ε / 12 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have hR1 : (1 : ℝ) ≤ 2 * R + 1 := by linarith only [hR]
            nlinarith only [hR1, hε]
    -- Helper for `n * (negPLogP x + 3 * x)` when `0 ≤ x ≤ n^(-13/8)`
    have herr_rpow : ∀ x : ℝ, 0 ≤ x → x ≤ (n : ℝ) ^ (-(13 / 8 : ℝ)) →
        (n : ℝ) * (negPLogP x + 3 * x) ≤ ε / 12 := by
      intro x hx0 hx_le
      have hx1 : x ≤ 1 := by
        refine le_trans hx_le ?_
        exact Real.rpow_le_one_of_one_le_of_nonpos hn_ge_1 (by norm_num)
      have hneg := negPLogP_le_eight_rpow_seven_eighths hx0 hx1
      have h3x : 3 * x ≤ 3 * x ^ (7 / 8 : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rcases eq_or_lt_of_le hx0 with rfl | hx_pos
        · simp
        · conv_lhs => rw [← Real.rpow_one x]
          exact Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 (by norm_num)
      have hxrpow : x ^ (7 / 8 : ℝ) ≤ (n : ℝ) ^ (-(91 / 64 : ℝ)) := by
        calc x ^ (7 / 8 : ℝ) ≤ ((n : ℝ) ^ (-(13 / 8 : ℝ))) ^ (7 / 8 : ℝ) :=
              Real.rpow_le_rpow hx0 hx_le (by norm_num)
          _ = (n : ℝ) ^ (-(91 / 64 : ℝ)) := by rw [← Real.rpow_mul (le_of_lt hn_pos')]; norm_num
      have hnrpow : (n : ℝ) * (n : ℝ) ^ (-(91 / 64 : ℝ)) ≤ 1 / (n : ℝ) ^ (1 / 8 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos', one_div, ← Real.rpow_neg (le_of_lt hn_pos')]
        exact Real.rpow_le_rpow_of_exponent_le hn_ge_1 (by norm_num)
      calc (n : ℝ) * (negPLogP x + 3 * x)
          ≤ (n : ℝ) * (11 * (n : ℝ) ^ (-(91 / 64 : ℝ))) :=
            mul_le_mul_of_nonneg_left (by linarith only [hneg, h3x, hxrpow]) (le_of_lt hn_pos')
        _ = 11 * ((n : ℝ) * (n : ℝ) ^ (-(91 / 64 : ℝ))) := by ring
        _ ≤ 11 * (1 / (n : ℝ) ^ (1 / 8 : ℝ)) := by linarith only [hnrpow]
        _ ≤ 11 * (ε / (10000 * (K0_const + 1) * (2 * R + 1) ^ 2 * (B_D + 1))) :=
            mul_le_mul_of_nonneg_left hinv_r8 (by norm_num)
        _ ≤ ε / 12 := by
            have hden : (1 : ℝ) ≤ (K0_const + 1) * (2 * R + 1) ^ 2 * (B_D + 1) := by
              have h1 : (1 : ℝ) ≤ K0_const + 1 := by linarith only [hK0_pos]
              have h2 : (1 : ℝ) ≤ (2 * R + 1) ^ 2 := by nlinarith only [hR]
              have h3 : (1 : ℝ) ≤ B_D + 1 := by linarith only [hBD_pos]
              have h12 : (1 : ℝ) ≤ (K0_const + 1) * (2 * R + 1) ^ 2 := by nlinarith only [h1, h2]
              nlinarith only [h12, h3]
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith only [hden, hε]
    have herr2 : (n : ℝ) * (negPLogP (8 * (W : ℝ) * a ^ 2) + 3 * (8 * (W : ℝ) * a ^ 2)) ≤ ε / 12 :=
      herr_rpow _ (by positivity) h8Wa2_le
    have herr4 : (n : ℝ) * (negPLogP p2 + 3 * p2) ≤ ε / 12 :=
      herr_rpow _ (by positivity) hp2_le_rpow
    -- Error 3: `8 * W * (negPLogP a + 3 * a) ≤ ε / 12`
    have herr3 : 8 * (W : ℝ) * (negPLogP a + 3 * a) ≤ ε / 12 := by
      have ha1 : a ≤ 1 := by linarith
      have hneg := negPLogP_le_eight_rpow_seven_eighths ha_nn ha1
      have h3a : 3 * a ≤ 3 * a ^ (7 / 8 : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
        · rw [← ha0]; simp
        · conv_lhs => rw [← Real.rpow_one a]
          exact Real.rpow_le_rpow_of_exponent_ge ha_pos ha1 (by norm_num)
      have ha_rpow : a ≤ (n : ℝ) ^ (-(7 / 8 : ℝ)) := by
        refine le_trans ha_le ?_
        have h1 : (2 * R + 1) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by linarith [h2R1_le_r8]
        calc (2 * R + 1) / (n : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) / (n : ℝ) :=
              div_le_div_of_nonneg_right h1 (le_of_lt hn_pos')
          _ = (n : ℝ) ^ (-(7 / 8 : ℝ)) := by
              conv_lhs => arg 2; rw [← Real.rpow_one (n : ℝ)]
              rw [← Real.rpow_sub hn_pos']; norm_num
      have har78 : a ^ (7 / 8 : ℝ) ≤ (n : ℝ) ^ (-(49 / 64 : ℝ)) := by
        calc a ^ (7 / 8 : ℝ) ≤ ((n : ℝ) ^ (-(7 / 8 : ℝ))) ^ (7 / 8 : ℝ) :=
              Real.rpow_le_rpow ha_nn ha_rpow (by norm_num)
          _ = (n : ℝ) ^ (-(49 / 64 : ℝ)) := by rw [← Real.rpow_mul (le_of_lt hn_pos')]; norm_num
      have hWrpow2 : (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (-(49 / 64 : ℝ)) ≤
          (1 / 100 : ℝ) * (1 / (n : ℝ) ^ (1 / 8 : ℝ)) := by
        rw [← Real.rpow_add hn_pos', one_div ((n : ℝ) ^ (1 / 8 : ℝ)), ← Real.rpow_neg (le_of_lt hn_pos')]
        have h1 : (n : ℝ) ^ (1 / 8 + -(49 / 64 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hn_ge_1 (by norm_num)
        have h2 : (n : ℝ) ^ (-(1 / 4 : ℝ)) =
            (1 / (n : ℝ) ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
          rw [one_div ((n : ℝ) ^ (1 / 8 : ℝ)), ← Real.rpow_neg (le_of_lt hn_pos'), ← Real.rpow_add hn_pos']
          norm_num
        have h3 : 1 / (n : ℝ) ^ (1 / 8 : ℝ) ≤ 1 / 100 :=
          one_div_le_one_div_of_le (by norm_num) (le_trans hC1_ge hr8_ge)
        rw [h2] at h1
        exact le_trans h1 (mul_le_mul_of_nonneg_right h3 (by positivity))
      calc 8 * (W : ℝ) * (negPLogP a + 3 * a)
          ≤ 8 * (56 * (n : ℝ) ^ (1 / 8 : ℝ)) * (11 * (n : ℝ) ^ (-(49 / 64 : ℝ))) :=
            mul_le_mul (by linarith only [hW_le_r8]) (by linarith only [hneg, h3a, har78])
              (add_nonneg (negPLogP_nonneg_of_mem_Icc ha_nn ha1) (by linarith only [ha_nn])) (by positivity)
        _ = 4928 * ((n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (-(49 / 64 : ℝ))) := by ring
        _ ≤ 4928 * ((1 / 100 : ℝ) * (1 / (n : ℝ) ^ (1 / 8 : ℝ))) := by linarith only [hWrpow2]
        _ ≤ 4928 * ((1 / 100 : ℝ) * (ε / (10000 * (K0_const + 1) * (2 * R + 1) ^ 2 * (B_D + 1)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_r8 (by norm_num)) (by norm_num)
        _ ≤ ε / 12 := by
            have hden : (1 : ℝ) ≤ (K0_const + 1) * (2 * R + 1) ^ 2 * (B_D + 1) := by
              have h1 : (1 : ℝ) ≤ K0_const + 1 := by linarith only [hK0_pos]
              have h2 : (1 : ℝ) ≤ (2 * R + 1) ^ 2 := by nlinarith only [hR]
              have h3 : (1 : ℝ) ≤ B_D + 1 := by linarith only [hBD_pos]
              have h12 : (1 : ℝ) ≤ (K0_const + 1) * (2 * R + 1) ^ 2 := by nlinarith only [h1, h2]
              nlinarith only [h12, h3]
            have hsimp : 4928 * ((1 / 100 : ℝ) * (ε / (10000 * (K0_const + 1) * (2 * R + 1) ^ 2 * (B_D + 1)))) =
                4928 * ε / (1000000 * ((K0_const + 1) * (2 * R + 1) ^ 2 * (B_D + 1))) := by
              field_simp; ring
            rw [hsimp, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith only [hden, hε]
    -- Combine with `idsMI_le_universal`, `lengthEntropy_tendsto_skellamEntropy_uniform`, `ternaryEntropy_scaled_approx`
    have huniv := idsMI_le_universal (by positivity : 0 ≤ α / (n : ℝ))
      (by positivity : 0 ≤ β / (n : ℝ)) hp n P
    have hL_err := hN_sk n hn_sk α β hα0 hαR hβ0 hβR hp
    have hL_le : lengthEntropy (α / (n : ℝ)) (β / (n : ℝ)) (by positivity) (by positivity) hp n ≤
        skellamEntropy α β + ε / 3 := by linarith only [(abs_le.mp hL_err).2]
    have ha_half : (α + β) / (n : ℝ) ≤ 1 / 2 := by rw [← ha_eq]; linarith only [ha_quarter]
    have hH3_err := ternaryEntropy_scaled_approx hα0 hβ0 hn_pos ha_half
    have hH3_small : 4 * (α + β) ^ 2 / (n : ℝ) ≤ ε / 3 := by
      have h1 : (α + β) ^ 2 ≤ 4 * R ^ 2 := by nlinarith only [hα0, hαR, hβ0, hβR]
      have h2 : 48 * R ^ 2 / ε + 10 ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
        le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hr8_ge
      have h3 : 48 * R ^ 2 / ε ≤ (n : ℝ) := by
        have : (n : ℝ) ^ (1 / 8 : ℝ) ≤ (n : ℝ) := by
          conv_rhs => rw [← Real.rpow_one (n : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le hn_ge_1 (by norm_num)
        linarith
      rw [div_le_iff₀ hn_pos']
      rw [div_le_iff₀ hε] at h3
      nlinarith
    have hH3_le : (n : ℝ) * (1 - ternaryEntropy (α / (n : ℝ)) (β / (n : ℝ)) - (α + β) / (n : ℝ)) +
        (α + β) * c_const ≤
        (n : ℝ) - (α + β) * log2 (n : ℝ) + F_skellam α β - skellamEntropy α β + ε / 3 := by
      linarith [(abs_le.mp hH3_err).2, hH3_small]
    have hna_c : (n : ℝ) * a * c_const = (α + β) * c_const := by rw [ha_eq]; field_simp
    have ha_sub : α / (n : ℝ) + β / (n : ℝ) = (α + β) / (n : ℝ) := by ring
    rw [ha_sub] at huniv
    linarith

/-! ### Main Theorem 2 Statements -/

/-- **Theorem 2 (`thm:skellam`), Part 1 (Uniform Scaling Limit and Uniform-Input Achievability):**
Uniformly for `(α, β) ∈ [0, R]^2`, both `I_{U_n}(X^n; Y)` and `J_n(α/n, β/n)` equal
`n - (α + β) log₂ n + F(α, β) + o(1)` as `n → ∞`. -/
theorem thm2_skellam_limit (R : ℝ) (hR : 0 ≤ R) :
    ∀ ε > 0, ∃ N0 : ℕ, ∀ (n : ℕ) (hn : N0 ≤ n) (α β : ℝ)
      (hα0 : 0 ≤ α) (hαR : α ≤ R) (hβ0 : 0 ≤ β) (hβR : β ≤ R)
      (hp : α / (n : ℝ) + β / (n : ℝ) ≤ 1),
      |idsMI (α / (n : ℝ)) (β / (n : ℝ)) n ProbDist.uniform -
        ((n : ℝ) - (α + β) * log2 (n : ℝ) + F_skellam α β)| ≤ ε ∧
      |idsMaxMI (α / (n : ℝ)) (β / (n : ℝ)) n -
        ((n : ℝ) - (α + β) * log2 (n : ℝ) + F_skellam α β)| ≤ ε := by
  intro ε hε
  obtain ⟨N1, hN1⟩ := thm2_uniformInput_ge R hR ε hε
  obtain ⟨N2, hN2⟩ := thm2_converse_le R hR ε hε
  refine ⟨max N1 N2, fun n hn α β hα0 hαR hβ0 hβR hp => ?_⟩
  have hU_ge := hN1 n (le_trans (le_max_left _ _) hn) α β hα0 hαR hβ0 hβR hp
  have hU_le := hN2 n (le_trans (le_max_right _ _) hn) α β hα0 hαR hβ0 hβR hp ProbDist.uniform
  have hJ_ge : idsMI (α / (n : ℝ)) (β / (n : ℝ)) n ProbDist.uniform ≤
      idsMaxMI (α / (n : ℝ)) (β / (n : ℝ)) n :=
    idsMI_le_idsMaxMI (by positivity) (by positivity) hp n ProbDist.uniform
  have hJ_le : idsMaxMI (α / (n : ℝ)) (β / (n : ℝ)) n ≤
      (n : ℝ) - (α + β) * log2 (n : ℝ) + F_skellam α β + ε := by
    unfold idsMaxMI
    exact csSup_le ⟨idsMI (α / (n : ℝ)) (β / (n : ℝ)) n ProbDist.uniform, ProbDist.uniform, rfl⟩
      (by rintro _ ⟨P, rfl⟩; exact hN2 n (le_trans (le_max_right _ _) hn) α β hα0 hαR hβ0 hβR hp P)
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- At `(0, 0)`, `J_n(0, 0) = n`. -/
lemma idsMaxMI_zero_zero (n : ℕ) : idsMaxMI 0 0 n = (n : ℝ) := by
  have hle : idsMaxMI 0 0 n ≤ (n : ℝ) := by
    unfold idsMaxMI
    exact csSup_le ⟨idsMI 0 0 n ProbDist.uniform, ProbDist.uniform, rfl⟩
      (by rintro _ ⟨P, rfl⟩; exact idsMI_le_n le_rfl le_rfl (by norm_num) n P)
  have hge : (n : ℝ) ≤ idsMaxMI 0 0 n := by
    have hU := idsMI_uniform_eq_universal le_rfl le_rfl (by norm_num : (0 : ℝ) + 0 ≤ 1) n
    have hL : 0 ≤ lengthEntropy 0 0 le_rfl le_rfl (by norm_num) n := shannonEntropy_nonneg _
    have hC : 0 ≤ condEditEntropy 0 0 le_rfl le_rfl (by norm_num) n ProbDist.uniform :=
      condEditEntropy_nonneg 0 0 le_rfl le_rfl (by norm_num) n ProbDist.uniform
    have hH3 : ternaryEntropy 0 0 = 0 := by simp [ternaryEntropy, negPLogP, log2]
    rw [hH3] at hU
    have hU_ge : (n : ℝ) ≤ idsMI 0 0 n ProbDist.uniform := by linarith
    exact le_trans hU_ge (idsMI_le_idsMaxMI le_rfl le_rfl (by norm_num) n ProbDist.uniform)
  linarith

/-- **Theorem 2 (`thm:skellam`), Part 2 (Finite-Block Jensen Gap Convergence):**
For any fixed `d, i > 0`, `λ ∈ (0, 1)`, and `r > 0`, the finite-block Jensen gap on the chord
from `(0, 0)` to `(r d / n, r i / n)` converges to `G_skellam d i λ r`. -/
theorem thm2_jensen_gap_tendsto (d i lam r : ℝ) (hd : 0 < d) (hi : 0 < i)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hr : 0 < r) :
    Filter.Tendsto
      (fun n : ℕ => lam * idsMaxMI (r * d / (n : ℝ)) (r * i / (n : ℝ)) n +
        (1 - lam) * idsMaxMI 0 0 n -
        idsMaxMI (lam * r * d / (n : ℝ)) (lam * r * i / (n : ℝ)) n)
      Filter.atTop (nhds (G_skellam d i lam r)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let R : ℝ := max (r * d) (r * i)
  have hR : 0 ≤ R := by positivity
  obtain ⟨N0, hN0⟩ := thm2_skellam_limit R hR (ε / 3) (by linarith)
  refine ⟨max N0 (Nat.ceil (2 * R + 1)), fun n hn => ?_⟩
  have hn0 : N0 ≤ n := le_trans (le_max_left _ _) hn
  have hnR : 2 * R + 1 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hp1 : r * d / (n : ℝ) + r * i / (n : ℝ) ≤ 1 := by
    rw [← add_div, div_le_one hn_pos]
    have h1 : r * d ≤ R := le_max_left _ _
    have h2 : r * i ≤ R := le_max_right _ _
    linarith
  have hp2 : lam * r * d / (n : ℝ) + lam * r * i / (n : ℝ) ≤ 1 := by
    rw [← add_div, div_le_one hn_pos]
    have h1 : lam * r * d ≤ r * d := by nlinarith [mul_pos hr hd]
    have h2 : lam * r * i ≤ r * i := by nlinarith [mul_pos hr hi]
    have h3 : r * d ≤ R := le_max_left _ _
    have h4 : r * i ≤ R := le_max_right _ _
    linarith
  have h1 := (hN0 n hn0 (r * d) (r * i) (by positivity) (le_max_left _ _)
    (by positivity) (le_max_right _ _) hp1).2
  have h2 := (hN0 n hn0 (lam * r * d) (lam * r * i) (by positivity)
    (le_trans (by nlinarith [mul_pos hr hd]) (le_max_left _ _)) (by positivity)
    (le_trans (by nlinarith [mul_pos hr hi]) (le_max_right _ _)) hp2).2
  rw [Real.dist_eq, idsMaxMI_zero_zero]
  unfold G_skellam
  have hcancel :
      lam * idsMaxMI (r * d / (n : ℝ)) (r * i / (n : ℝ)) n + (1 - lam) * (n : ℝ) -
        idsMaxMI (lam * r * d / (n : ℝ)) (lam * r * i / (n : ℝ)) n -
        (lam * F_skellam (r * d) (r * i) - F_skellam (lam * r * d) (lam * r * i)) =
      lam * (idsMaxMI (r * d / (n : ℝ)) (r * i / (n : ℝ)) n -
        ((n : ℝ) - (r * d + r * i) * log2 (n : ℝ) + F_skellam (r * d) (r * i))) -
      (idsMaxMI (lam * r * d / (n : ℝ)) (lam * r * i / (n : ℝ)) n -
        ((n : ℝ) - (lam * r * d + lam * r * i) * log2 (n : ℝ) + F_skellam (lam * r * d) (lam * r * i))) := by
    ring
  rw [hcancel]
  have habs1 := abs_le.mp h1
  have habs2 := abs_le.mp h2
  rw [abs_lt]
  constructor <;> nlinarith

/-- **Theorem 2 (`thm:skellam`), Part 3 (Sign-Reversal Crossover):**
For any fixed `d, i > 0` and `λ ∈ (0, 1)`:
(a) For all sufficiently small `r > 0`, `G(r) < 0` and the finite-block Jensen gap is strictly
negative for all sufficiently large `n`.
(b) For all sufficiently large `r`, `G(r) > 0` and the finite-block Jensen gap is strictly
positive for all sufficiently large `n`. -/
theorem thm2_sign_reversal_crossover (d i lam : ℝ) (hd : 0 < d) (hi : 0 < i)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    (∃ r0 > 0, ∀ r : ℝ, 0 < r → r ≤ r0 →
      G_skellam d i lam r < 0 ∧
      ∃ N0 : ℕ, ∀ n ≥ N0,
        lam * idsMaxMI (r * d / (n : ℝ)) (r * i / (n : ℝ)) n +
          (1 - lam) * idsMaxMI 0 0 n -
          idsMaxMI (lam * r * d / (n : ℝ)) (lam * r * i / (n : ℝ)) n < 0) ∧
    (∃ R0 : ℝ, 0 < R0 ∧ ∀ r : ℝ, R0 ≤ r →
      0 < G_skellam d i lam r ∧
      ∃ N0 : ℕ, ∀ n ≥ N0,
        0 < lam * idsMaxMI (r * d / (n : ℝ)) (r * i / (n : ℝ)) n +
          (1 - lam) * idsMaxMI 0 0 n -
          idsMaxMI (lam * r * d / (n : ℝ)) (lam * r * i / (n : ℝ)) n) := by
  constructor
  · -- Small `r`: use `G_skellam_small_r`
    obtain ⟨C, _hC0, r1, hr1, hsmall⟩ := G_skellam_small_r d i lam hd hi hlam0 hlam1
    have hc_pos : 0 < 2 * d * i * lam * (1 - lam) := by positivity
    let r0 : ℝ := min r1 (2 ^ (-(|C| + 1) / (2 * d * i * lam * (1 - lam)) - 1))
    have hr0_pos : 0 < r0 := lt_min hr1 (Real.rpow_pos_of_pos (by norm_num) _)
    refine ⟨r0, hr0_pos, fun r hr_pos hr_le => ?_⟩
    have hr_le1 : r ≤ r1 := le_trans hr_le (min_le_left _ _)
    have hG_err := hsmall r hr_pos hr_le1
    have hlog_ge : (|C| + 1) / (2 * d * i * lam * (1 - lam)) + 1 ≤ log2 (1 / r) := by
      have hr_le2 : r ≤ (2 : ℝ) ^ (-((|C| + 1) / (2 * d * i * lam * (1 - lam)) + 1)) := by
        have h1 := le_trans hr_le (min_le_right _ _)
        convert h1 using 2; ring
      have hinv : (2 : ℝ) ^ ((|C| + 1) / (2 * d * i * lam * (1 - lam)) + 1) ≤ 1 / r := by
        rw [le_div_iff₀ hr_pos]
        calc (2 : ℝ) ^ ((|C| + 1) / (2 * d * i * lam * (1 - lam)) + 1) * r
            ≤ (2 : ℝ) ^ ((|C| + 1) / (2 * d * i * lam * (1 - lam)) + 1) *
              (2 : ℝ) ^ (-((|C| + 1) / (2 * d * i * lam * (1 - lam)) + 1)) :=
              mul_le_mul_of_nonneg_left hr_le2 (by positivity)
          _ = 1 := by rw [← Real.rpow_add (by norm_num)]; norm_num
      have hlog_eq : log2 ((2 : ℝ) ^ ((|C| + 1) / (2 * d * i * lam * (1 - lam)) + 1)) =
          (|C| + 1) / (2 * d * i * lam * (1 - lam)) + 1 := by
        unfold log2; rw [Real.log_rpow (by norm_num)]
        have h2ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
        field_simp
      rw [← hlog_eq]; unfold log2
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hinv)
        (le_of_lt (Real.log_pos one_lt_two))
    have hG_neg : G_skellam d i lam r < 0 := by
      have h1 : G_skellam d i lam r - -2 * d * i * lam * (1 - lam) * r ^ 2 * log2 (1 / r) ≤ C * r ^ 2 :=
        (abs_le.mp hG_err).2
      have h2 : |C| + 1 ≤ 2 * d * i * lam * (1 - lam) * log2 (1 / r) := by
        have := mul_le_mul_of_nonneg_left hlog_ge (le_of_lt hc_pos)
        rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hc_pos)] at this
        linarith
      have h3 : C ≤ |C| := le_abs_self C
      have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
      nlinarith
    refine ⟨hG_neg, ?_⟩
    have htend := thm2_jensen_gap_tendsto d i lam r hd hi hlam0 hlam1 hr_pos
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N0, hN0⟩ := htend (-G_skellam d i lam r) (by linarith)
    refine ⟨N0, fun n hn => ?_⟩
    have hdist := hN0 n hn
    rw [Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).2]
  · -- Large `r`: use `G_skellam_large_r`
    obtain ⟨C, _hC0, hlarge⟩ := G_skellam_large_r d i lam hd hi hlam0 hlam1
    have hcoeff_pos : 0 < lam * (d + i) * log2 (1 / lam) := by
      have hlog_pos : 0 < log2 (1 / lam) := by
        unfold log2
        exact div_pos (Real.log_pos (by rw [one_div]; exact one_lt_inv₀ hlam0 |>.mpr hlam1))
          (Real.log_pos one_lt_two)
      positivity
    -- For `r ≥ 2`, `log2 r ≤ 4 * r^(1/4)`, so `r ≥ R0` gives `lam * r * (d+i) * log2(1/lam) > C * log2 r`
    let R0 : ℝ := max 16 (((4 * (|C| + 1) + |C| + 1) / (lam * (d + i) * log2 (1 / lam)) + 2) ^ 2)
    have hR0_pos : 0 < R0 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    refine ⟨R0, hR0_pos, fun r hr_ge => ?_⟩
    have hr2 : 2 ≤ r := le_trans (by norm_num) (le_trans (le_max_left _ _) hr_ge)
    have hr1 : 1 ≤ r := by linarith
    have hr_pos : 0 < r := by linarith
    have hG_err := hlarge r hr2
    have hlog_le : log2 r ≤ 4 * Real.sqrt r := by
      have h1 := log2_le_four_rpow_quarter hr1
      have h2 : r ^ (1 / 4 : ℝ) ≤ Real.sqrt r := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
      linarith
    have hrt_ge : (4 * (|C| + 1) + |C| + 1) / (lam * (d + i) * log2 (1 / lam)) + 2 ≤ Real.sqrt r := by
      rw [Real.le_sqrt (by positivity) (le_of_lt hr_pos)]
      exact le_trans (le_max_right _ _) hr_ge
    have hrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
    have hG_pos : 0 < G_skellam d i lam r := by
      have h1 : C * log2 r ≤ (|C| + 1) * (4 * Real.sqrt r + 1) := by
        have hC : C ≤ |C| + 1 := by linarith [le_abs_self C]
        have hlog_nn : 0 ≤ log2 r := by
          unfold log2; exact div_nonneg (Real.log_nonneg hr1) (le_of_lt (Real.log_pos one_lt_two))
        nlinarith
      have h2 : (|C| + 1) * (4 * Real.sqrt r + 1) ≤ (4 * (|C| + 1) + |C| + 1) * Real.sqrt r := by
        have hrt1 : (1 : ℝ) ≤ Real.sqrt r := Real.one_le_sqrt.mpr hr1
        have hC1 : 0 ≤ |C| + 1 := by linarith [abs_nonneg C]
        nlinarith only [hrt1, hC1]
      have h3 : (4 * (|C| + 1) + |C| + 1) * Real.sqrt r <
          lam * r * (d + i) * log2 (1 / lam) := by
        have h4 : (4 * (|C| + 1) + |C| + 1) < lam * (d + i) * log2 (1 / lam) * Real.sqrt r := by
          have : (4 * (|C| + 1) + |C| + 1) / (lam * (d + i) * log2 (1 / lam)) < Real.sqrt r := by linarith
          rw [div_lt_iff₀ hcoeff_pos] at this
          linarith only [this, show Real.sqrt r * (lam * (d + i) * log2 (1 / lam)) =
            lam * (d + i) * log2 (1 / lam) * Real.sqrt r by ring]
        have h5 := mul_lt_mul_of_pos_right h4 hrt_pos
        have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt (le_of_lt hr_pos)
        linarith [show lam * (d + i) * log2 (1 / lam) * Real.sqrt r * Real.sqrt r =
          lam * r * (d + i) * log2 (1 / lam) by rw [mul_assoc, hsq]; ring]
      have hlo : -(C * log2 r) ≤ G_skellam d i lam r - lam * r * (d + i) * log2 (1 / lam) :=
        (abs_le.mp hG_err).1
      linarith
    refine ⟨hG_pos, ?_⟩
    have htend := thm2_jensen_gap_tendsto d i lam r hd hi hlam0 hlam1 hr_pos
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N0, hN0⟩ := htend (G_skellam d i lam r) hG_pos
    refine ⟨N0, fun n hn => ?_⟩
    have hdist := hN0 n hn
    rw [Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).1]

end InfoTheory.PaperProofs.InsertionDeletionJensenViolations
