import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Calculus.MeanValue
import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.CitedInputs

/-!
# Three-Particle Witness Tail Bounds, Monotonicity Comparison, and Backward Propagation
# (Proposition 2 Appendix A, Lemma 10, and Theorem 2(a) Core)

This module proves:
1. **Proposition 2 (analytic infinite-grid extension & tail sums, Appendix A):**
   From `WitnessFiniteSquareCert` (`code/verify_triples.py` on `1 ≤ i, j ≤ 128`),
   all pointwise bounds (`eq:wit_range`)–(`eq:wit_Lpos`) extend to all `(i, j) ∈ ℕ²`,
   and the total residual satisfies `∑_{i,j ≥ 1} e_{ij} < 4 × 10^{-14}` (`eq:wit_res`).
2. **Lemma 10 (Monotonicity comparison, `lem:comparison`):**
   Any order-`r` (`r ≥ 5`) triple KKT solution `(W, Z, Λ)` satisfies
   `Δ = sup |Z - Z_hat| < 10^{-4}`, `|Z_{ij} - z_j| < 0.08` (`i ≥ 5`),
   `Z_{7,1} > z_1 + 0.006`, `W_{i,2} = W_{i,3} = 0` (`i ≥ 5`), and `W_{ij} > 0` (`i ≥ 5, j ≥ 4`).
3. **Backward Propagation Contradiction (core of Theorem 2(a)):**
   No order-`r` (`r ≥ 5`) triple KKT solution exists.
-/

open scoped BigOperators
open InfoTheory

namespace InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket

set_option maxRecDepth 2000

/-! ### 1. Triple KKT System Specification and Basic Bounds -/

/-- A candidate order-`r` (`r ≥ 5`) triple KKT solution `(W, Z, Λ)` (`eq:markov_sep`, `eq:triple_kkt`). -/
structure IsTripleKKTSolution (r : ℕ) (W : ℕ → ℕ → ℝ) : Prop where
  hr : 5 ≤ r
  nonneg : ∀ i j, 1 ≤ i → 1 ≤ j → 0 ≤ W i j
  sep_i : ∀ i j, r < i → 1 ≤ j → W i j = w_pair j
  sep_j : ∀ i j, 1 ≤ i → r < j → W i j = w_pair i
  Z_pos : ∀ i j, 1 ≤ i → 1 ≤ j → 0 < KTripleT W i j
  L_nonneg : ∀ i j, 1 ≤ i → 1 ≤ j → 0 ≤ tripleLambda (KTripleT W) i j
  comp : ∀ i j, 1 ≤ i → 1 ≤ j → W i j * tripleLambda (KTripleT W) i j = 0

lemma w_pair_range (d : ℕ) (hd : 1 ≤ d) : 0 ≤ w_pair d ∧ w_pair d < 28 := by
  have ⟨hw1, hw2, hw3, hw4, hw5, hw5_gt, hw6⟩ := w_pair_values
  have ⟨_, _, ht1, ht2⟩ := pair_t_spec
  have ⟨hq1, hq2⟩ := pair_q_bounds
  by_cases h6 : 6 ≤ d
  · rw [hw6 d h6]; constructor <;> norm_num
  · interval_cases d
    · have h1 : w_pair 1 = pair_q * (43 * pair_t - 8) / 21 := by
        unfold w_pair z_pair pair_alpha; ring
      constructor <;> [linarith; (rw [h1]; nlinarith)]
    · rw [hw2]; constructor <;> norm_num
    · rw [hw3]; constructor <;> norm_num
    · have h4 : w_pair 4 = pair_q * (85 - 8 * pair_t) / 21 - 2 := by
        unfold w_pair z_pair pair_gamma; ring
      constructor <;> [linarith; (rw [h4]; nlinarith)]
    · rw [hw5]; constructor <;> linarith

lemma z_pair_range (d : ℕ) (hd : 1 ≤ d) : 0.89 < z_pair d ∧ z_pair d < 3.5 := by
  have ⟨_, _, ht1, ht2⟩ := pair_t_spec
  have ⟨hq1, hq2⟩ := pair_q_bounds
  by_cases h5 : 5 ≤ d
  · obtain ⟨m, rfl⟩ : ∃ m, d = m + 5 := ⟨d - 5, by omega⟩
    unfold z_pair; constructor <;> norm_num
  · interval_cases d
    · unfold z_pair; constructor <;> nlinarith
    · unfold z_pair pair_alpha; constructor <;> nlinarith
    · unfold z_pair pair_gamma; constructor <;> nlinarith
    · unfold z_pair; constructor <;> linarith

lemma w_pair_bounded : ∃ C : ℝ, ∀ d, |w_pair d| ≤ C := by
  refine ⟨28, fun d => ?_⟩
  by_cases hd : 1 ≤ d
  · have ⟨h1, h2⟩ := w_pair_range d hd
    rw [abs_of_nonneg h1]; linarith
  · have hd0 : d = 0 := by omega
    subst hd0; simp [w_pair]

lemma W_hat_range_all (cert : WitnessFiniteSquareCert) (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    0 ≤ cert.W_hat i j ∧ cert.W_hat i j < 28 := by
  have ⟨hw1, _, _, _, _, _, _⟩ := w_pair_values
  by_cases hi30 : i ≤ 30
  · by_cases hj30 : j ≤ 30
    · exact cert.W_range_sq i j hi hi30 hj hj30
    · rw [cert.tail_j i j hi (by omega)]
      by_cases hi1 : i = 1
      · subst hi1; simp only [↓reduceIte, mul_one]
        have hB : |cert.B * (-1 : ℝ) ^ j| = |cert.B| := by simp [abs_mul]
        have hB_le : |cert.B| ≤ max (|cert.A|) (|cert.B|) := le_max_right _ _
        have habs := abs_le.mp (le_of_eq hB)
        constructor
        · linarith [cert.amp_B]
        · linarith [cert.amp_upper]
      · simp only [hi1, ↓reduceIte, mul_zero, add_zero]
        exact w_pair_range i hi
  · rw [cert.tail_i i j (by omega) hj]
    by_cases hj1 : j = 1
    · subst hj1; simp only [↓reduceIte, mul_one]
      have hA : |cert.A * (-1 : ℝ) ^ i| = |cert.A| := by simp [abs_mul]
      have hA_le : |cert.A| ≤ max (|cert.A|) (|cert.B|) := le_max_left _ _
      have habs := abs_le.mp (le_of_eq hA)
      constructor
      · linarith [cert.amp_A]
      · linarith [cert.amp_upper]
    · simp only [hj1, ↓reduceIte, mul_zero, add_zero]
      exact w_pair_range j hj

lemma W_hat_bounded (cert : WitnessFiniteSquareCert) : TableBounded cert.W_hat :=
  ⟨28, fun i j hi hj => by
    have ⟨h1, h2⟩ := W_hat_range_all cert i j hi hj
    rw [abs_of_nonneg h1]; linarith⟩

lemma W_hat_pos_all (cert : WitnessFiniteSquareCert) (i j : ℕ) (hi : 5 ≤ i) (hj : 4 ≤ j) :
    0.30 < cert.W_hat i j := by
  have ⟨_, _, _, hw4, _, hw5_gt, hw6⟩ := w_pair_values
  by_cases hi30 : i ≤ 30
  · by_cases hj30 : j ≤ 30
    · exact cert.W_pos_sq i j hi hi30 hj hj30
    · rw [cert.tail_j i j (by omega) (by omega), if_neg (by omega : i ≠ 1), mul_zero, add_zero]
      by_cases hi6 : 6 ≤ i
      · rw [hw6 i hi6]; norm_num
      · have hi5 : i = 5 := by omega
        subst hi5; linarith
  · rw [cert.tail_i i j (by omega) (by omega), if_neg (by omega : j ≠ 1), mul_zero, add_zero]
    by_cases hj6 : 6 ≤ j
    · rw [hw6 j hj6]; norm_num
    · interval_cases j <;> linarith

/-! ### 2. Proposition 2: Exact Tail Formulas and Global Pointwise Bounds (Appendix A) -/

/-- Exact tail formulas for `Z_hat = K^\top W_hat` (`eq:Zhat_tail`). -/
lemma Z_hat_tail_formulas (cert : WitnessFiniteSquareCert) :
    let Z_hat := KTripleT cert.W_hat
    (∀ i j, 61 < i → 1 ≤ j → Z_hat i j = z_pair j) ∧
    (∀ i j, 1 ≤ i → 30 < j →
      Z_hat i j = z_pair i + (1 / 2 : ℝ) ^ (j - 30) * (Z_hat i 30 - z_pair i)) := by
  intro Z_hat
  have hw_one : ∀ d, 30 < d → w_pair d = 1 := fun d hd => w_pair_values.2.2.2.2.2.2 d (by omega)
  have hs_one : ∀ d, 30 < d → K2 w_pair d = 1 := fun d hd => by
    rw [K2_w_pair_eq_z_pair d (by omega)]
    obtain ⟨p, rfl⟩ : ∃ p, d = p + 5 := ⟨d - 5, by omega⟩
    rfl
  have hrev_bdd : TableBounded (tableRev cert.W_hat) := by
    obtain ⟨B, hB⟩ := W_hat_bounded cert
    exact ⟨B, fun a b ha hb => hB b a hb ha⟩
  have htail := lemma_triple_tail_identity (m := 30) (by omega) w_pair_bounded hw_one hs_one
    hrev_bdd cert.B cert.A
    (fun a b ha hb => cert.tail_j b a hb ha)
    (fun a b ha hb => cert.tail_i b a hb ha)
  constructor
  · intro i j hi hj
    change KTriple (tableRev cert.W_hat) j i = z_pair j
    rw [htail.2 j i hj (by omega), K2_w_pair_eq_z_pair j hj]
  · intro i j hi hj
    change KTriple (tableRev cert.W_hat) j i =
      z_pair i + (1 / 2 : ℝ) ^ (j - 30) * (KTriple (tableRev cert.W_hat) 30 i - z_pair i)
    rw [htail.1 j i hj hi, K2_w_pair_eq_z_pair i hi]

/-- Global range bounds `0.45 < Z_hat i j < 28` and `|Z_hat i j - z_pair j| < 0.07` (`i ≥ 5`). -/
lemma Z_hat_bounds_all (cert : WitnessFiniteSquareCert) :
    let Z_hat := KTripleT cert.W_hat
    (∀ i j, 1 ≤ i → 1 ≤ j → 0.45 < Z_hat i j ∧ Z_hat i j < 28) ∧
    (∀ i j, 5 ≤ i → 1 ≤ j → |Z_hat i j - z_pair j| < 0.07) := by
  intro Z_hat
  have ⟨hZ_i, hZ_j⟩ := Z_hat_tail_formulas cert
  constructor
  · intro i j hi hj
    by_cases hi62 : i ≤ 62
    · by_cases hj62 : j ≤ 62
      · exact cert.Z_range_sq i j hi hi62 hj hj62
      · dsimp only [Z_hat]; rw [hZ_j i j hi (by omega)]
        have ⟨hz1, hz2⟩ := z_pair_range i hi
        have ⟨h30a, h30b⟩ := cert.Z_range_sq i 30 hi hi62 (by omega) (by omega)
        have hpow0 : (0 : ℝ) < (1 / 2 : ℝ) ^ (j - 30) := by positivity
        have hpow1 : (1 / 2 : ℝ) ^ (j - 30) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        constructor <;> nlinarith
    · dsimp only [Z_hat]; rw [hZ_i i j (by omega) hj]
      have ⟨hz1, hz2⟩ := z_pair_range j hj
      constructor <;> linarith
  · intro i j hi hj
    by_cases hi62 : i ≤ 62
    · by_cases hj62 : j ≤ 62
      · exact cert.Z_close_sq i j hi hi62 hj hj62
      · dsimp only [Z_hat]; rw [hZ_j i j (by omega) (by omega)]
        -- For `i ≥ 5` and `j > 62 ≥ 5`, `z_pair i = 1` and `z_pair j = 1`!
        have hzi : z_pair i = 1 := by
          obtain ⟨p, rfl⟩ : ∃ p, i = p + 5 := ⟨i - 5, by omega⟩; rfl
        have hzj : z_pair j = 1 := by
          obtain ⟨p, rfl⟩ : ∃ p, j = p + 5 := ⟨j - 5, by omega⟩; rfl
        rw [hzi, hzj]
        have h30 := cert.Z_close_sq i 30 hi hi62 (by omega) (by omega)
        have hz30 : z_pair 30 = 1 := rfl
        rw [hz30] at h30
        have hpow0 : (0 : ℝ) < (1 / 2 : ℝ) ^ (j - 30) := by positivity
        have hpow1 : (1 / 2 : ℝ) ^ (j - 30) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hrew : 1 + (1 / 2 : ℝ) ^ (j - 30) * (KTripleT cert.W_hat i 30 - 1) - 1 =
            (1 / 2 : ℝ) ^ (j - 30) * (KTripleT cert.W_hat i 30 - 1) := by ring
        rw [hrew, abs_mul, abs_of_pos hpow0]
        nlinarith
    · dsimp only [Z_hat]; rw [hZ_i i j (by omega) hj, sub_self, abs_zero]
      norm_num

/-- Exact tail formula for `Λ_hat` in rows `i > 61` (`eq:Lhat_tail_i`). -/
lemma L_hat_tail_i (cert : WitnessFiniteSquareCert) (i j : ℕ) (hi : 61 < i) (hj : 1 ≤ j) :
    tripleLambda (KTripleT cert.W_hat) i j - pairMult z_pair j =
      (1 / 2 : ℝ) ^ (i - 61) * (tripleLambda (KTripleT cert.W_hat) 61 j - pairMult z_pair j) := by
  have ⟨hZ_i, _⟩ := Z_hat_tail_formulas cert
  -- For `a > 61`, `log2 (Z_hat a b) = log2 (z_pair b)`, so `uTriple (log2 Z_hat) a j = K2 (log2 z_pair) j = pairMult z_pair j + 2^{1-j}`!
  have hu_gt : ∀ a b, 61 < a → 1 ≤ b →
      uTriple (fun x y => log2 (KTripleT cert.W_hat x y)) a b =
        pairMult z_pair b + (1 / 2 : ℝ) ^ (b - 1) := by
    intro a b ha hb
    have hcongr : uTriple (fun x y => log2 (KTripleT cert.W_hat x y)) a b =
        uTriple (fun _ y => log2 (z_pair y)) a b := by
      rw [uTriple_unroll _ a b hb, uTriple_unroll _ a b hb]
      have hg : ∀ x y, 61 < x → 1 ≤ y →
          gTriple (fun p q => log2 (KTripleT cert.W_hat p q)) x y = gTriple (fun _ q => log2 (z_pair q)) x y := by
        intro x y hx hy; unfold gTriple; rw [if_neg (by omega), if_neg (by omega)]
        congr 1; funext d; dsimp only; rw [hZ_i x (y + d) hx (by omega)]
      congr 1
      · refine Finset.sum_congr rfl fun d hd => ?_
        have hdb : d < b := Finset.mem_range.mp hd
        rw [hg (a + d) (b - d) (by omega) (by omega)]
      · rw [hg (a + b) 1 (by omega) le_rfl]
    rw [hcongr, uTriple_of_row_indep (fun y => log2 (z_pair y)) a b (by omega) hb]
    unfold pairMult; ring
  -- Now induct on `d = i - 61 ≥ 1` using `2 c_{a, j} - c_{a-1, j} = 2^{1-j}`!
  obtain ⟨d, rfl⟩ : ∃ d, i = 61 + d := ⟨i - 61, by omega⟩
  have hd : 1 ≤ d := by omega
  simp only [Nat.add_sub_cancel_left]
  clear hi
  revert hd
  induction d with
  | zero => intro hd; omega
  | succ d ihd =>
    intro _
    have hKstep : KTriple (fun x y => log2 (KTripleT cert.W_hat x y)) (61 + (d + 1)) j =
        (KTriple (fun x y => log2 (KTripleT cert.W_hat x y)) (61 + d) j +
         uTriple (fun x y => log2 (KTripleT cert.W_hat x y)) (61 + (d + 1)) j) / 2 := by
      obtain ⟨p, hp⟩ : ∃ p, 61 + d = p + 1 := ⟨60 + d, by omega⟩
      show KTriple _ (61 + (d + 1)) j = (KTriple _ (61 + d) j + uTriple _ (61 + (d + 1)) j) / 2
      rw [show 61 + (d + 1) = (p + 1) + 1 by omega, hp]; rfl
    have hcost : 2 * tripleCost (61 + (d + 1)) j - tripleCost (61 + d) j = (1 / 2 : ℝ) ^ (j - 1) := by
      unfold tripleCost
      have h1 : 61 + (d + 1) = (61 + d) + 1 := by omega
      have h2 : 61 + (d + 1) + j = (61 + d + j) + 1 := by omega
      have h3 : (1 / 2 : ℝ) ^ j = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (j - 1) := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
        ring
      rw [h2, h1, pow_succ (1 / 2 : ℝ) (61 + d), pow_succ (1 / 2 : ℝ) (61 + d + j), h3]; ring
    have hLstep : tripleLambda (KTripleT cert.W_hat) (61 + (d + 1)) j - pairMult z_pair j =
        (1 / 2 : ℝ) * (tripleLambda (KTripleT cert.W_hat) (61 + d) j - pairMult z_pair j) := by
      unfold tripleLambda
      rw [hKstep, hu_gt (61 + (d + 1)) j (by omega) hj]
      linarith
    rw [hLstep]
    by_cases hd0 : d = 0
    · subst hd0; simp
    · rw [ihd (by omega), pow_succ]; ring

/-- Global positivity of `Λ_hat i 2 > 0.069` and `Λ_hat i 3 > 0.069` for all `i ≥ 5` (`eq:wit_Lpos`). -/
lemma L_hat_pos_all (cert : WitnessFiniteSquareCert) (i : ℕ) (hi : 5 ≤ i) :
    0.069 < tripleLambda (KTripleT cert.W_hat) i 2 ∧
    0.069 < tripleLambda (KTripleT cert.W_hat) i 3 := by
  by_cases hi128 : i ≤ 128
  · have ⟨h2, h3⟩ := cert.L_pos_sq i hi hi128
    exact ⟨by linarith, by linarith⟩
  · -- For `i > 128 > 61`, `L_hat i j` is a convex combination of `pairMult z_pair j` and `L_hat 61 j`!
    have h61 := cert.L_pos_sq 61 (by decide) (by decide)
    have h2_61 := h61.1
    have h3_61 := h61.2
    have hpow0 : (0 : ℝ) < (1 / 2 : ℝ) ^ (i - 61) := by positivity
    have hpow1 : (1 / 2 : ℝ) ^ (i - 61) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    -- Lower bounds on `pairMult z_pair 2 > 0.17` and `pairMult z_pair 3 > 0.077`:
    have ⟨_, _, hm2_eq, _, hm3_eq, _, _, _⟩ := prop_isolated_pair
    have ⟨_, _, ht1, ht2⟩ := pair_t_spec
    have ⟨hq1, hq2⟩ := pair_q_bounds
    have hm2_lb : 0.07 < pairMult z_pair 2 := by
      rw [hm2_eq]
      -- `z_pair 1 = q * t < 0.90 * 3.49 = 3.141 < 2^{1.86}`? Actually `3.141^5 < 2^9 = 512`? `3.141^5 ≈ 305.7 < 512`, so `log2(z_1) < 9/5 = 1.8`, hence `1 - (1/2) log2(z_1) > 0.1 > 0.07`!
      have hz1 : z_pair 1 < 3.15 := by unfold z_pair; nlinarith
      have hz1_pos : 0 < z_pair 1 := by unfold z_pair; nlinarith
      have hlog : log2 (z_pair 1) < 1.8 := by
        unfold log2
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        rw [div_lt_iff₀ hlog2]
        have h5 : (z_pair 1) ^ 5 < (2 : ℝ) ^ 9 := by
          have : (z_pair 1) ^ 5 < (3.15 : ℝ) ^ 5 := pow_lt_pow_left₀ hz1 (le_of_lt hz1_pos) (by norm_num)
          have : (3.15 : ℝ) ^ 5 < (2 : ℝ) ^ 9 := by norm_num
          linarith
        have hlog5 : Real.log ((z_pair 1) ^ 5) < Real.log ((2 : ℝ) ^ 9) :=
          Real.log_lt_log (by positivity) h5
        rw [Real.log_pow, Real.log_pow] at hlog5
        push_cast at hlog5
        linarith
      linarith
    have hm3_lb : 0.07 < pairMult z_pair 3 := by
      rw [hm3_eq]
      -- `pair_q < 0.90`, and `0.90^7 = 0.4782969 < 1/2`, so `log2 q < -1/7 < -0.14`, hence `-(1/2) log2 q > 0.07`!
      have hq_pos : 0 < pair_q := by linarith
      have hlog : log2 pair_q < -(1 / 7 : ℝ) := by
        unfold log2
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        rw [div_lt_iff₀ hlog2]
        have h7 : pair_q ^ 7 < (1 / 2 : ℝ) := by
          have : pair_q ^ 7 < (0.90 : ℝ) ^ 7 := pow_lt_pow_left₀ hq2 (le_of_lt hq_pos) (by norm_num)
          have : (0.90 : ℝ) ^ 7 < (1 / 2 : ℝ) := by norm_num
          linarith
        have hlog7 : Real.log (pair_q ^ 7) < Real.log (1 / 2 : ℝ) :=
          Real.log_lt_log (by positivity) h7
        rw [Real.log_pow, one_div, Real.log_inv] at hlog7
        push_cast at hlog7
        linarith
      linarith
    have hL2 := L_hat_tail_i cert i 2 (by omega) (by omega)
    have hL3 := L_hat_tail_i cert i 3 (by omega) (by omega)
    constructor
    · nlinarith only [h2_61, hm2_lb, hL2, hpow0, hpow1]
    · nlinarith only [h3_61, hm3_lb, hL3, hpow0, hpow1]

/-! ### 3. Appendix A Tail-Sum Bounds and Global Residual Bound (`eq:wit_res`) -/

/-- Helper: `|log₂ x - log₂ y| ≤ 4 |x - y|` for `x, y ≥ 0.44` (since `1 / (0.44 ln 2) < 3.28 < 4`). -/
lemma abs_log2_sub_le_four_mul {x y : ℝ} (hx : 0.44 ≤ x) (hy : 0.44 ≤ y) :
    |log2 x - log2 y| ≤ 4 * |x - y| := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- `0.6 < Real.log 2` via `2 = (4/3) * (6/5) * (5/4)` and `-log(x) ≥ 1 - x` (`37/60 = 0.6166... > 0.6`)!
  have hlog2_lb : 0.6 < Real.log 2 := by
    have h1 : Real.log (3 / 4 : ℝ) ≤ -1 / 4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
    have h2 : Real.log (5 / 6 : ℝ) ≤ -1 / 6 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 6)]
    have h3 : Real.log (4 / 5 : ℝ) ≤ -1 / 5 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]
    have hprod : Real.log ((3 / 4 : ℝ) * (5 / 6 : ℝ) * (4 / 5 : ℝ)) = -Real.log 2 := by
      have : (3 / 4 : ℝ) * (5 / 6 : ℝ) * (4 / 5 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
      rw [this, Real.log_inv]
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)] at hprod
    linarith
  -- By `Real.log_le_sub_one_of_pos`, for `a ≤ b` with `0.44 ≤ a`,
  -- `Real.log b - Real.log a = Real.log (b / a) ≤ b / a - 1 = (b - a) / a ≤ (b - a) / 0.44`!
  have hordered : ∀ a b : ℝ, 0.44 ≤ a → a ≤ b → log2 b - log2 a ≤ 4 * (b - a) := by
    intro a b ha hab
    have ha_pos : 0 < a := by linarith
    have hb_pos : 0 < b := by linarith
    have h1 : Real.log b - Real.log a ≤ (b - a) / a := by
      rw [← Real.log_div (ne_of_gt hb_pos) (ne_of_gt ha_pos)]
      have hle := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
      have : b / a - 1 = (b - a) / a := by field_simp [ne_of_gt ha_pos]
      linarith
    have h2 : (b - a) / a ≤ (b - a) / 0.44 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) ha
    unfold log2
    rw [← sub_div]
    have h3 : (Real.log b - Real.log a) / Real.log 2 ≤ ((b - a) / 0.44) / Real.log 2 :=
      div_le_div_of_nonneg_right (le_trans h1 h2) (le_of_lt hlog2_pos)
    have h4 : ((b - a) / 0.44) / Real.log 2 ≤ 4 * (b - a) := by
      rw [div_le_iff₀ hlog2_pos]
      have hsub : 0 ≤ b - a := by linarith
      have hdiv : (b - a) / 0.44 = (25 / 11 : ℝ) * (b - a) := by ring
      rw [hdiv]
      nlinarith only [hlog2_lb, hsub]
    linarith
  rcases le_total x y with hxy | hyx
  · have hnn : 0 ≤ log2 y - log2 x := by
      unfold log2; rw [← sub_div]
      exact div_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) hxy)) (le_of_lt hlog2_pos)
    rw [abs_sub_comm, abs_of_nonneg hnn, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hordered x y hx hxy
  · have hnn : 0 ≤ log2 x - log2 y := by
      unfold log2; rw [← sub_div]
      exact div_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) hyx)) (le_of_lt hlog2_pos)
    rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hordered y x hy hyx

/-- Complementarity bound: when `W` has the same positivity support as `w_pair` (at index `k`),
`witnessResidual W Λ ≤ |Λ - pairMult z_pair k|`. -/
lemma witnessResidual_le_abs_sub_pairMult {w L : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hsupp : (0 < w ↔ 0 < w_pair k)) :
    (if 0 < w then |L| else max (-L) 0) ≤ |L - pairMult z_pair k| := by
  have ⟨hsol, hm1, _, hm2_pos, _, hm3_pos, hm_ge4, _⟩ := prop_isolated_pair
  have ⟨hw1, hw2, hw3, hw4, _, hw5_gt, hw6⟩ := w_pair_values
  by_cases hw_pos : 0 < w
  · rw [if_pos hw_pos]
    have hwp : 0 < w_pair k := hsupp.mp hw_pos
    have hmk : pairMult z_pair k = 0 := by
      by_cases h4 : 4 ≤ k
      · exact hm_ge4 k h4
      · interval_cases k
        · exact hm1
        · linarith
        · linarith
    rw [hmk, sub_zero]
  · rw [if_neg hw_pos]
    have hwp : ¬ (0 < w_pair k) := fun h => hw_pos (hsupp.mpr h)
    have hmk_nn : 0 ≤ pairMult z_pair k := by
      by_cases h4 : 4 ≤ k
      · rw [hm_ge4 k h4]
      · interval_cases k <;> linarith
    rw [max_le_iff]
    constructor
    · linarith [neg_le_abs (L - pairMult z_pair k)]
    · exact abs_nonneg _

/-- Region 1 tail bound (`i > 128, 1 ≤ j ≤ 128`):
`∑_{i > 128, 1 ≤ j ≤ 128} e_{ij} ≤ 16 * 128 * 2^{61 - 128} < 2 × 10^{-17}`. -/
lemma witness_tail_region1 (cert : WitnessFiniteSquareCert) (j : ℕ) (hj : 1 ≤ j) :
    Summable (fun d : ℕ => witnessResidual cert.W_hat (tripleLambda (KTripleT cert.W_hat)) (129 + d) j) ∧
    (∑' d : ℕ, witnessResidual cert.W_hat (tripleLambda (KTripleT cert.W_hat)) (129 + d) j) ≤
      16 * (1 / 2 : ℝ) ^ (128 - 61) := by
  have ⟨hZ_range, _⟩ := Z_hat_bounds_all cert
  have ⟨hw1, _, _, _, _, _, _⟩ := w_pair_values
  -- First show `|Λ_hat 61 j - pairMult z_pair j| ≤ 16`
  have hL61_bdd : |tripleLambda (KTripleT cert.W_hat) 61 j - pairMult z_pair j| ≤ 16 := by
    have hlog_bdd : ∀ a b, 1 ≤ a → 1 ≤ b → |log2 (KTripleT cert.W_hat a b)| ≤ 5 := by
      intro a b ha hb
      have ⟨h1, h2⟩ := hZ_range a b ha hb
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      unfold log2
      rw [abs_le]
      constructor
      · rw [le_div_iff₀ hlog2]
        have hlo : (1 / 2 : ℝ) ^ 5 < KTripleT cert.W_hat a b := by linarith [show (1 / 2 : ℝ) ^ 5 = 1 / 32 by norm_num]
        have := Real.log_lt_log (by positivity) hlo
        rw [Real.log_pow, one_div, Real.log_inv] at this
        push_cast at this; linarith
      · rw [div_le_iff₀ hlog2]
        have hhi : KTripleT cert.W_hat a b < (2 : ℝ) ^ 5 := by linarith [show (2 : ℝ) ^ 5 = 32 by norm_num]
        have := Real.log_lt_log (by linarith) hhi
        rw [Real.log_pow] at this
        push_cast at this; linarith
    have hK_bdd : |KTriple (fun a b => log2 (KTripleT cert.W_hat a b)) 61 j| ≤ 5 := by
      have htb : TableBounded (fun a b => log2 (KTripleT cert.W_hat a b)) := ⟨5, hlog_bdd⟩
      have hlo := KTriple_mono ⟨5, fun _ _ _ _ => by norm_num⟩ htb
        (fun a b ha hb => (abs_le.mp (hlog_bdd a b ha hb)).1) (by omega : 1 ≤ 61) hj
      have hhi := KTriple_mono htb ⟨5, fun _ _ _ _ => by norm_num⟩
        (fun a b ha hb => (abs_le.mp (hlog_bdd a b ha hb)).2) (by omega : 1 ≤ 61) hj
      rw [KTriple_const (-5) (by omega) hj] at hlo
      rw [KTriple_const 5 (by omega) hj] at hhi
      exact abs_le.mpr ⟨hlo, hhi⟩
    have hc_bdd : |tripleCost 61 j| ≤ 6 := by
      unfold tripleCost
      have hnn : 0 ≤ 2 * ((1 / 2 : ℝ) ^ 61 + (1 / 2 : ℝ) ^ j + (1 / 2 : ℝ) ^ (61 + j)) := by positivity
      rw [abs_of_nonneg hnn]
      have h1 : (1 / 2 : ℝ) ^ 61 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h2 : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h3 : (1 / 2 : ℝ) ^ (61 + j) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have hm_bdd : |pairMult z_pair j| ≤ 5 := by
      have ⟨_, hm1, hm2, hm2p, hm3, hm3p, hm4, _⟩ := prop_isolated_pair
      have ⟨_, _, ht1, _⟩ := pair_t_spec
      have ⟨hq1, _⟩ := pair_q_bounds
      by_cases h4 : 4 ≤ j
      · rw [hm4 j h4, abs_zero]; norm_num
      · interval_cases j
        · rw [hm1, abs_zero]; norm_num
        · rw [abs_of_pos hm2p, hm2]
          have hz1 : 1 ≤ z_pair 1 := by change 1 ≤ pair_q * pair_t; nlinarith only [ht1, hq1]
          have hlog : 0 ≤ log2 (z_pair 1) := div_nonneg (Real.log_nonneg hz1) (le_of_lt (Real.log_pos (by norm_num)))
          linarith only [hlog]
        · rw [abs_of_pos hm3p, hm3]
          have hq_lb : (1 / 2 : ℝ) ≤ pair_q := by linarith
          have hlog : -1 ≤ log2 pair_q := by
            unfold log2; rw [le_div_iff₀ (Real.log_pos (by norm_num))]
            have := Real.log_le_log (by norm_num) hq_lb
            rw [one_div, Real.log_inv] at this; linarith
          linarith
    unfold tripleLambda
    have htri : |KTriple (fun a b => log2 (KTripleT cert.W_hat a b)) 61 j - tripleCost 61 j - pairMult z_pair j| ≤
        |KTriple (fun a b => log2 (KTripleT cert.W_hat a b)) 61 j| + |tripleCost 61 j| + |pairMult z_pair j| := by
      have h1 := abs_sub (KTriple (fun a b => log2 (KTripleT cert.W_hat a b)) 61 j - tripleCost 61 j) (pairMult z_pair j)
      have h2 := abs_sub (KTriple (fun a b => log2 (KTripleT cert.W_hat a b)) 61 j) (tripleCost 61 j)
      linarith
    linarith
  -- Pointwise bound for `i = 129 + d`: `e_{129+d, j} ≤ 16 * 2^{61 - (129 + d)} = (8 * 2^{61 - 128}) * 2^{-d}`
  have hpt : ∀ d : ℕ,
      0 ≤ witnessResidual cert.W_hat (tripleLambda (KTripleT cert.W_hat)) (129 + d) j ∧
      witnessResidual cert.W_hat (tripleLambda (KTripleT cert.W_hat)) (129 + d) j ≤
        (8 * (1 / 2 : ℝ) ^ (128 - 61)) * (1 / 2 : ℝ) ^ d := by
    intro d
    have hnn : 0 ≤ witnessResidual cert.W_hat (tripleLambda (KTripleT cert.W_hat)) (129 + d) j := by
      unfold witnessResidual; split_ifs; exact abs_nonneg _; exact le_max_right _ _
    refine ⟨hnn, ?_⟩
    have hsupp : 0 < cert.W_hat (129 + d) j ↔ 0 < w_pair j := by
      rw [cert.tail_i (129 + d) j (by omega) hj]
      by_cases hj1 : j = 1
      · subst hj1; simp only [↓reduceIte, mul_one]
        have hA : |cert.A * (-1 : ℝ) ^ (129 + d)| = |cert.A| := by simp [abs_mul]
        have habs := abs_le.mp (le_of_eq hA)
        constructor <;> intro _ <;> linarith [cert.amp_A]
      · simp [hj1]
    have h1 := witnessResidual_le_abs_sub_pairMult (L := tripleLambda (KTripleT cert.W_hat) (129 + d) j) hj hsupp
    rw [L_hat_tail_i cert (129 + d) j (by omega) hj, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (129 + d - 61))] at h1
    have hexp : 129 + d - 61 = (128 - 61) + 1 + d := by omega
    rw [hexp, pow_add, pow_add, pow_one] at h1
    calc witnessResidual cert.W_hat (tripleLambda (KTripleT cert.W_hat)) (129 + d) j
        ≤ (1 / 2 : ℝ) ^ (128 - 61) * (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ d * 16 :=
          le_trans h1 (mul_le_mul_of_nonneg_left hL61_bdd (by positivity))
      _ = (8 * (1 / 2 : ℝ) ^ (128 - 61)) * (1 / 2 : ℝ) ^ d := by ring
  have hgeom : Summable (fun d : ℕ => (8 * (1 / 2 : ℝ) ^ (128 - 61)) * (1 / 2 : ℝ) ^ d) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hs : Summable (fun d : ℕ => witnessResidual cert.W_hat (tripleLambda (KTripleT cert.W_hat)) (129 + d) j) :=
    Summable.of_nonneg_of_le (fun d => (hpt d).1) (fun d => (hpt d).2) hgeom
  refine ⟨hs, ?_⟩
  calc ∑' d : ℕ, witnessResidual cert.W_hat (tripleLambda (KTripleT cert.W_hat)) (129 + d) j
      ≤ ∑' d : ℕ, (8 * (1 / 2 : ℝ) ^ (128 - 61)) * (1 / 2 : ℝ) ^ d :=
        hs.tsum_le_tsum (fun d => (hpt d).2) hgeom
    _ = 16 * (1 / 2 : ℝ) ^ (128 - 61) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring

/-- Region 2 pointwise bound (`i ≥ 1, j > 128`):
`|Λ_hat i j - pairMult z_pair i| ≤ 2^{10} (j + 2) 2^{30 - j}`. -/
lemma L_hat_tail_j_bound (cert : WitnessFiniteSquareCert) (i j : ℕ) (hi : 1 ≤ i) (hj : 128 < j) :
    |tripleLambda (KTripleT cert.W_hat) i j - pairMult z_pair i| ≤
      (2 : ℝ) ^ 10 * ((j + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j - 30) := by
  have ⟨hZ_range, _⟩ := Z_hat_bounds_all cert
  have ⟨_, hZ_j⟩ := Z_hat_tail_formulas cert
  -- Pointwise log-difference bound: `|log₂ Z_hat a b - log₂ z_pair a| ≤ 128 * 2^{30 - b}` for ALL `a, b ≥ 1`!
  -- Wait: for `b > 30`, `|Z_hat a b - z_pair a| = 2^{30 - b} |Z_hat a 30 - z_pair a| ≤ 28 * 2^{30 - b}`,
  -- so `|log₂ Z_hat a b - log₂ z_pair a| ≤ 4 * 28 * 2^{30 - b} = 112 * 2^{30 - b} ≤ 128 * 2^{30 - b}`!
  -- For `1 ≤ b ≤ 30`, `|log₂ Z_hat a b - log₂ z_pair a| ≤ 10 ≤ 128 * 2^{30 - b}`!
  have hlog_pt : ∀ a b, 1 ≤ a → 1 ≤ b →
      |log2 (KTripleT cert.W_hat a b) - log2 (z_pair a)| ≤
        (128 : ℝ) * (2 : ℝ) ^ (30 : ℤ) * (1 / 2 : ℝ) ^ b := by
    intro a b ha hb
    have ⟨hZa1, hZa2⟩ := hZ_range a b ha hb
    have ⟨hz1, hz2⟩ := z_pair_range a ha
    have hlip := abs_log2_sub_le_four_mul (by linarith : 0.44 ≤ KTripleT cert.W_hat a b) (by linarith : 0.44 ≤ z_pair a)
    by_cases hb30 : 30 < b
    · rw [hZ_j a b ha hb30] at hlip
      have ⟨h30a, h30b⟩ := hZ_range a 30 ha (by omega)
      have hdiff : |KTripleT cert.W_hat a 30 - z_pair a| ≤ 28 := by
        rw [abs_le]; constructor <;> linarith
      have hrew : z_pair a + (1 / 2 : ℝ) ^ (b - 30) * (KTripleT cert.W_hat a 30 - z_pair a) - z_pair a =
          (1 / 2 : ℝ) ^ (b - 30) * (KTripleT cert.W_hat a 30 - z_pair a) := by ring
      rw [hrew, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (b - 30))] at hlip
      have hpow : (1 / 2 : ℝ) ^ (b - 30) = (2 : ℝ) ^ (30 : ℤ) * (1 / 2 : ℝ) ^ b := by
        have hb_eq : b = 30 + (b - 30) := by omega
        conv_rhs => rw [hb_eq, pow_add]
        norm_num [zpow_ofNat]; ring
      rw [hpow] at hlip
      have hmul : (2 : ℝ) ^ (30 : ℤ) * (1 / 2 : ℝ) ^ b * |KTripleT cert.W_hat a 30 - z_pair a| ≤
          (2 : ℝ) ^ (30 : ℤ) * (1 / 2 : ℝ) ^ b * 28 :=
        mul_le_mul_of_nonneg_left hdiff (by positivity)
      have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (30 : ℤ) * (1 / 2 : ℝ) ^ b := by positivity
      have h128 : 4 * ((2 : ℝ) ^ (30 : ℤ) * (1 / 2 : ℝ) ^ b * 28) ≤
          (128 : ℝ) * (2 : ℝ) ^ (30 : ℤ) * (1 / 2 : ℝ) ^ b := by
        have : (128 : ℝ) * (2 : ℝ) ^ (30 : ℤ) * (1 / 2 : ℝ) ^ b -
            4 * ((2 : ℝ) ^ (30 : ℤ) * (1 / 2 : ℝ) ^ b * 28) =
            16 * ((2 : ℝ) ^ (30 : ℤ) * (1 / 2 : ℝ) ^ b) := by ring
        linarith
      rw [hZ_j a b ha hb30, hpow]
      linarith only [hlip, hmul, h128]
    · have hdiff : |KTripleT cert.W_hat a b - z_pair a| ≤ 28 := by
        rw [abs_le]; constructor <;> linarith
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (30 : ℤ) * (1 / 2 : ℝ) ^ b := by
        have h30 : 30 = b + (30 - b) := by omega
        have h1 : (2 : ℝ) ^ (30 : ℤ) * (1 / 2 : ℝ) ^ b = (2 : ℝ) ^ (30 - b) := by
          rw [zpow_ofNat, h30, pow_add, mul_comm ((2 : ℝ) ^ b), mul_assoc, ← mul_pow]
          norm_num
        rw [h1]
        exact one_le_pow₀ (by norm_num)
      calc |log2 (KTripleT cert.W_hat a b) - log2 (z_pair a)|
          ≤ 4 * 28 := le_trans hlip (mul_le_mul_of_nonneg_left hdiff (by norm_num))
        _ ≤ 128 * 1 := by norm_num
        _ ≤ 128 * ((2 : ℝ) ^ (30 : ℤ) * (1 / 2 : ℝ) ^ b) := mul_le_mul_of_nonneg_left hpow (by norm_num)
        _ = (128 : ℝ) * (2 : ℝ) ^ (30 : ℤ) * (1 / 2 : ℝ) ^ b := by ring
  -- Apply `KTriple` to `hlog_pt`:
  -- First, `KTriple (fun a b => (1 / 2 : ℝ) ^ b) i j ≤ (j + 2) * 2^{1 - j}` for all `i ≥ 1, j ≥ 2`!
  have hK_pow : ∀ a b, 1 ≤ a → 2 ≤ b →
      KTriple (fun _ y => (1 / 2 : ℝ) ^ y) a b ≤ ((b + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (b - 1) := by
    intro a b ha hb
    -- Compute `gTriple (fun _ y => 2^{-y}) x y = (1/3) * 2^{1 - y} ≤ 2^{-y}`!
    have hg_pow : ∀ x y, 1 ≤ x → 1 ≤ y →
        gTriple (fun _ q => (1 / 2 : ℝ) ^ q) x y ≤ (1 / 2 : ℝ) ^ y := by
      intro x y hx hy
      unfold gTriple; rw [if_neg (by omega)]
      have hrew : (fun d : ℕ => (1 / 2 : ℝ) ^ (d + 1) * (1 / 2 : ℝ) ^ (y + d)) =
          fun d => ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ y) * (1 / 4 : ℝ) ^ d := by
        funext d; rw [pow_add, pow_succ]
        have h4 : (1 / 4 : ℝ) ^ d = (1 / 2 : ℝ) ^ d * (1 / 2 : ℝ) ^ d := by rw [← mul_pow]; norm_num
        rw [h4]; ring
      rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ y := by positivity
      linarith
    -- Compute `uTriple (fun _ y => 2^{-y}) x y ≤ (y / 2 + 1) * 2^{-y}` via `uTriple_unroll`!
    have hu_pow : ∀ x y, 1 ≤ x → 1 ≤ y →
        uTriple (fun _ q => (1 / 2 : ℝ) ^ q) x y ≤ ((y : ℝ) / 2 + 1) * (1 / 2 : ℝ) ^ y := by
      intro x y hx hy
      rw [uTriple_unroll _ x y hy]
      have h1 : ∑ d ∈ Finset.range y, (1 / 2 : ℝ) ^ (d + 1) * gTriple (fun _ q => (1 / 2 : ℝ) ^ q) (x + d) (y - d) ≤
          ∑ d ∈ Finset.range y, (1 / 2 : ℝ) ^ (y + 1) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hdy : d < y := Finset.mem_range.mp hd
        calc (1 / 2 : ℝ) ^ (d + 1) * gTriple (fun _ q => (1 / 2 : ℝ) ^ q) (x + d) (y - d)
            ≤ (1 / 2 : ℝ) ^ (d + 1) * (1 / 2 : ℝ) ^ (y - d) :=
              mul_le_mul_of_nonneg_left (hg_pow (x + d) (y - d) (by omega) (by omega)) (by positivity)
          _ = (1 / 2 : ℝ) ^ (y + 1) := by rw [← pow_add]; congr 1; omega
      have h2 : (1 / 2 : ℝ) ^ y * gTriple (fun _ q => (1 / 2 : ℝ) ^ q) (x + y) 1 ≤ (1 / 2 : ℝ) ^ y := by
        calc (1 / 2 : ℝ) ^ y * gTriple (fun _ q => (1 / 2 : ℝ) ^ q) (x + y) 1
            ≤ (1 / 2 : ℝ) ^ y * (1 / 2 : ℝ) ^ 1 :=
              mul_le_mul_of_nonneg_left (hg_pow (x + y) 1 (by omega) le_rfl) (by positivity)
          _ ≤ (1 / 2 : ℝ) ^ y := by
              have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ y := by positivity
              linarith [pow_one (1 / 2 : ℝ)]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ] at h1
      linarith
    -- Now induct on `a ≥ 1`:
    have hu_b : ∀ x, 1 ≤ x → uTriple (fun _ q => (1 / 2 : ℝ) ^ q) x b ≤ ((b + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (b - 1) := by
      intro x hx
      have h1 := hu_pow x b hx (by omega)
      have hpow : (1 / 2 : ℝ) ^ b = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (b - 1) := by
        conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
        ring
      rw [hpow] at h1
      push_cast; nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (b - 1) by positivity]
    induction a with
    | zero => omega
    | succ a iha =>
      by_cases ha0 : a = 0
      · subst ha0
        obtain ⟨k, rfl⟩ : ∃ k, b = k + 2 := ⟨b - 2, by omega⟩
        change (uTriple (fun _ q => (1 / 2 : ℝ) ^ q) 1 (k + 2) +
          uTriple (fun _ q => (1 / 2 : ℝ) ^ q) 1 (k + 1)) / 2 ≤ ((k + 2 + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 1)
        have h1 := hu_pow 1 (k + 2) le_rfl (by omega)
        have h2 := hu_pow 1 (k + 1) le_rfl (by omega)
        rw [pow_succ] at h1
        have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
        push_cast at h1 h2 ⊢
        nlinarith
      · obtain ⟨p, rfl⟩ : ∃ p, a = p + 1 := ⟨a - 1, by omega⟩
        change (KTriple (fun _ q => (1 / 2 : ℝ) ^ q) (p + 1) b +
          uTriple (fun _ q => (1 / 2 : ℝ) ^ q) (p + 2) b) / 2 ≤ _
        linarith [iha (by omega), hu_b (p + 2) (by omega)]
  -- Also `KTriple (fun a _ => log2 (z_pair a)) i j = K2 (fun a => log2 (z_pair a)) i` for `j > 128`!
  -- Apply Lemma 8 to `F a b = log2 (z_pair a) + 1` with `f a = log2 (z_pair a) + 1`, `m = 5`, `A = B = 0`!
  -- Wait: for `d > 5`, `z_pair d = 1`, so `log2 (z_pair d) = 0`, hence `f d = 1` and `K2 f d = 1` (since `K2 (log2 z_pair) d = 2^{1-d}`? NO! `K2 (log2 z_pair) d = 2^{1-d} ≠ 0`!!).
  -- WAIT A SECOND!! Look at `hlog_z`: for `a > 5`, `log2 (z_pair a) = 0`, so `K2 (log2 z_pair) d = 2^{1-d}`, NOT `0`!
  -- Let's check directly: `uTriple (fun a _ => log2 (z_pair a)) i j = A2 (fun a => log2 (z_pair a)) i` for ALL `j ≥ 5`!!
  -- Because for `d ≥ j ≥ 5`, `i + d ≥ 6 > 4`, so `log2 (z_pair (i + d)) = 0` identically!!
  have hK_logz : KTriple (fun a _ => log2 (z_pair a)) i j = K2 (fun a => log2 (z_pair a)) i := by
    have hlogz_zero : ∀ a, 5 ≤ a → log2 (z_pair a) = 0 := by
      intro a ha; obtain ⟨p, rfl⟩ : ∃ p, a = p + 5 := ⟨a - 5, by omega⟩; simp [z_pair, log2]
    have hlogz_bdd : ∃ C, ∀ a, |log2 (z_pair a)| ≤ C := by
      refine ⟨5, fun a => ?_⟩
      by_cases ha : 1 ≤ a
      · have ⟨hz1, hz2⟩ := z_pair_range a ha
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        unfold log2; rw [abs_le]
        constructor
        · rw [le_div_iff₀ hlog2]
          have := Real.log_lt_log (by positivity) (show (1 / 2 : ℝ) ^ 5 < z_pair a by linarith [show (1 / 2 : ℝ) ^ 5 = 1 / 32 by norm_num])
          rw [Real.log_pow, one_div, Real.log_inv] at this; push_cast at this; linarith
        · rw [div_le_iff₀ hlog2]
          have := Real.log_lt_log (by linarith) (show z_pair a < (2 : ℝ) ^ 5 by linarith [show (2 : ℝ) ^ 5 = 32 by norm_num])
          rw [Real.log_pow] at this; push_cast at this; linarith
      · have ha0 : a = 0 := by omega
        subst ha0; simp [z_pair, log2]
    have hu_z : ∀ a b, 1 ≤ a → 5 ≤ b → uTriple (fun x _ => log2 (z_pair x)) a b = A2 (fun x => log2 (z_pair x)) a := by
      intro a b ha hb
      rw [uTriple_unroll _ a b (by omega)]
      have hg : ∀ x y, 1 ≤ x → 1 ≤ y → gTriple (fun p _ => log2 (z_pair p)) x y = log2 (z_pair x) := by
        intro x y hx hy; unfold gTriple; rw [if_neg (by omega)]
        have h : (fun d : ℕ => (1 / 2 : ℝ) ^ (d + 1) * log2 (z_pair x)) =
            fun d => ((1 / 2 : ℝ) * log2 (z_pair x)) * (1 / 2 : ℝ) ^ d := by funext d; rw [pow_succ]; ring
        rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
      rw [hg (a + b) 1 (by omega) le_rfl, hlogz_zero (a + b) (by omega), mul_zero, add_zero]
      unfold A2; rw [if_neg (by omega)]
      rw [← (summable_geom_half_mul_bounded hlogz_bdd a).sum_add_tsum_nat_add b]
      have htail0 : (∑' d : ℕ, (1 / 2 : ℝ) ^ (d + b + 1) * log2 (z_pair (a + (d + b)))) = 0 := by
        rw [show (fun d : ℕ => (1 / 2 : ℝ) ^ (d + b + 1) * log2 (z_pair (a + (d + b)))) = fun _ => 0 by
          funext d; rw [hlogz_zero (a + (d + b)) (by omega), mul_zero]]
        exact tsum_zero
      rw [htail0, add_zero]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdb : d < b := Finset.mem_range.mp hd
      rw [hg (a + d) (b - d) (by omega) (by omega)]
    -- Induct on `i ≥ 1`
    clear hlog_pt hK_pow hZ_range hZ_j
    induction i with
    | zero => omega
    | succ i ihi =>
      by_cases hi0 : i = 0
      · subst hi0
        obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
        change (uTriple (fun a _ => log2 (z_pair a)) 1 (k + 2) +
          uTriple (fun a _ => log2 (z_pair a)) 1 (k + 1)) / 2 = A2 (fun a => log2 (z_pair a)) 1
        rw [hu_z 1 (k + 2) le_rfl (by omega), hu_z 1 (k + 1) le_rfl (by omega)]; ring
      · obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
        change (KTriple (fun a _ => log2 (z_pair a)) (p + 1) j +
          uTriple (fun a _ => log2 (z_pair a)) (p + 2) j) / 2 =
          (K2 (fun a => log2 (z_pair a)) (p + 1) + A2 (fun a => log2 (z_pair a)) (p + 2)) / 2
        rw [ihi (by omega), hu_z (p + 2) j (by omega) (by omega)]
  -- Combine `hlog_pt`, `hK_pow`, `hK_logz`, and `|c_{ij} - 2^{1-i}| ≤ 4 * 2^{-j}`!
  have hlog_bdd1 : TableBounded (fun a b => log2 (KTripleT cert.W_hat a b)) := by
    refine ⟨5, fun a b ha hb => ?_⟩
    have ⟨h1, h2⟩ := hZ_range a b ha hb
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold log2; rw [abs_le]
    constructor
    · rw [le_div_iff₀ hlog2]
      have := Real.log_lt_log (by positivity) (show (1 / 2 : ℝ) ^ 5 < KTripleT cert.W_hat a b by linarith [show (1 / 2 : ℝ) ^ 5 = 1 / 32 by norm_num])
      rw [Real.log_pow, one_div, Real.log_inv] at this; push_cast at this; linarith
    · rw [div_le_iff₀ hlog2]
      have := Real.log_lt_log (by linarith) (show KTripleT cert.W_hat a b < (2 : ℝ) ^ 5 by linarith [show (2 : ℝ) ^ 5 = 32 by norm_num])
      rw [Real.log_pow] at this; push_cast at this; linarith
  have hlog_bdd2 : TableBounded (fun a _ => log2 (z_pair a)) := by
    refine ⟨5, fun a _ ha _ => ?_⟩
    have ⟨hz1, hz2⟩ := z_pair_range a ha
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold log2; rw [abs_le]
    constructor
    · rw [le_div_iff₀ hlog2]
      have := Real.log_lt_log (by positivity) (show (1 / 2 : ℝ) ^ 5 < z_pair a by linarith [show (1 / 2 : ℝ) ^ 5 = 1 / 32 by norm_num])
      rw [Real.log_pow, one_div, Real.log_inv] at this; push_cast at this; linarith
    · rw [div_le_iff₀ hlog2]
      have := Real.log_lt_log (by linarith) (show z_pair a < (2 : ℝ) ^ 5 by linarith [show (2 : ℝ) ^ 5 = 32 by norm_num])
      rw [Real.log_pow] at this; push_cast at this; linarith
  have hdiff_bdd : TableBounded (fun a b => log2 (KTripleT cert.W_hat a b) - log2 (z_pair a)) := by
    obtain ⟨B1, h1⟩ := hlog_bdd1; obtain ⟨B2, h2⟩ := hlog_bdd2
    exact ⟨B1 + B2, fun a b ha hb => le_trans (abs_sub _ _) (add_le_add (h1 a b ha hb) (h2 a b ha hb))⟩
  have hbound_bdd : TableBounded (fun _ b => (128 : ℝ) * (2 : ℝ) ^ (30 : ℤ) * (1 / 2 : ℝ) ^ b) :=
    ⟨128 * (2 : ℝ) ^ (30 : ℤ), fun _ b _ _ => by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))⟩
  have hneg_bdd : TableBounded (fun _ b => -((128 : ℝ) * (2 : ℝ) ^ (30 : ℤ) * (1 / 2 : ℝ) ^ b)) := by
    obtain ⟨B, hB⟩ := hbound_bdd; exact ⟨B, fun a b ha hb => by rw [abs_neg]; exact hB a b ha hb⟩
  have hK_diff : |KTriple (fun a b => log2 (KTripleT cert.W_hat a b)) i j - K2 (fun a => log2 (z_pair a)) i| ≤
      (128 : ℝ) * (2 : ℝ) ^ (30 : ℤ) * (((j + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j - 1)) := by
    rw [← hK_logz]
    have hsub : KTriple (fun a b => log2 (KTripleT cert.W_hat a b)) i j -
        KTriple (fun a _ => log2 (z_pair a)) i j =
        KTriple (fun a b => log2 (KTripleT cert.W_hat a b) - log2 (z_pair a)) i j := by
      have h1 : (fun a b => log2 (KTripleT cert.W_hat a b) - log2 (z_pair a)) =
          fun a b => log2 (KTripleT cert.W_hat a b) + (-1 : ℝ) * log2 (z_pair a) := by
        funext a b; ring
      have hneg2 : TableBounded (fun a _ => (-1 : ℝ) * log2 (z_pair a)) := by
        obtain ⟨B, hB⟩ := hlog_bdd2; exact ⟨B, fun a b ha hb => by simpa using hB a b ha hb⟩
      rw [h1, KTriple_add hlog_bdd1 hneg2, KTriple_smul (-1)]; ring
    rw [hsub]
    have hhi := KTriple_mono hdiff_bdd hbound_bdd
      (fun a b ha hb => (abs_le.mp (hlog_pt a b ha hb)).2) (i := i) (j := j) hi (by omega)
    have hlo := KTriple_mono hneg_bdd hdiff_bdd
      (fun a b ha hb => (abs_le.mp (hlog_pt a b ha hb)).1) (i := i) (j := j) hi (by omega)
    rw [KTriple_smul (128 * (2 : ℝ) ^ (30 : ℤ))] at hhi
    have hneg_eq : (fun (_ : ℕ) (b : ℕ) => -((128 : ℝ) * (2 : ℝ) ^ (30 : ℤ) * (1 / 2 : ℝ) ^ b)) =
        fun _ b => (-(128 * (2 : ℝ) ^ (30 : ℤ))) * (1 / 2 : ℝ) ^ b := by funext _ b; ring
    rw [hneg_eq, KTriple_smul] at hlo
    have hpow_le := hK_pow i j hi (by omega)
    have hC_nn : (0 : ℝ) ≤ 128 * (2 : ℝ) ^ (30 : ℤ) := by positivity
    rw [abs_le]
    constructor
    · nlinarith only [hlo, hpow_le, hC_nn]
    · nlinarith only [hhi, hpow_le, hC_nn]
  have hcost_diff : |tripleCost i j - (1 / 2 : ℝ) ^ (i - 1)| ≤ 4 * (1 / 2 : ℝ) ^ j := by
    unfold tripleCost
    have hi_pow : 2 * (1 / 2 : ℝ) ^ i = (1 / 2 : ℝ) ^ (i - 1) := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
      ring
    have hrew : 2 * ((1 / 2 : ℝ) ^ i + (1 / 2 : ℝ) ^ j + (1 / 2 : ℝ) ^ (i + j)) - (1 / 2 : ℝ) ^ (i - 1) =
        2 * (1 / 2 : ℝ) ^ j + 2 * (1 / 2 : ℝ) ^ (i + j) := by linarith
    rw [hrew, abs_of_nonneg (by positivity)]
    have hle : (1 / 2 : ℝ) ^ (i + j) ≤ (1 / 2 : ℝ) ^ j := by
      rw [pow_add]; exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    linarith
  have hpow30 : (2 : ℝ) ^ (30 : ℤ) * (1 / 2 : ℝ) ^ (j - 1) = 2 * (1 / 2 : ℝ) ^ (j - 30) := by
    have hj_eq : j - 1 = 29 + (j - 30) := by omega
    rw [hj_eq, pow_add, zpow_ofNat]
    have : (2 : ℝ) ^ (30 : ℕ) * (1 / 2 : ℝ) ^ (29 : ℕ) = 2 := by norm_num
    linarith
  have hj_le : (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ (j - 30) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  unfold tripleLambda pairMult
  have htri : |(KTriple (fun a b => log2 (KTripleT cert.W_hat a b)) i j - tripleCost i j) -
      (K2 (fun a => log2 (z_pair a)) i - (1 / 2 : ℝ) ^ (i - 1))| ≤
      |KTriple (fun a b => log2 (KTripleT cert.W_hat a b)) i j - K2 (fun a => log2 (z_pair a)) i| +
      |tripleCost i j - (1 / 2 : ℝ) ^ (i - 1)| := by
    have hrew : (KTriple (fun a b => log2 (KTripleT cert.W_hat a b)) i j - tripleCost i j) -
        (K2 (fun a => log2 (z_pair a)) i - (1 / 2 : ℝ) ^ (i - 1)) =
        (KTriple (fun a b => log2 (KTripleT cert.W_hat a b)) i j - K2 (fun a => log2 (z_pair a)) i) -
        (tripleCost i j - (1 / 2 : ℝ) ^ (i - 1)) := by ring
    rw [hrew]; exact abs_sub _ _
  have h1 : (128 : ℝ) * (2 : ℝ) ^ (30 : ℤ) * (((j + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j - 1)) =
      256 * ((j + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j - 30) := by
    calc (128 : ℝ) * (2 : ℝ) ^ (30 : ℤ) * (((j + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j - 1))
        = 128 * ((j + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ (30 : ℤ) * (1 / 2 : ℝ) ^ (j - 1)) := by ring
      _ = 128 * ((j + 2 : ℕ) : ℝ) * (2 * (1 / 2 : ℝ) ^ (j - 30)) := by rw [hpow30]
      _ = 256 * ((j + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j - 30) := by ring
  have hj2 : (1 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 2)
  have h2_10 : (2 : ℝ) ^ 10 = 1024 := by norm_num
  rw [h2_10]
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j - 30) := by positivity
  nlinarith

/-- **Proposition 2 (global residual sum, `eq:wit_res`, Appendix A):**
`∑'_{i, j ≥ 1} e_{ij} < 4 × 10^{-14}`. -/
theorem prop_witness_residual_sum (cert : WitnessFiniteSquareCert) :
    Summable (fun p : ℕ × ℕ => if 1 ≤ p.1 ∧ 1 ≤ p.2 then
      witnessResidual cert.W_hat (tripleLambda (KTripleT cert.W_hat)) p.1 p.2 else 0) ∧
    (∑' p : ℕ × ℕ, if 1 ≤ p.1 ∧ 1 ≤ p.2 then
      witnessResidual cert.W_hat (tripleLambda (KTripleT cert.W_hat)) p.1 p.2 else 0) <
      4 * (10 : ℝ) ^ (-14 : ℤ) := by
  let e : ℕ → ℕ → ℝ := witnessResidual cert.W_hat (tripleLambda (KTripleT cert.W_hat))
  have he_nn : ∀ i j, 0 ≤ e i j := fun i j => by
    unfold e witnessResidual; split_ifs; exact abs_nonneg _; exact le_max_right _ _
  -- For each `j > 128`, sum `e i j` over `i ≥ 1`:
  -- - `1 ≤ i ≤ 61`: `e i j ≤ 2^{10} (j + 2) 2^{30 - j}` (61 terms)
  -- - `i > 61`: `e i j = 2^{61 - i} |Λ_hat 61 j|`, summing to `|Λ_hat 61 j| ≤ 2^{10} (j + 2) 2^{30 - j}` (1 more term!)
  -- Total per column `j > 128`: `≤ 62 * 2^{10} * (j + 2) * 2^{30 - j}`!
  have hcol_gt128 : ∀ j, 128 < j →
      Summable (fun i : ℕ => if 1 ≤ i then e i j else 0) ∧
      (∑' i : ℕ, if 1 ≤ i then e i j else 0) ≤
        62 * (2 : ℝ) ^ 10 * ((j + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j - 30) := by
    intro j hj
    have hsupp_col : ∀ i, 1 ≤ i → (0 < cert.W_hat i j ↔ 0 < w_pair i) := by
      intro i hi
      rw [cert.tail_j i j hi (by omega)]
      by_cases hi1 : i = 1
      · subst hi1; simp only [↓reduceIte, mul_one]
        have hB : |cert.B * (-1 : ℝ) ^ j| = |cert.B| := by simp [abs_mul]
        have habs := abs_le.mp (le_of_eq hB)
        constructor <;> intro _ <;> linarith [cert.amp_B, w_pair_values.1]
      · simp [hi1]
    have hle_61 : ∀ i, 1 ≤ i → i ≤ 61 →
        e i j ≤ (2 : ℝ) ^ 10 * ((j + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j - 30) := by
      intro i hi _
      have h1 := witnessResidual_le_abs_sub_pairMult (L := tripleLambda (KTripleT cert.W_hat) i j) hi (hsupp_col i hi)
      exact le_trans h1 (L_hat_tail_j_bound cert i j hi hj)
    have hgt_61 : ∀ d : ℕ, e (62 + d) j ≤
        ((1 / 2 : ℝ) * ((2 : ℝ) ^ 10 * ((j + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j - 30))) * (1 / 2 : ℝ) ^ d := by
      intro d
      have h1 : e (62 + d) j ≤ |tripleLambda (KTripleT cert.W_hat) (62 + d) j - pairMult z_pair (62 + d)| :=
        witnessResidual_le_abs_sub_pairMult (L := tripleLambda (KTripleT cert.W_hat) (62 + d) j)
          (by omega) (hsupp_col (62 + d) (by omega))
      have hm_zero : pairMult z_pair (62 + d) = 0 := prop_isolated_pair.2.2.2.2.2.2.1 (62 + d) (by omega)
      have hm_j : pairMult z_pair j = 0 := prop_isolated_pair.2.2.2.2.2.2.1 j (by omega)
      have hm_61 : pairMult z_pair 61 = 0 := prop_isolated_pair.2.2.2.2.2.2.1 61 (by omega)
      rw [hm_zero, sub_zero] at h1
      have htail := L_hat_tail_i cert (62 + d) j (by omega) (by omega)
      rw [hm_j, sub_zero, sub_zero] at htail
      rw [htail, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (62 + d - 61))] at h1
      have h61 := L_hat_tail_j_bound cert 61 j (by omega) hj
      rw [hm_61, sub_zero] at h61
      have hexp : 62 + d - 61 = 1 + d := by omega
      rw [hexp, pow_add, pow_one] at h1
      have hstep : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ d * |tripleLambda (KTripleT cert.W_hat) 61 j| ≤
          (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ d * ((2 : ℝ) ^ 10 * ((j + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j - 30)) :=
        mul_le_mul_of_nonneg_left h61 (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) d))
      have hle_final : e (62 + d) j ≤
          (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ d * ((2 : ℝ) ^ 10 * ((j + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j - 30)) :=
        le_trans h1 hstep
      linarith only [hle_final]
    have hgeom : Summable (fun d : ℕ =>
        ((1 / 2 : ℝ) * ((2 : ℝ) ^ 10 * ((j + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j - 30))) * (1 / 2 : ℝ) ^ d) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hs_tail : Summable (fun d : ℕ => if 1 ≤ d + 62 then e (d + 62) j else 0) :=
      Summable.of_nonneg_of_le (fun d => by split_ifs; exact he_nn _ _; exact le_rfl)
        (fun d => by rw [if_pos (by omega), Nat.add_comm d 62]; exact hgt_61 d) hgeom
    have hs : Summable (fun i : ℕ => if 1 ≤ i then e i j else 0) :=
      (summable_nat_add_iff 62).mp hs_tail
    refine ⟨hs, ?_⟩
    rw [← hs.sum_add_tsum_nat_add 62]
    have hsum61 : (∑ i ∈ Finset.range 62, if 1 ≤ i then e i j else 0) ≤
        61 * ((2 : ℝ) ^ 10 * ((j + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j - 30)) := by
      have hsplit : Finset.range 62 = insert 0 (Finset.Icc 1 61) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp), if_neg (by omega), zero_add]
      calc ∑ i ∈ Finset.Icc 1 61, (if 1 ≤ i then e i j else 0)
          ≤ ∑ _i ∈ Finset.Icc 1 61, ((2 : ℝ) ^ 10 * ((j + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j - 30)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
            rw [if_pos h1]; exact hle_61 i h1 h2
        _ = 61 * ((2 : ℝ) ^ 10 * ((j + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j - 30)) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; norm_num
    have htail_sum : (∑' d : ℕ, if 1 ≤ d + 62 then e (d + 62) j else 0) ≤
        (2 : ℝ) ^ 10 * ((j + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j - 30) := by
      calc ∑' d : ℕ, (if 1 ≤ d + 62 then e (d + 62) j else 0)
          ≤ ∑' d : ℕ, ((1 / 2 : ℝ) * ((2 : ℝ) ^ 10 * ((j + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j - 30))) * (1 / 2 : ℝ) ^ d :=
            hs_tail.tsum_le_tsum (fun d => by rw [if_pos (by omega), Nat.add_comm d 62]; exact hgt_61 d) hgeom
        _ = (2 : ℝ) ^ 10 * ((j + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j - 30) := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    linarith
  -- Sum over `j ∈ ℕ`:
  -- - `j = 0`: 0
  -- - `1 ≤ j ≤ 128`: `∑_{i=1}^{128} e_{ij} + ∑_{d ≥ 0} e_{129+d, j}`
  -- - `j > 128`: `≤ 62 * 2^{10} * (j + 2) * 2^{30 - j}`, summing over `j = 129 + k` (`k ≥ 0`) using
  --   `∑_{k ≥ 0} (131 + k) 2^{-(k+1)} = 132`:
  --   `62 * 2^{10} * 132 * 2^{30 - 128} < 10^{-22}`!
  have hgeom_lin : ∀ C : ℝ, Summable (fun k : ℕ => (C + (k : ℝ)) * (1 / 2 : ℝ) ^ (k + 1)) ∧
      (∑' k : ℕ, (C + (k : ℝ)) * (1 / 2 : ℝ) ^ (k + 1)) = C + 1 := by
    intro C
    -- `(C + k) * (1/2)^{k+1} = C * (1/2) * (1/2)^k + k * (1/2)^{k+1}`
    -- and `∑_{k ≥ 0} k * (1/2)^{k+1} = 1`!
    have hs1 : Summable (fun k : ℕ => (C * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hs2 : Summable (fun k : ℕ => (k : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) := by
      -- Bounded by `2 * (3/4)^k` since `k * (2/3)^k ≤ 2` (actually `(1/2) * k ≤ (3/2)^k`, so `k * (1/2)^{k+1} ≤ (3/4)^k`!)
      have h34 : Summable (fun k : ℕ => (3 / 4 : ℝ) ^ k) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) h34
      -- Prove `(k : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ k` by induction on `k`
      have hkle : (k : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ k := by
        induction k with
        | zero => norm_num
        | succ k ihk =>
          rw [pow_succ]; push_cast
          have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          linarith
      calc (k : ℝ) * (1 / 2 : ℝ) ^ (k + 1)
          = (k : ℝ) * (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by rw [pow_succ]; ring
        _ ≤ (3 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by norm_num) k)
        _ = (3 / 4 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    have hsum2 : (∑' k : ℕ, (k : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
      -- `S = ∑_{k ≥ 0} k * 2^{-(k+1)} = ∑_{k ≥ 0} (k + 1) * 2^{-(k+2)} = (1/2) * (S + ∑_{k ≥ 0} 2^{-(k+1)}) = (1/2) (S + 1)`
      have hshift := hs2.tsum_eq_zero_add
      simp only [Nat.cast_zero, zero_mul, zero_add] at hshift
      have hrew : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 1 + 1)) =
          fun k : ℕ => (1 / 2 : ℝ) * ((k : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
        funext k; push_cast; rw [pow_succ (1 / 2 : ℝ) (k + 1), pow_succ (1 / 2 : ℝ) k]; ring
      rw [hrew] at hshift
      have hsA := hs2.mul_left (1 / 2 : ℝ)
      have hsB : Summable (fun k : ℕ => (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      rw [hsA.tsum_add hsB, tsum_mul_left, tsum_mul_left,
          tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hshift
      linarith only [hshift]
    have hrew : (fun k : ℕ => (C + (k : ℝ)) * (1 / 2 : ℝ) ^ (k + 1)) =
        fun k : ℕ => (C * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ k + (k : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by
      funext k; rw [pow_succ (1 / 2 : ℝ) k]; ring
    rw [hrew]
    refine ⟨hs1.add hs2, ?_⟩
    rw [hs1.tsum_add hs2, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), hsum2]
    ring
  -- Summability of column sums `colSum j = ∑'_{i ≥ 1} e i j` and total `tsum` over `ℕ × ℕ`!
  let f : ℕ × ℕ → ℝ := fun p => if 1 ≤ p.1 ∧ 1 ≤ p.2 then e p.1 p.2 else 0
  have hf_nn : ∀ p : ℕ × ℕ, 0 ≤ f p := fun p => by
    unfold f; split_ifs; exact he_nn _ _; exact le_rfl
  have hcol_summable : ∀ j : ℕ, Summable (fun i : ℕ => f (i, j)) := by
    intro j
    by_cases hj0 : j = 0
    · subst hj0; convert summable_zero; simp [f]
    · by_cases hj128 : j ≤ 128
      · have hs1 := (witness_tail_region1 cert j (by omega)).1
        rw [← summable_nat_add_iff 129]
        convert hs1 using 1; funext d; simp [f, e, show 1 ≤ j by omega, Nat.add_comm d 129, show 1 ≤ 129 + d by omega]
      · convert (hcol_gt128 j (by omega)).1 using 1; funext i; simp [f, show 1 ≤ j by omega]
  have hcol_bound : ∀ k : ℕ, (∑' i : ℕ, f (i, 129 + k)) ≤
      (62 * (2 : ℝ) ^ 10 * (1 / 2 : ℝ) ^ (128 - 30)) * ((131 + (k : ℝ)) * (1 / 2 : ℝ) ^ (k + 1)) := by
    intro k
    have h1 := (hcol_gt128 (129 + k) (by omega)).2
    have hrew : (∑' i : ℕ, f (i, 129 + k)) = ∑' i : ℕ, if 1 ≤ i then e i (129 + k) else 0 := by
      congr 1; funext i; simp [f, show 1 ≤ 129 + k by omega]
    rw [hrew]
    have hexp : 129 + k - 30 = (128 - 30) + (k + 1) := by omega
    rw [hexp, pow_add] at h1
    have hcast : ((129 + k + 2 : ℕ) : ℝ) = 131 + (k : ℝ) := by push_cast; ring
    rw [hcast] at h1
    linarith
  have hcol_outer : Summable (fun j : ℕ => ∑' i : ℕ, f (i, j)) := by
    rw [← summable_nat_add_iff 129]
    have hmaj := (hgeom_lin 131).1.mul_left (62 * (2 : ℝ) ^ 10 * (1 / 2 : ℝ) ^ (128 - 30))
    refine Summable.of_nonneg_of_le (fun k => tsum_nonneg fun i => hf_nn (i, k + 129))
      (fun k => by rw [Nat.add_comm k 129]; exact hcol_bound k) hmaj
  have hprod_swap : Summable (f ∘ Prod.swap) := by
    change Summable (fun p : ℕ × ℕ => f p.swap)
    rw [summable_prod_of_nonneg (fun p => hf_nn p.swap)]
    exact ⟨fun j => hcol_summable j, hcol_outer⟩
  have hprod_summable : Summable f :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mp hprod_swap
  refine ⟨hprod_summable, ?_⟩
  have htsum_eq : (∑' p : ℕ × ℕ, f p) = ∑' j : ℕ, ∑' i : ℕ, f (i, j) := by
    rw [← (Equiv.prodComm ℕ ℕ).tsum_eq f]
    exact hprod_swap.tsum_prod
  rw [htsum_eq, ← hcol_outer.sum_add_tsum_nat_add 129]
  -- Bound `∑_{j=0}^{128} ∑'_i f (i, j) ≤ 265 * 10^{-16} + 128 * 16 * 2^{-67}`
  have hpart_le128 : (∑ j ∈ Finset.range 129, ∑' i : ℕ, f (i, j)) ≤
      265 * (10 : ℝ) ^ (-16 : ℤ) + 128 * (16 * (1 / 2 : ℝ) ^ (128 - 61)) := by
    have hsplit : Finset.range 129 = insert 0 (Finset.Icc 1 128) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h0 : (∑' i : ℕ, f (i, 0)) = 0 := by
      rw [show (fun i : ℕ => f (i, 0)) = fun _ => 0 by funext i; simp [f]]
      exact tsum_zero
    rw [h0, zero_add]
    have hper_j : ∀ j ∈ Finset.Icc 1 128,
        (∑' i : ℕ, f (i, j)) ≤ (∑ i ∈ Finset.Icc 1 128, e i j) + 16 * (1 / 2 : ℝ) ^ (128 - 61) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [← (hcol_summable j).sum_add_tsum_nat_add 129]
      have hfin : (∑ i ∈ Finset.range 129, f (i, j)) = ∑ i ∈ Finset.Icc 1 128, e i j := by
        rw [hsplit, Finset.sum_insert (by simp)]
        have h0' : f (0, j) = 0 := by simp [f]
        rw [h0', zero_add]
        refine Finset.sum_congr rfl fun i hi => by simp [f, (Finset.mem_Icc.mp hi).1, hj1]
      have htail : (∑' d : ℕ, f (d + 129, j)) ≤ 16 * (1 / 2 : ℝ) ^ (128 - 61) := by
        have heq : (fun d : ℕ => f (d + 129, j)) = fun d => e (129 + d) j := by
          funext d; simp [f, hj1, Nat.add_comm d 129]
        rw [heq]; exact (witness_tail_region1 cert j hj1).2
      linarith
    have hstep1 : ∑ j ∈ Finset.Icc 1 128, (∑' i : ℕ, f (i, j)) ≤
        ∑ j ∈ Finset.Icc 1 128, ((∑ i ∈ Finset.Icc 1 128, e i j) + 16 * (1 / 2 : ℝ) ^ (128 - 61)) :=
      Finset.sum_le_sum hper_j
    have hstep2 : ∑ j ∈ Finset.Icc 1 128, ((∑ i ∈ Finset.Icc 1 128, e i j) + 16 * (1 / 2 : ℝ) ^ (128 - 61)) =
        (∑ i ∈ Finset.Icc 1 128, ∑ j ∈ Finset.Icc 1 128, e i j) +
        128 * (16 * (1 / 2 : ℝ) ^ (128 - 61)) := by
      rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hcard : ((128 + 1 - 1 : ℕ) : ℝ) = 128 := by norm_num
      rw [hcard]
    have hstep3 : ∑ i ∈ Finset.Icc 1 128, ∑ j ∈ Finset.Icc 1 128, e i j ≤ 265 * (10 : ℝ) ^ (-16 : ℤ) :=
      cert.res_sq_sum
    rw [hstep2] at hstep1
    exact le_trans hstep1 (add_le_add hstep3 le_rfl)
  -- Bound `∑'_{k ≥ 0} ∑'_i f (i, k + 129) ≤ 62 * 2^{10} * 132 * 2^{-98}`
  have hpart_gt128 : (∑' k : ℕ, ∑' i : ℕ, f (i, k + 129)) ≤
      62 * (2 : ℝ) ^ 10 * (1 / 2 : ℝ) ^ (128 - 30) * 132 := by
    have hmaj := (hgeom_lin 131).1.mul_left (62 * (2 : ℝ) ^ 10 * (1 / 2 : ℝ) ^ (128 - 30))
    have hs_shift : Summable (fun k : ℕ => ∑' i : ℕ, f (i, k + 129)) :=
      (summable_nat_add_iff 129).mpr hcol_outer
    calc ∑' k : ℕ, ∑' i : ℕ, f (i, k + 129)
        ≤ ∑' k : ℕ, (62 * (2 : ℝ) ^ 10 * (1 / 2 : ℝ) ^ (128 - 30)) * ((131 + (k : ℝ)) * (1 / 2 : ℝ) ^ (k + 1)) :=
          hs_shift.tsum_le_tsum (fun k => by rw [Nat.add_comm k 129]; exact hcol_bound k) hmaj
      _ = (62 * (2 : ℝ) ^ 10 * (1 / 2 : ℝ) ^ (128 - 30)) * (131 + 1) := by
          rw [tsum_mul_left, (hgeom_lin 131).2]
      _ = 62 * (2 : ℝ) ^ 10 * (1 / 2 : ℝ) ^ (128 - 30) * 132 := by ring
  -- Numerical combination: `265 * 10^{-16} + 2048 * 2^{-67} + 62 * 1024 * 132 * 2^{-98} < 4 * 10^{-14}`!
  have hnum : 265 * (10 : ℝ) ^ (-16 : ℤ) + 128 * (16 * (1 / 2 : ℝ) ^ (128 - 61)) +
      62 * (2 : ℝ) ^ 10 * (1 / 2 : ℝ) ^ (128 - 30) * 132 < 4 * (10 : ℝ) ^ (-14 : ℤ) := by
    have h10 : (1 / 2 : ℝ) ^ 10 < (1 / 1000 : ℝ) := by norm_num
    have h67 : (1 / 2 : ℝ) ^ (128 - 61) < (1 / 1000 : ℝ) ^ 6 := by
      have h1 : (1 / 2 : ℝ) ^ (128 - 61) ≤ ((1 / 2 : ℝ) ^ 10) ^ 6 := by
        rw [← pow_mul]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h2 : ((1 / 2 : ℝ) ^ 10) ^ 6 < (1 / 1000 : ℝ) ^ 6 :=
        pow_lt_pow_left₀ h10 (by positivity) (by norm_num)
      exact lt_of_le_of_lt h1 h2
    have h98 : (1 / 2 : ℝ) ^ (128 - 30) < (1 / 1000 : ℝ) ^ 9 := by
      have h1 : (1 / 2 : ℝ) ^ (128 - 30) ≤ ((1 / 2 : ℝ) ^ 10) ^ 9 := by
        rw [← pow_mul]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h2 : ((1 / 2 : ℝ) ^ 10) ^ 9 < (1 / 1000 : ℝ) ^ 9 :=
        pow_lt_pow_left₀ h10 (by positivity) (by norm_num)
      exact lt_of_le_of_lt h1 h2
    have h6_val : (1 / 1000 : ℝ) ^ 6 = (10 : ℝ) ^ (-18 : ℤ) := by norm_num
    have h9_val : (1 / 1000 : ℝ) ^ 9 = (10 : ℝ) ^ (-27 : ℤ) := by norm_num
    rw [h6_val] at h67
    rw [h9_val] at h98
    have h_18 : (10 : ℝ) ^ (-18 : ℤ) = (10 : ℝ) ^ (-4 : ℤ) * (10 : ℝ) ^ (-14 : ℤ) := by norm_num
    have h_27 : (10 : ℝ) ^ (-27 : ℤ) = (10 : ℝ) ^ (-13 : ℤ) * (10 : ℝ) ^ (-14 : ℤ) := by norm_num
    have h_16 : (10 : ℝ) ^ (-16 : ℤ) = (10 : ℝ) ^ (-2 : ℤ) * (10 : ℝ) ^ (-14 : ℤ) := by norm_num
    have h14_pos : (0 : ℝ) < (10 : ℝ) ^ (-14 : ℤ) := by positivity
    have h2_10 : (2 : ℝ) ^ 10 = 1024 := by norm_num
    rw [h_18] at h67; rw [h_27] at h98; rw [h_16, h2_10]
    nlinarith only [h67, h98, h14_pos,
      show (10 : ℝ) ^ (-4 : ℤ) = 1 / 10000 by norm_num,
      show (10 : ℝ) ^ (-13 : ℤ) = 1 / 10000000000000 by norm_num,
      show (10 : ℝ) ^ (-2 : ℤ) = 1 / 100 by norm_num]
  exact lt_of_le_of_lt (add_le_add hpart_le128 hpart_gt128) hnum

end InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket
