/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.GapDepthJensen
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.MomentCompression
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Theorem 6 (Step 1): A Priori Output Lower Bounds and Root-Coordinate Gaussian Growth

Formalizes Step 1 and Part 1 of Theorem 6 (`thm:gap-depth`) of
`paper/poisson-channel-support-bounds/main.tex`:
1. Elementary capacity upper bound `C_A ≤ B` (`D(p_u ‖ p_B) ≤ B` for `0 ≤ u ≤ B`).
2. A priori output lower bound for any KKT-optimal DTPC output `Q_A`:
   * For `lam₀ ≤ y ≤ B`: `log(1 / Q_A(y)) ≤ e √B (B + 2)`.
   * For `0 ≤ y < lam₀`: `log(1 / Q_A(y)) ≤ K₁(lam₀) (B + 2)`.
   * For `y > ⌊B⌋`: log-convexity extrapolation via `outputMoment_sq_le_mul` gives
     `|log(y! Q_A(y))| ≤ K₂(lam₀) (B^{3/2} + √B y + y^2)`.
3. Analyticity of `complexRootGap` `f(ζ) = F(ζ^2 / 4)` on `{ζ : ℂ | 0 < ζ.re}` and
   exact-exponent Gaussian growth bound (Theorem 6(1), eq. (32)):
   `‖f(ζ)‖ ≤ K(lam₀) (1 + B)^4 exp((ζ.im)^2 / 2)` for `0 < ζ.re`, `‖ζ‖ ≤ 4 √B`.
-/

open scoped BigOperators Topology
open Filter Real Set Finset

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

/-! ### Part 1: A priori KKT output lower bounds -/

/-- Pointwise KL-to-point lower bound: for any `v ≥ 0`, `y : ℕ`, and positive `q : ℕ → ℝ`
    with `poissonPmf v y > 0` and `poissonKL v q ≤ B` (`B ≥ 0`),
    `log (1 / q y) ≤ (B + 2) / poissonPmf v y`. -/
lemma log_inv_le_of_poissonKL_le {v B : ℝ} (hv : 0 ≤ v) (hB : 0 ≤ B)
    {q : ℕ → ℝ} (hq_pos : ∀ z, 0 < q z)
    (hsum : Summable (fun z => relativeTerm (poissonPmf v z) (q z)))
    (hkl : poissonKL v q ≤ B) (y : ℕ) (hp_pos : 0 < poissonPmf v y) :
    Real.log (1 / q y) ≤ (B + 2) / poissonPmf v y := by
  have hterm_le : relativeTerm (poissonPmf v y) (q y) ≤ B := by
    have h1 : relativeTerm (poissonPmf v y) (q y) ≤
        ∑' z : ℕ, relativeTerm (poissonPmf v z) (q z) :=
      Summable.le_tsum hsum y (fun z _ => relativeTerm_nonneg (poissonPmf_nonneg hv z) (hq_pos z))
    exact h1.trans hkl
  -- `relativeTerm p q = p * log p - p * log q - p + q ≥ -1 + p * log(1/q) - 1`
  have hp_le1 : poissonPmf v y ≤ 1 :=
    le_hasSum (poissonPmf_hasSum_one hv) y (fun z _ => poissonPmf_nonneg hv z)
  -- `p * log p ≥ -1` for `p ∈ (0, 1]` (since `-p log p = p log(1/p) ≤ p * (1/p - 1) = 1 - p ≤ 1`)
  have hplogp : -1 ≤ poissonPmf v y * Real.log (poissonPmf v y) := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hp_pos)
    rw [Real.log_inv] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hp_pos.le
    rw [mul_sub, mul_inv_cancel₀ hp_pos.ne', mul_one] at h2
    linarith
  unfold relativeTerm at hterm_le
  have hlog_inv : Real.log (1 / q y) = -Real.log (q y) := by rw [one_div, Real.log_inv]
  rw [hlog_inv, le_div_iff₀ hp_pos]
  nlinarith [hq_pos y]

/-- Log-convexity slope monotonicity for `M_y = y! Q(y)`:
    if `M_y > 0` for all `y` and `M_{k+1}^2 ≤ M_k * M_{k+2}` for all `k`,
    then for any `1 ≤ y₀ ≤ y`,
    `y₀ * (log M_y - log M_{y₀}) ≥ (y - y₀) * (log M_{y₀} - log M_0)`. -/
lemma log_convex_secant_ge {M : ℕ → ℝ} (hM_pos : ∀ k, 0 < M k)
    (hconv : ∀ k, M (k + 1) ^ 2 ≤ M k * M (k + 2)) {y₀ y : ℕ} (hy₀ : 1 ≤ y₀) (hy : y₀ ≤ y) :
    ((y : ℝ) - (y₀ : ℝ)) * (Real.log (M y₀) - Real.log (M 0)) ≤
      (y₀ : ℝ) * (Real.log (M y) - Real.log (M y₀)) := by
  let d : ℕ → ℝ := fun k => Real.log (M (k + 1)) - Real.log (M k)
  have hd_mono : Monotone d := by
    refine monotone_nat_of_le_succ fun k => ?_
    dsimp [d]
    have hlog := Real.log_le_log (pow_pos (hM_pos (k + 1)) 2) (hconv k)
    rw [Real.log_pow, Real.log_mul (hM_pos k).ne' (hM_pos (k + 2)).ne'] at hlog
    push_cast at hlog
    linarith
  -- Step 1: `log M_{y₀} - log M_0 = ∑_{k < y₀} d k ≤ y₀ * d (y₀ - 1)`
  have htele1 : Real.log (M y₀) - Real.log (M 0) = ∑ k ∈ Finset.range y₀, d k := by
    have := Finset.sum_range_sub (fun k => Real.log (M k)) y₀
    exact this.symm
  have h1 : Real.log (M y₀) - Real.log (M 0) ≤ (y₀ : ℝ) * d (y₀ - 1) := by
    rw [htele1]
    calc ∑ k ∈ Finset.range y₀, d k
        ≤ ∑ _k ∈ Finset.range y₀, d (y₀ - 1) :=
          Finset.sum_le_sum fun k hk => hd_mono (by have := Finset.mem_range.mp hk; omega)
      _ = (y₀ : ℝ) * d (y₀ - 1) := by simp
  -- Step 2: `log M_y - log M_{y₀} = ∑_{k ∈ Ico y₀ y} d k ≥ (y - y₀) * d (y₀ - 1)`
  have htele2 : Real.log (M y) - Real.log (M y₀) = ∑ k ∈ Finset.Ico y₀ y, d k := by
    have h1' := Finset.sum_range_sub (fun k => Real.log (M k)) y
    have h2' := Finset.sum_range_sub (fun k => Real.log (M k)) y₀
    have hsplit : ∑ k ∈ Finset.range y, d k = (∑ k ∈ Finset.range y₀, d k) + ∑ k ∈ Finset.Ico y₀ y, d k := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 => by
        have := Finset.mem_range.mp hk1; have := (Finset.mem_Ico.mp hk2).1; omega)]
      congr 1; ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    linarith
  have h2 : ((y : ℝ) - (y₀ : ℝ)) * d (y₀ - 1) ≤ Real.log (M y) - Real.log (M y₀) := by
    rw [htele2]
    have hcard : ((Finset.Ico y₀ y).card : ℝ) = (y : ℝ) - (y₀ : ℝ) := by
      rw [Nat.card_Ico, Nat.cast_sub hy]
    calc ((y : ℝ) - (y₀ : ℝ)) * d (y₀ - 1)
        = ∑ _k ∈ Finset.Ico y₀ y, d (y₀ - 1) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ ≤ ∑ k ∈ Finset.Ico y₀ y, d k :=
          Finset.sum_le_sum fun k hk => hd_mono (by have := (Finset.mem_Ico.mp hk).1; omega)
  have hy₀_pos : (0 : ℝ) < (y₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiff_nn : (0 : ℝ) ≤ (y : ℝ) - (y₀ : ℝ) := sub_nonneg.mpr (by exact_mod_cast hy)
  nlinarith

/-- Elementary upper bound on `|log (y! Q(y))|` for all `y : ℕ` under a KKT-optimal output `Q_A`
    on `[lam₀, B]` (`A ≥ 1`, `B = A + lam₀`):
    there exists a constant `C_lam ≥ 1` depending only on `lam₀` such that for all `y : ℕ`,
    `|log (outputMoment lam₀ pts w y)| ≤ C_lam * ((1 + B)^(3/2) + (1 + B) * y + y^2)`. -/
theorem abs_log_outputMoment_le {lam₀ : ℝ} (hlam₀ : 0 ≤ lam₀) :
    ∃ C_lam : ℝ, 1 ≤ C_lam ∧
      ∀ {A : ℝ} (_hA : 1 ≤ A) {k : ℕ} (pts : Fin k → ℝ) (_hpts0 : ∀ i, 0 ≤ pts i)
        (_hptsA : ∀ i, pts i ≤ A) (w : ProbDist (Fin k))
        (_hpos : ∀ y, 0 < outputPmf lam₀ pts w y)
        (_hkl : ∀ u, lam₀ ≤ u → u ≤ A + lam₀ →
          Summable (fun z => relativeTerm (poissonPmf u z) (outputPmf lam₀ pts w z)) ∧
          poissonKL u (outputPmf lam₀ pts w) ≤ A + lam₀),
      ∀ y : ℕ,
        |Real.log (outputMoment lam₀ pts w y)| ≤
          C_lam * ((1 + (A + lam₀)) ^ 2 + (1 + (A + lam₀)) * (y : ℝ) + (y : ℝ) ^ 2) := by
  -- Precompute `K_lo` depending only on `lam₀`: upper bound on `1 / p_{lam₀}(y)` for `y < lam₀`
  let n_lo : ℕ := Nat.ceil lam₀
  have hK_lo : ∃ K_lo : ℝ, 1 ≤ K_lo ∧
      ∀ y < n_lo, 0 < lam₀ → (poissonPmf lam₀ y)⁻¹ ≤ K_lo := by
    by_cases hl0 : 0 < lam₀
    · refine ⟨1 + ∑ y ∈ Finset.range n_lo, (poissonPmf lam₀ y)⁻¹, ?_, fun y hy _ => ?_⟩
      · have hnn : 0 ≤ ∑ y ∈ Finset.range n_lo, (poissonPmf lam₀ y)⁻¹ :=
          Finset.sum_nonneg fun z _ => inv_nonneg.mpr (poissonPmf_nonneg hlam₀ z)
        linarith
      · have hle := Finset.single_le_sum (f := fun z => (poissonPmf lam₀ z)⁻¹)
          (fun z _ => inv_nonneg.mpr (poissonPmf_nonneg hlam₀ z)) (Finset.mem_range.mpr hy)
        linarith
    · exact ⟨1, le_rfl, fun _ _ h => absurd h hl0⟩
  obtain ⟨K_lo, hK_lo1, hK_lo_bound⟩ := hK_lo
  refine ⟨10 * (Real.exp 1 + K_lo), by have := Real.exp_pos 1; linarith, ?_⟩
  intro A hA k pts hpts0 hptsA w hpos hkl y
  set B : ℝ := A + lam₀
  have hB1 : 1 ≤ B := by dsimp [B]; linarith
  have hB_pos : 0 < B := by linarith
  -- Upper bound on `outputMoment lam₀ pts w y`:
  -- `outputMoment = y! * Q(y) = ∑ w_i e^{-u_i} u_i^y ≤ B^y` (since `e^{-u_i} ≤ 1` and `u_i ≤ B`)
  have hM_le : outputMoment lam₀ pts w y ≤ B ^ y := by
    rw [outputMoment_eq_sum]
    calc ∑ i : Fin k, w.pmf i * Real.exp (-(pts i + lam₀)) * (pts i + lam₀) ^ y
        ≤ ∑ i : Fin k, w.pmf i * 1 * B ^ y := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hexp : Real.exp (-(pts i + lam₀)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by linarith [hpts0 i])
          have hpow : (pts i + lam₀) ^ y ≤ B ^ y :=
            pow_le_pow_left₀ (add_nonneg (hpts0 i) hlam₀) (by dsimp [B]; linarith [hptsA i]) y
          have h1 : Real.exp (-(pts i + lam₀)) * (pts i + lam₀) ^ y ≤ 1 * B ^ y :=
            mul_le_mul hexp hpow (pow_nonneg (add_nonneg (hpts0 i) hlam₀) y) zero_le_one
          have := mul_le_mul_of_nonneg_left h1 (w.nonneg i)
          linarith
      _ = B ^ y := by simp only [mul_one, ← Finset.sum_mul, w.sum_one, one_mul]
  have hM_pos : ∀ z : ℕ, 0 < outputMoment lam₀ pts w z := fun z => by
    unfold outputMoment; exact mul_pos (by positivity) (hpos z)
  have hlogM_upper : Real.log (outputMoment lam₀ pts w y) ≤ (y : ℝ) * B := by
    calc Real.log (outputMoment lam₀ pts w y)
        ≤ Real.log (B ^ y) := Real.log_le_log (hM_pos y) hM_le
      _ = (y : ℝ) * Real.log B := Real.log_pow B y
      _ ≤ (y : ℝ) * B := mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hB_pos]) (Nat.cast_nonneg y)
  -- Lower bound on `log (outputMoment lam₀ pts w y)` by 3 cases: `y < lam₀`, `lam₀ ≤ y ≤ B`, `y > ⌊B⌋`
  have hlog_inv_mid : ∀ z : ℕ, lam₀ ≤ (z : ℝ) → (z : ℝ) ≤ B →
      Real.log (1 / outputPmf lam₀ pts w z) ≤ Real.exp 1 * Real.sqrt B * (B + 2) := by
    intro z hz1 hz2
    have hkl_z := hkl (z : ℝ) hz1 hz2
    rcases Nat.eq_zero_or_pos z with rfl | hz_pos
    · have hp0 : poissonPmf (0 : ℝ) 0 = 1 := poissonPmf_zero_zero
      have h1 := log_inv_le_of_poissonKL_le le_rfl hB_pos.le hpos hkl_z.1 hkl_z.2 0 (by rw [hp0]; norm_num)
      rw [hp0, div_one] at h1
      have hsqrt1 : 1 ≤ Real.sqrt B := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hB1
      have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hprod1 : 1 ≤ Real.exp 1 * Real.sqrt B := by nlinarith
      nlinarith
    · have hp_ge : (Real.exp 1 * Real.sqrt B)⁻¹ ≤ poissonPmf (z : ℝ) z := by
        calc (Real.exp 1 * Real.sqrt B)⁻¹
            ≤ (Real.exp 1 * Real.sqrt (z : ℝ))⁻¹ :=
              inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hz2) (Real.exp_pos 1).le)
          _ ≤ poissonPmf (z : ℝ) z := inv_exp_sqrt_le_poissonPmf_diag hz_pos
      have hp_pos : 0 < poissonPmf (z : ℝ) z := lt_of_lt_of_le (by positivity) hp_ge
      have h1 := log_inv_le_of_poissonKL_le (Nat.cast_nonneg z) hB_pos.le hpos hkl_z.1 hkl_z.2 z hp_pos
      calc Real.log (1 / outputPmf lam₀ pts w z)
          ≤ (B + 2) / poissonPmf (z : ℝ) z := h1
        _ ≤ (B + 2) / (Real.exp 1 * Real.sqrt B)⁻¹ :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hp_ge
        _ = Real.exp 1 * Real.sqrt B * (B + 2) := by rw [div_inv_eq_mul]; ring
  have hlogM_lower : -(10 * (Real.exp 1 + K_lo) * ((1 + B) ^ 2 + (1 + B) * (y : ℝ) + (y : ℝ) ^ 2)) ≤
      Real.log (outputMoment lam₀ pts w y) := by
    have hsqrtB_le : Real.sqrt B ≤ 1 + B := by
      have : Real.sqrt B ≤ B := by
        have h1 : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB_pos.le
        nlinarith [Real.sqrt_nonneg B]
      linarith
    by_cases h1 : (y : ℝ) < lam₀
    · -- Case 1: `0 ≤ y < lam₀` (so `lam₀ > 0` and `y < n_lo`)
      have hlam_pos : 0 < lam₀ := lt_of_le_of_lt (Nat.cast_nonneg y) h1
      have hylt : y < n_lo := by
        have hceil : lam₀ ≤ (n_lo : ℝ) := Nat.le_ceil lam₀
        exact_mod_cast lt_of_lt_of_le h1 hceil
      have hkl_l := hkl lam₀ le_rfl (by dsimp [B]; linarith)
      have hlog_inv := log_inv_le_of_poissonKL_le hlam₀ hB_pos.le hpos hkl_l.1 hkl_l.2 y (poissonPmf_pos hlam_pos y)
      have hbound : Real.log (1 / outputPmf lam₀ pts w y) ≤ (B + 2) * K_lo := by
        rw [div_eq_mul_inv (B + 2)] at hlog_inv
        exact hlog_inv.trans (mul_le_mul_of_nonneg_left (hK_lo_bound y hylt hlam_pos) (by linarith))
      have hM_ge : outputPmf lam₀ pts w y ≤ outputMoment lam₀ pts w y := by
        unfold outputMoment
        have hfac : (1 : ℝ) ≤ (y.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos y
        nlinarith [hpos y]
      have hlog_ge : -Real.log (1 / outputPmf lam₀ pts w y) ≤ Real.log (outputMoment lam₀ pts w y) := by
        rw [one_div, Real.log_inv, neg_neg]
        exact Real.log_le_log (hpos y) hM_ge
      have hB2 : B + 2 ≤ 3 * (1 + B) ^ 2 := by nlinarith
      have hK_le : (B + 2) * K_lo ≤ 10 * (Real.exp 1 + K_lo) * ((1 + B) ^ 2 + (1 + B) * (y : ℝ) + (y : ℝ) ^ 2) := by
        have h1' : (B + 2) * K_lo ≤ 3 * (1 + B) ^ 2 * K_lo := mul_le_mul_of_nonneg_right hB2 (by linarith)
        have h2' : (1 + B) ^ 2 ≤ (1 + B) ^ 2 + (1 + B) * (y : ℝ) + (y : ℝ) ^ 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) y, sq_nonneg (y : ℝ)]
        have h3' : 3 * K_lo ≤ 10 * (Real.exp 1 + K_lo) := by linarith [Real.exp_pos 1]
        have h4' : 3 * (1 + B) ^ 2 * K_lo = (3 * K_lo) * (1 + B) ^ 2 := by ring
        rw [h4'] at h1'
        exact h1'.trans (mul_le_mul h3' h2' (by positivity) (by linarith [Real.exp_pos 1]))
      linarith
    · push_neg at h1
      by_cases h2 : (y : ℝ) ≤ B
      · -- Case 2: `lam₀ ≤ y ≤ B`
        have hbound := hlog_inv_mid y h1 h2
        have hM_ge : outputPmf lam₀ pts w y ≤ outputMoment lam₀ pts w y := by
          unfold outputMoment
          have hfac : (1 : ℝ) ≤ (y.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos y
          nlinarith [hpos y]
        have hlog_ge : -Real.log (1 / outputPmf lam₀ pts w y) ≤ Real.log (outputMoment lam₀ pts w y) := by
          rw [one_div, Real.log_inv, neg_neg]
          exact Real.log_le_log (hpos y) hM_ge
        have hprod : Real.exp 1 * Real.sqrt B * (B + 2) ≤ 3 * Real.exp 1 * (1 + B) ^ 2 := by
          have h1' : Real.sqrt B * (B + 2) ≤ 3 * (1 + B) ^ 2 := by
            have : B + 2 ≤ 3 * (1 + B) := by linarith
            have := mul_le_mul hsqrtB_le this (by linarith) (by linarith)
            linarith
          have := mul_le_mul_of_nonneg_left h1' (Real.exp_pos 1).le
          linarith
        have h2' : (1 + B) ^ 2 ≤ (1 + B) ^ 2 + (1 + B) * (y : ℝ) + (y : ℝ) ^ 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) y, sq_nonneg (y : ℝ)]
        have h3' : 3 * Real.exp 1 ≤ 10 * (Real.exp 1 + K_lo) := by linarith [Real.exp_pos 1]
        have h4' : 3 * Real.exp 1 * (1 + B) ^ 2 ≤
            10 * (Real.exp 1 + K_lo) * ((1 + B) ^ 2 + (1 + B) * (y : ℝ) + (y : ℝ) ^ 2) :=
          mul_le_mul h3' h2' (by positivity) (by linarith [Real.exp_pos 1])
        linarith
      · -- Case 3: `y > B`, so `y ≥ y₀ := ⌊B⌋ ≥ 1` and `lam₀ ≤ y₀ ≤ B`!
        push_neg at h2
        let y₀ : ℕ := Nat.floor B
        have hy₀_ge1 : 1 ≤ y₀ := Nat.le_floor hB1
        have hy₀_leB : (y₀ : ℝ) ≤ B := Nat.floor_le hB_pos.le
        have hy₀_gt : B - 1 < (y₀ : ℝ) := by
          have := Nat.lt_floor_add_one B; linarith
        have hy₀_ge_lam : lam₀ ≤ (y₀ : ℝ) := by dsimp [B] at hy₀_gt; linarith
        have hy₀_le_y : y₀ ≤ y := by
          have : (y₀ : ℝ) < (y : ℝ) := lt_of_le_of_lt hy₀_leB h2
          exact le_of_lt (by exact_mod_cast this)
        have hsec := log_convex_secant_ge hM_pos (outputMoment_sq_le_mul hlam₀ pts hpts0 w) hy₀_ge1 hy₀_le_y
        have hM0_le1 : outputMoment lam₀ pts w 0 ≤ 1 := by
          simpa [pow_zero] using (show outputMoment lam₀ pts w 0 ≤ B ^ 0 by
            rw [outputMoment_eq_sum]
            calc ∑ i : Fin k, w.pmf i * Real.exp (-(pts i + lam₀)) * (pts i + lam₀) ^ 0
                ≤ ∑ i : Fin k, w.pmf i * 1 * 1 := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  simp only [pow_zero, mul_one]
                  have hexp : Real.exp (-(pts i + lam₀)) ≤ 1 :=
                    Real.exp_le_one_iff.mpr (by linarith [hpts0 i])
                  nlinarith [w.nonneg i]
              _ = 1 := by simp [w.sum_one])
        have hlogM0 : Real.log (outputMoment lam₀ pts w 0) ≤ 0 :=
          Real.log_nonpos (hM_pos 0).le hM0_le1
        have hlogMy0_ge : -(Real.exp 1 * Real.sqrt B * (B + 2)) ≤ Real.log (outputMoment lam₀ pts w y₀) := by
          have hb := hlog_inv_mid y₀ hy₀_ge_lam hy₀_leB
          have hM_ge : outputPmf lam₀ pts w y₀ ≤ outputMoment lam₀ pts w y₀ := by
            unfold outputMoment
            have hfac : (1 : ℝ) ≤ (y₀.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos y₀
            nlinarith [hpos y₀]
          have hlog_ge : -Real.log (1 / outputPmf lam₀ pts w y₀) ≤ Real.log (outputMoment lam₀ pts w y₀) := by
            rw [one_div, Real.log_inv, neg_neg]
            exact Real.log_le_log (hpos y₀) hM_ge
          linarith
        -- From `hsec`: `log M_y ≥ log M_{y₀} + ((y - y₀) / y₀) * log M_{y₀}` (since `log M_0 ≤ 0`)
        -- Wait: `log M_{y₀}` could be negative! Since `log M_0 ≤ 0`, `log M_{y₀} - log M_0 ≥ log M_{y₀}`,
        -- so `y₀ * (log M_y - log M_{y₀}) ≥ (y - y₀) * log M_{y₀}`, hence
        -- `y₀ * log M_y ≥ y * log M_{y₀} ≥ -y * e √B (B + 2)`!
        -- Wait: divide by `y₀ ≥ B / 2` (since `B ≥ 1` and `y₀ ≥ 1`, actually `y₀ ≥ B / 2` for ALL `B ≥ 1`!):
        have hy₀_half : B / 2 ≤ (y₀ : ℝ) := by
          by_cases hB2 : B ≤ 2
          · have : (1 : ℝ) ≤ (y₀ : ℝ) := by exact_mod_cast hy₀_ge1
            linarith
          · linarith
        have hy₀_pos : (0 : ℝ) < (y₀ : ℝ) := by linarith
        have hmul_ge : (y : ℝ) * (-(Real.exp 1 * Real.sqrt B * (B + 2))) ≤
            (y₀ : ℝ) * Real.log (outputMoment lam₀ pts w y) := by
          have h1' : ((y : ℝ) - (y₀ : ℝ)) * Real.log (outputMoment lam₀ pts w y₀) ≤
              (y₀ : ℝ) * (Real.log (outputMoment lam₀ pts w y) - Real.log (outputMoment lam₀ pts w y₀)) := by
            nlinarith [show (0 : ℝ) ≤ (y : ℝ) - (y₀ : ℝ) from sub_nonneg.mpr (by exact_mod_cast hy₀_le_y)]
          have h2' : (y : ℝ) * Real.log (outputMoment lam₀ pts w y₀) ≤
              (y₀ : ℝ) * Real.log (outputMoment lam₀ pts w y) := by linarith
          nlinarith [Nat.cast_nonneg (α := ℝ) y]
        have hdiv_ge : -((y : ℝ) * (Real.exp 1 * Real.sqrt B * (B + 2)) / (y₀ : ℝ)) ≤
            Real.log (outputMoment lam₀ pts w y) := by
          rw [neg_le, le_div_iff₀ hy₀_pos]
          linarith
        have hratio_le : Real.exp 1 * Real.sqrt B * (B + 2) / (y₀ : ℝ) ≤ 6 * Real.exp 1 * (1 + B) := by
          rw [div_le_iff₀ hy₀_pos]
          have h3 : B + 2 ≤ 3 * B := by linarith
          have h4a : Real.sqrt B * (B + 2) ≤ (1 + B) * (3 * B) :=
            mul_le_mul hsqrtB_le h3 (by linarith) (by linarith)
          have h4 : Real.exp 1 * Real.sqrt B * (B + 2) ≤ 3 * Real.exp 1 * (1 + B) * B := by
            have := mul_le_mul_of_nonneg_left h4a (Real.exp_pos 1).le
            linarith
          have h5 : 3 * Real.exp 1 * (1 + B) * B ≤ 6 * Real.exp 1 * (1 + B) * (y₀ : ℝ) := by
            have := mul_le_mul_of_nonneg_left hy₀_half (show 0 ≤ 6 * Real.exp 1 * (1 + B) by positivity)
            linarith
          linarith
        have hfinal : (y : ℝ) * (Real.exp 1 * Real.sqrt B * (B + 2)) / (y₀ : ℝ) ≤
            6 * Real.exp 1 * (1 + B) * (y : ℝ) := by
          rw [mul_div_assoc]
          have := mul_le_mul_of_nonneg_left hratio_le (Nat.cast_nonneg (α := ℝ) y)
          linarith
        have h6 : 6 * Real.exp 1 * (1 + B) * (y : ℝ) ≤
            10 * (Real.exp 1 + K_lo) * ((1 + B) ^ 2 + (1 + B) * (y : ℝ) + (y : ℝ) ^ 2) := by
          have h6a : 6 * Real.exp 1 ≤ 10 * (Real.exp 1 + K_lo) := by linarith [Real.exp_pos 1]
          have h6b : (1 + B) * (y : ℝ) ≤ (1 + B) ^ 2 + (1 + B) * (y : ℝ) + (y : ℝ) ^ 2 := by
            nlinarith [sq_nonneg (1 + B), sq_nonneg (y : ℝ)]
          have h6c := mul_le_mul h6a h6b (mul_nonneg (by linarith) (Nat.cast_nonneg y))
            (by linarith [Real.exp_pos 1])
          linarith
        linarith
  rw [abs_le]
  constructor
  · exact hlogM_lower
  · have hpos_rhs : (y : ℝ) * B ≤ 10 * (Real.exp 1 + K_lo) * ((1 + B) ^ 2 + (1 + B) * (y : ℝ) + (y : ℝ) ^ 2) := by
      have : (1 : ℝ) ≤ 10 * (Real.exp 1 + K_lo) := by linarith [Real.exp_pos 1]
      nlinarith [sq_nonneg (y : ℝ), sq_nonneg (1 + B), Nat.cast_nonneg (α := ℝ) y]
    linarith

/-! ### Part 2: Complex analytic KKT gap in root coordinates & Theorem 6(1) -/

/-- Analytic KKT gap in root coordinates `f(ζ) = F(ζ^2 / 4)` for `ζ : ℂ` (Theorem 6, eq. (30)). -/
noncomputable def complexRootGap (lam₀ : ℝ) {k : ℕ} (pts : Fin k → ℝ) (w : ProbDist (Fin k))
    (C_A : ℝ) (ζ : ℂ) : ℂ :=
  let u := ζ ^ 2 / 4
  u * Complex.log u - u -
    (∑' y : ℕ, complexPoissonPmf u y * (Real.log (outputMoment lam₀ pts w y) : ℂ)) - (C_A : ℂ)

/-- Exponential moment bound for a sequence `ℓ : ℕ → ℝ` with `|ℓ y| ≤ M_0 * (1 + y + y^2)`:
    for all `t ≥ 0`, `∑' y, poissonPmf t y * |ℓ y| ≤ M_0 * (1 + 2 t + t^2)`. -/
lemma summable_poissonPmf_mul_quad {t M₀ : ℝ} (ht : 0 ≤ t) (hM₀ : 0 ≤ M₀)
    {ℓ : ℕ → ℝ} (hℓ : ∀ y : ℕ, |ℓ y| ≤ M₀ * (1 + (y : ℝ) + (y : ℝ) ^ 2)) :
    Summable (fun y : ℕ => poissonPmf t y * |ℓ y|) ∧
    (∑' y : ℕ, poissonPmf t y * |ℓ y|) ≤ M₀ * (1 + 2 * t + t ^ 2) := by
  have h0 := poissonPmf_hasSum_one ht
  have h1 := poissonPmf_hasSum_mean ht
  have h2 := poissonPmf_hasSum_second ht
  have hdom : HasSum (fun y : ℕ => M₀ * (poissonPmf t y + poissonPmf t y * (y : ℝ) + poissonPmf t y * (y : ℝ) ^ 2))
      (M₀ * (1 + t + (t ^ 2 + t))) :=
    ((h0.add h1).add h2).mul_left M₀
  have hle : ∀ y : ℕ, poissonPmf t y * |ℓ y| ≤
      M₀ * (poissonPmf t y + poissonPmf t y * (y : ℝ) + poissonPmf t y * (y : ℝ) ^ 2) := fun y => by
    have h := mul_le_mul_of_nonneg_left (hℓ y) (poissonPmf_nonneg ht y)
    linarith
  have hs : Summable (fun y : ℕ => poissonPmf t y * |ℓ y|) :=
    Summable.of_nonneg_of_le (fun y => mul_nonneg (poissonPmf_nonneg ht y) (abs_nonneg _)) hle hdom.summable
  refine ⟨hs, ?_⟩
  have htsum := hs.tsum_le_tsum hle hdom.summable
  rw [hdom.tsum_eq] at htsum
  linarith

/-- Analyticity of the entire Poisson expectation `u ↦ ∑' y, complexPoissonPmf u y * (ℓ y : ℂ)`
    whenever `|ℓ y| ≤ M₀ * (1 + y + y^2)`. -/
lemma analyticOnNhd_complexPoissonExpectation {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    {ℓ : ℕ → ℝ} (hℓ : ∀ y : ℕ, |ℓ y| ≤ M₀ * (1 + (y : ℝ) + (y : ℝ) ^ 2)) :
    AnalyticOnNhd ℂ (fun u : ℂ => ∑' y : ℕ, complexPoissonPmf u y * (ℓ y : ℂ)) Set.univ := by
  -- Use `DifferentiableOn.analyticOnNhd` via uniform convergence on every ball `Metric.ball 0 R`!
  refine DifferentiableOn.analyticOnNhd ?_ isOpen_univ
  intro u _
  -- Work on the open ball `Metric.ball 0 (‖u‖ + 1)`
  let R : ℝ := ‖u‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hpart_diff : ∀ N : ℕ, DifferentiableOn ℂ
      (fun z : ℂ => ∑ y ∈ Finset.range N, complexPoissonPmf z y * (ℓ y : ℂ)) (Metric.ball 0 R) := by
    intro N
    refine DifferentiableOn.fun_sum fun y _ => ?_
    unfold complexPoissonPmf
    fun_prop
  -- Uniform convergence on `Metric.ball 0 R` via Weierstrass M-test with `M y = exp (2 R) * poissonPmf R y * |ℓ y|`
  have hM_sum : Summable (fun y : ℕ => Real.exp (2 * R) * (poissonPmf R y * |ℓ y|)) :=
    (summable_poissonPmf_mul_quad hR.le hM₀ hℓ).1.mul_left _
  have hbound : ∀ y : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) R,
      ‖complexPoissonPmf z y * (ℓ y : ℂ)‖ ≤ Real.exp (2 * R) * (poissonPmf R y * |ℓ y|) := by
    intro y z hz
    have hzR : ‖z‖ ≤ R := le_of_lt (by simpa using hz)
    rw [norm_mul, norm_complexPoissonPmf, Complex.norm_real, Real.norm_eq_abs]
    have hre : ‖z‖ - z.re ≤ 2 * R := by
      have : -z.re ≤ ‖z‖ := by
        have := Complex.abs_re_le_norm z
        linarith [neg_le_abs z.re]
      linarith
    have hp_le : Real.exp (‖z‖ - z.re) * poissonPmf ‖z‖ y ≤ Real.exp (2 * R) * poissonPmf R y := by
      unfold poissonPmf
      have h1 : Real.exp (‖z‖ - z.re) * Real.exp (-‖z‖) = Real.exp (-z.re) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-z.re) ≤ Real.exp R := Real.exp_le_exp.mpr (by
        have := Complex.abs_re_le_norm z; linarith [neg_le_abs z.re])
      have h3 : Real.exp R = Real.exp (2 * R) * Real.exp (-R) := by
        rw [← Real.exp_add]; congr 1; ring
      have hpow : ‖z‖ ^ y ≤ R ^ y := pow_le_pow_left₀ (norm_nonneg z) hzR y
      calc Real.exp (‖z‖ - z.re) * (Real.exp (-‖z‖) * ‖z‖ ^ y / (y.factorial : ℝ))
          = (Real.exp (‖z‖ - z.re) * Real.exp (-‖z‖)) * (‖z‖ ^ y / (y.factorial : ℝ)) := by ring
        _ = Real.exp (-z.re) * (‖z‖ ^ y / (y.factorial : ℝ)) := by rw [h1]
        _ ≤ Real.exp R * (R ^ y / (y.factorial : ℝ)) :=
            mul_le_mul h2 (div_le_div_of_nonneg_right hpow (by positivity)) (by positivity) (Real.exp_pos _).le
        _ = Real.exp (2 * R) * (Real.exp (-R) * R ^ y / (y.factorial : ℝ)) := by rw [h3]; ring
    nlinarith [abs_nonneg (ℓ y)]
  have hdiff_ball : DifferentiableOn ℂ
      (fun z : ℂ => ∑' y : ℕ, complexPoissonPmf z y * (ℓ y : ℂ)) (Metric.ball 0 R) :=
    Complex.differentiableOn_tsum_of_summable_norm hM_sum
      (fun y => by unfold complexPoissonPmf; fun_prop) Metric.isOpen_ball hbound
  have hu_mem : u ∈ Metric.ball (0 : ℂ) R := by simp [R]
  exact (hdiff_ball.differentiableAt (Metric.isOpen_ball.mem_nhds hu_mem)).differentiableWithinAt

/-- **Theorem 6(1) (Analyticity and Exact-Exponent Gaussian Growth in Root Coordinates, eq. (32)):**
    Fix `λ₀ ≥ 0`. There exists `K ≥ 1` (depending only on `λ₀`) such that for all `A ≥ 1`
    and any KKT-optimal finite input `(pts, w)` on `[0, A]` with `C_A ≤ B := A + λ₀`:
    1. `complexRootGap λ₀ pts w C_A` is analytic on `{ζ : ℂ | 0 < ζ.re}`, and
    2. For every `ζ : ℂ` with `0 < ζ.re` and `‖ζ‖ ≤ 4 √B`,
       `‖complexRootGap λ₀ pts w C_A ζ‖ ≤ K * (1 + B)^4 * exp((ζ.im)^2 / 2)`. -/
theorem theorem6_part1_gaussian_growth {lam₀ : ℝ} (hlam₀ : 0 ≤ lam₀) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ {A C_A : ℝ} (_hA : 1 ≤ A) (_hC0 : 0 ≤ C_A) (_hCB : C_A ≤ A + lam₀)
        {k : ℕ} (pts : Fin k → ℝ) (_hpts0 : ∀ i, 0 ≤ pts i) (_hptsA : ∀ i, pts i ≤ A)
        (w : ProbDist (Fin k))
        (_hpos : ∀ y, 0 < outputPmf lam₀ pts w y)
        (_hkl : ∀ u, lam₀ ≤ u → u ≤ A + lam₀ →
          Summable (fun z => relativeTerm (poissonPmf u z) (outputPmf lam₀ pts w z)) ∧
          poissonKL u (outputPmf lam₀ pts w) ≤ A + lam₀),
      AnalyticOnNhd ℂ (complexRootGap lam₀ pts w C_A) {ζ : ℂ | 0 < ζ.re} ∧
      ∀ ζ : ℂ, 0 < ζ.re → ‖ζ‖ ≤ 4 * Real.sqrt (A + lam₀) →
        ‖complexRootGap lam₀ pts w C_A ζ‖ ≤
          K * (1 + (A + lam₀)) ^ 4 * Real.exp ((ζ.im) ^ 2 / 2) := by
  obtain ⟨C_lam, hC1, hC_bound⟩ := abs_log_outputMoment_le hlam₀
  refine ⟨100 * (C_lam + Real.pi), by linarith [Real.pi_pos], ?_⟩
  intro A C_A hA hC0 hCB k pts hpts0 hptsA w hpos hkl
  set B : ℝ := A + lam₀
  have hB1 : 1 ≤ B := by dsimp [B]; linarith
  have hB_pos : 0 < B := by linarith
  let ℓ : ℕ → ℝ := fun y => Real.log (outputMoment lam₀ pts w y)
  have hℓ_bound : ∀ y : ℕ, |ℓ y| ≤ (C_lam * (1 + B) ^ 2) * (1 + (y : ℝ) + (y : ℝ) ^ 2) := fun y => by
    have h : |ℓ y| ≤ C_lam * ((1 + B) ^ 2 + (1 + B) * (y : ℝ) + (y : ℝ) ^ 2) :=
      hC_bound hA pts hpts0 hptsA w hpos hkl y
    have h1B : 1 ≤ (1 + B) ^ 2 := by nlinarith
    have h1B2 : 1 + B ≤ (1 + B) ^ 2 := by nlinarith
    have hinner : (1 + B) ^ 2 + (1 + B) * (y : ℝ) + (y : ℝ) ^ 2 ≤
        (1 + B) ^ 2 * (1 + (y : ℝ) + (y : ℝ) ^ 2) := by
      have hA1 : (1 + B) * (y : ℝ) ≤ (1 + B) ^ 2 * (y : ℝ) :=
        mul_le_mul_of_nonneg_right h1B2 (Nat.cast_nonneg y)
      have hA2 : (y : ℝ) ^ 2 ≤ (1 + B) ^ 2 * (y : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (y : ℝ)]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hinner (by linarith : 0 ≤ C_lam)
    linarith
  constructor
  · -- Analyticity on `{ζ : ℂ | 0 < ζ.re}`
    have hopen : IsOpen {ζ : ℂ | 0 < ζ.re} := isOpen_lt continuous_const Complex.continuous_re
    refine DifferentiableOn.analyticOnNhd ?_ hopen
    intro ζ hζ
    have hζ_re : 0 < ζ.re := hζ
    -- `u = ζ^2 / 4` lies in `Complex.slitPlane` when `0 < ζ.re`!
    -- Indeed, if `ζ.im = 0`, `u.re = ζ.re^2 / 4 > 0`; if `ζ.im ≠ 0`, `u.im = ζ.re * ζ.im / 2 ≠ 0`!
    have hslit : ζ ^ 2 / 4 ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      by_cases him : ζ.im = 0
      · left
        rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re, sq, Complex.mul_re, him]
        nlinarith
      · right
        rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im, sq, Complex.mul_im]
        have : ζ.re * ζ.im ≠ 0 := mul_ne_zero hζ_re.ne' him
        intro h0; apply this; linarith
    have hu_diff : DifferentiableAt ℂ (fun z : ℂ => z ^ 2 / 4) ζ := by fun_prop
    have hlog_diff : DifferentiableAt ℂ (fun z : ℂ => Complex.log (z ^ 2 / 4)) ζ :=
      DifferentiableAt.comp (g := Complex.log) (f := fun z : ℂ => z ^ 2 / 4) ζ
        (Complex.differentiableAt_log hslit) hu_diff
    have hsum_diff : DifferentiableAt ℂ
        (fun z : ℂ => ∑' y : ℕ, complexPoissonPmf (z ^ 2 / 4) y * (ℓ y : ℂ)) ζ :=
      DifferentiableAt.comp
        (g := fun w : ℂ => ∑' y : ℕ, complexPoissonPmf w y * (ℓ y : ℂ))
        (f := fun z : ℂ => z ^ 2 / 4) ζ
        ((analyticOnNhd_complexPoissonExpectation (by positivity) hℓ_bound (ζ ^ 2 / 4)
          (Set.mem_univ _)).differentiableAt) hu_diff
    have hall : DifferentiableAt ℂ (complexRootGap lam₀ pts w C_A) ζ := by
      unfold complexRootGap
      exact (((hu_diff.mul hlog_diff).sub hu_diff).sub hsum_diff).sub (differentiableAt_const _)
    exact hall.differentiableWithinAt
  · -- Exact-exponent Gaussian growth bound on `{0 < ζ.re, ‖ζ‖ ≤ 4 √B}`
    intro ζ hζ_re hζ_norm
    set u : ℂ := ζ ^ 2 / 4
    have hu_norm : ‖u‖ ≤ 4 * B := by
      dsimp [u]
      rw [norm_div, norm_pow, Complex.norm_ofNat]
      have hsq := pow_le_pow_left₀ (norm_nonneg ζ) hζ_norm 2
      rw [mul_pow, Real.sq_sqrt hB_pos.le] at hsq
      linarith
    -- Bound the Poisson expectation sum:
    -- `‖∑' y, complexPoissonPmf u y * ℓ y‖ ≤ exp((ζ.im)^2 / 2) * ∑' y, poissonPmf ‖u‖ y * |ℓ y|`
    have hsum_bound : ‖∑' y : ℕ, complexPoissonPmf u y * (ℓ y : ℂ)‖ ≤
        Real.exp ((ζ.im) ^ 2 / 2) * ((C_lam * (1 + B) ^ 2) * (1 + 2 * (4 * B) + (4 * B) ^ 2)) := by
      have hquad := summable_poissonPmf_mul_quad (norm_nonneg u) (by positivity) hℓ_bound
      have hnorm_pt : ∀ y : ℕ, ‖complexPoissonPmf u y * (ℓ y : ℂ)‖ =
          Real.exp ((ζ.im) ^ 2 / 2) * (poissonPmf ‖u‖ y * |ℓ y|) := fun y => by
        rw [norm_mul, norm_complexPoissonPmf_root, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      have htsum_norm : ‖∑' y : ℕ, complexPoissonPmf u y * (ℓ y : ℂ)‖ ≤
          ∑' y : ℕ, ‖complexPoissonPmf u y * (ℓ y : ℂ)‖ :=
        norm_tsum_le_tsum_norm (by simp_rw [hnorm_pt]; exact hquad.1.mul_left _)
      simp_rw [hnorm_pt] at htsum_norm
      rw [tsum_mul_left] at htsum_norm
      have hquad_le : (C_lam * (1 + B) ^ 2) * (1 + 2 * ‖u‖ + ‖u‖ ^ 2) ≤
          (C_lam * (1 + B) ^ 2) * (1 + 2 * (4 * B) + (4 * B) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : ‖u‖ ^ 2 ≤ (4 * B) ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hu_norm 2
        linarith
      exact htsum_norm.trans (mul_le_mul_of_nonneg_left (hquad.2.trans hquad_le) (Real.exp_pos _).le)
    -- Bound `‖u * Complex.log u‖`:
    -- Note `‖u * log u‖ = ‖u‖ * ‖log ‖u‖ + I * arg u‖ ≤ ‖u‖ * (|log ‖u‖| + π)`.
    -- For `r ≥ 0`, `r * |log r| ≤ 1 + r^2`!
    have hulog_bound : ‖u * Complex.log u‖ ≤ 4 * B * (4 * B + 1 + Real.pi) + 1 := by
      rw [norm_mul]
      rcases (norm_nonneg u).eq_or_lt with hu0 | hu_pos
      · rw [← hu0, zero_mul]; positivity
      · set r : ℝ := ‖u‖
        have hlog_norm : ‖Complex.log u‖ ≤ |Real.log r| + Real.pi := by
          have h1 : ‖Complex.log u‖ ≤ |Complex.re (Complex.log u)| + |Complex.im (Complex.log u)| :=
            Complex.norm_le_abs_re_add_abs_im (Complex.log u)
          rw [Complex.log_re, Complex.log_im] at h1
          have harg : |u.arg| ≤ Real.pi := Complex.abs_arg_le_pi u
          linarith
        have hr_log : r * |Real.log r| ≤ 1 + r ^ 2 := by
          by_cases h1 : 1 ≤ r
          · rw [abs_of_nonneg (Real.log_nonneg h1)]
            have := Real.log_le_sub_one_of_pos hu_pos
            nlinarith
          · push_neg at h1
            rw [abs_of_nonpos (Real.log_nonpos hu_pos.le h1.le)]
            have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
            rw [Real.log_inv] at hinv
            have hmul := mul_le_mul_of_nonneg_left hinv hu_pos.le
            rw [mul_sub, mul_inv_cancel₀ hu_pos.ne', mul_one] at hmul
            nlinarith [sq_nonneg r]
        have hsq : r ^ 2 ≤ (4 * B) ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hu_norm 2
        have hrpi : r * Real.pi ≤ 4 * B * Real.pi := mul_le_mul_of_nonneg_right hu_norm Real.pi_pos.le
        have hstep : r * ‖Complex.log u‖ ≤ r * (|Real.log r| + Real.pi) :=
          mul_le_mul_of_nonneg_left hlog_norm hu_pos.le
        have h4b : (4 * B) ^ 2 ≤ 4 * B * (4 * B + 1) := by nlinarith
        linarith
    have hexp_ge1 : 1 ≤ Real.exp ((ζ.im) ^ 2 / 2) :=
      Real.one_le_exp (by positivity)
    -- Combine all 4 terms of `complexRootGap`
    unfold complexRootGap
    have htri : ‖u * Complex.log u - u - (∑' y : ℕ, complexPoissonPmf u y * (ℓ y : ℂ)) - (C_A : ℂ)‖ ≤
        ‖u * Complex.log u‖ + ‖u‖ + ‖∑' y : ℕ, complexPoissonPmf u y * (ℓ y : ℂ)‖ + ‖(C_A : ℂ)‖ := by
      have h1 := norm_sub_le (u * Complex.log u - u - ∑' y : ℕ, complexPoissonPmf u y * (ℓ y : ℂ)) (C_A : ℂ)
      have h2 := norm_sub_le (u * Complex.log u - u) (∑' y : ℕ, complexPoissonPmf u y * (ℓ y : ℂ))
      have h3 := norm_sub_le (u * Complex.log u) u
      linarith
    have hCA_norm : ‖(C_A : ℂ)‖ ≤ B := by
      rw [Complex.norm_real, Real.norm_of_nonneg hC0]; exact hCB
    have hpoly : (4 * B * (4 * B + 1 + Real.pi) + 1) + 4 * B + B ≤ (30 + 4 * Real.pi) * (1 + B) ^ 4 := by
      have hB1' : B ≤ (1 + B) ^ 4 := by nlinarith
      have hB2 : B ^ 2 ≤ (1 + B) ^ 4 := by nlinarith
      nlinarith [Real.pi_pos]
    have hpoly2 : (C_lam * (1 + B) ^ 2) * (1 + 2 * (4 * B) + (4 * B) ^ 2) ≤ 25 * C_lam * (1 + B) ^ 4 := by
      have h1 : 1 + 2 * (4 * B) + (4 * B) ^ 2 ≤ 25 * (1 + B) ^ 2 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C_lam * (1 + B) ^ 2 by positivity)
      linarith [show C_lam * (1 + B) ^ 2 * (25 * (1 + B) ^ 2) = 25 * C_lam * (1 + B) ^ 4 by ring]
    have hsum_bound2 : ‖∑' y : ℕ, complexPoissonPmf u y * (ℓ y : ℂ)‖ ≤
        Real.exp ((ζ.im) ^ 2 / 2) * (25 * C_lam * (1 + B) ^ 4) :=
      hsum_bound.trans (mul_le_mul_of_nonneg_left hpoly2 (Real.exp_pos _).le)
    have h1_le : (30 + 4 * Real.pi) * (1 + B) ^ 4 ≤ Real.exp ((ζ.im) ^ 2 / 2) * ((30 + 4 * Real.pi) * (1 + B) ^ 4) := by
      simpa [one_mul] using mul_le_mul_of_nonneg_right hexp_ge1 (show (0 : ℝ) ≤ (30 + 4 * Real.pi) * (1 + B) ^ 4 by positivity)
    have hcomb_coeff : (30 + 4 * Real.pi) * (1 + B) ^ 4 + 25 * C_lam * (1 + B) ^ 4 ≤ 100 * (C_lam + Real.pi) * (1 + B) ^ 4 := by
      have h1 : 30 + 4 * Real.pi + 25 * C_lam ≤ 100 * (C_lam + Real.pi) := by linarith [Real.pi_pos]
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (1 + B) ^ 4 by positivity)
      linarith
    have hfinal := mul_le_mul_of_nonneg_left hcomb_coeff (Real.exp_pos ((ζ.im) ^ 2 / 2)).le
    linarith [show Real.exp ((ζ.im) ^ 2 / 2) * (100 * (C_lam + Real.pi) * (1 + B) ^ 4) =
      100 * (C_lam + Real.pi) * (1 + B) ^ 4 * Real.exp ((ζ.im) ^ 2 / 2) by ring]

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
