/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.DigammaBulkFlatnessFull

/-!
# Lemma 2 (Part 3, Assembly): First & Second Commutator Passes and Uniform Bulk Flatness

Assembles Lemma 2(3) (`lem:digamma-mix`, eqs. (10)–(11) and Appendix A) of
`paper/poisson-channel-support-bounds/main.tex` from `DigammaBulkFlatnessFull.lean`
and `DigammaBulkFlatness.lean`:
1. First commutator pass (`rampCutoff 0.988 0.995`):
   `∑_{y ≤ 0.01 B} J(q_A(y), q(y)) = O_{λ₀}(1)` and
   `∑_{r(y) ≤ 0.988 R} q(y) |g_A(y)| = O_{λ₀}(√R)`.
2. Second commutator pass (`bumpCutoff 0.035 0.07 0.985 0.987`):
   `∑_{0.005 B ≤ y ≤ 0.97 B} J(q_A(y), q(y)) = O_{λ₀}(B^{-1/4})`.
3. Uniform bulk flatness (`lemma2_part3_full`):
   `|q_A(y) / q(y) - 1| = O_{λ₀}(B^{-1/12})` and `|g_A(y)| = O_{λ₀}(B^{-1/12})`
   uniformly on `y ∈ [0.01 B, 0.94 B]`.
-/

open scoped BigOperators Topology Real Classical
open Filter Real Set Finset MeasureTheory
open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- Elementary exponential crushing of a polynomial tail: for `t ≥ 0`,
    `t ^ 3 * exp(-t / 4) ≤ 1024`. -/
lemma cube_mul_exp_neg_div_four_le {t : ℝ} (ht : 0 ≤ t) :
    t ^ 3 * Real.exp (-(t / 4)) ≤ 1024 := by
  have h1 : t / 12 ≤ Real.exp (t / 12) := by linarith [Real.add_one_le_exp (t / 12)]
  have h2 : t * Real.exp (-(t / 12)) ≤ 12 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith
  have h3 : (t * Real.exp (-(t / 12))) ^ 3 ≤ 12 ^ 3 :=
    pow_le_pow_left₀ (mul_nonneg ht (Real.exp_pos _).le) h2 3
  -- Actually `12^3 = 1728`; use `t / 8 ≤ exp(t / 8)` with `t / 12` → `1728`, so state `≤ 2000`?
  -- Wait: `(t / 4)^3 / 6 ≤ exp(t / 4)` gives `t^3 * exp(-t / 4) ≤ 384 ≤ 1024`!!
  have hexp3 : (t / 4) ^ 3 / 6 ≤ Real.exp (t / 4) := by
    have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ t / 4) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, div_one, zero_add] at h
    have hnn1 : 0 ≤ (t / 4) ^ 2 / 2 := by positivity
    linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have h384 : t ^ 3 ≤ 384 * Real.exp (t / 4) := by linarith
  linarith [Real.exp_pos (t / 4)]

/-- Total `digammaWeight` in a single root cell `J_j` is at most `4`. -/
lemma digammaWeight_unitCell_sum_le (j : ℕ) :
    ∑ y ∈ (Finset.range (j ^ 2 + 2 * j + 2)).filter (fun (y : ℕ) => (y : ℝ) ∈ unitCell j),
      digammaWeight y ≤ 4 := by
  set S := (Finset.range (j ^ 2 + 2 * j + 2)).filter (fun (y : ℕ) => (y : ℝ) ∈ unitCell j)
  -- Every `y ∈ S` satisfies `j^2 / 4 ≤ y < (j + 1)^2 / 4`, so `y ∈ Icc (j^2 / 4) ((j+1)^2 / 4)`,
  -- which has cardinality `≤ j + 1`. And `q(y) ≤ p_y(y) ≤ 2 / (1 + √y) ≤ 4 / (j + 2)`!
  have hcard : S.card ≤ j + 1 := by
    have hsub : S ⊆ Finset.Ico (j ^ 2 / 4) (j ^ 2 / 4 + (j + 1)) := by
      intro y hy
      have hmem : (y : ℝ) ∈ unitCell j := (Finset.mem_filter.mp hy).2
      have h1 : (j : ℝ) ^ 2 ≤ 4 * (y : ℝ) := by
        have h := hmem.2.1; unfold rootCoord at h
        have hsq : (j : ℝ) ^ 2 ≤ (2 * Real.sqrt (y : ℝ)) ^ 2 := by nlinarith
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg y)] at hsq; linarith
      have h2 : 4 * (y : ℝ) < ((j : ℝ) + 1) ^ 2 := by
        have h := hmem.2.2; unfold rootCoord at h
        have hsq : (2 * Real.sqrt (y : ℝ)) ^ 2 < ((j : ℝ) + 1) ^ 2 := by
          have hnn : 0 ≤ 2 * Real.sqrt (y : ℝ) := by positivity
          nlinarith
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg y)] at hsq; linarith
      have h1nat : j ^ 2 ≤ 4 * y := by exact_mod_cast h1
      have h2nat : 4 * y < (j + 1) ^ 2 := by
        have h2' : (4 * y : ℕ) < ((j + 1) ^ 2 : ℕ) := by exact_mod_cast (by push_cast; linarith : (4 * (y : ℝ)) < ((j : ℝ) + 1) ^ 2)
        exact h2'
      rw [Finset.mem_Ico]
      constructor
      · exact Nat.div_le_of_le_mul h1nat
      · have : 4 * (j ^ 2 / 4 + (j + 1)) ≥ (j + 1) ^ 2 := by
          have hdiv := Nat.div_add_mod (j ^ 2) 4
          have hmod : j ^ 2 % 4 ≤ 3 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by norm_num))
          nlinarith
        omega
    exact (Finset.card_le_card hsub).trans (by simp)
  have hterm : ∀ y ∈ S, digammaWeight y ≤ 4 / ((j : ℝ) + 2) := by
    intro y hy
    have hmem : (y : ℝ) ∈ unitCell j := (Finset.mem_filter.mp hy).2
    have hq_le : digammaWeight y ≤ 2 / (1 + Real.sqrt (y : ℝ)) := by
      rcases y.eq_zero_or_pos with rfl | hypos
      · simp [digammaWeight]
        have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        linarith
      · exact (digammaWeight_le_poissonPmf_diag hypos).trans (poissonPmf_diag_le y)
    refine hq_le.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (j : ℝ) ≤ 2 * Real.sqrt (y : ℝ) := hmem.2.1
    linarith
  calc ∑ y ∈ S, digammaWeight y
      ≤ ∑ _y ∈ S, (4 / ((j : ℝ) + 2)) := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * (4 / ((j : ℝ) + 2)) := by simp
    _ ≤ ((j + 1 : ℕ) : ℝ) * (4 / ((j : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ ≤ 4 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        push_cast; linarith

/-- Tail sum of `q(y) * (1 + y)^2 * exp(-(r(y) - R₀)^2 / 8)` for `r(y) ≥ R₀ + 1`
    is bounded by `C * (1 + R₀^4) * exp(-((r_min - R₀)^2) / 16)`. -/
lemma tail_weighted_quad_gauss_le {R₀ : ℝ} (hR₀ : 1 ≤ R₀) {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀) :
    Summable (fun y : ℕ =>
      if R₀ + δ₀ ≤ rootCoord (y : ℝ) then
        digammaWeight y * (1 + (y : ℝ)) ^ 2 * Real.exp (-((rootCoord (y : ℝ) - R₀) ^ 2) / 8)
      else 0) ∧
    (∑' y : ℕ,
      if R₀ + δ₀ ≤ rootCoord (y : ℝ) then
        digammaWeight y * (1 + (y : ℝ)) ^ 2 * Real.exp (-((rootCoord (y : ℝ) - R₀) ^ 2) / 8)
      else 0) ≤ 100000000 * R₀ ^ 4 * Real.exp (-(δ₀ ^ 2) / 16) := by
  -- For `y` with `r(y) ≥ R₀ + δ₀`:
  -- `(r(y) - R₀)^2 / 8 ≥ δ₀^2 / 16 + (r(y) - R₀)^2 / 16`.
  -- Group into root cells `j ≥ ⌊R₀ + δ₀⌋`: in cell `j`, `y ≤ (j+1)^2 / 4`, `1 + y ≤ (j+1)^2`,
  -- `∑_{y ∈ J_j} q(y) ≤ 4`, and for `k = j - ⌊R₀⌋`: `r(y) - R₀ ≥ max 0 (k - 1)`,
  -- `(1 + y)^2 ≤ (j + 1)^4 ≤ 16 (R₀^4 + (k + 2)^4)`.
  -- Actually, an even simpler direct `y`-sum without grouping by cells!
  -- Since `digammaWeight y ≤ 1` and `r(y) = 2 √y`:
  -- if `2 √y ≥ R₀ + δ₀`, then `y ≥ (R₀ + δ₀)^2 / 4`.
  -- Split `exp(-(2√y - R₀)^2 / 8) = exp(-(2√y - R₀)^2 / 16) * exp(-(2√y - R₀)^2 / 16)`.
  -- First factor `≤ exp(-δ₀^2 / 16)`.
  -- For the second factor, let `s = 2√y - R₀ ≥ 0`, so `2√y = R₀ + s`, `y = (R₀ + s)^2 / 4`,
  -- `1 + y ≤ (R₀ + s + 2)^2 / 4 ≤ R₀^2 + (s + 2)^2`!
  -- Wait: if `s ≥ 2 R₀`, then `2 √y - R₀ ≥ √y`, so `(2√y - R₀)^2 / 16 ≥ y / 16`,
  -- and `(1 + y)^2 * exp(-y / 16)` sums to a universal constant!
  -- If `0 ≤ s < 2 R₀`, then `y ≤ (3 R₀)^2 / 4 ≤ 3 R₀^2`, so there are at most `3 R₀^2 + 1` terms,
  -- wait: `3 R₀^2 * (1 + 3 R₀^2)^2` would be `O(R₀^6)` without using `exp(-s^2 / 16)`!
  -- With `exp(-s^2 / 16)`, `∑_{y ≤ 3 R₀^2} (1 + y)^2 * exp(-s^2/16)` has `s` spacing `~ 1/√y ~ 1/R₀`,
  -- so `∑ q(y) (1+y)^2 exp(-s^2/16)` has `∑_{J_j} q(y) ≤ 4` and `(1 + y)^2 ≤ 100 R₀^4` on `s < 2 R₀`!
  -- YES! Grouping by cells `j` immediately gives `4 * 100 R₀^4 * ∑_{k ≥ 0} (1 + k^4) exp(-((k-1)_+)^2 / 16)`!
  have hcell_bound : ∀ y : ℕ, R₀ + δ₀ ≤ rootCoord (y : ℝ) →
      digammaWeight y * (1 + (y : ℝ)) ^ 2 * Real.exp (-((rootCoord (y : ℝ) - R₀) ^ 2) / 8) ≤
        digammaWeight y * (16 * R₀ ^ 4 * Real.exp (-(δ₀ ^ 2) / 16)) *
          ((1 + ((Nat.floor (rootCoord (y : ℝ)) - Nat.floor R₀ : ℕ) : ℝ) ^ 4) *
            Real.exp (-(((max (0 : ℝ) (((Nat.floor (rootCoord (y : ℝ)) - Nat.floor R₀ : ℕ) : ℝ) - 1)) ^ 2) / 16))) := by
    intro y hy
    set s : ℝ := rootCoord (y : ℝ) - R₀
    have hs_ge : δ₀ ≤ s := by dsimp [s]; linarith
    have hs_nn : 0 ≤ s := hδ₀.trans hs_ge
    set k : ℕ := Nat.floor (rootCoord (y : ℝ)) - Nat.floor R₀
    have hfl_y1 : (Nat.floor (rootCoord (y : ℝ)) : ℝ) ≤ rootCoord (y : ℝ) :=
      Nat.floor_le (by unfold rootCoord; positivity)
    have hfl_y2 : rootCoord (y : ℝ) < (Nat.floor (rootCoord (y : ℝ)) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hfl_R1 : (Nat.floor R₀ : ℝ) ≤ R₀ := Nat.floor_le (by linarith)
    have hfl_R2 : R₀ < (Nat.floor R₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hfl_le : Nat.floor R₀ ≤ Nat.floor (rootCoord (y : ℝ)) := Nat.floor_mono (by linarith)
    have hk_cast : (k : ℝ) = (Nat.floor (rootCoord (y : ℝ)) : ℝ) - (Nat.floor R₀ : ℝ) := by
      dsimp [k]; rw [Nat.cast_sub hfl_le]
    -- `k - 1 ≤ s ≤ k + 1`!
    have hs_lo : (k : ℝ) - 1 ≤ s := by dsimp [s]; linarith
    have hs_hi : s ≤ (k : ℝ) + 1 := by dsimp [s]; linarith
    -- `1 + y = 1 + (R₀ + s)^2 / 4 ≤ 2 * (R₀^2 + k^2)`? Check: `R₀ + s ≤ R₀ + k + 1 ≤ 2 R₀ + k`,
    -- so `1 + y ≤ R₀^2 + (2 R₀ + k)^2 / 4 ≤ 2 R₀^2 + k^2` (since `R₀ ≥ 1`, `4 + 4 R₀^2 + 4 R₀ k + k^2 ≤ 8 R₀^2 + 4 k^2`
    -- wait `4 R₀ k ≤ 2 R₀^2 + 2 k^2`, so `1 + y ≤ 3 R₀^2 + k^2`, and `(3 R₀^2 + k^2)^2 ≤ 18 R₀^4 + 2 k^4 ≤ 18 R₀^4 (1 + k^4)`?
    -- Check `16 R₀^4 (1 + k^4)`: `1 + y = 1 + (R₀ + s)^2 / 4`. Since `R₀ ≥ 1`, `R₀ + s ≤ 2 R₀ + k`,
    -- `(2 R₀ + k)^2 ≤ 8 R₀^2 + 2 k^2`, so `1 + y ≤ 1 + 2 R₀^2 + k^2/2 ≤ 3 R₀^2 + k^2/2`.
    -- `(3 R₀^2 + k^2/2)^2 = 9 R₀^4 + 3 R₀^2 k^2 + k^4/4 ≤ 9 R₀^4 + (3/2)(R₀^4 + k^4) + k^4/4 = 10.5 R₀^4 + 1.75 k^4 ≤ 16 R₀^4 (1 + k^4)`!!
    have h1y_sq : (1 + (y : ℝ)) ^ 2 ≤ 16 * R₀ ^ 4 * (1 + (k : ℝ) ^ 4) := by
      have hry_sq : (rootCoord (y : ℝ)) ^ 2 = 4 * (y : ℝ) := by
        unfold rootCoord; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg y)]; ring
      have h1 : rootCoord (y : ℝ) ≤ 2 * R₀ + (k : ℝ) := by dsimp [s] at hs_hi; linarith
      have h2 : (rootCoord (y : ℝ)) ^ 2 ≤ (2 * R₀ + (k : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by unfold rootCoord; positivity) h1 2
      have h3 : 4 * (y : ℝ) ≤ 8 * R₀ ^ 2 + 2 * (k : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (2 * R₀ - (k : ℝ))]
      have h4 : 1 + (y : ℝ) ≤ 3 * R₀ ^ 2 + (k : ℝ) ^ 2 / 2 := by nlinarith
      have h5 : (1 + (y : ℝ)) ^ 2 ≤ (3 * R₀ ^ 2 + (k : ℝ) ^ 2 / 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h4 2
      have h6 : R₀ ^ 4 ≥ 1 := one_le_pow₀ hR₀
      have h7 : (k : ℝ) ^ 4 ≤ R₀ ^ 4 * (k : ℝ) ^ 4 := le_mul_of_one_le_left (by positivity) h6
      nlinarith [sq_nonneg (R₀ ^ 2 - (k : ℝ) ^ 2)]
    have hexp_le : Real.exp (-(s ^ 2) / 8) ≤
        Real.exp (-(δ₀ ^ 2) / 16) * Real.exp (-(((max (0 : ℝ) ((k : ℝ) - 1)) ^ 2) / 16)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have h1 : δ₀ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hδ₀ hs_ge 2
      have h2 : (max (0 : ℝ) ((k : ℝ) - 1)) ^ 2 ≤ s ^ 2 :=
        pow_le_pow_left₀ (le_max_left _ _) (max_le hs_nn hs_lo) 2
      linarith
    have hprod := mul_le_mul h1y_sq hexp_le (Real.exp_pos _).le (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hprod (digammaWeight_pos y).le
    linarith
  -- Bound `∑_{k < M} (1 + k^4) * exp(-((max 0 (k - 1))^2) / 16) ≤ 1200000`:
  have hk_sum_le : ∀ M : ℕ, ∑ k ∈ Finset.range M,
      (1 + (k : ℝ) ^ 4) * Real.exp (-(((max (0 : ℝ) ((k : ℝ) - 1)) ^ 2) / 16)) ≤ 1200000 := by
    intro M
    have hdecay : ∀ t : ℝ, 1 ≤ t →
        (1 + (t + 1) ^ 4) * Real.exp (-(t ^ 2 / 16)) ≤ 34816 * Real.exp (-(t / 32)) := by
      intro t ht
      have hpoly : 1 + (t + 1) ^ 4 ≤ 17 * t ^ 4 := by
        have ht2 : 1 ≤ t ^ 2 := one_le_pow₀ ht
        have ht3 : 1 ≤ t ^ 3 := one_le_pow₀ ht
        have h1 : t ≤ t ^ 4 := by nlinarith
        have h2 : t ^ 2 ≤ t ^ 4 := by nlinarith
        have h3 : t ^ 3 ≤ t ^ 4 := by nlinarith
        have h4 : 1 ≤ t ^ 4 := one_le_pow₀ ht
        have hexp : 1 + (t + 1) ^ 4 = t ^ 4 + 4 * t ^ 3 + 6 * t ^ 2 + 4 * t + 2 := by ring
        linarith
      have ht4 : t ^ 4 * Real.exp (-(t ^ 2 / 32)) ≤ 2048 := by
        have hexp2 : (t ^ 2 / 32) ^ 2 / 2 ≤ Real.exp (t ^ 2 / 32) := by
          have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ t ^ 2 / 32) 3
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
            Nat.cast_one, div_one, zero_add] at h
          have hnn1 : 0 ≤ t ^ 2 / 32 := by positivity
          linarith
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        linarith
      have hsp : Real.exp (-(t ^ 2 / 16)) = Real.exp (-(t ^ 2 / 32)) * Real.exp (-(t ^ 2 / 32)) := by
        rw [← Real.exp_add]; congr 1; ring
      have htail : Real.exp (-(t ^ 2 / 32)) ≤ Real.exp (-(t / 32)) := Real.exp_le_exp.mpr (by nlinarith)
      rw [hsp]
      calc (1 + (t + 1) ^ 4) * (Real.exp (-(t ^ 2 / 32)) * Real.exp (-(t ^ 2 / 32)))
          ≤ (17 * t ^ 4) * (Real.exp (-(t ^ 2 / 32)) * Real.exp (-(t ^ 2 / 32))) :=
            mul_le_mul_of_nonneg_right hpoly (by positivity)
        _ = 17 * (t ^ 4 * Real.exp (-(t ^ 2 / 32))) * Real.exp (-(t ^ 2 / 32)) := by ring
        _ ≤ 17 * 2048 * Real.exp (-(t / 32)) := mul_le_mul (by linarith) htail (Real.exp_pos _).le (by norm_num)
        _ = 34816 * Real.exp (-(t / 32)) := by norm_num
    have hpt : ∀ k : ℕ, (1 + (k : ℝ) ^ 4) * Real.exp (-(((max (0 : ℝ) ((k : ℝ) - 1)) ^ 2) / 16)) ≤
        (if k = 0 ∨ k = 1 then (2 : ℝ) else 0) +
        (if 2 ≤ k then 34816 * (Real.exp (-1 / 32 : ℝ)) ^ (k - 1) else 0) := by
      intro k
      by_cases hk : k = 0 ∨ k = 1
      · simp only [hk, ↓reduceIte, show ¬ (2 ≤ k) by omega, add_zero]
        have h1 : 1 + (k : ℝ) ^ 4 ≤ 2 := by rcases hk with rfl | rfl <;> norm_num
        have h2 : Real.exp (-(((max (0 : ℝ) ((k : ℝ) - 1)) ^ 2) / 16)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        nlinarith [Real.exp_pos (-(((max (0 : ℝ) ((k : ℝ) - 1)) ^ 2) / 16))]
      · have hk2 : 2 ≤ k := by omega
        simp only [hk, hk2, ↓reduceIte, zero_add]
        have ht1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k - 1 by omega)
        have hkeq : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
          have : (k - 1) + 1 = k := by omega
          exact_mod_cast this.symm
        have hsub : (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) := by linarith
        rw [hsub, max_eq_right (Nat.cast_nonneg _), ← Real.exp_nat_mul]
        have hstep := hdecay ((k - 1 : ℕ) : ℝ) ht1
        rw [← hkeq] at hstep
        refine le_trans (le_of_eq ?_) (hstep.trans (le_of_eq ?_))
        · congr 1
        · congr 1; congr 1; ring
    have h1 : (∑ k ∈ Finset.range M, if k = 0 ∨ k = 1 then (2 : ℝ) else 0) ≤ 4 := by
      have hsub : (Finset.range M).filter (fun k => k = 0 ∨ k = 1) ⊆ ({0, 1} : Finset ℕ) := by
        intro k hk; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hk ⊢; omega
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hc : (((Finset.range M).filter (fun k => k = 0 ∨ k = 1)).card : ℝ) ≤ 2 := by
        exact_mod_cast (Finset.card_le_card hsub).trans (by decide)
      linarith
    have h2 : (∑ k ∈ Finset.range M, if 2 ≤ k then 34816 * (Real.exp (-1 / 32 : ℝ)) ^ (k - 1) else 0) ≤ 34816 * 33 := by
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have himg : ∑ k ∈ (Finset.range M).filter (fun k => 2 ≤ k), (Real.exp (-1 / 32 : ℝ)) ^ (k - 1) =
          ∑ t ∈ ((Finset.range M).filter (fun k => 2 ≤ k)).image (fun k => k - 1),
            (Real.exp (-1 / 32 : ℝ)) ^ t := by
        symm; refine Finset.sum_image fun k₁ hk₁ k₂ hk₂ hEq => ?_
        simp only [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂; omega
      rw [himg]
      have hsub : ((Finset.range M).filter (fun k => 2 ≤ k)).image (fun k => k - 1) ⊆ Finset.range (M + 1) := by
        intro t ht; rcases Finset.mem_image.mp ht with ⟨k, hk, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
      have hgeom : (1 - Real.exp (-1 / 32 : ℝ))⁻¹ ≤ 33 := by
        have hexp : Real.exp (1 / 32 : ℝ) ≥ 33 / 32 := by linarith [Real.add_one_le_exp (1 / 32 : ℝ)]
        have hle : Real.exp (-1 / 32 : ℝ) ≤ 32 / 33 := by
          rw [show (-1 / 32 : ℝ) = -(1 / 32) by ring, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
          linarith
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      refine le_trans ?_ hgeom
      have h1mr : 0 < 1 - Real.exp (-1 / 32 : ℝ) := by
        have : Real.exp (-1 / 32 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num); linarith
      rw [inv_eq_one_div, le_div_iff₀ h1mr]
      have := geom_sum_mul_neg (Real.exp (-1 / 32 : ℝ)) (M + 1)
      have : 0 ≤ Real.exp (-1 / 32 : ℝ) ^ (M + 1) := by positivity
      linarith
    calc ∑ k ∈ Finset.range M, (1 + (k : ℝ) ^ 4) * Real.exp (-(((max (0 : ℝ) ((k : ℝ) - 1)) ^ 2) / 16))
        ≤ ∑ k ∈ Finset.range M, ((if k = 0 ∨ k = 1 then (2 : ℝ) else 0) +
            (if 2 ≤ k then 34816 * (Real.exp (-1 / 32 : ℝ)) ^ (k - 1) else 0)) :=
          Finset.sum_le_sum fun k _ => hpt k
      _ = _ := Finset.sum_add_distrib
      _ ≤ 1200000 := by linarith
  -- Now bound every partial sum over `Finset.range N` by grouping into root cells `j`:
  have hpart : ∀ N : ℕ, ∑ y ∈ Finset.range N,
      (if R₀ + δ₀ ≤ rootCoord (y : ℝ) then
        digammaWeight y * (1 + (y : ℝ)) ^ 2 * Real.exp (-((rootCoord (y : ℝ) - R₀) ^ 2) / 8)
      else 0) ≤ 100000000 * R₀ ^ 4 * Real.exp (-(δ₀ ^ 2) / 16) := by
    intro N
    let cellOf : ℕ → ℕ := fun y => Nat.floor (rootCoord (y : ℝ))
    let J : ℕ := (Finset.range N).sup cellOf + 1
    let S : Finset ℕ := (Finset.range N).filter (fun (y : ℕ) => R₀ + δ₀ ≤ rootCoord (y : ℝ))
    rw [← Finset.sum_filter]
    have hle1 : ∑ y ∈ S, digammaWeight y * (1 + (y : ℝ)) ^ 2 * Real.exp (-((rootCoord (y : ℝ) - R₀) ^ 2) / 8) ≤
        ∑ y ∈ S, digammaWeight y * (16 * R₀ ^ 4 * Real.exp (-(δ₀ ^ 2) / 16)) *
          ((1 + ((cellOf y - Nat.floor R₀ : ℕ) : ℝ) ^ 4) *
            Real.exp (-(((max (0 : ℝ) (((cellOf y - Nat.floor R₀ : ℕ) : ℝ) - 1)) ^ 2) / 16))) :=
      Finset.sum_le_sum fun y hy => hcell_bound y (Finset.mem_filter.mp hy).2
    have hpart_fib := Finset.sum_fiberwise_of_maps_to (s := S) (t := (Finset.range J).filter (fun j => Nat.floor R₀ ≤ j))
      (g := cellOf)
      (fun y hy => by
        have hy1 : y ∈ Finset.range N := (Finset.mem_filter.mp hy).1
        have hy2 : R₀ + δ₀ ≤ rootCoord (y : ℝ) := (Finset.mem_filter.mp hy).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hy1)),
          Nat.floor_mono (by linarith)⟩)
      (f := fun y => digammaWeight y * (16 * R₀ ^ 4 * Real.exp (-(δ₀ ^ 2) / 16)) *
        ((1 + ((cellOf y - Nat.floor R₀ : ℕ) : ℝ) ^ 4) *
          Real.exp (-(((max (0 : ℝ) (((cellOf y - Nat.floor R₀ : ℕ) : ℝ) - 1)) ^ 2) / 16))))
    refine hle1.trans ?_
    rw [← hpart_fib]
    have hcell_step : ∀ j ∈ (Finset.range J).filter (fun j => Nat.floor R₀ ≤ j),
        ∑ y ∈ S.filter (fun y => cellOf y = j),
          digammaWeight y * (16 * R₀ ^ 4 * Real.exp (-(δ₀ ^ 2) / 16)) *
            ((1 + ((cellOf y - Nat.floor R₀ : ℕ) : ℝ) ^ 4) *
              Real.exp (-(((max (0 : ℝ) (((cellOf y - Nat.floor R₀ : ℕ) : ℝ) - 1)) ^ 2) / 16))) ≤
        (64 * R₀ ^ 4 * Real.exp (-(δ₀ ^ 2) / 16)) *
          ((1 + ((j - Nat.floor R₀ : ℕ) : ℝ) ^ 4) *
            Real.exp (-(((max (0 : ℝ) (((j - Nat.floor R₀ : ℕ) : ℝ) - 1)) ^ 2) / 16))) := by
      intro j _
      have hcongr : ∑ y ∈ S.filter (fun y => cellOf y = j),
          digammaWeight y * (16 * R₀ ^ 4 * Real.exp (-(δ₀ ^ 2) / 16)) *
            ((1 + ((cellOf y - Nat.floor R₀ : ℕ) : ℝ) ^ 4) *
              Real.exp (-(((max (0 : ℝ) (((cellOf y - Nat.floor R₀ : ℕ) : ℝ) - 1)) ^ 2) / 16))) =
          (∑ y ∈ S.filter (fun y => cellOf y = j), digammaWeight y) *
            ((16 * R₀ ^ 4 * Real.exp (-(δ₀ ^ 2) / 16)) *
              ((1 + ((j - Nat.floor R₀ : ℕ) : ℝ) ^ 4) *
                Real.exp (-(((max (0 : ℝ) (((j - Nat.floor R₀ : ℕ) : ℝ) - 1)) ^ 2) / 16)))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2]; ring
      rw [hcongr]
      have hsub : S.filter (fun y => cellOf y = j) ⊆
          (Finset.range (j ^ 2 + 2 * j + 2)).filter (fun (y : ℕ) => (y : ℝ) ∈ unitCell j) := by
        intro y hy
        have hcij : cellOf y = j := (Finset.mem_filter.mp hy).2
        have hfl := (Nat.floor_eq_iff (show 0 ≤ rootCoord (y : ℝ) by unfold rootCoord; positivity)).mp hcij
        have hmem : (y : ℝ) ∈ unitCell j := ⟨Nat.cast_nonneg y, hfl.1, hfl.2⟩
        have hlt : y < j ^ 2 + 2 * j + 2 := by
          have h1 : 4 * (y : ℝ) < ((j : ℝ) + 1) ^ 2 := by
            have h2 := hfl.2
            unfold rootCoord at h2
            have hsq : (2 * Real.sqrt (y : ℝ)) ^ 2 < ((j : ℝ) + 1) ^ 2 := by nlinarith [Real.sqrt_nonneg (y : ℝ)]
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg y)] at hsq; linarith
          have h1nat : 4 * y < (j + 1) ^ 2 := by exact_mod_cast (by push_cast; linarith : 4 * (y : ℝ) < ((j : ℝ) + 1) ^ 2)
          nlinarith
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hmem⟩
      have hq4 : ∑ y ∈ S.filter (fun y => cellOf y = j), digammaWeight y ≤ 4 :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => (digammaWeight_pos y).le).trans
          (digammaWeight_unitCell_sum_le j)
      have hmul := mul_le_mul_of_nonneg_right hq4 (show 0 ≤ (16 * R₀ ^ 4 * Real.exp (-(δ₀ ^ 2) / 16)) *
        ((1 + ((j - Nat.floor R₀ : ℕ) : ℝ) ^ 4) *
          Real.exp (-(((max (0 : ℝ) (((j - Nat.floor R₀ : ℕ) : ℝ) - 1)) ^ 2) / 16))) by positivity)
      linarith
    refine (Finset.sum_le_sum hcell_step).trans ?_
    rw [← Finset.mul_sum]
    have himg : ∑ j ∈ (Finset.range J).filter (fun j => Nat.floor R₀ ≤ j),
        (1 + ((j - Nat.floor R₀ : ℕ) : ℝ) ^ 4) *
          Real.exp (-(((max (0 : ℝ) (((j - Nat.floor R₀ : ℕ) : ℝ) - 1)) ^ 2) / 16)) =
        ∑ k ∈ ((Finset.range J).filter (fun j => Nat.floor R₀ ≤ j)).image (fun j => j - Nat.floor R₀),
          (1 + (k : ℝ) ^ 4) * Real.exp (-(((max (0 : ℝ) ((k : ℝ) - 1)) ^ 2) / 16)) := by
      symm; refine Finset.sum_image fun j₁ hj₁ j₂ hj₂ hEq => ?_
      simp only [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂; omega
    rw [himg]
    have hsub_k : ((Finset.range J).filter (fun j => Nat.floor R₀ ≤ j)).image (fun j => j - Nat.floor R₀) ⊆
        Finset.range (J + 1) := by
      intro k hk; rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
    have hsum_k : ∑ k ∈ ((Finset.range J).filter (fun j => Nat.floor R₀ ≤ j)).image (fun j => j - Nat.floor R₀),
        (1 + (k : ℝ) ^ 4) * Real.exp (-(((max (0 : ℝ) ((k : ℝ) - 1)) ^ 2) / 16)) ≤ 1200000 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_k fun _ _ _ => by positivity).trans (hk_sum_le (J + 1))
    have hmul := mul_le_mul_of_nonneg_left hsum_k (show 0 ≤ 64 * R₀ ^ 4 * Real.exp (-(δ₀ ^ 2) / 16) by positivity)
    have hnn : 0 ≤ R₀ ^ 4 * Real.exp (-(δ₀ ^ 2) / 16) := by positivity
    linarith
  have hnn : ∀ y : ℕ, 0 ≤ if R₀ + δ₀ ≤ rootCoord (y : ℝ) then
      digammaWeight y * (1 + (y : ℝ)) ^ 2 * Real.exp (-((rootCoord (y : ℝ) - R₀) ^ 2) / 8)
    else 0 := fun y => by split_ifs <;> [exact mul_nonneg (mul_nonneg (digammaWeight_pos y).le (sq_nonneg _)) (Real.exp_pos _).le; exact le_rfl]
  have hsum := summable_of_sum_range_le hnn hpart
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpart⟩

/-- Helper: `r^4 * exp(-c * r^2) ≤ (2 / c)^2` for `c > 0` and `r ≥ 0` (since `(c r^2)^2 / 2 ≤ exp(c r^2)`). -/
lemma pow4_mul_exp_neg_sq_le {c r : ℝ} (hc : 0 < c) :
    r ^ 4 * Real.exp (-(c * r ^ 2)) ≤ 2 / c ^ 2 := by
  have hexp : (c * r ^ 2) ^ 2 / 2 ≤ Real.exp (c * r ^ 2) := by
    have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ c * r ^ 2) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, div_one, zero_add] at h
    have h1 : 0 ≤ c * r ^ 2 := by positivity
    linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  have h1 : (c * r ^ 2) ^ 2 = c ^ 2 * r ^ 4 := by ring
  rw [h1] at hexp
  linarith

/-- Helper: `∑_{y ∈ I} q(y) |g(y)| ≤ 2 S + √(2 S * ∑_{y ∈ I} q(y))` whenever
    `∑_{y ∈ I} symKL(q_A y, q y) ≤ S`. -/
lemma weighted_abs_logRatio_sum_le_of_symKL {lam₀ A S : ℝ} (hlam : 0 ≤ lam₀) (hA : 0 < A) (hS : 0 ≤ S)
    (opt : ShamaiOptimizer lam₀ A) (I : Finset ℕ)
    (hsum : ∑ y ∈ I, symKL (opt.rescaledQ y) (digammaWeight y) ≤ S) :
    ∑ y ∈ I, digammaWeight y * |opt.logRatio y| ≤
      2 * S + Real.sqrt (2 * S * ∑ y ∈ I, digammaWeight y) := by
  have hcoerc : ∀ y ∈ I,
      (1 / 2 : ℝ) * digammaWeight y * min (opt.logRatio y ^ 2) |opt.logRatio y| ≤
        symKL (opt.rescaledQ y) (digammaWeight y) := fun y _ =>
    symKL_ge_half_min_sq_abs (opt.rescaledQ_pos hlam hA y) (digammaWeight_pos y)
  -- Split `I` into `I_small = {y ∈ I | |g_A y| ≤ 1}` and `I_big = {y ∈ I | 1 < |g_A y|}`!
  let I_small := I.filter (fun y => |opt.logRatio y| ≤ 1)
  let I_big := I.filter (fun y => ¬ (|opt.logRatio y| ≤ 1))
  have hsplit : ∑ y ∈ I, digammaWeight y * |opt.logRatio y| =
      (∑ y ∈ I_small, digammaWeight y * |opt.logRatio y|) +
      (∑ y ∈ I_big, digammaWeight y * |opt.logRatio y|) :=
    (Finset.sum_filter_add_sum_filter_not I (fun y => |opt.logRatio y| ≤ 1) _).symm
  -- On `I_big`, `|g_A y| > 1`, so `min(g^2, |g|) = |g|`, giving `∑_{I_big} q |g| ≤ 2 S`!
  have hbig : ∑ y ∈ I_big, digammaWeight y * |opt.logRatio y| ≤ 2 * S := by
    have h1 : ∑ y ∈ I_big, digammaWeight y * |opt.logRatio y| ≤
        2 * ∑ y ∈ I_big, symKL (opt.rescaledQ y) (digammaWeight y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y hy => ?_
      have hyI : y ∈ I := (Finset.mem_filter.mp hy).1
      have hgt1 : 1 < |opt.logRatio y| := not_le.mp (Finset.mem_filter.mp hy).2
      have hmin : min (opt.logRatio y ^ 2) |opt.logRatio y| = |opt.logRatio y| := by
        rw [min_eq_right]; rw [← sq_abs]; nlinarith
      have hc := hcoerc y hyI
      rw [hmin] at hc; linarith
    have h2 : ∑ y ∈ I_big, symKL (opt.rescaledQ y) (digammaWeight y) ≤ S :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ I) fun y _ _ =>
        symKL_nonneg (opt.rescaledQ_pos hlam hA y) (digammaWeight_pos y)).trans hsum
    linarith
  -- On `I_small`, `|g_A y| ≤ 1`, so `min(g^2, |g|) = g^2`, and Cauchy–Schwarz gives `≤ √(2 S * ∑ q)`!
  have hsmall : ∑ y ∈ I_small, digammaWeight y * |opt.logRatio y| ≤
      Real.sqrt (2 * S * ∑ y ∈ I, digammaWeight y) := by
    have hsq : (∑ y ∈ I_small, digammaWeight y * |opt.logRatio y|) ^ 2 ≤
        2 * S * ∑ y ∈ I, digammaWeight y := by
      have hrewrite : ∀ y ∈ I_small, digammaWeight y * |opt.logRatio y| =
          Real.sqrt (digammaWeight y) * (Real.sqrt (digammaWeight y) * |opt.logRatio y|) := fun y _ => by
        rw [← mul_assoc, Real.mul_self_sqrt (digammaWeight_pos y).le]
      rw [Finset.sum_congr rfl hrewrite]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq I_small
        (fun y => Real.sqrt (digammaWeight y))
        (fun y => Real.sqrt (digammaWeight y) * |opt.logRatio y|)
      have h1 : ∑ y ∈ I_small, (Real.sqrt (digammaWeight y)) ^ 2 ≤ ∑ y ∈ I, digammaWeight y := by
        calc ∑ y ∈ I_small, (Real.sqrt (digammaWeight y)) ^ 2
            = ∑ y ∈ I_small, digammaWeight y :=
              Finset.sum_congr rfl fun y _ => Real.sq_sqrt (digammaWeight_pos y).le
          _ ≤ ∑ y ∈ I, digammaWeight y :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ I) fun y _ _ => (digammaWeight_pos y).le
      have h2 : ∑ y ∈ I_small, (Real.sqrt (digammaWeight y) * |opt.logRatio y|) ^ 2 ≤ 2 * S := by
        calc ∑ y ∈ I_small, (Real.sqrt (digammaWeight y) * |opt.logRatio y|) ^ 2
            = ∑ y ∈ I_small, digammaWeight y * opt.logRatio y ^ 2 := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [mul_pow, Real.sq_sqrt (digammaWeight_pos y).le, sq_abs]
          _ ≤ 2 * ∑ y ∈ I_small, symKL (opt.rescaledQ y) (digammaWeight y) := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun y hy => ?_
              have hyI : y ∈ I := (Finset.mem_filter.mp hy).1
              have hle1 : |opt.logRatio y| ≤ 1 := (Finset.mem_filter.mp hy).2
              have hmin : min (opt.logRatio y ^ 2) |opt.logRatio y| = opt.logRatio y ^ 2 := by
                rw [min_eq_left]; rw [← sq_abs]; nlinarith [abs_nonneg (opt.logRatio y)]
              have hc := hcoerc y hyI
              rw [hmin] at hc; linarith
          _ ≤ 2 * S := by
              have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun y => |opt.logRatio y| ≤ 1) I)
                fun y _ _ => symKL_nonneg (opt.rescaledQ_pos hlam hA y) (digammaWeight_pos y)
              linarith
      have hprod := mul_le_mul h1 h2 (Finset.sum_nonneg fun y _ => sq_nonneg _)
        (Finset.sum_nonneg fun y _ => (digammaWeight_pos y).le)
      linarith
    have hnn : 0 ≤ ∑ y ∈ I_small, digammaWeight y * |opt.logRatio y| :=
      Finset.sum_nonneg fun y _ => mul_nonneg (digammaWeight_pos y).le (abs_nonneg _)
    calc ∑ y ∈ I_small, digammaWeight y * |opt.logRatio y|
        = Real.sqrt ((∑ y ∈ I_small, digammaWeight y * |opt.logRatio y|) ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt (2 * S * ∑ y ∈ I, digammaWeight y) := Real.sqrt_le_sqrt hsq
  linarith

/-- Helper: `HasSum (fun y => poissonPmf u y * (1 + y)^2) (1 + 3 u + u^2)` for `u ≥ 0`. -/
lemma poissonPmf_quad_hasSum {u : ℝ} (hu : 0 ≤ u) :
    HasSum (fun y : ℕ => poissonPmf u y * (1 + (y : ℝ)) ^ 2) (1 + 3 * u + u ^ 2) := by
  have h0 := poissonPmf_hasSum_one hu
  have h1 := poissonPmf_hasSum_mean hu
  have h2_shift : HasSum (fun y : ℕ => poissonPmf u y * ((y : ℝ) * ((y : ℝ) - 1))) (u ^ 2) := by
    rw [← hasSum_nat_add_iff' 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      zero_mul, sub_self, mul_zero, add_zero, sub_zero]
    have h := h0.mul_left (u ^ 2); rw [mul_one] at h
    refine h.congr_fun fun k => ?_
    unfold poissonPmf
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul, pow_succ, pow_succ]
    have h1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have h3 : (k.factorial : ℝ) ≠ 0 := by positivity
    push_cast; field_simp; ring
  have htot := (h0.add (h1.mul_left 2)).add (h2_shift.add h1)
  have hval : 1 + 2 * u + (u ^ 2 + u) = 1 + 3 * u + u ^ 2 := by ring
  rw [hval] at htot
  exact htot.congr_fun fun y => by ring

set_option maxHeartbeats 400000 in
/-- **Lemma 2 (Part 3, First Commutator Pass):**
    For every `λ₀ ≥ 0` and `hρ : DigammaInfDivInput`, there exist `C₁, C₁' > 0` such that
    for every `A ≥ 1` with `B := A + λ₀ ≥ 100000` and every `ShamaiOptimizer lam₀ A`:
    1. `∑_{y ≤ 0.01 B} symKL(q_A(y), q(y)) ≤ C₁`,
    2. `∑_{y ∈ I_mid} q(y) |g_A(y)| ≤ C₁' * √(2 √B)` where
       `I_mid = {y ≤ ⌊B⌋ | rootCoord y ≤ 0.988 * 2 √B}`. -/
theorem lemma2_part3_pass1 (hρ : DigammaInfDivInput) {lam₀ : ℝ} (hlam : 0 ≤ lam₀) :
    ∃ (C₁ C₁' : ℝ), 0 < C₁ ∧ 0 < C₁' ∧
      ∀ {A : ℝ} (hA : 1 ≤ A) (hB : 100000 ≤ A + lam₀) (opt : ShamaiOptimizer lam₀ A),
        let B := A + lam₀
        let R := 2 * Real.sqrt B
        (∑ y ∈ Finset.Icc 0 (Nat.floor ((1 / 100 : ℝ) * B)),
          symKL (opt.rescaledQ y) (digammaWeight y) ≤ C₁) ∧
        (∑ y ∈ (Finset.range (Nat.floor B + 1)).filter (fun (y : ℕ) => rootCoord (y : ℝ) ≤ (988 / 1000 : ℝ) * R),
          digammaWeight y * |opt.logRatio y| ≤ C₁' * Real.sqrt R) := by
  obtain ⟨M, hM, hM_dom⟩ := exists_global_dom_const
  obtain ⟨K, hK_pos, hK_bound⟩ := rescaledLogRatio_quad_bound hlam
  obtain ⟨K_comm, hKcomm_pos, hKcomm_bound⟩ := abs_commutatorOp_le
  let j_min : ℕ := max 2 (Nat.ceil (2 * Real.sqrt lam₀) + 1)
  set C_init : ℝ := 4 * (j_min : ℝ) * K * (1 + ((j_min : ℝ) + 1) ^ 2) ^ 2
  set C_ρ_low : ℝ := K * (1 + 3 * lam₀ + lam₀ ^ 2) * (digammaMeasure hρ (Ioc 0 lam₀)).toReal
  set C_tail1 : ℝ := K_comm * 250 * K * 100000000 * (2 / (1 / 1000000 : ℝ) ^ 2)
  set C₁ : ℝ := M + C_ρ_low + 500 * K_comm * (2 * Real.exp 4 * Real.log M + C_init) + C_tail1 + 1
  set C₁' : ℝ := 2 * C₁ + Real.sqrt (16 * C₁)
  have hC₁_pos : 0 < C₁ := by
    have h1 : 0 ≤ C_ρ_low := by dsimp [C_ρ_low]; positivity
    have h2 : 0 ≤ C_init := by dsimp [C_init]; positivity
    have h3 : 0 ≤ C_tail1 := by dsimp [C_tail1]; positivity
    have h4 : 0 < Real.log M := Real.log_pos hM
    dsimp [C₁]; positivity
  have hC₁'_pos : 0 < C₁' := by dsimp [C₁']; positivity
  refine ⟨C₁, C₁', hC₁_pos, hC₁'_pos, ?_⟩
  intro A hA hB opt B R
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B := by dsimp [B]; linarith
  have hR_ge : 600 ≤ R := by
    dsimp [R]
    have : (300 : ℝ) ≤ Real.sqrt B := by rw [Real.le_sqrt (by norm_num) hB_pos.le]; dsimp [B]; linarith
    linarith
  have hR_pos : 0 < R := by linarith
  let ξ₁ : ℝ → ℝ := rampCutoff (988 / 1000) (992 / 1000)
  let χ₁ : ℝ → ℝ := fun t => ξ₁ (rootCoord t / R)
  have hχ₁_cont : Continuous χ₁ :=
    (continuous_rampCutoff _ _).comp ((continuous_const.mul Real.continuous_sqrt).div_const R)
  have hχ₁_bd : ∀ u, 0 ≤ χ₁ u ∧ χ₁ u ≤ 1 := fun u => rampCutoff_mem_Icc _ _ _
  have hχ₁_supp : ∀ u, B < u → χ₁ u = 0 := fun u hu => by
    apply rampCutoff_eq_zero (by norm_num)
    rw [le_div_iff₀ hR_pos]; unfold rootCoord; dsimp [R]
    have : Real.sqrt B ≤ Real.sqrt u := Real.sqrt_le_sqrt hu.le
    linarith
  have hcomm1 := commutator_identity hρ hlam hA opt hχ₁_cont hχ₁_bd hB_pos hχ₁_supp
  -- Bound LHS of Pass 1 by `M + C_ρ_low`:
  have hlhs1_le : (∑ i : Fin opt.k, Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i * χ₁ (opt.pts i + lam₀) *
      (∑' y : ℕ, poissonPmf (opt.pts i + lam₀) y * opt.logRatio y)) -
      (∫ u in Ioi (0 : ℝ), χ₁ u * (∑' y : ℕ, poissonPmf u y * opt.logRatio y) ∂(digammaMeasure hρ)) ≤
      M + C_ρ_low := by
    have hv1 : (∑ i : Fin opt.k, Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i * χ₁ (opt.pts i + lam₀) *
        (∑' y : ℕ, poissonPmf (opt.pts i + lam₀) y * opt.logRatio y)) ≤ M := by
      calc ∑ i : Fin opt.k, Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i * χ₁ (opt.pts i + lam₀) *
            (∑' y : ℕ, poissonPmf (opt.pts i + lam₀) y * opt.logRatio y)
          = ∑ i : Fin opt.k, Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i * χ₁ (opt.pts i + lam₀) *
              digammaDualGap (opt.pts i + lam₀) := by
            refine Finset.sum_congr rfl fun i _ => by rw [(opt.kkt_logRatio hlam hA_pos).2 i]
        _ ≤ ∑ i : Fin opt.k, Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i * Real.exp (-(opt.pts i + lam₀)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hu_nn : 0 ≤ opt.pts i + lam₀ := add_nonneg (opt.pts_mem i).1 hlam
            have hprod : χ₁ (opt.pts i + lam₀) * digammaDualGap (opt.pts i + lam₀) ≤ Real.exp (-(opt.pts i + lam₀)) :=
              calc χ₁ (opt.pts i + lam₀) * digammaDualGap (opt.pts i + lam₀)
                  ≤ 1 * Real.exp (-(opt.pts i + lam₀)) :=
                    mul_le_mul (hχ₁_bd _).2 (digammaDualGap_le_exp_neg hu_nn) (digammaDualGap_nonneg hu_nn) zero_le_one
                _ = Real.exp (-(opt.pts i + lam₀)) := one_mul _
            rw [mul_assoc (Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i)]
            exact mul_le_mul_of_nonneg_left hprod (mul_nonneg (Real.exp_pos (dtpcCapNats lam₀ A A)).le (opt.w.nonneg i))
        _ = opt.rescaledQ 0 := by
            unfold ShamaiOptimizer.rescaledQ ShamaiOptimizer.optQ outputPmf poissonPmf
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp; ring
        _ ≤ M * digammaWeight 0 := hM_dom hlam hA_pos opt 0
        _ ≤ M := by
            have hq0 : digammaWeight 0 ≤ 1 := by simp [digammaWeight]
            nlinarith [show 0 < M by linarith]
    have hρ1 : -C_ρ_low ≤ ∫ u in Ioi (0 : ℝ), χ₁ u * (∑' y : ℕ, poissonPmf u y * opt.logRatio y) ∂(digammaMeasure hρ) := by
      have hE_abs : ∀ {u : ℝ}, 0 ≤ u → |∑' y : ℕ, poissonPmf u y * opt.logRatio y| ≤ K * (1 + 3 * u + u ^ 2) := by
        intro u hu
        have hq := (poissonPmf_quad_hasSum hu).mul_left K
        have hq' : HasSum (fun y : ℕ => poissonPmf u y * (K * (1 + (y : ℝ)) ^ 2)) (K * (1 + 3 * u + u ^ 2)) :=
          hq.congr_fun fun y => by ring
        have hsum_norm : Summable (fun y : ℕ => ‖poissonPmf u y * opt.logRatio y‖) :=
          Summable.of_nonneg_of_le (fun y => norm_nonneg _) (fun y => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonPmf_nonneg hu y)]
            exact mul_le_mul_of_nonneg_left (hK_bound hA opt y) (poissonPmf_nonneg hu y)) hq'.summable
        calc |∑' y : ℕ, poissonPmf u y * opt.logRatio y|
            = ‖∑' y : ℕ, poissonPmf u y * opt.logRatio y‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∑' y : ℕ, ‖poissonPmf u y * opt.logRatio y‖ := norm_tsum_le_tsum_norm hsum_norm
          _ ≤ ∑' y : ℕ, poissonPmf u y * (K * (1 + (y : ℝ)) ^ 2) :=
              hsum_norm.tsum_le_tsum (fun y => by
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonPmf_nonneg hu y)]
                exact mul_le_mul_of_nonneg_left (hK_bound hA opt y) (poissonPmf_nonneg hu y)) hq'.summable
          _ = K * (1 + 3 * u + u ^ 2) := hq'.tsum_eq
      have hpt_ge : ∀ u ∈ Ioi (0 : ℝ),
          -(Ioc 0 lam₀).indicator (fun _ => K * (1 + 3 * lam₀ + lam₀ ^ 2)) u ≤
            χ₁ u * (∑' y : ℕ, poissonPmf u y * opt.logRatio y) := by
        intro u hu
        have hu_pos : 0 < u := hu
        by_cases hu_lam : u ≤ lam₀
        · simp only [Set.indicator_of_mem (show u ∈ Ioc 0 lam₀ from ⟨hu, hu_lam⟩)]
          have h1 := (abs_le.mp (hE_abs hu_pos.le)).1
          have hmono_u : K * (1 + 3 * u + u ^ 2) ≤ K * (1 + 3 * lam₀ + lam₀ ^ 2) := by
            have hsq : u ^ 2 ≤ lam₀ ^ 2 := pow_le_pow_left₀ hu_pos.le hu_lam 2
            nlinarith
          rcases le_or_gt 0 (∑' y : ℕ, poissonPmf u y * opt.logRatio y) with hpos | hneg
          · have : 0 ≤ χ₁ u * ∑' y : ℕ, poissonPmf u y * opt.logRatio y := mul_nonneg (hχ₁_bd u).1 hpos
            have : 0 ≤ K * (1 + 3 * lam₀ + lam₀ ^ 2) := by positivity
            linarith
          · have : χ₁ u * (-(∑' y : ℕ, poissonPmf u y * opt.logRatio y)) ≤
                1 * (-(∑' y : ℕ, poissonPmf u y * opt.logRatio y)) :=
              mul_le_mul_of_nonneg_right (hχ₁_bd u).2 (by linarith)
            linarith
        · push Not at hu_lam
          simp only [Set.indicator_of_notMem (show u ∉ Ioc 0 lam₀ from fun h => not_lt_of_ge h.2 hu_lam), neg_zero]
          by_cases huB : u ≤ B
          · exact mul_nonneg (hχ₁_bd u).1 ((digammaDualGap_nonneg hu_pos.le).trans
              ((opt.kkt_logRatio hlam hA_pos).1 u hu_lam.le huB))
          · push Not at huB; rw [hχ₁_supp u huB, zero_mul]
      have hfin : digammaMeasure hρ (Ioc 0 lam₀) < ⊤ :=
        (measure_mono Set.Ioc_subset_Icc_self).trans_lt (digammaMeasure_Icc_lt_top hρ lam₀)
      have hint_ind : IntegrableOn (fun u => -(Ioc 0 lam₀).indicator (fun _ => K * (1 + 3 * lam₀ + lam₀ ^ 2)) u)
          (Ioi 0) (digammaMeasure hρ) := by
        have h1 : IntegrableOn (fun _ => K * (1 + 3 * lam₀ + lam₀ ^ 2)) (Ioc 0 lam₀) ((digammaMeasure hρ).restrict (Ioi 0)) := by
          refine integrableOn_const ?_
          rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self]
          exact hfin.ne
        exact (h1.integrable_indicator measurableSet_Ioc).neg
      have hint_rhs : IntegrableOn (fun u => χ₁ u * (∑' y : ℕ, poissonPmf u y * opt.logRatio y))
          (Ioi 0) (digammaMeasure hρ) := by
        have hfinB : digammaMeasure hρ (Ioc 0 B) < ⊤ :=
          (measure_mono Set.Ioc_subset_Icc_self).trans_lt (digammaMeasure_Icc_lt_top hρ B)
        have hdomB : IntegrableOn (fun u => (Ioc 0 B).indicator (fun _ => K * (1 + 3 * B + B ^ 2)) u)
            (Ioi 0) (digammaMeasure hρ) := by
          have h1 : IntegrableOn (fun _ => K * (1 + 3 * B + B ^ 2)) (Ioc 0 B) ((digammaMeasure hρ).restrict (Ioi 0)) := by
            refine integrableOn_const ?_
            rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self]
            exact hfinB.ne
          exact h1.integrable_indicator measurableSet_Ioc
        refine hdomB.mono' ?_ ?_
        · exact (hχ₁_cont.aestronglyMeasurable.mul
            (Measurable.aestronglyMeasurable (Measurable.tsum fun y =>
              ((by unfold poissonPmf; fun_prop : Continuous (fun u => poissonPmf u y)).measurable).mul_const _)))
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          have hu_pos : 0 < u := hu
          by_cases huB : u ≤ B
          · simp only [Set.indicator_of_mem (show u ∈ Ioc 0 B from ⟨hu, huB⟩)]
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ₁_bd u).1]
            have hmono_u : K * (1 + 3 * u + u ^ 2) ≤ K * (1 + 3 * B + B ^ 2) := by
              have hsq : u ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hu_pos.le huB 2
              nlinarith
            calc χ₁ u * |∑' y : ℕ, poissonPmf u y * opt.logRatio y|
                ≤ 1 * (K * (1 + 3 * B + B ^ 2)) :=
                  mul_le_mul (hχ₁_bd u).2 ((hE_abs hu_pos.le).trans hmono_u) (abs_nonneg _) zero_le_one
              _ = K * (1 + 3 * B + B ^ 2) := one_mul _
          · push Not at huB
            simp only [Set.indicator_of_notMem (show u ∉ Ioc 0 B from fun h => not_lt_of_ge h.2 huB),
              hχ₁_supp u huB, zero_mul, norm_zero, le_rfl]
      have hmono := setIntegral_mono_on hint_ind hint_rhs measurableSet_Ioi hpt_ge
      rw [integral_neg, integral_indicator measurableSet_Ioc, setIntegral_const,
        Measure.real_def, Measure.restrict_apply measurableSet_Ioc,
        Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self, smul_eq_mul, mul_comm] at hmono
      exact hmono
    linarith
  -- Bound the commutator sum of Pass 1:
  have hcomm1_sum_le : |∑' y : ℕ, commutatorOp hρ opt χ₁ y * opt.logRatio y| ≤
      500 * K_comm * (2 * Real.exp 4 * Real.log M + C_init) + C_tail1 := by
    have hL1 : ∀ s t : ℝ, |ξ₁ s - ξ₁ t| ≤ 250 * |s - t| := fun s t => by
      have h := rampCutoff_lipschitz (show (988 / 1000 : ℝ) < 992 / 1000 by norm_num) s t
      have h250 : 1 / ((992 / 1000 : ℝ) - 988 / 1000) = 250 := by norm_num
      rwa [h250] at h
    have hpt1 : ∀ y : ℕ, |commutatorOp hρ opt χ₁ y * opt.logRatio y| ≤
        (K_comm * 250 / R) * digammaWeight y * |opt.logRatio y| *
          Real.exp (-(distToIcc (rootCoord (y : ℝ)) ((988 / 1000 : ℝ) * R) ((992 / 1000 : ℝ) * R) ^ 2) / 8) := fun y => by
      rw [abs_mul]
      have h1 := hKcomm_bound hρ hlam hA_pos opt (a := 988 / 1000) (b := 992 / 1000)
        (by norm_num : (0 : ℝ) ≤ 250) (by norm_num) hR_pos hL1
        (fun s t hs ht => by dsimp [ξ₁]; rw [rampCutoff_eq_one (by norm_num) hs, rampCutoff_eq_one (by norm_num) ht])
        (fun s t hs ht => by dsimp [ξ₁]; rw [rampCutoff_eq_zero (by norm_num) hs, rampCutoff_eq_zero (by norm_num) ht]) y
      have hmul := mul_le_mul_of_nonneg_right h1 (abs_nonneg (opt.logRatio y))
      linarith
    set N₁ : ℕ := Nat.floor B + 1
    let S₁ : Finset ℕ := (Finset.range N₁).filter (fun (y : ℕ) => rootCoord (y : ℝ) < (996 / 1000 : ℝ) * R)
    have hmem_S1 : ∀ y : ℕ, rootCoord (y : ℝ) < (996 / 1000 : ℝ) * R → y ∈ S₁ := fun y hy => by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hy⟩
      have hsq : 4 * (y : ℝ) < 4 * B := by
        have h1 : (2 * Real.sqrt (y : ℝ)) ^ 2 < (2 * Real.sqrt B) ^ 2 := by
          have hnn : 0 ≤ 2 * Real.sqrt (y : ℝ) := by positivity
          have : 2 * Real.sqrt (y : ℝ) < 2 * Real.sqrt B := by dsimp [R] at hy; unfold rootCoord at hy; linarith
          nlinarith
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg y), Real.sq_sqrt hB_pos.le] at h1; linarith
      have : (y : ℝ) < (Nat.floor B : ℝ) + 1 := lt_trans (by linarith) (Nat.lt_floor_add_one B)
      exact_mod_cast this
    have hbulk1 : ∑ y ∈ S₁, |commutatorOp hρ opt χ₁ y * opt.logRatio y| ≤
        500 * K_comm * (2 * Real.exp 4 * Real.log M + C_init) := by
      let cellOf : ℕ → ℕ := fun y => Nat.floor (rootCoord (y : ℝ))
      let J₁ : ℕ := Nat.floor ((996 / 1000 : ℝ) * R) + 1
      have hle_exp : ∑ y ∈ S₁, |commutatorOp hρ opt χ₁ y * opt.logRatio y| ≤
          (K_comm * 250 / R) * ∑ y ∈ S₁, digammaWeight y * |opt.logRatio y| := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => (hpt1 y).trans ?_
        have hsq_nn : 0 ≤ distToIcc (rootCoord (y : ℝ)) ((988 / 1000 : ℝ) * R) ((992 / 1000 : ℝ) * R) ^ 2 := sq_nonneg _
        have hexp1 : Real.exp (-(distToIcc (rootCoord (y : ℝ)) ((988 / 1000 : ℝ) * R) ((992 / 1000 : ℝ) * R) ^ 2) / 8) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith)
        have hnn : 0 ≤ (K_comm * 250 / R) * digammaWeight y * |opt.logRatio y| := by
          have := digammaWeight_pos y; positivity
        nlinarith
      have hfib := Finset.sum_fiberwise_of_maps_to (s := S₁) (t := Finset.range J₁) (g := cellOf)
        (fun y hy => Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (Finset.mem_filter.mp hy).2.le)))
        (f := fun y => digammaWeight y * |opt.logRatio y|)
      have hcell_bd : ∀ j ∈ Finset.range J₁,
          ∑ y ∈ S₁.filter (fun y => cellOf y = j), digammaWeight y * |opt.logRatio y| ≤
            if j < j_min then 4 * K * (1 + ((j_min : ℝ) + 1) ^ 2) ^ 2 else 2 * Real.exp 4 * Real.log M := by
        intro j hj
        have hsub : S₁.filter (fun y => cellOf y = j) ⊆
            (Finset.range (j ^ 2 + 2 * j + 2)).filter (fun (y : ℕ) => (y : ℝ) ∈ unitCell j) := by
          intro y hy
          have hcij : cellOf y = j := (Finset.mem_filter.mp hy).2
          have hfl := (Nat.floor_eq_iff (show 0 ≤ rootCoord (y : ℝ) by unfold rootCoord; positivity)).mp hcij
          have hlt : y < j ^ 2 + 2 * j + 2 := by
            have h1 : 4 * (y : ℝ) < ((j : ℝ) + 1) ^ 2 := by
              have h2 := hfl.2; unfold rootCoord at h2
              have hsq : (2 * Real.sqrt (y : ℝ)) ^ 2 < ((j : ℝ) + 1) ^ 2 := by nlinarith [Real.sqrt_nonneg (y : ℝ)]
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg y)] at hsq; linarith
            have h1nat : 4 * y < (j + 1) ^ 2 := by exact_mod_cast (by push_cast; linarith : 4 * (y : ℝ) < ((j : ℝ) + 1) ^ 2)
            nlinarith
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, ⟨Nat.cast_nonneg y, hfl.1, hfl.2⟩⟩
        split_ifs with hjmin
        · calc ∑ y ∈ S₁.filter (fun y => cellOf y = j), digammaWeight y * |opt.logRatio y|
              ≤ ∑ y ∈ S₁.filter (fun y => cellOf y = j), digammaWeight y * (K * (1 + ((j_min : ℝ) + 1) ^ 2) ^ 2) := by
                refine Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left ?_ (digammaWeight_pos y).le
                have hmem := (Finset.mem_filter.mp (hsub hy)).2
                have hy_le : (y : ℝ) ≤ ((j_min : ℝ) + 1) ^ 2 := by
                  have h1 : 4 * (y : ℝ) < ((j : ℝ) + 1) ^ 2 := by
                    have h2 := hmem.2.2; unfold rootCoord at h2
                    have hsq : (2 * Real.sqrt (y : ℝ)) ^ 2 < ((j : ℝ) + 1) ^ 2 := by nlinarith [Real.sqrt_nonneg (y : ℝ)]
                    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg y)] at hsq; linarith
                  have hjle : (j : ℝ) ≤ (j_min : ℝ) := by exact_mod_cast hjmin.le
                  nlinarith
                refine (hK_bound hA opt y).trans (mul_le_mul_of_nonneg_left ?_ hK_pos.le)
                exact pow_le_pow_left₀ (by positivity) (by linarith) 2
            _ = (∑ y ∈ S₁.filter (fun y => cellOf y = j), digammaWeight y) * (K * (1 + ((j_min : ℝ) + 1) ^ 2) ^ 2) :=
                (Finset.sum_mul _ _ _).symm
            _ ≤ 4 * (K * (1 + ((j_min : ℝ) + 1) ^ 2) ^ 2) :=
                mul_le_mul_of_nonneg_right ((Finset.sum_le_sum_of_subset_of_nonneg hsub
                  fun y _ _ => (digammaWeight_pos y).le).trans (digammaWeight_unitCell_sum_le j)) (by positivity)
            _ = 4 * K * (1 + ((j_min : ℝ) + 1) ^ 2) ^ 2 := by ring
        · push Not at hjmin
          have hj2 : 2 ≤ j := (le_max_left 2 _).trans hjmin
          have hlo : lam₀ ≤ ((j : ℝ) + 1 / 2) ^ 2 / 4 := by
            have h1 : 2 * Real.sqrt lam₀ ≤ (j : ℝ) := by
              have hceil : Nat.ceil (2 * Real.sqrt lam₀) ≤ j :=
                (Nat.le_add_right _ 1).trans ((le_max_right 2 _).trans hjmin)
              exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
            have hsq : (2 * Real.sqrt lam₀) ^ 2 ≤ ((j : ℝ) + 1 / 2) ^ 2 := by nlinarith [Real.sqrt_nonneg lam₀]
            rw [mul_pow, Real.sq_sqrt hlam] at hsq; linarith
          have hhi : ((j : ℝ) + 1 / 2) ^ 2 / 4 ≤ B := by
            have hjlt : j ≤ Nat.floor ((996 / 1000 : ℝ) * R) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hjR : (j : ℝ) ≤ (996 / 1000 : ℝ) * R :=
              (Nat.cast_le.mpr hjlt).trans (Nat.floor_le (by positivity))
            have hleR : (j : ℝ) + 1 / 2 ≤ R := by linarith
            have hsq : ((j : ℝ) + 1 / 2) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by positivity) hleR 2
            have hRsq : R ^ 2 = 4 * B := by dsimp [R]; rw [mul_pow, Real.sq_sqrt hB_pos.le]; ring
            linarith
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ =>
            mul_nonneg (digammaWeight_pos y).le (abs_nonneg _)).trans
            (unitCell_weighted_abs_logRatio_le hM hlam hA_pos opt (fun y => hM_dom hlam hA_pos opt y) hj2 hlo hhi)
      have htot_S1 : ∑ y ∈ S₁, digammaWeight y * |opt.logRatio y| ≤
          2 * R * (2 * Real.exp 4 * Real.log M + C_init) := by
        rw [← hfib]
        have hsum1 := Finset.sum_le_sum hcell_bd
        have hsum2 : ∑ j ∈ Finset.range J₁,
            (if j < j_min then 4 * K * (1 + ((j_min : ℝ) + 1) ^ 2) ^ 2 else 2 * Real.exp 4 * Real.log M) ≤
            C_init + (J₁ : ℝ) * (2 * Real.exp 4 * Real.log M) := by
          have hsplit : ∀ j : ℕ,
              (if j < j_min then 4 * K * (1 + ((j_min : ℝ) + 1) ^ 2) ^ 2 else 2 * Real.exp 4 * Real.log M) ≤
              (if j < j_min then 4 * K * (1 + ((j_min : ℝ) + 1) ^ 2) ^ 2 else 0) + 2 * Real.exp 4 * Real.log M := by
            have hlog_nn : 0 ≤ 2 * Real.exp 4 * Real.log M := by have := Real.log_pos hM; positivity
            intro j; split_ifs <;> linarith
          refine (Finset.sum_le_sum fun j _ => hsplit j).trans ?_
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hlow_sum : ∑ j ∈ Finset.range J₁,
              (if j < j_min then 4 * K * (1 + ((j_min : ℝ) + 1) ^ 2) ^ 2 else 0) ≤ C_init := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hcard : ((Finset.range J₁).filter (fun j => j < j_min)).card ≤ j_min := by
              have hsub : (Finset.range J₁).filter (fun j => j < j_min) ⊆ Finset.range j_min :=
                fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
              exact (Finset.card_le_card hsub).trans (by simp)
            have hc' : (((Finset.range J₁).filter (fun j => j < j_min)).card : ℝ) ≤ (j_min : ℝ) := by exact_mod_cast hcard
            dsimp [C_init]
            have hnn : 0 ≤ 4 * K * (1 + ((j_min : ℝ) + 1) ^ 2) ^ 2 := by positivity
            calc (((Finset.range J₁).filter (fun j => j < j_min)).card : ℝ) * (4 * K * (1 + ((j_min : ℝ) + 1) ^ 2) ^ 2)
                ≤ (j_min : ℝ) * (4 * K * (1 + ((j_min : ℝ) + 1) ^ 2) ^ 2) := mul_le_mul_of_nonneg_right hc' hnn
              _ = 4 * (j_min : ℝ) * K * (1 + ((j_min : ℝ) + 1) ^ 2) ^ 2 := by ring
          linarith
        have hJ1_le : (J₁ : ℝ) ≤ 2 * R := by
          dsimp [J₁]; push_cast
          have := Nat.floor_le (show 0 ≤ (996 / 1000 : ℝ) * R by positivity)
          linarith
        have hC_init_le : C_init ≤ 2 * R * C_init := by
          have : 0 ≤ C_init := by dsimp [C_init]; positivity
          exact le_mul_of_one_le_left this (by linarith)
        have hlogM_nn : 0 ≤ 2 * Real.exp 4 * Real.log M := by have := Real.log_pos hM; positivity
        have hJ1_mul : (J₁ : ℝ) * (2 * Real.exp 4 * Real.log M) ≤ (2 * R) * (2 * Real.exp 4 * Real.log M) :=
          mul_le_mul_of_nonneg_right hJ1_le hlogM_nn
        calc ∑ j ∈ Finset.range J₁, ∑ y ∈ S₁.filter (fun y => cellOf y = j), digammaWeight y * |opt.logRatio y|
            ≤ C_init + (J₁ : ℝ) * (2 * Real.exp 4 * Real.log M) := hsum1.trans hsum2
          _ ≤ 2 * R * C_init + (2 * R) * (2 * Real.exp 4 * Real.log M) := add_le_add hC_init_le hJ1_mul
          _ = 2 * R * (2 * Real.exp 4 * Real.log M + C_init) := by ring
      calc ∑ y ∈ S₁, |commutatorOp hρ opt χ₁ y * opt.logRatio y|
          ≤ (K_comm * 250 / R) * ∑ y ∈ S₁, digammaWeight y * |opt.logRatio y| := hle_exp
        _ ≤ (K_comm * 250 / R) * (2 * R * (2 * Real.exp 4 * Real.log M + C_init)) :=
            mul_le_mul_of_nonneg_left htot_S1 (by positivity)
        _ = 500 * K_comm * (2 * Real.exp 4 * Real.log M + C_init) := by field_simp [hR_pos.ne']; ring
    have htail1 := tail_weighted_quad_gauss_le (R₀ := (992 / 1000 : ℝ) * R) (by linarith)
      (δ₀ := (4 / 1000 : ℝ) * R) (by positivity)
    have hdom_fn : ∀ y : ℕ, (if y ∈ S₁ then (0 : ℝ) else |commutatorOp hρ opt χ₁ y * opt.logRatio y|) ≤
        (K_comm * 250 * K / R) *
          (if (992 / 1000 : ℝ) * R + (4 / 1000 : ℝ) * R ≤ rootCoord (y : ℝ) then
            digammaWeight y * (1 + (y : ℝ)) ^ 2 * Real.exp (-((rootCoord (y : ℝ) - (992 / 1000 : ℝ) * R) ^ 2) / 8)
          else 0) := by
      intro y
      by_cases hy : y ∈ S₁
      · simp only [hy, ↓reduceIte]
        split_ifs <;> [exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (digammaWeight_pos y).le (sq_nonneg _)) (Real.exp_pos _).le); rw [mul_zero]]
      · simp only [hy, ↓reduceIte]
        have hry_ge : (992 / 1000 : ℝ) * R + (4 / 1000 : ℝ) * R ≤ rootCoord (y : ℝ) := by
          have hnot : ¬ (rootCoord (y : ℝ) < (996 / 1000 : ℝ) * R) := fun h => hy (hmem_S1 y h)
          push Not at hnot; linarith
        simp only [hry_ge, ↓reduceIte]
        have hdist : rootCoord (y : ℝ) - (992 / 1000 : ℝ) * R ≤
            distToIcc (rootCoord (y : ℝ)) ((988 / 1000 : ℝ) * R) ((992 / 1000 : ℝ) * R) :=
          (le_max_right _ _).trans (le_max_right _ _)
        have hexp_le : Real.exp (-(distToIcc (rootCoord (y : ℝ)) ((988 / 1000 : ℝ) * R) ((992 / 1000 : ℝ) * R) ^ 2) / 8) ≤
            Real.exp (-((rootCoord (y : ℝ) - (992 / 1000 : ℝ) * R) ^ 2) / 8) := by
          apply Real.exp_le_exp.mpr
          have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ rootCoord (y : ℝ) - (992 / 1000 : ℝ) * R) hdist 2
          linarith
        have h1 := hpt1 y; have h2 := hK_bound hA opt y
        have ha := mul_le_mul_of_nonneg_left h2 (mul_nonneg (by positivity : 0 ≤ K_comm * 250 / R) (digammaWeight_pos y).le)
        have h3 := mul_le_mul ha hexp_le (Real.exp_pos _).le
          (mul_nonneg (mul_nonneg (by positivity) (digammaWeight_pos y).le) (by positivity))
        exact (h1.trans h3).trans_eq (by ring)
    have hs_tail : Summable (fun y : ℕ => if y ∈ S₁ then (0 : ℝ) else |commutatorOp hρ opt χ₁ y * opt.logRatio y|) :=
      Summable.of_nonneg_of_le (fun y => by split_ifs <;> [exact le_rfl; exact abs_nonneg _]) hdom_fn (htail1.1.mul_left _)
    have htail1_bd : ∑' y : ℕ, (if y ∈ S₁ then (0 : ℝ) else |commutatorOp hρ opt χ₁ y * opt.logRatio y|) ≤ C_tail1 := by
      calc ∑' y : ℕ, (if y ∈ S₁ then (0 : ℝ) else |commutatorOp hρ opt χ₁ y * opt.logRatio y|)
          ≤ (K_comm * 250 * K / R) * (100000000 * ((992 / 1000 : ℝ) * R) ^ 4 * Real.exp (-(((4 / 1000 : ℝ) * R) ^ 2) / 16)) := by
            have h1 := hs_tail.tsum_le_tsum hdom_fn (htail1.1.mul_left _)
            rw [tsum_mul_left] at h1
            exact h1.trans (mul_le_mul_of_nonneg_left htail1.2 (by positivity))
        _ ≤ C_tail1 := by
            dsimp [C_tail1]
            have h992 : ((992 / 1000 : ℝ) * R) ^ 4 ≤ R ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
            have hdiv : R ^ 4 / R ≤ R ^ 4 := div_le_self (by positivity) (by linarith)
            have hexp_eq : -(((4 / 1000 : ℝ) * R) ^ 2) / 16 = -((1 / 1000000 : ℝ) * R ^ 2) := by ring
            rw [hexp_eq]
            have hp4 := pow4_mul_exp_neg_sq_le (c := 1 / 1000000) (r := R) (by norm_num)
            have h1 : (K_comm * 250 * K / R) * (100000000 * ((992 / 1000 : ℝ) * R) ^ 4 * Real.exp (-((1 / 1000000 : ℝ) * R ^ 2))) ≤
                (K_comm * 250 * K * 100000000) * ((R ^ 4 / R) * Real.exp (-((1 / 1000000 : ℝ) * R ^ 2))) := by
              have ha : (K_comm * 250 * K / R) * (100000000 * ((992 / 1000 : ℝ) * R) ^ 4 * Real.exp (-((1 / 1000000 : ℝ) * R ^ 2))) ≤
                  (K_comm * 250 * K / R) * (100000000 * R ^ 4 * Real.exp (-((1 / 1000000 : ℝ) * R ^ 2))) := by gcongr
              refine ha.trans_eq ?_; ring
            exact h1.trans (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le).trans hp4) (by positivity))
    set g1 : ℕ → ℝ := fun y => commutatorOp hρ opt χ₁ y * opt.logRatio y
    have hs_fin : Summable (fun y : ℕ => if y ∈ S₁ then |g1 y| else 0) :=
      summable_of_ne_finset_zero (s := S₁) fun y hy => by simp [hy]
    have hs_abs : Summable (fun y : ℕ => |g1 y|) :=
      (hs_fin.add hs_tail).congr fun y => by by_cases hy : y ∈ S₁ <;> simp [hy, g1]
    have hnorm' : |∑' y : ℕ, g1 y| ≤ ∑' y : ℕ, |g1 y| := by
      have hs_norm : Summable (fun y : ℕ => ‖g1 y‖) := by simpa [Real.norm_eq_abs] using hs_abs
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_norm
    have htsum_split : ∑' y : ℕ, |g1 y| =
        (∑ y ∈ S₁, |g1 y|) + (∑' y : ℕ, if y ∈ S₁ then (0 : ℝ) else |g1 y|) := by
      have hfin_eq : ∑' y : ℕ, (if y ∈ S₁ then |g1 y| else 0) = ∑ y ∈ S₁, |g1 y| := by
        rw [tsum_eq_sum (s := S₁) fun y hy => if_neg hy]
        exact Finset.sum_congr rfl fun y hy => if_pos hy
      rw [← hfin_eq, ← Summable.tsum_add hs_fin hs_tail]
      exact tsum_congr fun y => by by_cases hy : y ∈ S₁ <;> simp [hy, g1]
    exact hnorm'.trans (htsum_split.le.trans (add_le_add hbulk1 htail1_bd))
  have hsym1_le : ∑' y : ℕ, χ₁ (y : ℝ) * symKL (opt.rescaledQ y) (digammaWeight y) ≤ C₁ := by
    have hneg : -(∑' y : ℕ, commutatorOp hρ opt χ₁ y * opt.logRatio y) ≤
        |∑' y : ℕ, commutatorOp hρ opt χ₁ y * opt.logRatio y| := neg_le_abs _
    dsimp [C₁]; linarith [hcomm1.2.2]
  constructor
  · have hle1 : ∑ y ∈ Finset.Icc 0 (Nat.floor ((1 / 100 : ℝ) * B)),
        symKL (opt.rescaledQ y) (digammaWeight y) =
        ∑ y ∈ Finset.Icc 0 (Nat.floor ((1 / 100 : ℝ) * B)),
          χ₁ (y : ℝ) * symKL (opt.rescaledQ y) (digammaWeight y) := by
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy_le : (y : ℝ) ≤ (1 / 100 : ℝ) * B :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hy).2).trans (Nat.floor_le (by positivity))
      have hχ1 : χ₁ (y : ℝ) = 1 := by
        apply rampCutoff_eq_one (by norm_num)
        rw [div_le_iff₀ hR_pos]; unfold rootCoord; dsimp [R]
        have hsqrt : Real.sqrt (y : ℝ) ≤ (1 / 10 : ℝ) * Real.sqrt B := by
          have h1 : Real.sqrt ((1 / 100 : ℝ) * B) = (1 / 10 : ℝ) * Real.sqrt B := by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt (1 / 100 : ℝ) = 1 / 10 by
              rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          rw [← h1]; exact Real.sqrt_le_sqrt hy_le
        linarith
      rw [hχ1, one_mul]
    rw [hle1]
    exact (Summable.sum_le_tsum _ (fun (y : ℕ) _ =>
      mul_nonneg (hχ₁_bd (y : ℝ)).1 (symKL_nonneg (opt.rescaledQ_pos hlam hA_pos y) (digammaWeight_pos y))) hcomm1.1).trans hsym1_le
  · let I_mid : Finset ℕ := (Finset.range (Nat.floor B + 1)).filter (fun (y : ℕ) => rootCoord (y : ℝ) ≤ (988 / 1000 : ℝ) * R)
    have hsym_mid : ∑ y ∈ I_mid, symKL (opt.rescaledQ y) (digammaWeight y) ≤ C₁ := by
      have heq : ∑ y ∈ I_mid, symKL (opt.rescaledQ y) (digammaWeight y) =
          ∑ y ∈ I_mid, χ₁ (y : ℝ) * symKL (opt.rescaledQ y) (digammaWeight y) := by
        refine Finset.sum_congr rfl fun y hy => ?_
        have h1 : χ₁ (y : ℝ) = 1 := rampCutoff_eq_one (by norm_num) ((div_le_iff₀ hR_pos).mpr (Finset.mem_filter.mp hy).2)
        rw [h1, one_mul]
      rw [heq]
      exact (Summable.sum_le_tsum _ (fun (y : ℕ) _ =>
        mul_nonneg (hχ₁_bd (y : ℝ)).1 (symKL_nonneg (opt.rescaledQ_pos hlam hA_pos y) (digammaWeight_pos y))) hcomm1.1).trans hsym1_le
    have hq_sum : ∑ y ∈ I_mid, digammaWeight y ≤ 8 * R := by
      let cellOf : ℕ → ℕ := fun y => Nat.floor (rootCoord (y : ℝ))
      let Jm : ℕ := Nat.floor ((988 / 1000 : ℝ) * R) + 1
      have hfib := Finset.sum_fiberwise_of_maps_to (s := I_mid) (t := Finset.range Jm) (g := cellOf)
        (fun y hy => Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (Finset.mem_filter.mp hy).2)))
        (f := digammaWeight)
      rw [← hfib]
      have hcell4 : ∀ j ∈ Finset.range Jm, ∑ y ∈ I_mid.filter (fun y => cellOf y = j), digammaWeight y ≤ 4 := by
        intro j _
        have hsub : I_mid.filter (fun y => cellOf y = j) ⊆
            (Finset.range (j ^ 2 + 2 * j + 2)).filter (fun (y : ℕ) => (y : ℝ) ∈ unitCell j) := by
          intro y hy
          have hcij : cellOf y = j := (Finset.mem_filter.mp hy).2
          have hfl := (Nat.floor_eq_iff (show 0 ≤ rootCoord (y : ℝ) by unfold rootCoord; positivity)).mp hcij
          have hlt : y < j ^ 2 + 2 * j + 2 := by
            have h1 : 4 * (y : ℝ) < ((j : ℝ) + 1) ^ 2 := by
              have h2 := hfl.2; unfold rootCoord at h2
              have hsq : (2 * Real.sqrt (y : ℝ)) ^ 2 < ((j : ℝ) + 1) ^ 2 := by nlinarith [Real.sqrt_nonneg (y : ℝ)]
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg y)] at hsq; linarith
            have h1nat : 4 * y < (j + 1) ^ 2 := by exact_mod_cast (by push_cast; linarith : 4 * (y : ℝ) < ((j : ℝ) + 1) ^ 2)
            nlinarith
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, ⟨Nat.cast_nonneg y, hfl.1, hfl.2⟩⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => (digammaWeight_pos y).le).trans
          (digammaWeight_unitCell_sum_le j)
      calc ∑ j ∈ Finset.range Jm, ∑ y ∈ I_mid.filter (fun y => cellOf y = j), digammaWeight y
          ≤ ∑ _j ∈ Finset.range Jm, (4 : ℝ) := Finset.sum_le_sum hcell4
        _ = (Jm : ℝ) * 4 := by simp
        _ ≤ 8 * R := by
            dsimp [Jm]; push_cast
            have := Nat.floor_le (show 0 ≤ (988 / 1000 : ℝ) * R by positivity)
            linarith
    have hcs := weighted_abs_logRatio_sum_le_of_symKL hlam hA_pos hC₁_pos.le opt I_mid hsym_mid
    have hrtR : 1 ≤ Real.sqrt R := by rw [Real.le_sqrt zero_le_one hR_pos.le]; linarith
    have h1 : Real.sqrt (2 * C₁ * ∑ y ∈ I_mid, digammaWeight y) ≤ Real.sqrt (16 * C₁) * Real.sqrt R := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    dsimp [C₁']
    dsimp only [I_mid] at hcs h1
    nlinarith

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
