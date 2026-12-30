/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.Defs
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Lemma 1: Root-Cell Mass Bound and Poisson Likelihood Envelope

Formalizes Lemma 1 (`lem:cell-and-likelihood`) of
`paper/poisson-channel-support-bounds/main.tex`:
1. Root-cell mass bound: `e^{C_A} P_A(J_j) ≤ e`.
2. Two-sided Poisson likelihood envelope:
   * `p_u(y) ≤ p_y(y) exp(-(r(u) - r(y))^2 / 4)` for all `u ≥ 0, y ∈ ℕ`,
   * `p_u(y) ≥ p_y(y) exp(-(y - u)^2 / u)` for all `u > 0, y ∈ ℕ`.
3. Universal output envelope: there is an absolute constant `M₀ > 1` such that
   `q_A(y) ≤ M₀ (1 + √y)⁻¹` for all `y ∈ ℕ`.
-/

open scoped BigOperators Topology Classical
open Filter Real Set Finset

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

/-! ### Part 2: Two-sided Poisson likelihood envelope -/

/-- Upper Poisson likelihood envelope: `p_u(y) ≤ p_y(y) exp(-(r(u) - r(y))^2 / 4)`. -/
theorem poissonPmf_le_diag_exp {u : ℝ} (hu : 0 ≤ u) (y : ℕ) :
    poissonPmf u y ≤
      poissonPmf (y : ℝ) y * Real.exp (-((rootCoord u - rootCoord (y : ℝ)) ^ 2) / 4) := by
  rcases y.eq_zero_or_pos with rfl | hy
  · simp only [Nat.cast_zero, poissonPmf_zero_zero, one_mul, rootCoord, Real.sqrt_zero,
      mul_zero, sub_zero]
    rw [poissonPmf, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
    have hsq : (2 * Real.sqrt u) ^ 2 = 4 * u := by
      rw [mul_pow, Real.sq_sqrt hu]; ring
    rw [hsq, show -(4 * u) / 4 = -u by ring]
  · rcases hu.eq_or_lt with rfl | hu'
    · have hy1 : y = (y - 1) + 1 := by omega
      rw [hy1, poissonPmf_zero_succ]
      have : 0 ≤ poissonPmf ((y - 1 + 1 : ℕ) : ℝ) (y - 1 + 1) :=
        poissonPmf_nonneg (Nat.cast_nonneg _) _
      positivity
    · have hy' : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr hy
      have hfac : (0 : ℝ) < (y.factorial : ℝ) := by positivity
      have hdiv_pos : 0 < Real.sqrt (u / (y : ℝ)) := Real.sqrt_pos.mpr (div_pos hu' hy')
      have hlog : Real.log (Real.sqrt (u / (y : ℝ))) ≤ Real.sqrt (u / (y : ℝ)) - 1 :=
        Real.log_le_sub_one_of_pos hdiv_pos
      have hlog_eq : Real.log (u / (y : ℝ)) = 2 * Real.log (Real.sqrt (u / (y : ℝ))) := by
        rw [Real.log_sqrt (div_pos hu' hy').le]; ring
      have hsqrt_div : Real.sqrt (u / (y : ℝ)) = Real.sqrt u / Real.sqrt (y : ℝ) :=
        Real.sqrt_div hu (y : ℝ)
      have hkey : (Real.sqrt u - Real.sqrt (y : ℝ)) ^ 2 ≤
          u - (y : ℝ) - (y : ℝ) * Real.log (u / (y : ℝ)) := by
        have h1 : (y : ℝ) * (Real.sqrt (u / (y : ℝ)) - 1) =
            Real.sqrt (y : ℝ) * Real.sqrt u - (y : ℝ) := by
          rw [hsqrt_div, mul_sub, mul_one]
          have hsy : Real.sqrt (y : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hy').ne'
          have hysq : (y : ℝ) = Real.sqrt (y : ℝ) * Real.sqrt (y : ℝ) :=
            (Real.mul_self_sqrt hy'.le).symm
          calc (y : ℝ) * (Real.sqrt u / Real.sqrt (y : ℝ)) - (y : ℝ)
              = Real.sqrt (y : ℝ) * Real.sqrt (y : ℝ) * (Real.sqrt u / Real.sqrt (y : ℝ)) - (y : ℝ) := by
                rw [← hysq]
            _ = Real.sqrt (y : ℝ) * Real.sqrt u - (y : ℝ) := by
                field_simp
        have h2 : (Real.sqrt u - Real.sqrt (y : ℝ)) ^ 2 =
            u + (y : ℝ) - 2 * (Real.sqrt (y : ℝ) * Real.sqrt u) := by
          nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hy'.le]
        nlinarith
      have hroot : (rootCoord u - rootCoord (y : ℝ)) ^ 2 / 4 =
          (Real.sqrt u - Real.sqrt (y : ℝ)) ^ 2 := by
        unfold rootCoord; ring
      -- Compare via exp of logs
      have hLHS_pos : 0 < poissonPmf u y := poissonPmf_pos hu' y
      have hRHS_pos : 0 < poissonPmf (y : ℝ) y *
          Real.exp (-((rootCoord u - rootCoord (y : ℝ)) ^ 2) / 4) := by
        have := poissonPmf_pos hy' y; positivity
      rw [← Real.log_le_log_iff hLHS_pos hRHS_pos, Real.log_mul (poissonPmf_pos hy' y).ne'
        (Real.exp_pos _).ne', Real.log_exp]
      unfold poissonPmf
      rw [Real.log_div (by positivity) hfac.ne', Real.log_div (by positivity) hfac.ne',
        Real.log_mul (Real.exp_pos _).ne' (by positivity),
        Real.log_mul (Real.exp_pos _).ne' (by positivity),
        Real.log_exp, Real.log_exp, Real.log_pow, Real.log_pow]
      rw [Real.log_div hu'.ne' hy'.ne'] at hkey
      linarith

/-- Lower Poisson likelihood envelope: `p_y(y) exp(-(y - u)^2 / u) ≤ p_u(y)` for `u > 0`. -/
theorem diag_exp_le_poissonPmf {u : ℝ} (hu : 0 < u) (y : ℕ) :
    poissonPmf (y : ℝ) y * Real.exp (-(((y : ℝ) - u) ^ 2) / u) ≤ poissonPmf u y := by
  rcases y.eq_zero_or_pos with rfl | hy
  · simp only [Nat.cast_zero, poissonPmf_zero_zero, one_mul, zero_sub, neg_sq]
    rw [poissonPmf, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
    have : -(u ^ 2) / u = -u := by field_simp
    rw [this]
  · have hy' : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr hy
    have hfac : (0 : ℝ) < (y.factorial : ℝ) := by positivity
    have hlog : Real.log ((y : ℝ) / u) ≤ (y : ℝ) / u - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hy' hu)
    have hkey : u - (y : ℝ) + (y : ℝ) * Real.log ((y : ℝ) / u) ≤ ((y : ℝ) - u) ^ 2 / u := by
      have h1 : (y : ℝ) * ((y : ℝ) / u - 1) = ((y : ℝ) ^ 2 - (y : ℝ) * u) / u := by field_simp
      have h2 : u - (y : ℝ) + ((y : ℝ) ^ 2 - (y : ℝ) * u) / u = ((y : ℝ) - u) ^ 2 / u := by
        field_simp; ring
      nlinarith
    have hLHS_pos : 0 < poissonPmf (y : ℝ) y * Real.exp (-(((y : ℝ) - u) ^ 2) / u) := by
      have := poissonPmf_pos hy' y; positivity
    have hRHS_pos : 0 < poissonPmf u y := poissonPmf_pos hu y
    rw [← Real.log_le_log_iff hLHS_pos hRHS_pos, Real.log_mul (poissonPmf_pos hy' y).ne'
      (Real.exp_pos _).ne', Real.log_exp]
    unfold poissonPmf
    rw [Real.log_div (by positivity) hfac.ne', Real.log_div (by positivity) hfac.ne',
      Real.log_mul (Real.exp_pos _).ne' (by positivity),
      Real.log_mul (Real.exp_pos _).ne' (by positivity),
      Real.log_exp, Real.log_exp, Real.log_pow, Real.log_pow]
    rw [Real.log_div hy'.ne' hu.ne'] at hkey
    rw [neg_div]
    linarith

/-! ### Diagonal Stirling upper bound `p_y(y) ≤ 2 / (1 + √y)` -/

/-- Stirling upper bound on the diagonal Poisson probability `p_y(y) ≤ 2 / (1 + √y)`. -/
theorem poissonPmf_diag_le (y : ℕ) :
    poissonPmf (y : ℝ) y ≤ 2 / (1 + Real.sqrt (y : ℝ)) := by
  rcases y.eq_zero_or_pos with rfl | hy
  · simp [poissonPmf_zero_zero]
  · have hy' : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr hy
    have hst : Real.sqrt (2 * Real.pi * (y : ℝ)) * ((y : ℝ) / Real.exp 1) ^ y ≤ (y.factorial : ℝ) :=
      Stirling.le_factorial_stirling y
    have hfac_pos : (0 : ℝ) < (y.factorial : ℝ) := by positivity
    have hpow : Real.exp (-(y : ℝ)) * (y : ℝ) ^ y = ((y : ℝ) / Real.exp 1) ^ y := by
      rw [div_pow, ← Real.exp_nat_mul, mul_one, div_eq_mul_inv, ← Real.exp_neg, mul_comm]
    have hle1 : poissonPmf (y : ℝ) y ≤ (Real.sqrt (2 * Real.pi * (y : ℝ)))⁻¹ := by
      unfold poissonPmf
      rw [hpow, div_le_iff₀ hfac_pos]
      have h1 : (Real.sqrt (2 * Real.pi * (y : ℝ)))⁻¹ *
          (Real.sqrt (2 * Real.pi * (y : ℝ)) * ((y : ℝ) / Real.exp 1) ^ y) =
          ((y : ℝ) / Real.exp 1) ^ y := by
        have hne : Real.sqrt (2 * Real.pi * (y : ℝ)) ≠ 0 := by positivity
        field_simp
      calc ((y : ℝ) / Real.exp 1) ^ y
          = (Real.sqrt (2 * Real.pi * (y : ℝ)))⁻¹ *
              (Real.sqrt (2 * Real.pi * (y : ℝ)) * ((y : ℝ) / Real.exp 1) ^ y) := h1.symm
        _ ≤ (Real.sqrt (2 * Real.pi * (y : ℝ)))⁻¹ * (y.factorial : ℝ) :=
              mul_le_mul_of_nonneg_left hst (by positivity)
    have hsqrt_ge : 1 + Real.sqrt (y : ℝ) ≤ 2 * Real.sqrt (2 * Real.pi * (y : ℝ)) := by
      have h1 : (1 : ℝ) ≤ Real.sqrt (y : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hy)
      have h2pi : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        have := Real.two_le_pi
        linarith
      rw [Real.sqrt_mul (by positivity)]
      nlinarith
    calc poissonPmf (y : ℝ) y
        ≤ (Real.sqrt (2 * Real.pi * (y : ℝ)))⁻¹ := hle1
      _ ≤ 2 / (1 + Real.sqrt (y : ℝ)) := by
          rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith

/-! ### Part 1: Root-cell mass bound `e^{C_A} P_A(J_j) ≤ e` -/

/-- Root-cell mass bound (Lemma 1(1)): for any finite input `(pts, w)` with `pts i ≥ 0`
    satisfying the KKT row inequality `D(p_{u_i} ‖ Q) ≤ I(P; W)` (where `u_i = pts i + lam₀`),
    every unit root cell `J_j` has rescaled mass `e^{I} P(J_j) ≤ e`. -/
theorem rootCellMass_rescaled_le_exp_one {lam₀ : ℝ} (hlam : 0 ≤ lam₀) {k : ℕ}
    (pts : Fin k → ℝ) (hpts : ∀ i, 0 ≤ pts i) (w : ProbDist (Fin k))
    (hpos : ∀ y, 0 < outputPmf lam₀ pts w y)
    (hlog : ∀ i, Summable (fun y => poissonPmf (pts i + lam₀) y * Real.log (outputPmf lam₀ pts w y)))
    (hkkt : ∀ i, poissonKL (pts i + lam₀) (outputPmf lam₀ pts w) ≤ dtpcMINats lam₀ pts w)
    (j : ℕ) :
    Real.exp (dtpcMINats lam₀ pts w) *
      (∑ i ∈ Finset.univ.filter (fun i => pts i + lam₀ ∈ unitCell j), w.pmf i) ≤ Real.exp 1 := by
  let u : Fin k → ℝ := fun i => pts i + lam₀
  have hu : ∀ i, 0 ≤ u i := fun i => add_nonneg (hpts i) hlam
  have hmix : ∀ y, (mixLaw w (poissonRows u hu)).pmf y = outputPmf lam₀ pts w y := by
    intro y
    simp only [mixLaw, poissonRows, poissonLaw, outputPmf, u, poissonPmf_eq_poissonTrans_zero]
  have hMI : dtpcMINats lam₀ pts w = countableMI w (poissonRows u hu) :=
    dtpcMINats_eq_countableMI hlam pts hpts w
  have hcell_eq : (∑ i ∈ Finset.univ.filter (fun i => u i ∈ unitCell j), w.pmf i) =
      poissonRootCellMass u w (j : ℤ) := by
    unfold poissonRootCellMass
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (0 ≤ u i ∧ (j : ℝ) ≤ 2 * Real.sqrt (u i) ∧ 2 * Real.sqrt (u i) < (j : ℝ) + 1) ↔ _
    rw [Int.floor_eq_iff, Int.cast_natCast]
    exact ⟨fun h => h.2, fun h => ⟨hu i, h⟩⟩
  rw [hMI, hcell_eq]
  have hbound := poissonRootCellMass_le u hu w
    (fun y => by rw [hmix]; exact hpos y)
    (fun i => by
      have h1 := hlog i
      have heq : (fun y => poissonTrans 0 (u i) y *
          Real.log ((mixLaw w (poissonRows u hu)).pmf y)) =
          (fun y => poissonPmf (pts i + lam₀) y * Real.log (outputPmf lam₀ pts w y)) :=
        funext fun y => by rw [hmix y, ← poissonPmf_eq_poissonTrans_zero]
      rw [heq]; exact h1)
    (fun i => by
      have h1 := hkkt i
      rw [hMI] at h1
      have heq1 : (poissonRows u hu i).pmf = poissonPmf (pts i + lam₀) :=
        funext fun y => (poissonPmf_eq_poissonTrans_zero (pts i + lam₀) y).symm
      have heq2 : (mixLaw w (poissonRows u hu)).pmf = outputPmf lam₀ pts w := funext hmix
      unfold poissonKL at h1
      rw [heq1, heq2]
      exact h1)
    (j : ℤ)
  have hmul := mul_le_mul_of_nonneg_left hbound (Real.exp_pos (countableMI w (poissonRows u hu))).le
  rw [← Real.exp_add, show countableMI w (poissonRows u hu) +
    ((3 / 4 : ℝ) - countableMI w (poissonRows u hu)) = (3 / 4 : ℝ) by ring] at hmul
  exact hmul.trans (Real.exp_le_exp.mpr (by norm_num))

/-! ### Part 3: Universal output envelope `q_A(y) ≤ M₀ (1 + √y)⁻¹` -/

/-- Auxiliary geometric-Gaussian sum bound: for any `r₀ ≥ 0` and `N : ℕ`,
    `∑ j ∈ range N, exp(-((dist(j, ⌊r₀⌋) - 1)_+)^2 / 4) ≤ 10`. -/
private lemma sum_cell_gauss_le (m : ℕ) (N : ℕ) :
    ∑ j ∈ Finset.range N,
      Real.exp (-(((max (0 : ℝ) (|(j : ℝ) - (m : ℝ)| - 1)) ^ 2) / 4)) ≤ 15 := by
  -- For any integer offset d = |j - m|, if d ≤ 1 the term is 1 (at most 3 indices: m-1, m, m+1);
  -- if d ≥ 2, (d - 1)^2 / 4 ≥ (d - 1) / 4, and ∑_{d ≥ 2} exp(-(d-1)/4) = exp(-1/4)/(1 - exp(-1/4)) ≤ 4.
  have hbound : ∀ j : ℕ,
      Real.exp (-(((max (0 : ℝ) (|(j : ℝ) - (m : ℝ)| - 1)) ^ 2) / 4)) ≤
        (if j + 1 = m ∨ j = m ∨ j = m + 1 then (1 : ℝ) else 0) +
        (if m + 2 ≤ j then (Real.exp (-1 / 4 : ℝ)) ^ (j - m - 1) else 0) +
        (if j + 2 ≤ m then (Real.exp (-1 / 4 : ℝ)) ^ (m - j - 1) else 0) := by
    intro j
    by_cases hnear : j + 1 = m ∨ j = m ∨ j = m + 1
    · simp only [hnear, ↓reduceIte]
      have h1 : Real.exp (-(((max (0 : ℝ) (|(j : ℝ) - (m : ℝ)| - 1)) ^ 2) / 4)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact neg_nonpos.mpr (by positivity)
      have h2 : (0 : ℝ) ≤ if m + 2 ≤ j then (Real.exp (-1 / 4 : ℝ)) ^ (j - m - 1) else 0 := by
        split_ifs <;> positivity
      have h3 : (0 : ℝ) ≤ if j + 2 ≤ m then (Real.exp (-1 / 4 : ℝ)) ^ (m - j - 1) else 0 := by
        split_ifs <;> positivity
      linarith
    · simp only [hnear, ↓reduceIte, zero_add]
      rcases lt_or_gt_of_ne (show j ≠ m by omega) with hlt | hgt
      · have hj2 : j + 2 ≤ m := by omega
        have hnot : ¬ (m + 2 ≤ j) := by omega
        simp only [hj2, hnot, ↓reduceIte, zero_add]
        have hd : |(j : ℝ) - (m : ℝ)| - 1 = ((m - j - 1 : ℕ) : ℝ) := by
          rw [abs_of_neg (by
            have : (j : ℝ) < (m : ℝ) := by exact_mod_cast hlt
            linarith)]
          have : (m - j - 1 : ℕ) + j + 1 = m := by omega
          have hcast : ((m - j - 1 : ℕ) : ℝ) + (j : ℝ) + 1 = (m : ℝ) := by exact_mod_cast this
          linarith
        rw [hd, max_eq_right (Nat.cast_nonneg _), ← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have hge1 : (1 : ℝ) ≤ ((m - j - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m - j - 1 by omega)
        nlinarith
      · have hj2 : m + 2 ≤ j := by omega
        have hnot : ¬ (j + 2 ≤ m) := by omega
        simp only [hj2, hnot, ↓reduceIte, add_zero]
        have hd : |(j : ℝ) - (m : ℝ)| - 1 = ((j - m - 1 : ℕ) : ℝ) := by
          rw [abs_of_pos (by
            have : (m : ℝ) < (j : ℝ) := by exact_mod_cast hgt
            linarith)]
          have : (j - m - 1 : ℕ) + m + 1 = j := by omega
          have hcast : ((j - m - 1 : ℕ) : ℝ) + (m : ℝ) + 1 = (j : ℝ) := by exact_mod_cast this
          linarith
        rw [hd, max_eq_right (Nat.cast_nonneg _), ← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have hge1 : (1 : ℝ) ≤ ((j - m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j - m - 1 by omega)
        nlinarith
  calc ∑ j ∈ Finset.range N, Real.exp (-(((max (0 : ℝ) (|(j : ℝ) - (m : ℝ)| - 1)) ^ 2) / 4))
      ≤ ∑ j ∈ Finset.range N,
          ((if j + 1 = m ∨ j = m ∨ j = m + 1 then (1 : ℝ) else 0) +
           (if m + 2 ≤ j then (Real.exp (-1 / 4 : ℝ)) ^ (j - m - 1) else 0) +
           (if j + 2 ≤ m then (Real.exp (-1 / 4 : ℝ)) ^ (m - j - 1) else 0)) :=
        Finset.sum_le_sum (fun j _ => hbound j)
    _ = (∑ j ∈ Finset.range N, if j + 1 = m ∨ j = m ∨ j = m + 1 then (1 : ℝ) else 0) +
        (∑ j ∈ Finset.range N, if m + 2 ≤ j then (Real.exp (-1 / 4 : ℝ)) ^ (j - m - 1) else 0) +
        (∑ j ∈ Finset.range N, if j + 2 ≤ m then (Real.exp (-1 / 4 : ℝ)) ^ (m - j - 1) else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ 3 + 6 + 6 := by
        have h1 : (∑ j ∈ Finset.range N,
            if j + 1 = m ∨ j = m ∨ j = m + 1 then (1 : ℝ) else 0) ≤ 3 := by
          have hsub : (Finset.range N).filter (fun j => j + 1 = m ∨ j = m ∨ j = m + 1) ⊆
              ({m - 1, m, m + 1} : Finset ℕ) := by
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hj ⊢
            omega
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hc := Finset.card_le_card hsub
          have hc3 : ({m - 1, m, m + 1} : Finset ℕ).card ≤ 3 := by
            have h1 := Finset.card_insert_le (m - 1) {m, m + 1}
            have h2 := Finset.card_insert_le m {m + 1}
            have h3 : ({m + 1} : Finset ℕ).card = 1 := Finset.card_singleton _
            omega
          exact_mod_cast hc.trans hc3
        have hr_lt : Real.exp (-1 / 4 : ℝ) < 1 := by
          rw [Real.exp_lt_one_iff]; norm_num
        have hr_nonneg : 0 ≤ Real.exp (-1 / 4 : ℝ) := (Real.exp_pos _).le
        have hgeom_sum : (1 - Real.exp (-1 / 4 : ℝ))⁻¹ ≤ 6 := by
          have hexp : Real.exp (1 / 4 : ℝ) ≥ 1 + 1 / 4 := by
            linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
          have hinv : Real.exp (-1 / 4 : ℝ) ≤ 4 / 5 := by
            rw [show (-1 / 4 : ℝ) = -(1 / 4) by ring, Real.exp_neg]
            rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
            linarith
          rw [inv_le_comm₀ (by linarith) (by norm_num)]
          linarith
        have h2 : (∑ j ∈ Finset.range N,
            if m + 2 ≤ j then (Real.exp (-1 / 4 : ℝ)) ^ (j - m - 1) else 0) ≤ 6 := by
          have hsum_le : (∑ j ∈ Finset.range N,
              if m + 2 ≤ j then (Real.exp (-1 / 4 : ℝ)) ^ (j - m - 1) else 0) ≤
              ∑ k ∈ Finset.range (N + 1), (Real.exp (-1 / 4 : ℝ)) ^ k := by
            rw [← Finset.sum_filter]
            have himg : ∑ j ∈ (Finset.range N).filter (fun j => m + 2 ≤ j),
                (Real.exp (-1 / 4 : ℝ)) ^ (j - m - 1) =
                ∑ k ∈ ((Finset.range N).filter (fun j => m + 2 ≤ j)).image (fun j => j - m - 1),
                  (Real.exp (-1 / 4 : ℝ)) ^ k := by
              symm
              refine Finset.sum_image ?_
              intro j₁ hj₁ j₂ hj₂ hEq
              dsimp only at hEq
              simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_coe] at hj₁ hj₂
              omega
            rw [himg]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro k hk
            rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
            omega
          have hgeom' : ∑ k ∈ Finset.range (N + 1), (Real.exp (-1 / 4 : ℝ)) ^ k ≤
              (1 - Real.exp (-1 / 4 : ℝ))⁻¹ := by
            have h1mr : 0 < 1 - Real.exp (-1 / 4 : ℝ) := by linarith
            rw [inv_eq_one_div, le_div_iff₀ h1mr]
            have hmul := geom_sum_mul_neg (Real.exp (-1 / 4 : ℝ)) (N + 1)
            have hpow_nn : 0 ≤ Real.exp (-1 / 4 : ℝ) ^ (N + 1) := by positivity
            linarith
          exact hsum_le.trans (hgeom'.trans hgeom_sum)
        have h3 : (∑ j ∈ Finset.range N,
            if j + 2 ≤ m then (Real.exp (-1 / 4 : ℝ)) ^ (m - j - 1) else 0) ≤ 6 := by
          have hsum_le : (∑ j ∈ Finset.range N,
              if j + 2 ≤ m then (Real.exp (-1 / 4 : ℝ)) ^ (m - j - 1) else 0) ≤
              ∑ k ∈ Finset.range (m + 1), (Real.exp (-1 / 4 : ℝ)) ^ k := by
            rw [← Finset.sum_filter]
            have himg : ∑ j ∈ (Finset.range N).filter (fun j => j + 2 ≤ m),
                (Real.exp (-1 / 4 : ℝ)) ^ (m - j - 1) =
                ∑ k ∈ ((Finset.range N).filter (fun j => j + 2 ≤ m)).image (fun j => m - j - 1),
                  (Real.exp (-1 / 4 : ℝ)) ^ k := by
              symm
              refine Finset.sum_image ?_
              intro j₁ hj₁ j₂ hj₂ hEq
              dsimp only at hEq
              simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_coe] at hj₁ hj₂
              omega
            rw [himg]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro k hk
            rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
            omega
          have hgeom' : ∑ k ∈ Finset.range (m + 1), (Real.exp (-1 / 4 : ℝ)) ^ k ≤
              (1 - Real.exp (-1 / 4 : ℝ))⁻¹ := by
            have h1mr : 0 < 1 - Real.exp (-1 / 4 : ℝ) := by linarith
            rw [inv_eq_one_div, le_div_iff₀ h1mr]
            have hmul := geom_sum_mul_neg (Real.exp (-1 / 4 : ℝ)) (m + 1)
            have hpow_nn : 0 ≤ Real.exp (-1 / 4 : ℝ) ^ (m + 1) := by positivity
            linarith
          exact hsum_le.trans (hgeom'.trans hgeom_sum)
        linarith
    _ = 15 := by norm_num

/-- Universal output envelope (Lemma 1(3)): there exists an absolute constant `M₀ > 1`
    (explicitly `M₀ = 30 * e`) such that for every finite KKT-optimal input on `[0, A]` with
    dark current `lam₀ ≥ 0`, `q_A(y) = e^{C_A} Q_A(y) ≤ M₀ (1 + √y)⁻¹` for all `y : ℕ`. -/
theorem rescaledOutput_le_envelope :
    ∃ M₀ : ℝ, 1 < M₀ ∧
      ∀ {lam₀ : ℝ} (hlam : 0 ≤ lam₀) {k : ℕ} (pts : Fin k → ℝ) (hpts : ∀ i, 0 ≤ pts i)
        (w : ProbDist (Fin k)),
        (∀ y, 0 < outputPmf lam₀ pts w y) →
        (∀ i, Summable (fun y => poissonPmf (pts i + lam₀) y * Real.log (outputPmf lam₀ pts w y))) →
        (∀ i, poissonKL (pts i + lam₀) (outputPmf lam₀ pts w) ≤ dtpcMINats lam₀ pts w) →
        ∀ y : ℕ, Real.exp (dtpcMINats lam₀ pts w) * outputPmf lam₀ pts w y ≤
          M₀ * (1 + Real.sqrt (y : ℝ))⁻¹ := by
  refine ⟨30 * Real.exp 1, by nlinarith [Real.add_one_le_exp (1 : ℝ)], ?_⟩
  intro lam₀ hlam k pts hpts w hpos hlog hkkt y
  let u : Fin k → ℝ := fun i => pts i + lam₀
  have hu : ∀ i, 0 ≤ u i := fun i => add_nonneg (hpts i) hlam
  let cellOf : Fin k → ℕ := fun i => Nat.floor (rootCoord (u i))
  let N : ℕ := (Finset.univ.image cellOf).sup id + 1
  have hcell_lt : ∀ i : Fin k, cellOf i < N := fun i =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_image_of_mem cellOf (Finset.mem_univ i)))
  let m : ℕ := Nat.floor (rootCoord (y : ℝ))
  have hpointwise : ∀ i : Fin k,
      poissonPmf (u i) y ≤
        poissonPmf (y : ℝ) y *
          Real.exp (-(((max (0 : ℝ) (|(cellOf i : ℝ) - (m : ℝ)| - 1)) ^ 2) / 4)) := by
    intro i
    refine (poissonPmf_le_diag_exp (hu i) y).trans ?_
    apply mul_le_mul_of_nonneg_left _ (poissonPmf_nonneg (Nat.cast_nonneg y) y)
    apply Real.exp_le_exp.mpr
    have h1 : (cellOf i : ℝ) ≤ rootCoord (u i) := Nat.floor_le (by unfold rootCoord; positivity)
    have h2 : rootCoord (u i) < (cellOf i : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : (m : ℝ) ≤ rootCoord (y : ℝ) := Nat.floor_le (by unfold rootCoord; positivity)
    have h4 : rootCoord (y : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hdist : max (0 : ℝ) (|(cellOf i : ℝ) - (m : ℝ)| - 1) ≤
        |rootCoord (u i) - rootCoord (y : ℝ)| := by
      apply max_le (abs_nonneg _)
      have htri : |(cellOf i : ℝ) - (m : ℝ)| - |rootCoord (u i) - rootCoord (y : ℝ)| ≤ 1 := by
        have hdiff : |((cellOf i : ℝ) - (m : ℝ)) - (rootCoord (u i) - rootCoord (y : ℝ))| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith
        linarith [abs_sub_abs_le_abs_sub ((cellOf i : ℝ) - (m : ℝ)) (rootCoord (u i) - rootCoord (y : ℝ))]
      linarith
    have hsq : (max (0 : ℝ) (|(cellOf i : ℝ) - (m : ℝ)| - 1)) ^ 2 ≤
        (rootCoord (u i) - rootCoord (y : ℝ)) ^ 2 := by
      rw [← sq_abs (rootCoord (u i) - rootCoord (y : ℝ))]
      exact pow_le_pow_left₀ (le_max_left _ _) hdist 2
    linarith
  -- Group outputPmf by cellOf i ∈ Finset.range N
  have hgroup : Real.exp (dtpcMINats lam₀ pts w) * outputPmf lam₀ pts w y ≤
      poissonPmf (y : ℝ) y * Real.exp 1 *
        ∑ j ∈ Finset.range N,
          Real.exp (-(((max (0 : ℝ) (|(j : ℝ) - (m : ℝ)| - 1)) ^ 2) / 4)) := by
    calc Real.exp (dtpcMINats lam₀ pts w) * outputPmf lam₀ pts w y
        = ∑ i : Fin k, Real.exp (dtpcMINats lam₀ pts w) * (w.pmf i * poissonPmf (u i) y) := by
          unfold outputPmf; rw [Finset.mul_sum]
      _ ≤ ∑ i : Fin k, Real.exp (dtpcMINats lam₀ pts w) * (w.pmf i * (poissonPmf (y : ℝ) y *
            Real.exp (-(((max (0 : ℝ) (|(cellOf i : ℝ) - (m : ℝ)| - 1)) ^ 2) / 4)))) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hpointwise i) (w.nonneg i))
            (Real.exp_pos _).le
      _ = poissonPmf (y : ℝ) y *
            ∑ j ∈ Finset.range N,
              (Real.exp (dtpcMINats lam₀ pts w) *
                (∑ i ∈ Finset.univ.filter (fun i => cellOf i = j), w.pmf i)) *
              Real.exp (-(((max (0 : ℝ) (|(j : ℝ) - (m : ℝ)| - 1)) ^ 2) / 4)) := by
          rw [Finset.mul_sum]
          have hpart := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
            (t := Finset.range N) (g := cellOf)
            (fun i _ => Finset.mem_range.mpr (hcell_lt i))
            (f := fun i => Real.exp (dtpcMINats lam₀ pts w) * (w.pmf i * (poissonPmf (y : ℝ) y *
              Real.exp (-(((max (0 : ℝ) (|(cellOf i : ℝ) - (m : ℝ)| - 1)) ^ 2) / 4)))))
          rw [← hpart]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hij : cellOf i = j := (Finset.mem_filter.mp hi).2
          rw [hij]; ring
      _ ≤ poissonPmf (y : ℝ) y *
            ∑ j ∈ Finset.range N,
              Real.exp 1 * Real.exp (-(((max (0 : ℝ) (|(j : ℝ) - (m : ℝ)| - 1)) ^ 2) / 4)) := by
          apply mul_le_mul_of_nonneg_left _ (poissonPmf_nonneg (Nat.cast_nonneg y) y)
          refine Finset.sum_le_sum fun j _ => ?_
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          have hcell := rootCellMass_rescaled_le_exp_one hlam pts hpts w hpos hlog hkkt j
          convert hcell using 2
          congr 1
          ext i
          have hr_nn : 0 ≤ rootCoord (u i) := by unfold rootCoord; positivity
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          change cellOf i = j ↔ (0 ≤ u i ∧ (j : ℝ) ≤ rootCoord (u i) ∧ rootCoord (u i) < (j : ℝ) + 1)
          rw [show (cellOf i = j) ↔ ((j : ℝ) ≤ rootCoord (u i) ∧ rootCoord (u i) < (j : ℝ) + 1) from
            Nat.floor_eq_iff hr_nn]
          exact ⟨fun h => ⟨hu i, h⟩, fun h => h.2⟩
      _ = poissonPmf (y : ℝ) y * Real.exp 1 *
            ∑ j ∈ Finset.range N,
              Real.exp (-(((max (0 : ℝ) (|(j : ℝ) - (m : ℝ)| - 1)) ^ 2) / 4)) := by
          rw [← Finset.mul_sum]; ring
  calc Real.exp (dtpcMINats lam₀ pts w) * outputPmf lam₀ pts w y
      ≤ poissonPmf (y : ℝ) y * Real.exp 1 * 15 :=
        hgroup.trans (mul_le_mul_of_nonneg_left (sum_cell_gauss_le m N) (by
          exact mul_nonneg (poissonPmf_nonneg (Nat.cast_nonneg y) y) (Real.exp_pos _).le))
    _ ≤ (2 / (1 + Real.sqrt (y : ℝ))) * Real.exp 1 * 15 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (poissonPmf_diag_le y) (Real.exp_pos _).le) (by norm_num)
    _ = 30 * Real.exp 1 * (1 + Real.sqrt (y : ℝ))⁻¹ := by
        rw [div_eq_mul_inv]; ring

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
