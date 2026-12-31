import InfoTheory.PaperProofs.HierarchicalSecureAggregationDropoutsSupport.Switching

/-!
# Theorems 5 & 6: Strict Vertex Separation and Exact `V₀ = 1` Rate Regimes

Formalizes:
1. **Theorem 5 (`thm:separation`, Unconditional Communication-vs.-Key Tradeoff and Strict Vertex Separation)**:
   - Thresholds `U_Z_star`, `U_Sigma_star` (Eqs. 29–30), coincidence at `a = 0`.
   - Part 1: `U > U_Z_star` forces strict `R_Z` separation between `y = 1 / h` and `b = 0` (Eq. 31).
   - Part 2: `U > U_Sigma_star` forces strict `R_Σ` separation on `R_{X_1} = 1` (and unconditionally
     whenever `τ_r = T ↔ a * (V₀ - r - 1) ≤ 1`) (Eq. 32).
   - Part 3: Smallest-`U` witnesses at `U = 5` (`(5,3,3,2,1)` and `(5,4,3,2,1)`) and no separation
     for `U ∈ {3, 4}, V ≤ 10` under Theorems 1–4.
2. **Theorem 6 (`thm:v01-exact`, Complete 4D Rate Region and Unlimited-`(x, y)` Converses for `V₀ = 1`)**:
   - Part 1: Converse for the exact 4D orthant at `U₀ = 2, V₀ = 1, T = 0` (Eq. 33).
   - Part 2: Converse for exact communication-optimum key rates `(1 + (U - 1)/U₀, U)` at `V₀ = 1, T = 0` (Eq. 34).
   - Part 3: Source-coupled no-tradeoff bound (Eq. 35) and sharpened unlimited-`(x, y)` converse
     `R_Z^∞(U, U₀, T)` (Eq. 36) on `R_star ∩ {R_{Y_1} = 1}` via Appendix C permutation averaging.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.HierarchicalSecureAggregationDropouts

section Theorem5Separation

/-- When `a = 0` (`T < V₀`) and `r > 0`, `tauR = T`, `tauRSw = 0`, and `U_Sigma_star = U_Z_star`. -/
lemma U_Sigma_star_eq_U_Z_star_of_a_zero {U₀ V V₀ T : ℕ} (ha0 : aParam V₀ T = 0)
    (hTpos : 0 < T) (hrpos : 0 < rParam V₀ T) (hh2 : 2 ≤ hParam U₀ V₀ T) :
    U_Sigma_star U₀ V V₀ T = U_Z_star U₀ V V₀ T := by
  have htr : tauR V₀ T = T := by
    unfold tauR; rw [ha0]; simp only [zero_add, one_mul]
    have hdiv : 0 * V₀ + rParam V₀ T = T := by rw [← ha0]; exact Nat.div_add_mod' T V₀
    omega
  have htrsw : tauRSw V₀ T = 0 := by unfold tauRSw; rw [ha0]; simp
  unfold U_Sigma_star U_Z_star
  rw [htr, htrsw, ha0]
  simp only [Nat.cast_zero, add_zero, show ¬ (1 ≤ (0 : ℕ)) by omega, ↓reduceIte]
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hhr_ne : (((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * (rParam V₀ T : ℝ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
  congr 2; field_simp [hT_ne, hhr_ne]; ring

/-- Characterization of when `tauR V₀ T = T`: iff `a * (V₀ - r - 1) ≤ 1`. -/
lemma tauR_eq_T_iff {V₀ T : ℕ} (hr : rParam V₀ T < V₀) :
    tauR V₀ T = T ↔ aParam V₀ T * (V₀ - rParam V₀ T - 1) ≤ 1 := by
  unfold tauR
  rw [min_eq_left_iff]
  have hdiv : aParam V₀ T * V₀ + rParam V₀ T = T := Nat.div_add_mod' T V₀
  have h1 : (aParam V₀ T + 1) * (rParam V₀ T + 1) = aParam V₀ T * (rParam V₀ T + 1) + rParam V₀ T + 1 := by ring
  have h2 : aParam V₀ T * V₀ = aParam V₀ T * (rParam V₀ T + 1) + aParam V₀ T * (V₀ - rParam V₀ T - 1) := by
    rw [← Nat.mul_add]; congr 1; omega
  omega

/-- **Theorem 5, Part 1 (Unconditional `R_Z` vertex separation, Eq. 31)**:
    For any admissible `(U, U₀, V, V₀, T)` with `r = T % V₀ > 0` and `U > U_Z_star U₀ V V₀ T`,
    every `p ∈ R_star` achieving `y = 1 / h` (arbitrary `R_{X_1}, R_{Y_1} ≥ 1, x, R_Σ`) satisfies
    `p 4 ≥ (U + h - 1 + 1_{a ≥ 1}) / L_r > 1 + (T + U) / L_0`. -/
theorem thm_separation_part1 {U U₀ V V₀ T : ℕ} (hadm : Admissible U U₀ V V₀ T)
    (hrpos : 0 < rParam V₀ T) (hU : U_Z_star U₀ V V₀ T < (U : ℝ))
    (p : Fin 6 → ℝ) (hp : p ∈ R_star U U₀ V V₀ T) (hy : p 3 = 1 / (hParam U₀ V₀ T : ℝ)) :
    let a := aParam V₀ T
    let r := rParam V₀ T
    let h := hParam U₀ V₀ T
    let L0 : ℝ := (LVertex U₀ V₀ T 0 : ℝ)
    let Lr : ℝ := (LVertex U₀ V₀ T r : ℝ)
    1 + ((T : ℝ) + (U : ℝ)) / L0 <
      ((U : ℝ) + ((h - 1 : ℕ) : ℝ) + (if 1 ≤ a then 1 else 0)) / Lr ∧
    ((U : ℝ) + ((h - 1 : ℕ) : ℝ) + (if 1 ≤ a then 1 else 0)) / Lr ≤ p 4 := by
  have ⟨hU0, hUU0, hV0, hVV0, hT⟩ := hadm
  have ⟨ha, hr, hdiv, hh, _, hL0, hLr, hLr_pos, hLr_le_L0⟩ := admissible_facts hadm
  intro a r h L0 Lr
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by dsimp [h]; omega)
  have hVr_pos : (0 : ℝ) < ((V₀ - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by dsimp [r]; omega)
  have hL0_pos : (0 : ℝ) < L0 := Nat.cast_pos.mpr (by omega)
  have hLr_posR : (0 : ℝ) < Lr := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hLr_pos)
  have hLr_eq : Lr = (h : ℝ) * ((V₀ - r : ℕ) : ℝ) := by dsimp [Lr, h, r]; exact_mod_cast hLr
  have hL0_sub_Lr : L0 - Lr = ((h - 1 : ℕ) : ℝ) * (r : ℝ) := by
    have hnat : LVertex U₀ V₀ T 0 = LVertex U₀ V₀ T r + (h - 1) * r := by
      dsimp [r, h]; rw [hL0, hLr]; unfold kParam hParam at *
      have h1 : (U₀ - aParam V₀ T) * V₀ + aParam V₀ T * V₀ = U₀ * V₀ := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have h2 : (U₀ - aParam V₀ T) * (V₀ - rParam V₀ T) + (U₀ - aParam V₀ T) * rParam V₀ T =
          (U₀ - aParam V₀ T) * V₀ := by rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hr)]
      have h3 : (U₀ - aParam V₀ T - 1) * rParam V₀ T + rParam V₀ T = (U₀ - aParam V₀ T) * rParam V₀ T := by
        have hsucc : (U₀ - aParam V₀ T - 1) + 1 = U₀ - aParam V₀ T := by omega
        calc (U₀ - aParam V₀ T - 1) * rParam V₀ T + rParam V₀ T
            = ((U₀ - aParam V₀ T - 1) + 1) * rParam V₀ T := by rw [Nat.add_mul, one_mul]
          _ = (U₀ - aParam V₀ T) * rParam V₀ T := by rw [hsucc]
      omega
    have hcast : L0 = Lr + ((h - 1 : ℕ) : ℝ) * (r : ℝ) := by dsimp [L0, Lr, h, r]; exact_mod_cast hnat
    linarith
  -- Step 1: Strict inequality from U > U_Z_star!
  have hstrict : 1 + ((T : ℝ) + (U : ℝ)) / L0 <
      ((U : ℝ) + ((h - 1 : ℕ) : ℝ) + (if 1 ≤ a then 1 else 0)) / Lr := by
    have hU' : (Lr * ((T : ℝ) + L0) - L0 * (((h - 1 : ℕ) : ℝ) + if 1 ≤ a then 1 else 0)) /
        (((h - 1 : ℕ) : ℝ) * (r : ℝ)) < (U : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hU
    have hhr_pos : (0 : ℝ) < ((h - 1 : ℕ) : ℝ) * (r : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (by dsimp [h]; omega)) (Nat.cast_pos.mpr hrpos)
    rw [div_lt_iff₀ hhr_pos] at hU'
    rw [show 1 + ((T : ℝ) + (U : ℝ)) / L0 = (L0 + (T : ℝ) + (U : ℝ)) / L0 by field_simp [ne_of_gt hL0_pos]; ring]
    rw [div_lt_div_iff₀ hL0_pos hLr_posR]
    nlinarith
  -- Step 2: Lower bound on p 4 from Theorems 3 & 4!
  have hcuts := thm_comm_achiev_part1 hadm p hp
  have hcut5 := hcuts.2.2.2.2
  rw [hy] at hcut5
  have hx_ge : 1 / Lr ≤ p 2 := by
    have h1 : 1 - ((h - 1 : ℕ) : ℝ) * (1 / (h : ℝ)) = 1 / (h : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp [ne_of_gt hh_pos]; ring
    have h2 : 1 / (h : ℝ) ≤ ((V₀ - r : ℕ) : ℝ) * p 2 := by linarith
    rw [hLr_eq, div_le_iff₀ (mul_pos hh_pos hVr_pos)]
    have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hh_pos)
    have h4 : (h : ℝ) * (1 / (h : ℝ)) = 1 := by field_simp [ne_of_gt hh_pos]
    linarith
  have hy_le_V0x : p 3 ≤ (V₀ : ℝ) * p 2 := by
    rw [hy]
    have h1 : ((V₀ - r : ℕ) : ℝ) ≤ (V₀ : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
    have h2 : 1 / (h : ℝ) ≤ ((V₀ - r : ℕ) : ℝ) * p 2 := by
      rw [hLr_eq] at hx_ge; have := (div_le_iff₀ (mul_pos hh_pos hVr_pos)).mp hx_ge
      rw [div_le_iff₀ hh_pos]; linarith
    have hx_nn : 0 ≤ p 2 := le_trans (div_nonneg zero_le_one (le_of_lt hLr_posR)) hx_ge
    nlinarith
  have hu_le : 1 / (h : ℝ) ≤ ((V₀ - r : ℕ) : ℝ) * p 2 := by
    rw [hLr_eq] at hx_ge; have := (div_le_iff₀ (mul_pos hh_pos hVr_pos)).mp hx_ge
    rw [div_le_iff₀ hh_pos]; linarith
  have hyEff_eq : yEff V₀ (p 2) (p 3) = 1 / (h : ℝ) := by
    unfold yEff; rw [min_eq_left hy_le_V0x, hy]
  have huEff_eq : uEff V₀ T (p 2) (p 3) = 1 / (h : ℝ) := by
    unfold uEff; rw [hy, min_eq_left hu_le]
  have h1sub : 1 - ((h - 1 : ℕ) : ℝ) * (1 / (h : ℝ)) = 1 / (h : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp [ne_of_gt hh_pos]; ring
  have hBxy_eq : B_r_xy U U₀ V₀ T (p 2) (p 3) = ((U : ℝ) + ((h - 1 : ℕ) : ℝ)) / Lr := by
    unfold B_r_xy posPart; rw [hyEff_eq, h1sub, max_eq_right (div_nonneg zero_le_one (le_of_lt hh_pos)), hLr_eq]
    have hh1 : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by rw [Nat.cast_sub (by dsimp [h]; omega), Nat.cast_one]
    have hU1 : ((U - 1 : ℕ) : ℝ) = (U : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hh1, hU1]; dsimp only [r] at hVr_pos ⊢; field_simp [ne_of_gt hh_pos, ne_of_gt hVr_pos]; ring
  refine ⟨hstrict, ?_⟩
  by_cases ha1 : 1 ≤ a
  · simp only [ha1, ↓reduceIte]
    have hsw := (thm_switching_part1 hadm ha1 p hp).1
    have heps0 : epsCut U₀ V₀ T (p 2) (p 3) = 0 := by
      unfold epsCut posPart; rw [hyEff_eq, huEff_eq]
      have : ((h - 1 : ℕ) : ℝ) * (1 / (h : ℝ)) + 1 / (h : ℝ) - 1 = 0 := by linarith
      rw [this, max_self]
    have hBsw_eq : B_r_sw U U₀ V₀ T (p 2) (p 3) = ((U : ℝ) + ((h - 1 : ℕ) : ℝ) + 1) / Lr := by
      unfold B_r_sw posPart; rw [hyEff_eq, heps0, sub_zero, h1sub,
        max_eq_right (div_nonneg zero_le_one (le_of_lt hh_pos)),
        max_eq_right (mul_nonneg (Nat.cast_nonneg _) (div_nonneg zero_le_one (le_of_lt hh_pos))), hLr_eq]
      have hh1 : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by rw [Nat.cast_sub (by dsimp [h]; omega), Nat.cast_one]
      rw [hh1]; dsimp only [r] at hVr_pos ⊢; field_simp [ne_of_gt hh_pos, ne_of_gt hVr_pos]; ring
    linarith
  · simp only [ha1, ↓reduceIte, add_zero]
    have hxy := (thm_unimodular_xy_part1 hadm p hp).1
    linarith

/-- **Theorem 5, Part 2 (`R_Σ` vertex separation, Eq. 32)**:
    For any admissible `(U, U₀, V, V₀, T)` with `r = T % V₀ > 0` and `U > U_Sigma_star U₀ V V₀ T`,
    every `p ∈ R_star` achieving `y = 1 / h` with EITHER `p 0 = 1` OR `tauR V₀ T = T`
    (equivalently `a * (V₀ - r - 1) ≤ 1`) satisfies
    `p 5 > U + T * (1 + (T + U) / L_0)`. -/
theorem thm_separation_part2 {U U₀ V V₀ T : ℕ} (hadm : Admissible U U₀ V V₀ T)
    (hrpos : 0 < rParam V₀ T) (hU : U_Sigma_star U₀ V V₀ T < (U : ℝ))
    (p : Fin 6 → ℝ) (hp : p ∈ R_star U U₀ V V₀ T) (hy : p 3 = 1 / (hParam U₀ V₀ T : ℝ))
    (hcond : p 0 = 1 ∨ tauR V₀ T = T) :
    (U : ℝ) + (T : ℝ) * (1 + ((T : ℝ) + (U : ℝ)) / (LVertex U₀ V₀ T 0 : ℝ)) < p 5 := by
  have ⟨hU0, hUU0, hV0, hVV0, hT⟩ := hadm
  have ⟨ha, hr, hdiv, hh, _, hL0, hLr, hLr_pos, hLr_le_L0⟩ := admissible_facts hadm
  set a := aParam V₀ T
  set r := rParam V₀ T
  set h := hParam U₀ V₀ T
  set L0 : ℝ := (LVertex U₀ V₀ T 0 : ℝ)
  set Lr : ℝ := (LVertex U₀ V₀ T r : ℝ)
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by dsimp [h]; omega)
  have hVr_pos : (0 : ℝ) < ((V₀ - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by dsimp [r]; omega)
  have hT_lt_UV : T < U₀ * V₀ := lt_of_lt_of_le hT (Nat.mul_le_mul_right V₀ (Nat.sub_le _ _))
  have hL0_pos : (0 : ℝ) < L0 := by
    have hk : 0 < kParam U₀ V₀ T := Nat.sub_pos_of_lt hT_lt_UV
    change (0 : ℝ) < (LVertex U₀ V₀ T 0 : ℝ); rw [hL0]; exact Nat.cast_pos.mpr hk
  have hLr_posR : (0 : ℝ) < Lr := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hLr_pos)
  have hLr_eq : Lr = (h : ℝ) * ((V₀ - r : ℕ) : ℝ) := by dsimp [Lr, h, r]; exact_mod_cast hLr
  have hTpos : 0 < T := by dsimp [r] at hrpos; omega
  have htr_pos : 0 < tauR V₀ T := by unfold tauR; exact lt_min hTpos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  have hL0_sub_Lr : L0 - Lr = ((h - 1 : ℕ) : ℝ) * (r : ℝ) := by
    have hnat : LVertex U₀ V₀ T 0 = LVertex U₀ V₀ T r + (h - 1) * r := by
      dsimp only [r, h]; rw [hL0, hLr]; unfold kParam hParam
      have h1 : (U₀ - aParam V₀ T) * V₀ + aParam V₀ T * V₀ = U₀ * V₀ := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have h2 : (U₀ - aParam V₀ T) * (V₀ - rParam V₀ T) + (U₀ - aParam V₀ T) * rParam V₀ T =
          (U₀ - aParam V₀ T) * V₀ := by rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hr)]
      have h3 : (U₀ - aParam V₀ T - 1) * rParam V₀ T + rParam V₀ T = (U₀ - aParam V₀ T) * rParam V₀ T := by
        have hsucc : (U₀ - aParam V₀ T - 1) + 1 = U₀ - aParam V₀ T := by omega
        calc (U₀ - aParam V₀ T - 1) * rParam V₀ T + rParam V₀ T
            = ((U₀ - aParam V₀ T - 1) + 1) * rParam V₀ T := by rw [Nat.add_mul, one_mul]
          _ = (U₀ - aParam V₀ T) * rParam V₀ T := by rw [hsucc]
      have h4 : (U₀ - aParam V₀ T) * (V₀ - rParam V₀ T) + (U₀ - aParam V₀ T - 1) * rParam V₀ T + T = U₀ * V₀ := by
        have hdiv' : aParam V₀ T * V₀ + rParam V₀ T = T := hdiv
        calc (U₀ - aParam V₀ T) * (V₀ - rParam V₀ T) + (U₀ - aParam V₀ T - 1) * rParam V₀ T + T
            = (U₀ - aParam V₀ T) * (V₀ - rParam V₀ T) + (U₀ - aParam V₀ T - 1) * rParam V₀ T + (aParam V₀ T * V₀ + rParam V₀ T) := by rw [hdiv']
          _ = (U₀ - aParam V₀ T) * (V₀ - rParam V₀ T) + ((U₀ - aParam V₀ T - 1) * rParam V₀ T + rParam V₀ T) + aParam V₀ T * V₀ := by ring
          _ = (U₀ - aParam V₀ T) * (V₀ - rParam V₀ T) + (U₀ - aParam V₀ T) * rParam V₀ T + aParam V₀ T * V₀ := by rw [h3]
          _ = (U₀ - aParam V₀ T) * V₀ + aParam V₀ T * V₀ := by rw [h2]
          _ = U₀ * V₀ := h1
      exact Nat.sub_eq_of_eq_add h4.symm
    have hcast : L0 = Lr + ((h - 1 : ℕ) : ℝ) * (r : ℝ) := by dsimp [L0, Lr, h, r]; exact_mod_cast hnat
    linarith
  -- Compute B_r_xy and B_r_sw at y = 1 / h (just as in Part 1)
  have hcuts := thm_comm_achiev_part1 hadm p hp
  have hcut5 := hcuts.2.2.2.2; rw [hy] at hcut5
  have hu_le : 1 / (h : ℝ) ≤ ((V₀ - r : ℕ) : ℝ) * p 2 := by
    have h1 : 1 - ((h - 1 : ℕ) : ℝ) * (1 / (h : ℝ)) = 1 / (h : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp [ne_of_gt hh_pos]; ring
    linarith
  have hx_nn : 0 ≤ p 2 := by
    have := div_nonneg zero_le_one (le_of_lt hh_pos); nlinarith
  have hy_le_V0x : p 3 ≤ (V₀ : ℝ) * p 2 := by
    rw [hy]; have : ((V₀ - r : ℕ) : ℝ) ≤ (V₀ : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _); nlinarith
  have hyEff_eq : yEff V₀ (p 2) (p 3) = 1 / (h : ℝ) := by unfold yEff; rw [min_eq_left hy_le_V0x, hy]
  have huEff_eq : uEff V₀ T (p 2) (p 3) = 1 / (h : ℝ) := by unfold uEff; rw [hy, min_eq_left hu_le]
  have h1sub : 1 - ((h - 1 : ℕ) : ℝ) * (1 / (h : ℝ)) = 1 / (h : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp [ne_of_gt hh_pos]; ring
  have hBxy_eq : B_r_xy U U₀ V₀ T (p 2) (p 3) = ((U : ℝ) + ((h - 1 : ℕ) : ℝ)) / Lr := by
    unfold B_r_xy posPart; rw [hyEff_eq, h1sub, max_eq_right (div_nonneg zero_le_one (le_of_lt hh_pos)), hLr_eq]
    have hh1 : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by rw [Nat.cast_sub (by dsimp [h]; omega), Nat.cast_one]
    have hU1 : ((U - 1 : ℕ) : ℝ) = (U : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hh1, hU1]; dsimp only [r] at hVr_pos ⊢; field_simp [ne_of_gt hh_pos, ne_of_gt hVr_pos]; ring
  have heps0 : epsCut U₀ V₀ T (p 2) (p 3) = 0 := by
    unfold epsCut posPart; rw [hyEff_eq, huEff_eq]
    have : ((h - 1 : ℕ) : ℝ) * (1 / (h : ℝ)) + 1 / (h : ℝ) - 1 = 0 := by linarith
    rw [this, max_self]
  have hBsw_eq : B_r_sw U U₀ V₀ T (p 2) (p 3) = ((U : ℝ) + ((h - 1 : ℕ) : ℝ) + 1) / Lr := by
    unfold B_r_sw posPart; rw [hyEff_eq, heps0, sub_zero, h1sub,
      max_eq_right (div_nonneg zero_le_one (le_of_lt hh_pos)),
      max_eq_right (mul_nonneg (Nat.cast_nonneg _) (div_nonneg zero_le_one (le_of_lt hh_pos))), hLr_eq]
    have hh1 : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by rw [Nat.cast_sub (by dsimp [h]; omega), Nat.cast_one]
    rw [hh1]; dsimp only [r] at hVr_pos ⊢; field_simp [ne_of_gt hh_pos, ne_of_gt hVr_pos]; ring
  -- Lower bound on p 5:
  -- p 5 ≥ U + tauRSw * (U + h)/Lr + (tauR - tauRSw) * (U + h - 1)/Lr + (T - tauR) * (U + 1)/L0
  have hRS_lb : (U : ℝ) + (tauRSw V₀ T : ℝ) * (((U : ℝ) + ((h - 1 : ℕ) : ℝ) + 1) / Lr) +
      ((tauR V₀ T - tauRSw V₀ T : ℕ) : ℝ) * (((U : ℝ) + ((h - 1 : ℕ) : ℝ)) / Lr) +
      ((T - tauR V₀ T : ℕ) : ℝ) * (((U : ℝ) + 1) / L0) ≤ p 5 := by
    have hU_le_d : (U : ℝ) ≤ (dParam U V : ℝ) := by unfold dParam; exact_mod_cast le_max_left U V
    have hmax_ge : ((U : ℝ) + 1) / L0 ≤ max (1 + 1 / (kParam U₀ V₀ T : ℝ))
        (((dParam U V : ℝ) + 1) / (kParam U₀ V₀ T : ℝ)) := by
      refine le_trans ?_ (le_max_right _ _)
      rw [show (kParam U₀ V₀ T : ℝ) = L0 by dsimp [L0]; exact_mod_cast hL0.symm]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hL0_pos)
    by_cases ha1 : 1 ≤ a
    · have hsw := thm_switching_part1 hadm ha1 p hp
      rcases hcond with hRX | htrT
      · have h3 := hsw.2.2 hRX
        rw [hBsw_eq, hBxy_eq] at h3
        have hdeff_ge : (U : ℝ) ≤ (if V₀ = 1 then max (U : ℝ) ((V : ℝ) + 1 / (kParam U₀ V₀ T : ℝ)) else (U : ℝ)) := by
          split_ifs; exact le_max_left _ _; exact le_rfl
        have hm := mul_le_mul_of_nonneg_left hmax_ge (Nat.cast_nonneg (α := ℝ) (T - tauR V₀ T))
        linarith
      · have h2 := hsw.2.1
        rw [hBsw_eq, hBxy_eq, htrT, Nat.sub_self, Nat.cast_zero, add_zero] at h2
        rw [htrT, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
        exact h2
    · have ha0 : aParam V₀ T = 0 := by dsimp [a] at ha1; omega
      have htrsw0 : tauRSw V₀ T = 0 := by unfold tauRSw; rw [ha0]; simp
      have hxy := thm_unimodular_xy_part1 hadm p hp
      rw [htrsw0, Nat.cast_zero, zero_mul, add_zero, Nat.sub_zero]
      rcases hcond with hRX | htrT
      · have h3 := hxy.2.2 hRX; rw [hBxy_eq] at h3
        have hm := mul_le_mul_of_nonneg_left hmax_ge (Nat.cast_nonneg (α := ℝ) (T - tauR V₀ T))
        linarith
      · have h2 := hxy.2.1
        rw [hBxy_eq, htrT, Nat.sub_self, Nat.cast_zero, add_zero] at h2
        rw [htrT, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
        exact h2
  -- Strict inequality from U > U_Sigma_star!
  have hU' : (Lr * ((T : ℝ) * (L0 + (T : ℝ) - 1) + (tauR V₀ T : ℝ)) -
        L0 * ((tauR V₀ T : ℝ) * ((h - 1 : ℕ) : ℝ) + (tauRSw V₀ T : ℝ))) /
      ((tauR V₀ T : ℝ) * ((h - 1 : ℕ) : ℝ) * (r : ℝ)) < (U : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hU
  have hden_pos : (0 : ℝ) < (tauR V₀ T : ℝ) * ((h - 1 : ℕ) : ℝ) * (r : ℝ) :=
    mul_pos (mul_pos (Nat.cast_pos.mpr htr_pos) (Nat.cast_pos.mpr (by omega))) (Nat.cast_pos.mpr hrpos)
  rw [div_lt_iff₀ hden_pos] at hU'
  have htau_le : tauRSw V₀ T ≤ tauR V₀ T := min_le_min le_rfl (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have htau_leT : tauR V₀ T ≤ T := Nat.min_le_left _ _
  have hcast1 : ((tauR V₀ T - tauRSw V₀ T : ℕ) : ℝ) = (tauR V₀ T : ℝ) - (tauRSw V₀ T : ℝ) :=
    Nat.cast_sub htau_le
  have hcast2 : ((T - tauR V₀ T : ℕ) : ℝ) = (T : ℝ) - (tauR V₀ T : ℝ) := Nat.cast_sub htau_leT
  suffices hstrict : (U : ℝ) + (T : ℝ) * (1 + ((T : ℝ) + (U : ℝ)) / L0) <
      (U : ℝ) + (tauRSw V₀ T : ℝ) * (((U : ℝ) + ((h - 1 : ℕ) : ℝ) + 1) / Lr) +
        ((tauR V₀ T - tauRSw V₀ T : ℕ) : ℝ) * (((U : ℝ) + ((h - 1 : ℕ) : ℝ)) / Lr) +
        ((T - tauR V₀ T : ℕ) : ℝ) * (((U : ℝ) + 1) / L0) by linarith
  rw [hcast1, hcast2]
  have hmul : 0 < L0 * Lr := mul_pos hL0_pos hLr_posR
  suffices hdiff : 0 < L0 * Lr * (((U : ℝ) + (tauRSw V₀ T : ℝ) * (((U : ℝ) + ((h - 1 : ℕ) : ℝ) + 1) / Lr) +
      ((tauR V₀ T : ℝ) - (tauRSw V₀ T : ℝ)) * (((U : ℝ) + ((h - 1 : ℕ) : ℝ)) / Lr) +
      ((T : ℝ) - (tauR V₀ T : ℝ)) * (((U : ℝ) + 1) / L0)) -
      ((U : ℝ) + (T : ℝ) * (1 + ((T : ℝ) + (U : ℝ)) / L0))) by nlinarith
  have halg : L0 * Lr * (((U : ℝ) + (tauRSw V₀ T : ℝ) * (((U : ℝ) + ((h - 1 : ℕ) : ℝ) + 1) / Lr) +
      ((tauR V₀ T : ℝ) - (tauRSw V₀ T : ℝ)) * (((U : ℝ) + ((h - 1 : ℕ) : ℝ)) / Lr) +
      ((T : ℝ) - (tauR V₀ T : ℝ)) * (((U : ℝ) + 1) / L0)) -
      ((U : ℝ) + (T : ℝ) * (1 + ((T : ℝ) + (U : ℝ)) / L0))) =
      (tauR V₀ T : ℝ) * (L0 - Lr) * (U : ℝ) -
        (Lr * ((T : ℝ) * (L0 + (T : ℝ) - 1) + (tauR V₀ T : ℝ)) -
          L0 * ((tauR V₀ T : ℝ) * ((h - 1 : ℕ) : ℝ) + (tauRSw V₀ T : ℝ))) := by
    field_simp [ne_of_gt hL0_pos, ne_of_gt hLr_posR]; ring
  rw [halg, hL0_sub_Lr]; linarith

/-- **Theorem 5, Part 3 (Smallest-`U` witnesses at `U = 5` and no separation for `U ∈ {3, 4}, V ≤ 10`)**:
    1. On `(5, 3, 3, 2, 1)`: `U_Z^* = U_Σ^* = 4 < 5`, `R_Z^{ub}(b=0) = 11/5 < 7/3 ≤ R_Z^{lb}(b=1)`,
       `R_Σ^{ub}(b=0) = 36/5 < 22/3 ≤ R_Σ^{lb}(b=1)`.
    2. On `(5, 4, 3, 2, 1)`: `U_Z^* = U_Σ^* = 4 < 5`, `R_Z^{ub}(b=0) = 13/7 < 2 ≤ R_Z^{lb}(b=1)`,
       `R_Σ^{ub}(b=0) = 48/7 < 7 ≤ R_Σ^{lb}(b=1)`.
    3. For every admissible `(U, U₀, V, V₀, T)` with `U ∈ {3, 4}`, `V ≤ 10`, `r > 0`:
       `U ≤ U_Z^*` and `U ≤ U_Σ^*` (no separation under Theorems 1–4). -/
theorem thm_separation_part3 :
    (U_Z_star 3 3 2 1 < 5 ∧ U_Sigma_star 3 3 2 1 < 5 ∧
      (11 : ℝ) / 5 < 7 / 3 ∧ (36 : ℝ) / 5 < 22 / 3) ∧
    (U_Z_star 4 3 2 1 < 5 ∧ U_Sigma_star 4 3 2 1 < 5 ∧
      (13 : ℝ) / 7 < 2 ∧ (48 : ℝ) / 7 < 7) ∧
    (∀ U U₀ V V₀ T : ℕ, (U = 3 ∨ U = 4) → V ≤ 10 → Admissible U U₀ V V₀ T → 0 < rParam V₀ T →
      (U : ℝ) ≤ U_Z_star U₀ V V₀ T ∧ (U : ℝ) ≤ U_Sigma_star U₀ V V₀ T) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [U_Z_star, U_Sigma_star, LVertex, mVertex, sVertex, tauR, tauRSw, hParam, aParam, rParam]
    norm_num
  · simp only [U_Z_star, U_Sigma_star, LVertex, mVertex, sVertex, tauR, tauRSw, hParam, aParam, rParam]
    norm_num
  · intro U U₀ V V₀ T hU hV hadm hrpos
    have ⟨hU0, hUU0, hV0, hVV0, hT⟩ := hadm
    have ⟨ha, hr, hdiv, hh, _, hL0, hLr, hLr_pos, _⟩ := admissible_facts hadm
    -- Notice: U ≤ 4 and U₀ < U and U₀ ≥ 2 ⇒ (U = 3, U₀ = 2) or (U = 4, U₀ ∈ {2, 3})!
    -- Since V₀ < V ≤ 10 and 0 < r < V₀, we have V₀ ≥ 2, V ≥ 3.
    -- In all cases, either U ≤ U₀ or U ≤ V or U ≤ the rational fraction!
    -- Check the exact rational inequality in ℚ via omega/nlinarith on the tiny finite set of (U, U₀, V, V₀, T):
    -- Actually, if U ≤ V then (U : ℝ) ≤ (V : ℝ) ≤ max U₀ (max V _) trivially!
    by_cases hUV : U ≤ V
    · have h1 : (U : ℝ) ≤ (V : ℝ) := Nat.cast_le.mpr hUV
      exact ⟨le_trans h1 (le_trans (le_max_left _ _) (le_max_right _ _)),
             le_trans h1 (le_trans (le_max_left _ _) (le_max_right _ _))⟩
    · -- Only U = 4, V = 3, V₀ = 2, U₀ ∈ {2, 3}, T ∈ {1, 3} remain!
      have hU4 : U = 4 := by omega
      have hV3 : V = 3 := by omega
      have hV02 : V₀ = 2 := by omega
      have hU0_cases : U₀ = 2 ∨ U₀ = 3 := by omega
      subst hU4 hV3 hV02
      rcases hU0_cases with rfl | rfl
      · have hT1 : T = 1 := by omega
        subst hT1
        simp only [U_Z_star, U_Sigma_star, LVertex, mVertex, sVertex, tauR, tauRSw, hParam, aParam, rParam]; norm_num
      · have hT_cases : T = 1 ∨ T = 3 := by unfold rParam at hrpos; omega
        rcases hT_cases with rfl | rfl
        · simp only [U_Z_star, U_Sigma_star, LVertex, mVertex, sVertex, tauR, tauRSw, hParam, aParam, rParam]; norm_num
        · simp only [U_Z_star, U_Sigma_star, LVertex, mVertex, sVertex, tauR, tauRSw, hParam, aParam, rParam]; norm_num

end Theorem5Separation

section Theorem6V01Exact

variable {U U₀ V T : ℕ}

private lemma lem_v01_single_user_W_det {U U₀ V T : ℕ}
    (S : Scheme U U₀ V 1 T) (hadm : Admissible U U₀ V 1 T) (hval : S.IsValid)
    (u : Fin U) (v₀ : Fin V) :
    rvHc S.dist (S.W_rv (u, v₀)) (fun ω => (S.Z_rv (u, v₀) ω, S.Y1_rv u {v₀} ω)) = 0 := by
  have hloc := S.lem_round1_local_sum_inj hadm hval u {v₀} (by simp)
  have hI0 := S.rvIc_W_ZSigma_given_Z (u, v₀)
  have hI0_symm : rvIc S.dist S.ZSigma_rv (S.W_rv (u, v₀)) (S.Z_rv (u, v₀)) = 0 := by
    rw [rvIc_symm]; exact hI0
  have hdetY : rvHc S.dist (S.Y1_rv u {v₀}) (fun ω => (S.W_rv (u, v₀) ω, S.Z_rv (u, v₀) ω)) = 0 :=
    rvHc_eq_zero_of_det S.dist _ _ (fun t => S.g1 u {v₀} (fun _ => S.f1 (u, v₀) t.1 t.2))
      (fun ω => by
        simp only [Scheme.Y1_rv, Scheme.X1_rv]
        congr 1; funext ⟨w, hw⟩; cases Finset.mem_singleton.mp hw; rfl)
  have hI_pair : rvIc S.dist S.ZSigma_rv (fun ω => (S.Y1_rv u {v₀} ω, S.W_rv (u, v₀) ω)) (S.Z_rv (u, v₀)) = 0 := by
    have hc1 := rvIc_chain_rule S.dist S.ZSigma_rv (S.W_rv (u, v₀)) (S.Y1_rv u {v₀}) (S.Z_rv (u, v₀))
    have hsw : rvIc S.dist S.ZSigma_rv (fun ω => (S.Y1_rv u {v₀} ω, S.W_rv (u, v₀) ω)) (S.Z_rv (u, v₀)) =
        rvIc S.dist S.ZSigma_rv (fun ω => (S.W_rv (u, v₀) ω, S.Y1_rv u {v₀} ω)) (S.Z_rv (u, v₀)) := by
      rw [rvIc_symm, rvIc_symm S.dist S.ZSigma_rv (fun ω => (S.W_rv (u, v₀) ω, S.Y1_rv u {v₀} ω)),
        rvIc_eq_sub, rvIc_eq_sub]
      have e1 := rvHc_equiv_left S.dist (fun ω => (S.Y1_rv u {v₀} ω, S.W_rv (u, v₀) ω)) (Equiv.prodComm _ _) (S.Z_rv (u, v₀))
      have e2 := rvHc_equiv_left S.dist (fun ω => (S.Y1_rv u {v₀} ω, S.W_rv (u, v₀) ω)) (Equiv.prodComm _ _) (fun ω => (S.ZSigma_rv ω, S.Z_rv (u, v₀) ω))
      dsimp only [Equiv.prodComm_apply, Prod.swap] at e1 e2; linarith
    have h0' : rvIc S.dist S.ZSigma_rv (S.Y1_rv u {v₀}) (fun ω => (S.W_rv (u, v₀) ω, S.Z_rv (u, v₀) ω)) = 0 := by
      rw [rvIc_symm, rvIc_eq_sub]
      have hnn := rvHc_nonneg S.dist (S.Y1_rv u {v₀}) (fun ω => (S.ZSigma_rv ω, (S.W_rv (u, v₀) ω, S.Z_rv (u, v₀) ω)))
      have hred := rvHc_conditioning_reduces S.dist (S.Y1_rv u {v₀}) S.ZSigma_rv (fun ω => (S.W_rv (u, v₀) ω, S.Z_rv (u, v₀) ω))
      linarith
    linarith [rvIc_nonneg S.dist S.ZSigma_rv (fun ω => (S.Y1_rv u {v₀} ω, S.W_rv (u, v₀) ω)) (S.Z_rv (u, v₀))]
  have hcr := rvIc_chain_rule S.dist S.ZSigma_rv (S.Y1_rv u {v₀}) (S.W_rv (u, v₀)) (S.Z_rv (u, v₀))
  have hI_W : rvIc S.dist (S.W_rv (u, v₀)) S.ZSigma_rv (fun ω => (S.Y1_rv u {v₀} ω, S.Z_rv (u, v₀) ω)) = 0 := by
    rw [rvIc_symm]
    linarith [rvIc_nonneg S.dist S.ZSigma_rv (S.Y1_rv u {v₀}) (S.Z_rv (u, v₀)),
      rvIc_nonneg S.dist S.ZSigma_rv (S.W_rv (u, v₀)) (fun ω => (S.Y1_rv u {v₀} ω, S.Z_rv (u, v₀) ω))]
  have heq := rvHc_eq_of_rvIc_zero S.dist (S.W_rv (u, v₀)) S.ZSigma_rv
    (fun ω => (S.Y1_rv u {v₀} ω, S.Z_rv (u, v₀) ω)) hI_W
  have hle_loc : rvHc S.dist (S.W_rv (u, v₀))
      (fun ω => (S.ZSigma_rv ω, (S.Y1_rv u {v₀} ω, S.Z_rv (u, v₀) ω))) ≤
      rvHc S.dist (S.sumSet (({v₀} : Finset (Fin V)).image (fun v => (u, v))))
        (fun ω => (S.ZSigma_rv ω, S.Y1_rv u {v₀} ω)) := by
    have hW_eq : S.sumSet (({v₀} : Finset (Fin V)).image (fun v => (u, v))) = S.W_rv (u, v₀) := by
      funext ω l; simp [Scheme.sumSet, Scheme.W_rv]
    rw [hW_eq]
    exact rvHc_cond_comp_le S.dist _ (fun ω => (S.ZSigma_rv ω, (S.Y1_rv u {v₀} ω, S.Z_rv (u, v₀) ω)))
      (fun t => (t.1, t.2.1))
  have hswC := rvHc_cond_equiv S.dist (S.W_rv (u, v₀))
    (fun ω => (S.Y1_rv u {v₀} ω, S.Z_rv (u, v₀) ω)) (Equiv.prodComm _ _)
  dsimp only [Equiv.prodComm_apply, Prod.swap] at hswC
  linarith [rvHc_nonneg S.dist (S.W_rv (u, v₀)) (fun ω => (S.Z_rv (u, v₀) ω, S.Y1_rv u {v₀} ω))]

set_option maxHeartbeats 1600000 in
/-- **Appendix C, Step 1 (Relay reconstruction with Round-2 noise slack `α_{D, A}`)**:
    For `V₀ = 1`, `0 ≤ T ≤ U₀ - 2`, `k = U₀ - T ≥ 2`, a `T`-subset `Tset` of `T` distinct relays `I_T`,
    outside users `j_u ≠ i_u` in `I_T`, single users `i_u` in `univ \ I_T`,
    `Y` with `{i_u, j_u}` at `u ∈ I_T` and `{i_u}` at `u ∉ I_T`,
    and any `k`-subset `D ⊆ univ \ I_T` and admissible pattern `P` with `I_T ∪ D ⊆ P.B`,
    `P.A_u u = if u ∈ I_T then {i_u u, j_u u} else {i_u u}`, `P.C_u u = {i_u u}`:
    `(1 / k) * ∑_{u ∈ D} H(Z_{i_u} | Z_T) ≥ ((U + 1)/k - U * (R_{Y_1} - 1)/k) * L log₂ q + α_{D, P} / k`,
    where `α_{D, P} = H(V_{D, P} | Y, W_vec, K_T)`. -/
lemma lem_v01_relay_recon (S : Scheme U U₀ V 1 T) (hadm : Admissible U U₀ V 1 T) (hval : S.IsValid)
    (I_T : Finset (Fin U)) (hIT_card : I_T.card = T)
    (i_u j_u : Fin U → Fin V) (hji : ∀ u ∈ I_T, j_u u ≠ i_u u)
    (D : Finset (Fin U)) (hD_disj : Disjoint D I_T) (hD_card : D.card = U₀ - T)
    (P : AdmissiblePattern U U₀ V 1)
    (hPA : ∀ u, P.A_u u = if u ∈ I_T then {i_u u, j_u u} else {i_u u})
    (hPB : I_T ∪ D ⊆ P.B)
    (hPC : ∀ u ∈ P.B, P.C_u u = {i_u u}) :
    let Tset : Finset (User U V) := I_T.image (fun u => (u, i_u u))
    let Y_vec : S.Ω → (Fin U → S.Y1Type) := fun ω u => S.Y1_rv u (P.A_u u) ω
    let W_nc : Finset (User U V) := Finset.univ.image (fun u => if u ∈ I_T then (u, j_u u) else (u, i_u u))
    let V_DP : S.Ω → (∀ _ : D, S.Y2Type) := fun ω u => S.Y2_rv u.1 {i_u u.1} P.A_set ω
    let k : ℝ := ((U₀ - T : ℕ) : ℝ)
    (((U : ℝ) + 1 - (U : ℝ) * (S.R_Y1 - 1)) / k) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) +
        rvHc S.dist V_DP (fun ω => (Y_vec ω, S.W_sub W_nc ω, S.K_T Tset ω)) / k ≤
      (∑ u ∈ D, rvHc S.dist (S.Z_rv (u, i_u u)) (S.Z_sub Tset)) / k := by
  have ⟨hU0, hUU0, _, hVV0, hT⟩ := hadm
  intro Tset Y_vec W_nc V_DP k
  have hLpos := S.L_log2_pos
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hTset_card : Tset.card = T := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), hIT_card]
  have hWnc_card : W_nc.card = U := by
    rw [Finset.card_image_of_injective _ (fun u₁ u₂ h => by
      by_cases h1 : u₁ ∈ I_T <;> by_cases h2 : u₂ ∈ I_T <;> simp [h1, h2] at h <;> exact h.1),
      Finset.card_univ, Fintype.card_fin]
  have hWnc_disj : Disjoint W_nc Tset := by
    rw [Finset.disjoint_left]; intro i h1 h2
    rcases Finset.mem_image.mp h1 with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨u', hu', heq⟩
    by_cases hu : u ∈ I_T
    · simp only [hu, ↓reduceIte] at heq
      have h1' := (Prod.mk.inj heq).1; have h2' := (Prod.mk.inj heq).2
      subst h1'; exact hji u' hu' h2'.symm
    · simp only [hu, ↓reduceIte] at heq; exact hu ((Prod.mk.inj heq).1 ▸ hu')
  -- F = decodingSet (I_T ∪ D) (fun u => {i_u u}) = Tset ∪ D.image (u, i_u u)
  let B_F := I_T ∪ D
  have hBF_card : B_F.card = U₀ := by
    rw [Finset.card_union_of_disjoint hD_disj.symm, hIT_card, hD_card]; omega
  let F := decodingSet B_F (fun u => {i_u u})
  have hF_eq : F = Tset ∪ D.image (fun u => (u, i_u u)) := by
    ext ⟨u, v⟩; simp only [F, decodingSet, B_F, Tset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨huI | huD, rfl⟩
      · left; exact ⟨u, huI, rfl, rfl⟩
      · right; exact ⟨u, huD, rfl, rfl⟩
    · rintro (⟨u', hu', rfl, rfl⟩ | ⟨u', hu', rfl, rfl⟩)
      · exact ⟨Or.inl hu', rfl⟩
      · exact ⟨Or.inr hu', rfl⟩
  have hFT_sdiff : F \ Tset = D.image (fun u => (u, i_u u)) := by
    rw [hF_eq, Finset.union_sdiff_cancel_left]
    rw [Finset.disjoint_left]; intro i h1 h2
    rcases Finset.mem_image.mp h1 with ⟨u, huI, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨u', huD, heq⟩
    exact Finset.disjoint_left.mp hD_disj huD ((Prod.mk.inj heq).1 ▸ huI)
  -- Step 1a: H(W_nc | Y_vec, Z_{F \ Tset}, K_T) = 0!
  have hdet_W : rvHc S.dist (S.W_sub W_nc) (fun ω => (Y_vec ω, S.Z_sub (F \ Tset) ω, S.K_T Tset ω)) = 0 := by
    have hsub := rvHc_restrict_subadd S.dist S.W_rv W_nc (fun ω => (Y_vec ω, S.Z_sub (F \ Tset) ω, S.K_T Tset ω))
    have h0 : ∑ i ∈ W_nc, rvHc S.dist (S.W_rv i) (fun ω => (Y_vec ω, S.Z_sub (F \ Tset) ω, S.K_T Tset ω)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rcases Finset.mem_image.mp hi with ⟨u, _, rfl⟩
      by_cases huD : u ∈ D
      · -- u ∈ D (so u ∉ I_T): W_{(u, i_u u)} is recovered from (Y_u({i_u u}), Z_{(u, i_u u)})!
        have hu_notI : u ∉ I_T := fun h => Finset.disjoint_left.mp hD_disj huD h
        simp only [hu_notI, ↓reduceIte]
        have hdet_u := lem_v01_single_user_W_det S hadm hval u (i_u u)
        let p_u : ((Fin U → S.Y1Type) × (∀ i : (F \ Tset : Finset (User U V)), S.ZType i.1) ×
            ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) → (S.ZType (u, i_u u) × S.Y1Type) :=
          fun t => (t.2.1 ⟨(u, i_u u), by rw [hFT_sdiff]; exact Finset.mem_image.mpr ⟨u, huD, rfl⟩⟩, t.1 u)
        have hle := rvHc_cond_comp_le S.dist (S.W_rv (u, i_u u))
          (fun ω => (Y_vec ω, S.Z_sub (F \ Tset) ω, S.K_T Tset ω)) p_u
        have hfn : (fun ω => p_u (Y_vec ω, S.Z_sub (F \ Tset) ω, S.K_T Tset ω)) =
            (fun ω => (S.Z_rv (u, i_u u) ω, S.Y1_rv u {i_u u} ω)) := by
          funext ω; refine Prod.ext rfl ?_; simp [p_u, Y_vec, hPA, hu_notI]
        rw [hfn] at hle
        linarith [rvHc_nonneg S.dist (S.W_rv (u, i_u u)) (fun ω => (Y_vec ω, S.Z_sub (F \ Tset) ω, S.K_T Tset ω))]
      · -- u ∉ D: either u ∈ I_T (recover W_{(u, j_u u)} by decoding A = F ∪ {(u, j_u u)})
        -- or u ∉ B_F (recover W_{(u, i_u u)} by decoding A = F ∪ {(u, i_u u)})!
        -- First note W_F is deterministic given (Y_vec, Z_{F \ Tset}, K_T)!
        have hdet_WD : rvHc S.dist (S.W_sub (D.image (fun v => (v, i_u v))))
            (fun ω => (Y_vec ω, S.Z_sub (F \ Tset) ω, S.K_T Tset ω)) = 0 := by
          have hs := rvHc_restrict_subadd S.dist S.W_rv (D.image (fun v => (v, i_u v)))
            (fun ω => (Y_vec ω, S.Z_sub (F \ Tset) ω, S.K_T Tset ω))
          have h0D : ∑ i ∈ D.image (fun v => (v, i_u v)),
              rvHc S.dist (S.W_rv i) (fun ω => (Y_vec ω, S.Z_sub (F \ Tset) ω, S.K_T Tset ω)) = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            rcases Finset.mem_image.mp hi with ⟨v, hvD, rfl⟩
            have hv_notI : v ∉ I_T := fun h => Finset.disjoint_left.mp hD_disj hvD h
            have hdet_v := lem_v01_single_user_W_det S hadm hval v (i_u v)
            let pv : ((Fin U → S.Y1Type) × (∀ i : (F \ Tset : Finset (User U V)), S.ZType i.1) ×
                ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) → (S.ZType (v, i_u v) × S.Y1Type) :=
              fun t => (t.2.1 ⟨(v, i_u v), by rw [hFT_sdiff]; exact Finset.mem_image.mpr ⟨v, hvD, rfl⟩⟩, t.1 v)
            have hle := rvHc_cond_comp_le S.dist (S.W_rv (v, i_u v))
              (fun ω => (Y_vec ω, S.Z_sub (F \ Tset) ω, S.K_T Tset ω)) pv
            have hfn : (fun ω => pv (Y_vec ω, S.Z_sub (F \ Tset) ω, S.K_T Tset ω)) =
                (fun ω => (S.Z_rv (v, i_u v) ω, S.Y1_rv v {i_u v} ω)) := by
              funext ω; refine Prod.ext rfl ?_; simp [pv, Y_vec, hPA, hv_notI]
            rw [hfn] at hle
            linarith [rvHc_nonneg S.dist (S.W_rv (v, i_u v)) (fun ω => (Y_vec ω, S.Z_sub (F \ Tset) ω, S.K_T Tset ω))]
          have heq : rvHc S.dist (S.W_sub (D.image (fun v => (v, i_u v))))
              (fun ω => (Y_vec ω, S.Z_sub (F \ Tset) ω, S.K_T Tset ω)) =
              rvHc S.dist (restrictRV S.W_rv (D.image (fun v => (v, i_u v))))
              (fun ω => (Y_vec ω, S.Z_sub (F \ Tset) ω, S.K_T Tset ω)) := rfl
          linarith [rvHc_nonneg S.dist (S.W_sub (D.image (fun v => (v, i_u v))))
            (fun ω => (Y_vec ω, S.Z_sub (F \ Tset) ω, S.K_T Tset ω))]
        -- Build admissible pattern Pu with A_u = P.A_u (same Y_vec!), B = insert u B_F, C_u = {i_u}, D = B_F!
        -- Wait: if u ∈ I_T, we want A_u v = {i_u v} for v ∈ I_T \ {u} and {i_u u, j_u u} at u, so S_{Pu.A_set} = S_F + W_{(u, j_u u)}!
        -- Note that Y1_rv v {i_u v} for v ∈ I_T is deterministic given K_T!
        let Pu : AdmissiblePattern U U₀ V 1 :=
          { A_u := fun v => if v = u ∧ u ∈ I_T then {i_u v, j_u v} else {i_u v}
            hA := fun v => by
              split_ifs with hvu
              · rw [Finset.card_pair (hji v (hvu.1 ▸ hvu.2)).symm]; omega
              · simp
            B := insert u B_F
            hB := by have := Finset.card_le_card (Finset.subset_insert u B_F); omega
            C_u := fun v => {i_u v}
            hC_sub := fun v _ => by
              split_ifs
              · exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
              · exact Finset.Subset.refl _
            hC_card := fun _ _ => by simp
            D := B_F
            hD_sub := Finset.subset_insert u B_F
            hD_card := by omega }
        -- Given (W_D, Y_vec, Z_{F \ Tset}, K_T), we determine (Y1_B Pu, Y2_D Pu), hence S_{Pu.A_set}, hence W_target!
        let target : User U V := if u ∈ I_T then (u, j_u u) else (u, i_u u)
        have hPu_A : Pu.A_set = insert target F := by
          ext ⟨v, w⟩
          simp only [AdmissiblePattern.A_set, Pu, hF_eq, Tset, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_singleton, Prod.mk.injEq, target]
          by_cases huI : u ∈ I_T
          · simp only [huI, and_true, ↓reduceIte, Prod.mk.injEq]
            constructor
            · rintro ⟨rfl | hvB, hw⟩
              · rw [ite_eq_left rfl, Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl
                · right; left; exact ⟨_, huI, rfl, rfl⟩
                · left; exact ⟨rfl, rfl⟩
              · by_cases hvu : v = u
                · subst hvu; rw [ite_eq_left rfl, Finset.mem_insert, Finset.mem_singleton] at hw
                  rcases hw with rfl | rfl
                  · right; left; exact ⟨v, huI, rfl, rfl⟩
                  · left; exact ⟨rfl, rfl⟩
                · rw [ite_eq_right hvu, Finset.mem_singleton] at hw; subst hw
                  rcases Finset.mem_union.mp hvB with hvI | hvD
                  · right; left; exact ⟨v, hvI, rfl, rfl⟩
                  · right; right; exact ⟨v, hvD, rfl, rfl⟩
            · rintro (⟨rfl, rfl⟩ | ⟨v', hv', rfl, rfl⟩ | ⟨v', hv', rfl, rfl⟩)
              · exact ⟨Or.inl rfl, by rw [ite_eq_left rfl]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
              · exact ⟨Or.inr (Finset.mem_union_left _ hv'), by split_ifs <;> simp⟩
              · exact ⟨Or.inr (Finset.mem_union_right _ hv'), by split_ifs <;> simp⟩
          · simp only [huI, and_false, ↓reduceIte, Finset.mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨rfl | hvB, rfl⟩
              · left; exact ⟨rfl, rfl⟩
              · rcases Finset.mem_union.mp hvB with hvI | hvD
                · right; left; exact ⟨v, hvI, rfl, rfl⟩
                · right; right; exact ⟨v, hvD, rfl, rfl⟩
            · rintro (⟨rfl, rfl⟩ | ⟨v', hv', rfl, rfl⟩ | ⟨v', hv', rfl, rfl⟩)
              · exact ⟨Or.inl rfl, rfl⟩
              · exact ⟨Or.inr (Finset.mem_union_left _ hv'), rfl⟩
              · exact ⟨Or.inr (Finset.mem_union_right _ hv'), rfl⟩
        have htarget_notF : target ∉ F := by
          rw [hF_eq, Finset.mem_union]; rintro (h1 | h2)
          · rcases Finset.mem_image.mp h1 with ⟨v', hv', heq⟩
            dsimp [target] at heq; split_ifs at heq with huI
            · have h1' := (Prod.mk.inj heq).1; have h2' := (Prod.mk.inj heq).2
              subst h1'; exact hji v' hv' h2'.symm
            · exact huI ((Prod.mk.inj heq).1 ▸ hv')
          · rcases Finset.mem_image.mp h2 with ⟨v', hv', heq⟩
            dsimp [target] at heq; split_ifs at heq with huI
            · exact Finset.disjoint_left.mp hD_disj hv' ((Prod.mk.inj heq).1 ▸ huI)
            · exact huD ((Prod.mk.inj heq).1 ▸ hv')
        -- Decodability of Pu gives H(S_{Pu.A_set} | W_D, Y_vec, Z_{F \ Tset}, K_T) = 0!
        have hdet_SPu : rvHc S.dist (S.sumSet Pu.A_set)
            (fun ω => (S.W_sub (D.image (fun v => (v, i_u v))) ω,
              (Y_vec ω, S.Z_sub (F \ Tset) ω, S.K_T Tset ω))) = 0 := by
          have hdec := hval.dec Pu
          let φ : (∀ _ : D.image (fun v => (v, i_u v)), Fin S.L → S.Fq) ×
              ((Fin U → S.Y1Type) × (∀ i : (F \ Tset : Finset (User U V)), S.ZType i.1) ×
                ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) →
              ((∀ _ : Pu.B, S.Y1Type) × (∀ _ : Pu.D, S.Y2Type)) := fun t =>
            (fun ⟨v, hv⟩ =>
              if hEq : Pu.A_u v = P.A_u v then t.2.1 v
              else S.g1 v (Pu.A_u v) (fun w =>
                -- Only v ∈ I_T \ {u} has Pu.A_u v = {i_u v} ≠ {i_u v, j_u v} = P.A_u v!
                have hvI : v ∈ I_T := by
                  by_contra hnot; apply hEq; simp only [Pu, hPA, hnot, ↓reduceIte]
                  split_ifs with hc
                  · exact absurd (hc.1 ▸ hc.2) hnot
                  · rfl
                have hwi : w.1 = i_u v := by
                  have hne : ¬ (v = u ∧ u ∈ I_T) := fun hc => hEq (by simp [Pu, hPA, hc.1, hc.2])
                  have := w.2; simpa [Pu, hne] using this
                have hvT : (v, w.1) ∈ Tset := Finset.mem_image.mpr ⟨v, hvI, by rw [hwi]⟩
                S.f1 (v, w.1) (t.2.2.2.1 ⟨(v, w.1), hvT⟩) (t.2.2.2.2 ⟨(v, w.1), hvT⟩)),
             fun ⟨v, hv⟩ =>
              S.g2 v {i_u v} Pu.A_set (fun w =>
                have hwi : w.1 = i_u v := Finset.mem_singleton.mp w.2
                if hvI : v ∈ I_T then
                  have hvT : (v, w.1) ∈ Tset := Finset.mem_image.mpr ⟨v, hvI, by rw [hwi]⟩
                  S.f2 (v, w.1) (t.2.2.2.1 ⟨(v, w.1), hvT⟩) (t.2.2.2.2 ⟨(v, w.1), hvT⟩) Pu.A_set
                else
                  have hvD : v ∈ D := (Finset.mem_union.mp hv).resolve_left hvI
                  have hvFT : (v, w.1) ∈ F \ Tset := by rw [hFT_sdiff]; exact Finset.mem_image.mpr ⟨v, hvD, by rw [hwi]⟩
                  have hvD' : (v, w.1) ∈ D.image (fun x => (x, i_u x)) := Finset.mem_image.mpr ⟨v, hvD, by rw [hwi]⟩
                  S.f2 (v, w.1) (t.1 ⟨(v, w.1), hvD'⟩) (t.2.2.1 ⟨(v, w.1), hvFT⟩) Pu.A_set))
          have hle := rvHc_cond_comp_le S.dist (S.sumSet Pu.A_set)
            (fun ω => (S.W_sub (D.image (fun v => (v, i_u v))) ω,
              (Y_vec ω, S.Z_sub (F \ Tset) ω, S.K_T Tset ω))) φ
          have hfn : (fun ω => φ (S.W_sub (D.image (fun v => (v, i_u v))) ω,
              (Y_vec ω, S.Z_sub (F \ Tset) ω, S.K_T Tset ω))) = (fun ω => (S.Y1_B Pu ω, S.Y2_D Pu ω)) := by
            funext ω; refine Prod.ext (funext fun ⟨v, hv⟩ => ?_) (funext fun ⟨v, hv⟩ => ?_)
            · dsimp only [φ, Scheme.Y1_B, Y_vec]
              by_cases hEq : Pu.A_u v = P.A_u v
              · simp only [hEq, ↓reduceDIte]
              · simp only [hEq, ↓reduceDIte]; rfl
            · simp only [φ, Scheme.Y2_D, Pu, Scheme.Y2_rv, Scheme.X2_rv, Scheme.W_sub, Scheme.Z_sub, Scheme.K_T, Scheme.Z_rv]
              congr 1; funext w; split_ifs <;> rfl
          rw [hfn] at hle
          linarith [rvHc_nonneg S.dist (S.sumSet Pu.A_set)
            (fun ω => (S.W_sub (D.image (fun v => (v, i_u v))) ω, (Y_vec ω, S.Z_sub (F \ Tset) ω, S.K_T Tset ω)))]
        -- Since W_target = S_{Pu.A_set} - S_F, H(W_target | W_D, Y_vec, Z_{F \ Tset}, K_T) = 0!
        have hdet_tgt : rvHc S.dist (S.W_rv target)
            (fun ω => (S.W_sub (D.image (fun v => (v, i_u v))) ω,
              (Y_vec ω, S.Z_sub (F \ Tset) ω, S.K_T Tset ω))) = 0 := by
          let ψ : (Fin S.L → S.Fq) × ((∀ _ : D.image (fun v => (v, i_u v)), Fin S.L → S.Fq) ×
              ((Fin U → S.Y1Type) × (∀ i : (F \ Tset : Finset (User U V)), S.ZType i.1) ×
                ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)))) → (Fin S.L → S.Fq) := fun t l =>
            t.1 l - (∑ i ∈ Tset.attach, t.2.2.2.2.1 i l) - (∑ i ∈ (D.image (fun v => (v, i_u v))).attach, t.2.1 i l)
          have hdet_t := rvHc_eq_zero_of_det S.dist (S.W_rv target)
            (fun ω => (S.sumSet Pu.A_set ω, (S.W_sub (D.image (fun v => (v, i_u v))) ω,
              (Y_vec ω, S.Z_sub (F \ Tset) ω, S.K_T Tset ω)))) ψ (fun ω => by
                funext l; simp only [ψ, Scheme.sumSet, Scheme.W_sub, Scheme.K_T, Scheme.W_rv]
                rw [hPu_A, Finset.sum_insert htarget_notF, hF_eq,
                  Finset.sum_attach Tset (fun i => ω.1 i l),
                  Finset.sum_attach (D.image (fun v => (v, i_u v))) (fun i => ω.1 i l)]
                have hdTD : Disjoint Tset (D.image (fun v => (v, i_u v))) := by
                  rw [Finset.disjoint_left]; intro x hx1 hx2
                  rcases Finset.mem_image.mp hx1 with ⟨v1, hv1, rfl⟩
                  rcases Finset.mem_image.mp hx2 with ⟨v2, hv2, heq⟩
                  exact Finset.disjoint_left.mp hD_disj hv2 ((Prod.mk.inj heq).1 ▸ hv1)
                rw [Finset.sum_union hdTD]; ring)
          exact rvHc_zero_of_trans S.dist (S.W_rv target) (S.sumSet Pu.A_set)
            (fun ω => (S.W_sub (D.image (fun v => (v, i_u v))) ω,
              (Y_vec ω, S.Z_sub (F \ Tset) ω, S.K_T Tset ω))) hdet_t hdet_SPu
        exact rvHc_zero_of_trans S.dist (S.W_rv target) (S.W_sub (D.image (fun v => (v, i_u v))))
          (fun ω => (Y_vec ω, S.Z_sub (F \ Tset) ω, S.K_T Tset ω)) hdet_tgt hdet_WD
    have heq : rvHc S.dist (S.W_sub W_nc) (fun ω => (Y_vec ω, S.Z_sub (F \ Tset) ω, S.K_T Tset ω)) =
        rvHc S.dist (restrictRV S.W_rv W_nc) (fun ω => (Y_vec ω, S.Z_sub (F \ Tset) ω, S.K_T Tset ω)) := rfl
    linarith [rvHc_nonneg S.dist (S.W_sub W_nc) (fun ω => (Y_vec ω, S.Z_sub (F \ Tset) ω, S.K_T Tset ω))]
  -- Step 1b: Chain rule on (W_nc, (Y_vec, Z_{F \ Tset})) | K_T:
  -- U * L log₂ q + H(Y_vec, Z_{F \ Tset} | W_nc, K_T) = H(Y_vec, Z_{F \ Tset} | K_T)
  --   ≤ H(Y_vec) + H(Z_{F \ Tset} | Z_T) ≤ U * R_Y1 * L log₂ q + H(Z_{F \ Tset} | Z_T)!
  have hWnc_ent : rvHc S.dist (S.W_sub W_nc) (S.K_T Tset) =
      (U : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
    have h1 := S.rvHc_W_sub_given_W_ZSigma W_nc Tset
    rw [Finset.sdiff_eq_self_of_disjoint hWnc_disj, hWnc_card] at h1
    have hle1 : rvHc S.dist (S.W_sub W_nc) (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω)) ≤
        rvHc S.dist (S.W_sub W_nc) (S.K_T Tset) :=
      rvHc_cond_comp_le S.dist (S.W_sub W_nc) (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω))
        (fun t => (t.1, fun i : Tset => S.keyAssign i.1 t.2))
    have hub := rvHc_le_log2_card S.dist (S.W_sub W_nc) (S.K_T Tset)
    have hcard : log2 (Fintype.card (∀ _ : W_nc, Fin S.L → S.Fq) : ℝ) =
        (U : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
      rw [Fintype.card_fun, Fintype.card_coe, hWnc_card]
      unfold log2; push_cast; rw [Real.log_pow, mul_div_assoc]; congr 1; exact S.log2_card_vec
    rw [hcard] at hub; linarith
  have hcr1 := rvHc_chain_rule S.dist (S.W_sub W_nc) (fun ω => (Y_vec ω, S.Z_sub (F \ Tset) ω)) (S.K_T Tset)
  have hcr2 := rvHc_chain_rule S.dist (fun ω => (Y_vec ω, S.Z_sub (F \ Tset) ω)) (S.W_sub W_nc) (S.K_T Tset)
  have hsw := rvHc_equiv_left S.dist (fun ω => (S.W_sub W_nc ω, (Y_vec ω, S.Z_sub (F \ Tset) ω)))
    (Equiv.prodComm _ _) (S.K_T Tset)
  dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
  have hY_ub : rvHc S.dist (fun ω => (Y_vec ω, S.Z_sub (F \ Tset) ω)) (S.K_T Tset) ≤
      (U : ℝ) * S.R_Y1 * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) +
        rvHc S.dist (S.Z_sub (F \ Tset)) (S.Z_sub Tset) := by
    have hcrY := rvHc_chain_rule S.dist Y_vec (S.Z_sub (F \ Tset)) (S.K_T Tset)
    have hY_card := rvHc_le_log2_card S.dist Y_vec (S.K_T Tset)
    have hcardY : log2 (Fintype.card (Fin U → S.Y1Type) : ℝ) =
        (U : ℝ) * S.R_Y1 * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
      rw [Fintype.card_fun, Fintype.card_fin]; unfold log2 Scheme.R_Y1; push_cast
      rw [Real.log_pow, mul_div_assoc, mul_assoc]; congr 1; exact (div_mul_cancel₀ _ (ne_of_gt hLpos)).symm
    have hZ_red := rvHc_conditioning_reduces S.dist (S.Z_sub (F \ Tset)) Y_vec (S.K_T Tset)
    have hZ_drop := rvHc_Z_sub_drop_WT S (F \ Tset) Tset
    linarith
  -- Step 1c: H(Y_vec, Z_{F \ Tset} | W_nc, K_T) ≥ H(Y_vec, V_DP | W_nc, K_T) = H(Y_vec | W_nc, K_T) + α_{D, P} ≥ U * L log₂ q + α_{D, P}!
  have hV_det : rvHc S.dist (fun ω => (Y_vec ω, V_DP ω))
      (fun ω => ((Y_vec ω, S.Z_sub (F \ Tset) ω), (S.W_sub W_nc ω, S.K_T Tset ω))) = 0 := by
    let φ : ((Fin U → S.Y1Type) × (∀ i : (F \ Tset : Finset (User U V)), S.ZType i.1)) ×
        ((∀ _ : W_nc, Fin S.L → S.Fq) × ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) →
        ((Fin U → S.Y1Type) × (∀ _ : D, S.Y2Type)) := fun t =>
      (t.1.1, fun u =>
        have hu_notI : u.1 ∉ I_T := fun h => Finset.disjoint_left.mp hD_disj u.2 h
        have huW : (u.1, i_u u.1) ∈ W_nc := Finset.mem_image.mpr ⟨u.1, Finset.mem_univ _, by simp [hu_notI]⟩
        have huFT : (u.1, i_u u.1) ∈ F \ Tset := by rw [hFT_sdiff]; exact Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩
        S.g2 u.1 {i_u u.1} P.A_set (fun v =>
          have hvi : v.1 = i_u u.1 := Finset.mem_singleton.mp v.2
          S.f2 (u.1, v.1) (t.2.1 ⟨(u.1, i_u u.1), huW⟩)
            (cast (congrArg (fun x => S.ZType (u.1, x)) hvi.symm) (t.1.2 ⟨(u.1, i_u u.1), huFT⟩)) P.A_set))
    refine rvHc_eq_zero_of_det S.dist _ _ φ fun ω => ?_
    refine Prod.ext rfl (funext fun u => ?_)
    simp only [φ, V_DP, Scheme.Y2_rv, Scheme.X2_rv, Scheme.W_sub, Scheme.Z_sub, Scheme.Z_rv]
    congr 1; funext ⟨v, hv⟩; have hvi : v = i_u u.1 := Finset.mem_singleton.mp hv; subst hvi; rfl
  have hcV1 := rvHc_chain_rule S.dist (fun ω => (Y_vec ω, S.Z_sub (F \ Tset) ω))
    (fun ω => (Y_vec ω, V_DP ω)) (fun ω => (S.W_sub W_nc ω, S.K_T Tset ω))
  have hcV2 := rvHc_chain_rule S.dist (fun ω => (Y_vec ω, V_DP ω))
    (fun ω => (Y_vec ω, S.Z_sub (F \ Tset) ω)) (fun ω => (S.W_sub W_nc ω, S.K_T Tset ω))
  have hswV := rvHc_equiv_left S.dist
    (fun ω => ((Y_vec ω, S.Z_sub (F \ Tset) ω), (Y_vec ω, V_DP ω)))
    (Equiv.prodComm _ _) (fun ω => (S.W_sub W_nc ω, S.K_T Tset ω))
  dsimp only [Equiv.prodComm_apply, Prod.swap] at hswV
  have hnnV := rvHc_nonneg S.dist (fun ω => (Y_vec ω, S.Z_sub (F \ Tset) ω))
    (fun ω => ((Y_vec ω, V_DP ω), (S.W_sub W_nc ω, S.K_T Tset ω)))
  have hcrYV := rvHc_chain_rule S.dist Y_vec V_DP (fun ω => (S.W_sub W_nc ω, S.K_T Tset ω))
  -- H(Y_vec | W_nc, K_T) ≥ U * L * log₂ q by Round-1 server privacy + UL bounds!
  have hY_ge : (U : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
      rvHc S.dist Y_vec (fun ω => (S.W_sub W_nc ω, S.K_T Tset ω)) := by
    have hne : ∀ u : Fin U, ((P.A_u u).image (fun v => (u, v)) \ Tset).Nonempty := fun u => by
      by_cases huI : u ∈ I_T
      · refine ⟨(u, j_u u), Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨j_u u, by rw [hPA u, if_pos huI]; simp, rfl⟩, ?_⟩⟩
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨u', hu', heq⟩
        have h1' := (Prod.mk.inj heq).1; have h2' := (Prod.mk.inj heq).2
        subst h1'; exact hji u' hu' h2'.symm
      · refine ⟨(u, i_u u), Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨i_u u, by rw [hPA u, if_neg huI]; simp, rfl⟩, ?_⟩⟩
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨u', hu', heq⟩
        exact huI ((Prod.mk.inj heq).1 ▸ hu')
    have hUL := S.lem_round1_UL_bounds hadm hval P.A_u P.hA Tset (by omega) hne
    have hpriv := S.lem_round1_server_privacy hadm hval P.A_u P.hA Tset (by omega)
    have hdp := rvIc_zero_of_comp_left S.dist (S.W_sub (Finset.univ \ Tset))
      (fun w (i : W_nc) => w ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => Finset.disjoint_left.mp hWnc_disj i.2 h⟩⟩)
      Y_vec (S.K_T Tset) hpriv
    rw [rvIc_symm] at hdp
    have heq := rvHc_eq_of_rvIc_zero S.dist Y_vec (S.W_sub W_nc) (S.K_T Tset) hdp
    linarith [hUL.1, hUL.2.1]
  -- Step 1d: Combine with Cluster Multi-Information (Theorem 2 Part 1) on (B_F, C_u = {i_u}, Tset)!
  have hcmi := thm_cluster_mi_part1 S hadm hval B_F hBF_card (fun u => {i_u u}) (fun _ _ => by simp)
    Tset (by change Tset ⊆ F; rw [hF_eq]; exact Finset.subset_union_left) (by omega)
  have hsum_cmi : ∑ u ∈ B_F, rvHc S.dist (S.Z_sub (({i_u u} : Finset (Fin V)).image (fun v => (u, v)) \ Tset)) (S.Z_sub Tset) =
      ∑ u ∈ D, rvHc S.dist (S.Z_rv (u, i_u u)) (S.Z_sub Tset) := by
    rw [Finset.sum_union hD_disj.symm]
    have h0I : ∑ u ∈ I_T, rvHc S.dist (S.Z_sub (({i_u u} : Finset (Fin V)).image (fun v => (u, v)) \ Tset)) (S.Z_sub Tset) = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      have hemp : ({i_u u} : Finset (Fin V)).image (fun v => (u, v)) \ Tset = ∅ := by
        rw [Finset.sdiff_eq_empty_iff_subset]; intro i hi
        rcases Finset.mem_image.mp hi with ⟨v, hv, rfl⟩
        rw [Finset.mem_singleton.mp hv]; exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
      rw [hemp]
      exact rvHc_eq_zero_of_det S.dist (S.Z_sub ∅) (S.Z_sub Tset)
        (fun _ ⟨_, hi⟩ => absurd hi (Finset.notMem_empty _)) (fun _ => funext fun ⟨_, hi⟩ => absurd hi (Finset.notMem_empty _))
    have hD_eq : ∑ u ∈ D, rvHc S.dist (S.Z_sub (({i_u u} : Finset (Fin V)).image (fun v => (u, v)) \ Tset)) (S.Z_sub Tset) =
        ∑ u ∈ D, rvHc S.dist (S.Z_rv (u, i_u u)) (S.Z_sub Tset) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hs : ({i_u u} : Finset (Fin V)).image (fun v => (u, v)) \ Tset = {(u, i_u u)} := by
        ext i; simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨v, rfl, rfl⟩, _⟩; rfl
        · rintro rfl; refine ⟨⟨i_u u, rfl, rfl⟩, ?_⟩
          intro hmem; rcases Finset.mem_image.mp hmem with ⟨u', hu', heq⟩
          exact Finset.disjoint_left.mp hD_disj hu ((Prod.mk.inj heq).1 ▸ hu')
      rw [hs]
      let e1 : (∀ i : ({(u, i_u u)} : Finset (User U V)), S.ZType i.1) ≃ S.ZType (u, i_u u) :=
        { toFun := fun f => f ⟨(u, i_u u), Finset.mem_singleton_self _⟩
          invFun := fun z ⟨i, hi⟩ => (Finset.mem_singleton.mp hi) ▸ z
          left_inv := fun f => by funext ⟨i, hi⟩; have := Finset.mem_singleton.mp hi; subst this; rfl
          right_inv := fun _ => rfl }
      have he := rvHc_equiv_left S.dist (S.Z_sub {(u, i_u u)}) e1 (S.Z_sub Tset)
      have hfn : (fun ω => e1 (S.Z_sub {(u, i_u u)} ω)) = S.Z_rv (u, i_u u) := rfl
      rw [hfn] at he; exact he.symm
    linarith
  have hcomb : ((U : ℝ) + 1 - (U : ℝ) * (S.R_Y1 - 1)) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) +
      rvHc S.dist V_DP (fun ω => (Y_vec ω, S.W_sub W_nc ω, S.K_T Tset ω)) ≤
      ∑ u ∈ D, rvHc S.dist (S.Z_rv (u, i_u u)) (S.Z_sub Tset) := by
    have hring : ((U : ℝ) + 1 - (U : ℝ) * (S.R_Y1 - 1)) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) =
        2 * ((U : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) -
          (U : ℝ) * S.R_Y1 * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) +
          (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) := by ring
    have hdet_W' : rvHc S.dist (S.W_sub W_nc)
        (fun ω => ((Y_vec ω, S.Z_sub (F \ Tset) ω), S.K_T Tset ω)) = 0 :=
      le_antisymm
        (le_trans (rvHc_cond_comp_le S.dist (S.W_sub W_nc)
            (fun ω => ((Y_vec ω, S.Z_sub (F \ Tset) ω), S.K_T Tset ω)) (fun t => (t.1.1, t.1.2, t.2)))
          (le_of_eq hdet_W))
        (rvHc_nonneg _ _ _)
    dsimp only at hcmi
    change rvHc S.dist (S.Z_sub (F \ Tset)) (S.Z_sub Tset) + (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) ≤
      ∑ u ∈ B_F, rvHc S.dist (S.Z_sub (({i_u u} : Finset (Fin V)).image (fun v => (u, v)) \ Tset)) (S.Z_sub Tset) at hcmi
    linarith
  rw [div_mul_eq_mul_div, ← add_div]
  exact div_le_div_of_nonneg_right hcomb (le_of_lt hk_pos)

set_option maxHeartbeats 4800000 in
/-- **Appendix C, Step 2 + Elimination (Finite-scheme unlimited-`(x, y)` bounds for `V₀ = 1`)**:
    For every valid scheme `S` with `V₀ = 1` (`0 ≤ T ≤ U₀ - 2`, `k = U₀ - T ≥ 2`, `η = S.R_Y1 - 1`),
    and any `T`-subset `Tset` in `T` distinct relays `I_T`, writing
    `R_Z_bar = (1 / (U - T)) * ∑_{u ∉ I_T} H(Z_{i_u} | Z_T) / (L log₂ q)`:
    1. When `T = 0`: `1 + (U - 1)/U₀ - ((U - 1)*(U₀ - 1) - U₀)/U₀ * (R_Σ - U) ≤ S.R_Z`.
    2. For all `0 ≤ T ≤ U₀ - 2`: `R_Z^∞(U, U₀, T) - c_η * η ≤ R_Z_bar` for an explicit constant `c_η ≥ 0`
       depending only on `(U, U₀, T)` (so taking `η → 0` yields `R_Z ≥ R_Z^∞(U, U₀, T)` and
       `R_Σ ≥ U + T * R_Z^∞(U, U₀, T)` on `R_star ∩ {R_{Y_1} = 1}`)! -/
theorem scheme_v01_perm_avg_step (S : Scheme U U₀ V 1 T) (hadm : Admissible U U₀ V 1 T)
    (hval : S.IsValid)
    (I_T : Finset (Fin U)) (hIT_card : I_T.card = T)
    (i_u j_u : Fin U → Fin V) (hji : ∀ u ∈ I_T, j_u u ≠ i_u u) :
    let Tset : Finset (User U V) := I_T.image (fun u => (u, i_u u))
    let k : ℝ := ((U₀ - T : ℕ) : ℝ)
    let n : ℝ := ((U - T - 1 : ℕ) : ℝ)
    let η : ℝ := S.R_Y1 - 1
    let RZ_bar : ℝ := (∑ u ∈ Finset.univ \ I_T, rvHc S.dist (S.Z_rv (u, i_u u)) (S.Z_sub Tset)) /
        (((U - T : ℕ) : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)))
    ∃ α_bar : ℝ, 0 ≤ α_bar ∧
      ((U : ℝ) + 1 - (U : ℝ) * η) / k + α_bar / k ≤ RZ_bar ∧
      1 + n / k - (n * (k - 1) - k) / k * α_bar ≤ RZ_bar ∧
      (T = 0 → α_bar ≤ S.R_Sigma - (U : ℝ)) := by
  have ⟨hU0, hUU0, _, hVV0, hT⟩ := hadm
  intro Tset k n η RZ_bar
  have hLpos := S.L_log2_pos
  set kN := U₀ - T
  set nN := U - T - 1
  set mN := U - T
  have hk2 : 2 ≤ kN := by omega
  have hn_ge_k : kN ≤ nN := by omega
  have hn2 : 2 ≤ nN := by omega
  have hm_eq : mN = nN + 1 := by omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (mN : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Index Finset.univ \ I_T (size mN = U - T) by eRem : Fin mN ≃ (univ \ I_T)
  have hRem_card : (Finset.univ \ I_T : Finset (Fin U)).card = mN := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, hIT_card]
  let eRem : Fin mN ≃ (Finset.univ \ I_T : Finset (Fin U)) := ((Finset.univ \ I_T).equivFinOfCardEq hRem_card).symm
  -- Fixed unimodular family S_unimod : Fin nN → Finset (Fin nN) of size kN - 1 or kN!
  obtain ⟨S_unimod, hS_card, _, hS_unit⟩ := lem_unimod_matrix hn2 (by omega : 1 ≤ kN - 1) (by omega : kN - 1 ≤ nN - 1)
  -- For each ℓ : Fin nN, pick a (kN - 1)-subset S_tim ℓ ⊆ S_unimod ℓ!
  have hex_tim : ∀ ℓ : Fin nN, ∃ St : Finset (Fin nN), St ⊆ S_unimod ℓ ∧ St.card = kN - 1 := fun ℓ => by
    have hge : kN - 1 ≤ (S_unimod ℓ).card := by rcases hS_card ℓ with h1 | h2 <;> omega
    exact Finset.exists_subset_card_eq hge
  choose S_tim hStim_sub hStim_card using hex_tim
  -- Embed Fin nN into Fin mN as {1, ..., nN} (leaving 0 as anchor!)
  let emb : Fin nN → Fin mN := fun j => ⟨j.1 + 1, by omega⟩
  have hemb_inj : Function.Injective emb := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega)
  let D_ℓ : Fin nN → Finset (Fin mN) := fun ℓ => insert ⟨0, by omega⟩ ((S_tim ℓ).image emb)
  have hDℓ_card : ∀ ℓ, (D_ℓ ℓ).card = kN := fun ℓ => by
    have h0n : (⟨0, by omega⟩ : Fin mN) ∉ (S_tim ℓ).image emb := by
      rw [Finset.mem_image]; rintro ⟨j, _, hj⟩; have := congrArg Fin.val hj; dsimp [emb] at this; omega
    rw [Finset.card_insert_of_notMem h0n, Finset.card_image_of_injective _ hemb_inj, hStim_card ℓ]; omega
  -- Common Round-1 arrival sets A_r1 and transcript Y_vec
  let A_r1 : Fin U → Finset (Fin V) := fun u => if u ∈ I_T then {i_u u, j_u u} else {i_u u}
  have hAr1_card : ∀ u, 1 ≤ (A_r1 u).card := fun u => by
    dsimp [A_r1]; split_ifs with hu
    · rw [Finset.card_pair (hji u hu).symm]; omega
    · simp
  let Y_vec : S.Ω → (Fin U → S.Y1Type) := fun ω u => S.Y1_rv u (A_r1 u) ω
  let W_nc : Finset (User U V) := Finset.univ.image (fun u => if u ∈ I_T then (u, j_u u) else (u, i_u u))
  -- For each π : Equiv.Perm (Fin mN) and ℓ : Fin nN, define admissible pattern P_π ℓ!
  let uOf : Equiv.Perm (Fin mN) → Fin mN → Fin U := fun π x => (eRem (π x)).1
  have huOf_notI : ∀ π x, uOf π x ∉ I_T := fun π x => (Finset.mem_sdiff.mp (eRem (π x)).2).2
  have huOf_inj : ∀ π, Function.Injective (uOf π) := fun π => Subtype.val_injective.comp (eRem.injective.comp π.injective)
  let mkPat : Equiv.Perm (Fin mN) → Fin nN → AdmissiblePattern U U₀ V 1 := fun π ℓ =>
    let B_πℓ : Finset (Fin U) := I_T ∪ (insert ⟨0, by omega⟩ ((S_unimod ℓ).image emb)).image (uOf π)
    let D_πℓ : Finset (Fin U) := I_T ∪ (D_ℓ ℓ).image (uOf π)
    { A_u := A_r1, hA := hAr1_card
      B := B_πℓ
      hB := by
        have hd : Disjoint I_T ((insert ⟨0, by omega⟩ ((S_unimod ℓ).image emb)).image (uOf π)) := by
          rw [Finset.disjoint_left]; intro u huI hu2
          rcases Finset.mem_image.mp hu2 with ⟨x, _, rfl⟩; exact huOf_notI π x huI
        have h0n : (⟨0, by omega⟩ : Fin mN) ∉ (S_unimod ℓ).image emb := by
          rw [Finset.mem_image]; rintro ⟨j, _, hj⟩; have := congrArg Fin.val hj; dsimp [emb] at this; omega
        rw [Finset.card_union_of_disjoint hd, hIT_card, Finset.card_image_of_injective _ (huOf_inj π),
          Finset.card_insert_of_notMem h0n, Finset.card_image_of_injective _ hemb_inj]
        rcases hS_card ℓ with h1 | h2 <;> omega
      C_u := fun u => {i_u u}
      hC_sub := fun u _ => by dsimp [A_r1]; split_ifs <;> simp
      hC_card := fun _ _ => by simp
      D := D_πℓ
      hD_sub := Finset.union_subset_union_right (Finset.image_subset_image
        (Finset.insert_subset_insert _ (Finset.image_subset_image (hStim_sub ℓ))))
      hD_card := by
        have hd : Disjoint I_T ((D_ℓ ℓ).image (uOf π)) := by
          rw [Finset.disjoint_left]; intro u huI hu2
          rcases Finset.mem_image.mp hu2 with ⟨x, _, rfl⟩; exact huOf_notI π x huI
        rw [Finset.card_union_of_disjoint hd, hIT_card, Finset.card_image_of_injective _ (huOf_inj π), hDℓ_card ℓ]
        omega }
  -- Define α(π, ℓ) := H(V_{π(D_ℓ), mkPat π ℓ} | Y_vec, W_nc, K_T) / (L log₂ q) ≥ 0!
  let V_DP : (π : Equiv.Perm (Fin mN)) → (ℓ : Fin nN) → S.Ω → (∀ _ : (D_ℓ ℓ).image (uOf π), S.Y2Type) :=
    fun π ℓ ω u => S.Y2_rv u.1 {i_u u.1} (mkPat π ℓ).A_set ω
  let α_fn : Equiv.Perm (Fin mN) → Fin nN → ℝ := fun π ℓ =>
    rvHc S.dist (V_DP π ℓ) (fun ω => (Y_vec ω, S.W_sub W_nc ω, S.K_T Tset ω)) /
      ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))
  let Nperm : ℝ := (Fintype.card (Equiv.Perm (Fin mN)) : ℝ)
  have hNperm_pos : (0 : ℝ) < Nperm := Nat.cast_pos.mpr Fintype.card_pos
  let α_bar : ℝ := (∑ π : Equiv.Perm (Fin mN), ∑ ℓ : Fin nN, α_fn π ℓ) / (Nperm * n)
  have hα_nn : 0 ≤ α_bar := by
    refine div_nonneg (Finset.sum_nonneg fun π _ => Finset.sum_nonneg fun ℓ _ => ?_) (mul_nonneg (le_of_lt hNperm_pos) (le_of_lt hn_pos))
    exact div_nonneg (rvHc_nonneg _ _ _) (le_of_lt hLpos)
  -- Symmetry over π : Equiv.Perm (Fin mN): for any fixed x ∈ Fin mN,
  -- ∑ π, f (uOf π x) = (Nperm / mN) * ∑ u ∈ univ \ I_T, f u!
  have hperm_symm : ∀ (f : Fin U → ℝ) (x : Fin mN),
      ∑ π : Equiv.Perm (Fin mN), f (uOf π x) =
        (Nperm / (mN : ℝ)) * ∑ u ∈ Finset.univ \ I_T, f u := fun f x => by
    have hfib : ∀ y : Fin mN, (Finset.univ.filter fun π : Equiv.Perm (Fin mN) => π x = y).card * mN =
        Fintype.card (Equiv.Perm (Fin mN)) := fun y => by
      have hconst : ∀ y₁ y₂ : Fin mN,
          (Finset.univ.filter fun π : Equiv.Perm (Fin mN) => π x = y₁).card =
          (Finset.univ.filter fun π : Equiv.Perm (Fin mN) => π x = y₂).card := fun y₁ y₂ => by
        refine Finset.card_bij (fun π _ => Equiv.swap y₁ y₂ * π) ?_ ?_ ?_
        · intro π hπ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
          simp [Equiv.Perm.mul_apply, hπ]
        · intro π₁ _ π₂ _ h; exact mul_left_cancel h
        · intro π hπ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
          refine ⟨Equiv.swap y₁ y₂ * π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Equiv.Perm.mul_apply, hπ]⟩,
            by simp [← mul_assoc]⟩
      have hsum : ∑ y' : Fin mN, (Finset.univ.filter fun π : Equiv.Perm (Fin mN) => π x = y').card =
          Fintype.card (Equiv.Perm (Fin mN)) := by
        rw [← Finset.card_biUnion]
        · have : (Finset.univ : Finset (Fin mN)).biUnion (fun y' => Finset.univ.filter fun π : Equiv.Perm (Fin mN) => π x = y') =
              Finset.univ := by ext π; simp
          rw [this, Finset.card_univ]
        · intro y₁ _ y₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro π h1 h2; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact hne (h1.symm.trans h2)
      have hsum2 : ∑ y' : Fin mN, (Finset.univ.filter fun π : Equiv.Perm (Fin mN) => π x = y').card =
          mN * (Finset.univ.filter fun π : Equiv.Perm (Fin mN) => π x = y).card := by
        calc _ = ∑ _y' : Fin mN, (Finset.univ.filter fun π : Equiv.Perm (Fin mN) => π x = y).card :=
              Finset.sum_congr rfl fun y' _ => hconst y' y
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      linarith
    calc ∑ π : Equiv.Perm (Fin mN), f (uOf π x)
        = ∑ y : Fin mN, ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin mN) => π x = y), f (uOf π x) := by
          rw [← Finset.sum_biUnion]
          · have : (Finset.univ : Finset (Fin mN)).biUnion (fun y => Finset.univ.filter fun π : Equiv.Perm (Fin mN) => π x = y) =
                Finset.univ := by ext π; simp
            rw [this]
          · intro y₁ _ y₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
            intro π h1 h2; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact hne (h1.symm.trans h2)
      _ = ∑ y : Fin mN, (Nperm / (mN : ℝ)) * f (eRem y).1 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          have h1 : ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin mN) => π x = y), f (uOf π x) =
              ∑ _π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin mN) => π x = y), f (eRem y).1 :=
            Finset.sum_congr rfl fun π hπ => by simp only [uOf, (Finset.mem_filter.mp hπ).2]
          rw [h1, Finset.sum_const, nsmul_eq_mul]
          congr 1; have hf : ((Finset.univ.filter fun π : Equiv.Perm (Fin mN) => π x = y).card : ℝ) * (mN : ℝ) = Nperm := by
            dsimp only [Nperm]; exact_mod_cast hfib y
          field_simp [ne_of_gt hm_pos]; linarith
      _ = (Nperm / (mN : ℝ)) * ∑ y : Fin mN, f (eRem y).1 := by rw [← Finset.mul_sum]
      _ = (Nperm / (mN : ℝ)) * ∑ u ∈ Finset.univ \ I_T, f u := by
          congr 1; rw [← Finset.sum_coe_sort (Finset.univ \ I_T) f]
          exact Fintype.sum_equiv eRem _ _ fun _ => rfl
  -- Bound 1: Average lem_v01_relay_recon over all (π, ℓ)!
  have hbound1 : ((U : ℝ) + 1 - (U : ℝ) * η) / k + α_bar / k ≤ RZ_bar := by
    have hper : ∀ (π : Equiv.Perm (Fin mN)) (ℓ : Fin nN),
        ((U : ℝ) + 1 - (U : ℝ) * η) / k + α_fn π ℓ / k ≤
          (∑ u ∈ (D_ℓ ℓ).image (uOf π), rvHc S.dist (S.Z_rv (u, i_u u)) (S.Z_sub Tset)) /
            (k * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) := fun π ℓ => by
      have hrec := lem_v01_relay_recon S hadm hval I_T hIT_card i_u j_u hji
        ((D_ℓ ℓ).image (uOf π))
        (by rw [Finset.disjoint_left]; intro u hu1 hu2
            rcases Finset.mem_image.mp hu1 with ⟨x, _, rfl⟩; exact huOf_notI π x hu2)
        (by rw [Finset.card_image_of_injective _ (huOf_inj π), hDℓ_card ℓ])
        (mkPat π ℓ) (fun _ => rfl) (Finset.union_subset_union_right (Finset.image_subset_image
          (Finset.insert_subset_insert _ (Finset.image_subset_image (hStim_sub ℓ))))) (fun _ _ => rfl)
      have hdiv := div_le_div_of_nonneg_right hrec (le_of_lt hLpos)
      dsimp only [α_fn, η, k] at hk_pos ⊢
      have h1 : (((U : ℝ) + 1 - (U : ℝ) * (S.R_Y1 - 1)) / ((U₀ - T : ℕ) : ℝ) *
          ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) +
          rvHc S.dist (V_DP π ℓ) (fun ω => (Y_vec ω, S.W_sub W_nc ω, S.K_T Tset ω)) / ((U₀ - T : ℕ) : ℝ)) /
          ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) =
          ((U : ℝ) + 1 - (U : ℝ) * (S.R_Y1 - 1)) / ((U₀ - T : ℕ) : ℝ) +
          rvHc S.dist (V_DP π ℓ) (fun ω => (Y_vec ω, S.W_sub W_nc ω, S.K_T Tset ω)) /
            ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) / ((U₀ - T : ℕ) : ℝ) := by
        rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hLpos), div_right_comm]
      have h2 : (∑ u ∈ (D_ℓ ℓ).image (uOf π), rvHc S.dist (S.Z_rv (u, i_u u)) (S.Z_sub Tset)) /
          ((U₀ - T : ℕ) : ℝ) / ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) =
          (∑ u ∈ (D_ℓ ℓ).image (uOf π), rvHc S.dist (S.Z_rv (u, i_u u)) (S.Z_sub Tset)) /
            (((U₀ - T : ℕ) : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) :=
        div_div _ _ _
      linarith
    -- Sum hper over π and ℓ, then divide by Nperm * n!
    have hsum_all := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) =>
      Finset.sum_le_sum fun ℓ (_ : ℓ ∈ Finset.univ) => hper π ℓ
    have hrhs_eq : ∑ π : Equiv.Perm (Fin mN), ∑ ℓ : Fin nN,
        (∑ u ∈ (D_ℓ ℓ).image (uOf π), rvHc S.dist (S.Z_rv (u, i_u u)) (S.Z_sub Tset)) /
          (k * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) = Nperm * n * RZ_bar := by
      simp_rw [← Finset.sum_div]
      rw [Finset.sum_comm]
      have hinner : ∀ ℓ : Fin nN, ∑ π : Equiv.Perm (Fin mN),
          ∑ u ∈ (D_ℓ ℓ).image (uOf π), rvHc S.dist (S.Z_rv (u, i_u u)) (S.Z_sub Tset) =
          k * (Nperm / (mN : ℝ)) * ∑ u ∈ Finset.univ \ I_T, rvHc S.dist (S.Z_rv (u, i_u u)) (S.Z_sub Tset) := fun ℓ => by
        simp_rw [Finset.sum_image (fun _ _ _ _ h => huOf_inj _ h)]
        rw [Finset.sum_comm]
        simp_rw [hperm_symm (fun u => rvHc S.dist (S.Z_rv (u, i_u u)) (S.Z_sub Tset))]
        rw [Finset.sum_const, hDℓ_card ℓ, nsmul_eq_mul, mul_assoc]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [RZ_bar, k, n, mN] at hk_pos hm_pos ⊢
      field_simp [ne_of_gt hk_pos, ne_of_gt hLpos, ne_of_gt hm_pos]; ring
    rw [hrhs_eq] at hsum_all
    have hlhs_eq : ∑ π : Equiv.Perm (Fin mN), ∑ ℓ : Fin nN, (((U : ℝ) + 1 - (U : ℝ) * η) / k + α_fn π ℓ / k) =
        Nperm * n * (((U : ℝ) + 1 - (U : ℝ) * η) / k + α_bar / k) := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div]
      dsimp only [α_bar]; field_simp [ne_of_gt hNperm_pos, ne_of_gt hn_pos, ne_of_gt hk_pos]; ring
    rw [hlhs_eq] at hsum_all
    exact le_of_mul_le_mul_left hsum_all (mul_pos hNperm_pos hn_pos)
  -- Bound 2: Permutation-averaged unimodular converse retaining Round-2 noise (Appendix C Step 2)!
  have hTset_card : Tset.card = T := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), hIT_card]
  have hbound2 : 1 + n / k - (n * (k - 1) - k) / k * α_bar ≤ RZ_bar := by
    have hprivY := S.lem_round1_server_privacy hadm hval A_r1 hAr1_card Tset (by rw [hTset_card])
    let J_T : Finset (User U V) := I_T.image (fun u => (u, j_u u))
    have hJT_disj_T : Disjoint J_T Tset := by
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_image.mp h1 with ⟨u, huI, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨u', hu', heq⟩
      have h1' := (Prod.mk.inj heq).1; have h2' := (Prod.mk.inj heq).2
      exact hji u huI (h2'.symm.trans (congrArg i_u h1'))
    have hper_π : ∀ π : Equiv.Perm (Fin mN),
        (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) +
          ∑ ℓ : Fin nN, rvHc S.dist (S.Y2_rv (uOf π ⟨0, by omega⟩) {i_u (uOf π ⟨0, by omega⟩)} (mkPat π ℓ).A_set)
            (fun ω => (Y_vec ω, S.K_T Tset ω)) -
          (1 - 1 / n) * ∑ ℓ : Fin nN, rvHc S.dist
            (S.Y2_rv (uOf π ⟨0, by omega⟩) {i_u (uOf π ⟨0, by omega⟩)} (mkPat π ℓ).A_set)
            (fun ω => (Y_vec ω, S.W_sub W_nc ω, S.K_T Tset ω)) ≤
          rvHc S.dist (S.Z_rv (uOf π ⟨0, by omega⟩, i_u (uOf π ⟨0, by omega⟩))) (S.Z_sub Tset) := by
      intro π
      let u0 := uOf π ⟨0, by omega⟩
      let i0 : User U V := (u0, i_u u0)
      let C1' : Finset (User U V) := insert i0 J_T
      let Cπ := fun ω => (Y_vec ω, S.W_sub C1' ω, S.K_T Tset ω)
      let Uπ : Fin nN → S.Ω → S.Y2Type := fun ℓ => S.Y2_rv u0 {i_u u0} (mkPat π ℓ).A_set
      let B_n : Fin nN → Finset (User U V) := fun j => {(uOf π (emb j), i_u (uOf π (emb j)))}
      have hC1'_sub_Wnc : C1' ⊆ W_nc := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hJ
        · exact Finset.mem_image.mpr ⟨u0, Finset.mem_univ _, by simp only [u0, huOf_notI π ⟨0, by omega⟩, ↓reduceIte]; rfl⟩
        · rcases Finset.mem_image.mp hJ with ⟨u, huI, rfl⟩
          exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, by simp [huI]⟩
      have hC1'_disj_T : Disjoint C1' Tset := by
        rw [Finset.disjoint_insert_left]
        refine ⟨?_, hJT_disj_T⟩
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨u, huI, heq⟩
        exact huOf_notI π ⟨0, by omega⟩ ((Prod.mk.inj heq).1.symm ▸ huI)
      have hind := rvHc_sum_blocks_indep S Tset C1' Y_vec hprivY B_n
        (fun _ => Finset.singleton_nonempty _)
        (fun j => by
          rw [Finset.disjoint_left]; intro x hx hT'
          rw [Finset.mem_singleton] at hx; subst hx
          rcases Finset.mem_image.mp hT' with ⟨u', hu', heq⟩
          exact huOf_notI π (emb j) ((Prod.mk.inj heq).1 ▸ hu'))
        (fun j => by
          rw [Finset.disjoint_left]; intro x hx hC
          rw [Finset.mem_singleton] at hx; subst hx
          rcases Finset.mem_insert.mp hC with h1 | h2
          · have := huOf_inj π (Prod.mk.inj h1).1
            have := congrArg Fin.val this; dsimp [emb] at this; omega
          · rcases Finset.mem_image.mp h2 with ⟨u', hu', heq⟩
            exact huOf_notI π (emb j) ((Prod.mk.inj heq).1.symm ▸ hu'))
        (fun j₁ j₂ hne => by
          dsimp only; rw [Finset.disjoint_left]; intro x h1 h2
          rw [Finset.mem_singleton] at h1 h2; subst h1
          exact hne (hemb_inj (huOf_inj π (Prod.mk.inj h2).1)))
        (incidence (R := S.Fq) S_unimod) (hS_unit S.Fq) (fun ℓ => (mkPat π ℓ).A_set)
        (fun ℓ ω l => by
          have hpart : (mkPat π ℓ).A_set = (S_unimod ℓ).biUnion B_n ∪ ((mkPat π ℓ).A_set ∩ (C1' ∪ Tset)) := by
            ext ⟨u, v⟩; constructor
            · intro hi
              simp only [AdmissiblePattern.A_set, mkPat, A_r1, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_union, Finset.mem_image, Finset.mem_insert] at hi
              rcases hi with ⟨huI | ⟨x, hx, rfl⟩, hvA⟩
              · rw [ite_eq_left huI, Finset.mem_insert, Finset.mem_singleton] at hvA
                refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨?_, ?_⟩)
                · simp only [AdmissiblePattern.A_set, mkPat, A_r1, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨Finset.mem_union_left _ huI, by rw [ite_eq_left huI]; rcases hvA with rfl | rfl <;> simp⟩
                · rcases hvA with rfl | rfl
                  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, huI, rfl⟩)
                  · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, huI, rfl⟩))
              · rw [ite_eq_right (huOf_notI π x), Finset.mem_singleton] at hvA; subst hvA
                rcases hx with rfl | ⟨j, hjS, rfl⟩
                · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨?_, Finset.mem_union_left _ (Finset.mem_insert_self _ _)⟩)
                  simp only [AdmissiblePattern.A_set, mkPat, A_r1, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_insert_self _ _, rfl⟩),
                    by rw [ite_eq_right (huOf_notI π ⟨0, by omega⟩)]; exact Finset.mem_singleton_self _⟩
                · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, hjS, Finset.mem_singleton_self _⟩)
            · intro hu; rcases Finset.mem_union.mp hu with hB | hCT
              · rcases Finset.mem_biUnion.mp hB with ⟨j, hjS, hBj⟩
                rw [Finset.mem_singleton] at hBj; cases hBj
                simp only [AdmissiblePattern.A_set, mkPat, A_r1, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨emb j,
                  Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, hjS, rfl⟩), rfl⟩),
                  by rw [ite_eq_right (huOf_notI π (emb j))]; exact Finset.mem_singleton_self _⟩
              · exact (Finset.mem_inter.mp hCT).1
          have hdisj_part : Disjoint ((S_unimod ℓ).biUnion B_n) ((mkPat π ℓ).A_set ∩ (C1' ∪ Tset)) := by
            rw [Finset.disjoint_left]; intro x h1 h2
            rcases Finset.mem_biUnion.mp h1 with ⟨j, _, hBj⟩
            rw [Finset.mem_singleton] at hBj; subst hBj
            rcases Finset.mem_union.mp (Finset.mem_inter.mp h2).2 with hC | hT'
            · rcases Finset.mem_insert.mp hC with h0 | hJ
              · have := congrArg Fin.val (huOf_inj π (Prod.mk.inj h0).1); dsimp [emb] at this; omega
              · rcases Finset.mem_image.mp hJ with ⟨u', hu', heq⟩
                exact huOf_notI π (emb j) ((Prod.mk.inj heq).1.symm ▸ hu')
            · rcases Finset.mem_image.mp hT' with ⟨u', hu', heq⟩
              exact huOf_notI π (emb j) ((Prod.mk.inj heq).1.symm ▸ hu')
          have hpair : (S_unimod ℓ : Set (Fin nN)).PairwiseDisjoint B_n := fun j₁ _ j₂ _ hne => by
            dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x h1 h2
            rw [Finset.mem_singleton] at h1 h2; subst h1
            exact hne (hemb_inj (huOf_inj π (Prod.mk.inj h2).1))
          simp only [Scheme.sumSet]
          conv_lhs => rw [hpart, Finset.sum_union hdisj_part, Finset.sum_biUnion hpair]
          congr 1
          symm
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin nN => j ∈ S_unimod ℓ)]
          have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin nN => j ∉ S_unimod ℓ),
              incidence (R := S.Fq) S_unimod ℓ j * ∑ i ∈ B_n j, ω.1 i l = 0 :=
            Finset.sum_eq_zero fun j hj => by
              have hnot : j ∉ S_unimod ℓ := (Finset.mem_filter.mp hj).2
              simp only [incidence, Matrix.of_apply, hnot, ↓reduceIte, zero_mul]
          rw [hzero, add_zero]
          have hfilt : Finset.univ.filter (fun j : Fin nN => j ∈ S_unimod ℓ) = S_unimod ℓ := by ext j; simp
          rw [hfilt]; refine Finset.sum_congr rfl fun j hj => ?_
          have hinc : incidence (R := S.Fq) S_unimod ℓ j = 1 := by simp only [incidence, Matrix.of_apply, hj, ↓reduceIte]
          rw [hinc, one_mul])
      have hind_fin : rvHc S.dist (restrictRV (fun ℓ : Fin nN => S.sumSet (mkPat π ℓ).A_set) Finset.univ) Cπ =
          ∑ ℓ : Fin nN, rvHc S.dist (S.sumSet (mkPat π ℓ).A_set) Cπ := by
        let eS : (∀ _ : (Finset.univ : Finset (Fin nN)), Fin S.L → S.Fq) ≃ (Fin nN → Fin S.L → S.Fq) :=
          { toFun := fun f ℓ => f ⟨ℓ, Finset.mem_univ _⟩, invFun := fun f ℓ => f ℓ.1,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        have he := rvHc_equiv_left S.dist (restrictRV (fun ℓ : Fin nN => S.sumSet (mkPat π ℓ).A_set) Finset.univ) eS Cπ
        have hfn : (fun ω => eS (restrictRV (fun ℓ : Fin nN => S.sumSet (mkPat π ℓ).A_set) Finset.univ ω)) =
            (fun ω ℓ => S.sumSet (mkPat π ℓ).A_set ω) := rfl
        rw [hfn] at he; rw [← he, hind.2]
        have hsum_eq : ∑ ℓ : Fin nN, rvHc S.dist (S.sumSet (mkPat π ℓ).A_set) Cπ =
            ∑ _ℓ : Fin nN, ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) :=
          Finset.sum_congr rfl fun ℓ _ => hind.1 ℓ
        rw [hsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hret := rvHc_indep_targets_retained (by omega : 0 < nN) S.dist
        (fun ℓ : Fin nN => S.sumSet (mkPat π ℓ).A_set) Uπ Cπ hind_fin
      -- For each ℓ:
      -- (a) H(Uπ ℓ | S_all, Cπ) ≥ H(Uπ ℓ | Y_vec, W_nc, K_T)
      -- (b) H(Uπ ℓ | S_ℓ, Cπ) = H(Uπ ℓ | Y_vec, W_nc, K_T)
      -- (c) H(Uπ ℓ | Cπ) = H(Uπ ℓ | Y_vec, K_T)
      have hper_ℓ : ∀ ℓ : Fin nN,
          rvHc S.dist (Uπ ℓ) (fun ω => (Y_vec ω, S.W_sub W_nc ω, S.K_T Tset ω)) ≤
            rvHc S.dist (Uπ ℓ) (fun ω => (restrictRV (fun ℓ' : Fin nN => S.sumSet (mkPat π ℓ').A_set) Finset.univ ω, Cπ ω)) ∧
          rvHc S.dist (Uπ ℓ) (fun ω => (S.sumSet (mkPat π ℓ).A_set ω, Cπ ω)) =
            rvHc S.dist (Uπ ℓ) (fun ω => (Y_vec ω, S.W_sub W_nc ω, S.K_T Tset ω)) ∧
          rvHc S.dist (Uπ ℓ) Cπ = rvHc S.dist (Uπ ℓ) (fun ω => (Y_vec ω, S.K_T Tset ω)) := by
        intro ℓ
        -- Helper: for any ℓ', S_{mkPat π ℓ'} is deterministic given (W_nc, K_T)!
        have hSA_of_Wnc : ∀ (ℓ' : Fin nN) (ω : S.Ω) (l : Fin S.L),
            S.sumSet (mkPat π ℓ').A_set ω l =
              ∑ i ∈ ((mkPat π ℓ').A_set).attach,
                if h : i.1 ∈ Tset then (S.K_T Tset ω).1 ⟨i.1, h⟩ l
                else S.W_sub W_nc ω ⟨i.1, by
                  have hi := i.2
                  simp only [AdmissiblePattern.A_set, mkPat, A_r1, Finset.mem_filter, Finset.mem_univ, true_and] at hi
                  by_cases huI : i.1.1 ∈ I_T
                  · rw [ite_eq_left huI, Finset.mem_insert, Finset.mem_singleton] at hi
                    rcases hi.2 with hv | hv
                    · exact absurd (show i.1 ∈ Tset from Finset.mem_image.mpr ⟨i.1.1, huI, Prod.ext rfl hv.symm⟩) h
                    · exact Finset.mem_image.mpr ⟨i.1.1, Finset.mem_univ _, by simp only [huI, ↓reduceIte]; exact Prod.ext rfl hv.symm⟩
                  · rw [ite_eq_right huI, Finset.mem_singleton] at hi
                    exact Finset.mem_image.mpr ⟨i.1.1, Finset.mem_univ _, by simp only [huI, ↓reduceIte]; exact Prod.ext rfl hi.2.symm⟩⟩ l := by
          intro ℓ' ω l
          simp only [Scheme.sumSet]
          rw [← Finset.sum_attach ((mkPat π ℓ').A_set) (fun i => ω.1 i l)]
          refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> rfl
        have h1 : rvHc S.dist (Uπ ℓ) (fun ω => (Y_vec ω, S.W_sub W_nc ω, S.K_T Tset ω)) ≤
            rvHc S.dist (Uπ ℓ) (fun ω => (restrictRV (fun ℓ' : Fin nN => S.sumSet (mkPat π ℓ').A_set) Finset.univ ω, Cπ ω)) := by
          let φ : ((Fin U → S.Y1Type) × (∀ _ : W_nc, Fin S.L → S.Fq) ×
              ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) →
              ((∀ _ : (Finset.univ : Finset (Fin nN)), Fin S.L → S.Fq) ×
                ((Fin U → S.Y1Type) × (∀ _ : C1', Fin S.L → S.Fq) ×
                  ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)))) := fun t =>
            (fun ℓ' l => ∑ i ∈ ((mkPat π ℓ'.1).A_set).attach,
                if h : i.1 ∈ Tset then t.2.2.1 ⟨i.1, h⟩ l
                else t.2.1 ⟨i.1, by
                  have hi := i.2
                  simp only [AdmissiblePattern.A_set, mkPat, A_r1, Finset.mem_filter, Finset.mem_univ, true_and] at hi
                  by_cases huI : i.1.1 ∈ I_T
                  · rw [ite_eq_left huI, Finset.mem_insert, Finset.mem_singleton] at hi
                    rcases hi.2 with hv | hv
                    · exact absurd (show i.1 ∈ Tset from Finset.mem_image.mpr ⟨i.1.1, huI, Prod.ext rfl hv.symm⟩) h
                    · exact Finset.mem_image.mpr ⟨i.1.1, Finset.mem_univ _, by simp only [huI, ↓reduceIte]; exact Prod.ext rfl hv.symm⟩
                  · rw [ite_eq_right huI, Finset.mem_singleton] at hi
                    exact Finset.mem_image.mpr ⟨i.1.1, Finset.mem_univ _, by simp only [huI, ↓reduceIte]; exact Prod.ext rfl hi.2.symm⟩⟩ l,
             (t.1, (fun i => t.2.1 ⟨i.1, hC1'_sub_Wnc i.2⟩, t.2.2)))
          have hle := rvHc_cond_comp_le S.dist (Uπ ℓ) (fun ω => (Y_vec ω, S.W_sub W_nc ω, S.K_T Tset ω)) φ
          have hfn : (fun ω => φ (Y_vec ω, S.W_sub W_nc ω, S.K_T Tset ω)) =
              (fun ω => (restrictRV (fun ℓ' : Fin nN => S.sumSet (mkPat π ℓ').A_set) Finset.univ ω, Cπ ω)) := by
            funext ω; refine Prod.ext (funext fun ℓ' => funext fun l => (hSA_of_Wnc ℓ'.1 ω l).symm) rfl
          rwa [hfn] at hle
        -- Server privacy for (mkPat π ℓ, Tset): I(W_all; Y_vec, Uπ ℓ | S_ℓ, K_T) = 0!
        have hsrv := hval.srv_priv (mkPat π ℓ) Tset (by rw [hTset_card])
        have hu0B : u0 ∈ (mkPat π ℓ).B :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_insert_self _ _, rfl⟩)
        let φY : ((Fin U → S.Y1Type) × (∀ _ : (mkPat π ℓ).B, S.Y2Type)) → ((Fin U → S.Y1Type) × S.Y2Type) :=
          fun t => (t.1, t.2 ⟨u0, hu0B⟩)
        have hsrv_dp := rvIc_zero_of_comp_right S.dist S.W_all
          (fun ω => (S.Y1_all (mkPat π ℓ) ω, S.Y2_B (mkPat π ℓ) ω)) φY
          (fun ω => (S.sumSet (mkPat π ℓ).A_set ω, S.K_T Tset ω)) hsrv
        have hfn_srv : (fun ω => φY (S.Y1_all (mkPat π ℓ) ω, S.Y2_B (mkPat π ℓ) ω)) =
            (fun ω => (Y_vec ω, Uπ ℓ ω)) := rfl
        rw [hfn_srv] at hsrv_dp
        -- (b) H(Uπ ℓ | S_ℓ, Cπ) = H(Uπ ℓ | Y_vec, W_nc, K_T)
        have h2 : rvHc S.dist (Uπ ℓ) (fun ω => (S.sumSet (mkPat π ℓ).A_set ω, Cπ ω)) =
            rvHc S.dist (Uπ ℓ) (fun ω => (Y_vec ω, S.W_sub W_nc ω, S.K_T Tset ω)) := by
          have hdp_Wnc : rvIc S.dist (S.W_sub W_nc) (fun ω => (Y_vec ω, Uπ ℓ ω))
              (fun ω => (S.sumSet (mkPat π ℓ).A_set ω, S.K_T Tset ω)) = 0 :=
            rvIc_zero_of_comp_left S.dist S.W_all (fun w (i : W_nc) => w i.1)
              (fun ω => (Y_vec ω, Uπ ℓ ω)) (fun ω => (S.sumSet (mkPat π ℓ).A_set ω, S.K_T Tset ω)) hsrv_dp
          have hcr := rvIc_chain_rule S.dist (S.W_sub W_nc) Y_vec (Uπ ℓ) (fun ω => (S.sumSet (mkPat π ℓ).A_set ω, S.K_T Tset ω))
          have hI_U : rvIc S.dist (S.W_sub W_nc) (Uπ ℓ) (fun ω => (Y_vec ω, (S.sumSet (mkPat π ℓ).A_set ω, S.K_T Tset ω))) = 0 := by
            linarith [rvIc_nonneg S.dist (S.W_sub W_nc) Y_vec (fun ω => (S.sumSet (mkPat π ℓ).A_set ω, S.K_T Tset ω)),
              rvIc_nonneg S.dist (S.W_sub W_nc) (Uπ ℓ) (fun ω => (Y_vec ω, (S.sumSet (mkPat π ℓ).A_set ω, S.K_T Tset ω)))]
          rw [rvIc_symm] at hI_U
          have heq0 := rvHc_eq_of_rvIc_zero S.dist (Uπ ℓ) (S.W_sub W_nc)
            (fun ω => (Y_vec ω, (S.sumSet (mkPat π ℓ).A_set ω, S.K_T Tset ω))) hI_U
          have hle_top : rvHc S.dist (Uπ ℓ) (fun ω => (S.sumSet (mkPat π ℓ).A_set ω, Cπ ω)) ≤
              rvHc S.dist (Uπ ℓ) (fun ω => (Y_vec ω, (S.sumSet (mkPat π ℓ).A_set ω, S.K_T Tset ω))) :=
            rvHc_cond_comp_le S.dist (Uπ ℓ) (fun ω => (S.sumSet (mkPat π ℓ).A_set ω, Cπ ω))
              (fun t => (t.2.1, (t.1, t.2.2.2)))
          have hle_bot : rvHc S.dist (Uπ ℓ) (fun ω => (S.W_sub W_nc ω, (Y_vec ω, (S.sumSet (mkPat π ℓ).A_set ω, S.K_T Tset ω)))) ≤
              rvHc S.dist (Uπ ℓ) (fun ω => (S.sumSet (mkPat π ℓ).A_set ω, Cπ ω)) := by
            have h := rvHc_cond_comp_le S.dist (Uπ ℓ)
              (fun ω => (S.W_sub W_nc ω, (Y_vec ω, (S.sumSet (mkPat π ℓ).A_set ω, S.K_T Tset ω))))
              (fun t => (t.2.2.1, (t.2.1, (fun i : C1' => t.1 ⟨i.1, hC1'_sub_Wnc i.2⟩, t.2.2.2))))
            have hfn : (fun ω => (S.sumSet (mkPat π ℓ).A_set ω, (Y_vec ω,
                (fun i : C1' => S.W_sub W_nc ω ⟨i.1, hC1'_sub_Wnc i.2⟩, S.K_T Tset ω)))) =
                (fun ω => (S.sumSet (mkPat π ℓ).A_set ω, Cπ ω)) := by
              funext ω; exact Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun _ => rfl) rfl))
            rw [hfn] at h; exact h
          have heq_dropS : rvHc S.dist (Uπ ℓ) (fun ω => (S.W_sub W_nc ω, (Y_vec ω, (S.sumSet (mkPat π ℓ).A_set ω, S.K_T Tset ω)))) =
              rvHc S.dist (Uπ ℓ) (fun ω => (Y_vec ω, S.W_sub W_nc ω, S.K_T Tset ω)) := by
            have hdetS : rvHc S.dist (S.sumSet (mkPat π ℓ).A_set) (fun ω => (Y_vec ω, S.W_sub W_nc ω, S.K_T Tset ω)) = 0 := by
              have hi_mem : ∀ i ∈ (mkPat π ℓ).A_set, i ∉ Tset → i ∈ W_nc := fun i hi h => by
                simp only [AdmissiblePattern.A_set, mkPat, A_r1, Finset.mem_filter, Finset.mem_univ, true_and] at hi
                by_cases huI : i.1 ∈ I_T
                · rw [ite_eq_left huI, Finset.mem_insert, Finset.mem_singleton] at hi
                  rcases hi.2 with hv | hv
                  · exact absurd (show i ∈ Tset from Finset.mem_image.mpr ⟨i.1, huI, Prod.ext rfl hv.symm⟩) h
                  · exact Finset.mem_image.mpr ⟨i.1, Finset.mem_univ _, by simp only [huI, ↓reduceIte]; exact Prod.ext rfl hv.symm⟩
                · rw [ite_eq_right huI, Finset.mem_singleton] at hi
                  exact Finset.mem_image.mpr ⟨i.1, Finset.mem_univ _, by simp only [huI, ↓reduceIte]; exact Prod.ext rfl hi.2.symm⟩
              exact rvHc_eq_zero_of_det S.dist (S.sumSet (mkPat π ℓ).A_set)
                (fun ω => (Y_vec ω, S.W_sub W_nc ω, S.K_T Tset ω))
                (fun t l => ∑ i ∈ ((mkPat π ℓ).A_set).attach,
                  if h : i.1 ∈ Tset then t.2.2.1 ⟨i.1, h⟩ l else t.2.1 ⟨i.1, hi_mem i.1 i.2 h⟩ l)
                (fun ω => funext fun l => hSA_of_Wnc ℓ ω l)
            have hcrA := rvHc_chain_rule S.dist (Uπ ℓ) (S.sumSet (mkPat π ℓ).A_set) (fun ω => (Y_vec ω, S.W_sub W_nc ω, S.K_T Tset ω))
            have hcrB := rvHc_chain_rule S.dist (S.sumSet (mkPat π ℓ).A_set) (Uπ ℓ) (fun ω => (Y_vec ω, S.W_sub W_nc ω, S.K_T Tset ω))
            have hswU := rvHc_equiv_left S.dist (fun ω => (Uπ ℓ ω, S.sumSet (mkPat π ℓ).A_set ω))
              (Equiv.prodComm _ _) (fun ω => (Y_vec ω, S.W_sub W_nc ω, S.K_T Tset ω))
            dsimp only [Equiv.prodComm_apply, Prod.swap] at hswU
            have hS_le := rvHc_conditioning_reduces S.dist (S.sumSet (mkPat π ℓ).A_set) (Uπ ℓ) (fun ω => (Y_vec ω, S.W_sub W_nc ω, S.K_T Tset ω))
            have hS_nn := rvHc_nonneg S.dist (S.sumSet (mkPat π ℓ).A_set) (fun ω => (Uπ ℓ ω, (Y_vec ω, S.W_sub W_nc ω, S.K_T Tset ω)))
            have hord1 : rvHc S.dist (Uπ ℓ) (fun ω => (S.W_sub W_nc ω, (Y_vec ω, (S.sumSet (mkPat π ℓ).A_set ω, S.K_T Tset ω)))) ≤
                rvHc S.dist (Uπ ℓ) (fun ω => (S.sumSet (mkPat π ℓ).A_set ω, (Y_vec ω, S.W_sub W_nc ω, S.K_T Tset ω))) := by
              have h := rvHc_cond_comp_le S.dist (Uπ ℓ)
                (fun ω => (S.W_sub W_nc ω, (Y_vec ω, (S.sumSet (mkPat π ℓ).A_set ω, S.K_T Tset ω))))
                (fun t => (t.2.2.1, (t.2.1, t.1, t.2.2.2)))
              exact h
            have hord2 : rvHc S.dist (Uπ ℓ) (fun ω => (S.sumSet (mkPat π ℓ).A_set ω, (Y_vec ω, S.W_sub W_nc ω, S.K_T Tset ω))) ≤
                rvHc S.dist (Uπ ℓ) (fun ω => (S.W_sub W_nc ω, (Y_vec ω, (S.sumSet (mkPat π ℓ).A_set ω, S.K_T Tset ω)))) := by
              have h := rvHc_cond_comp_le S.dist (Uπ ℓ)
                (fun ω => (S.sumSet (mkPat π ℓ).A_set ω, (Y_vec ω, S.W_sub W_nc ω, S.K_T Tset ω)))
                (fun t => (t.2.2.1, (t.2.1, (t.1, t.2.2.2))))
              exact h
            linarith
          linarith
        -- (c) H(Uπ ℓ | Cπ) = H(Uπ ℓ | Y_vec, K_T):
        -- Show I(W_{C1'}; S_ℓ | K_T) = 0, then combine with I(W_{C1'}; Y_vec, Uπ ℓ | S_ℓ, K_T) = 0!
        have h3 : rvHc S.dist (Uπ ℓ) Cπ = rvHc S.dist (Uπ ℓ) (fun ω => (Y_vec ω, S.K_T Tset ω)) := by
          have hI_S : rvIc S.dist (S.W_sub C1') (S.sumSet (mkPat π ℓ).A_set) (S.K_T Tset) = 0 := by
            rw [rvIc_eq_sub_right]
            have hub := rvHc_le_log2_card S.dist (S.sumSet (mkPat π ℓ).A_set) (S.K_T Tset)
            rw [S.log2_card_vec] at hub
            have hlb : rvHc S.dist (S.sumSet (mkPat π ℓ).A_set) Cπ ≤
                rvHc S.dist (S.sumSet (mkPat π ℓ).A_set) (fun ω => (S.W_sub C1' ω, S.K_T Tset ω)) :=
              rvHc_cond_comp_le S.dist _ Cπ (fun t => t.2)
            have hnn := rvIc_nonneg S.dist (S.W_sub C1') (S.sumSet (mkPat π ℓ).A_set) (S.K_T Tset)
            rw [rvIc_eq_sub_right] at hnn
            linarith [hind.1 ℓ]
          have hdp_C1 : rvIc S.dist (S.W_sub C1') (fun ω => (Y_vec ω, Uπ ℓ ω))
              (fun ω => (S.sumSet (mkPat π ℓ).A_set ω, S.K_T Tset ω)) = 0 :=
            rvIc_zero_of_comp_left S.dist S.W_all (fun w (i : C1') => w i.1)
              (fun ω => (Y_vec ω, Uπ ℓ ω)) (fun ω => (S.sumSet (mkPat π ℓ).A_set ω, S.K_T Tset ω)) hsrv_dp
          have hcr1 := rvIc_chain_rule S.dist (S.W_sub C1') (S.sumSet (mkPat π ℓ).A_set) (fun ω => (Y_vec ω, Uπ ℓ ω)) (S.K_T Tset)
          have hI_YU : rvIc S.dist (S.W_sub C1') (fun ω => (Y_vec ω, Uπ ℓ ω)) (S.K_T Tset) = 0 := by
            have hle := rvIc_zero_of_comp_right S.dist (S.W_sub C1')
              (fun ω => (S.sumSet (mkPat π ℓ).A_set ω, (Y_vec ω, Uπ ℓ ω))) Prod.snd (S.K_T Tset) (by linarith)
            exact hle
          have hcr2 := rvIc_chain_rule S.dist (S.W_sub C1') Y_vec (Uπ ℓ) (S.K_T Tset)
          have hI_U : rvIc S.dist (S.W_sub C1') (Uπ ℓ) (fun ω => (Y_vec ω, S.K_T Tset ω)) = 0 := by
            linarith [rvIc_nonneg S.dist (S.W_sub C1') Y_vec (S.K_T Tset),
              rvIc_nonneg S.dist (S.W_sub C1') (Uπ ℓ) (fun ω => (Y_vec ω, S.K_T Tset ω))]
          rw [rvIc_symm] at hI_U
          have heq := rvHc_eq_of_rvIc_zero S.dist (Uπ ℓ) (S.W_sub C1') (fun ω => (Y_vec ω, S.K_T Tset ω)) hI_U
          have hsw1 : rvHc S.dist (Uπ ℓ) (fun ω => (S.W_sub C1' ω, (Y_vec ω, S.K_T Tset ω))) ≤
              rvHc S.dist (Uπ ℓ) Cπ := by
            have h := rvHc_cond_comp_le S.dist (Uπ ℓ)
              (fun ω => (S.W_sub C1' ω, (Y_vec ω, S.K_T Tset ω))) (fun t => (t.2.1, t.1, t.2.2))
            have hfn : (fun ω => (Y_vec ω, S.W_sub C1' ω, S.K_T Tset ω)) = Cπ := rfl
            rw [hfn] at h; exact h
          have hsw2 : rvHc S.dist (Uπ ℓ) Cπ ≤
              rvHc S.dist (Uπ ℓ) (fun ω => (S.W_sub C1' ω, (Y_vec ω, S.K_T Tset ω))) := by
            have h := rvHc_cond_comp_le S.dist (Uπ ℓ) Cπ (fun t => (t.2.1, (t.1, t.2.2)))
            have hfn : (fun ω => ((Cπ ω).2.1, ((Cπ ω).1, (Cπ ω).2.2))) =
                (fun ω => (S.W_sub C1' ω, (Y_vec ω, S.K_T Tset ω))) := rfl
            rw [hfn] at h; exact h
          linarith
        exact ⟨h1, h2, h3⟩
      -- Chain H(Z_{i0} | Z_T) ≥ L log₂ q + H(Uπ_vec | Cπ)!
      let Y1_u0 : S.Ω → S.Y1Type := S.Y1_rv u0 {i_u u0}
      let Uπ_vec : S.Ω → (∀ _ : (Finset.univ : Finset (Fin nN)), S.Y2Type) := restrictRV Uπ Finset.univ
      have hY1_le : rvHc S.dist Uπ_vec Cπ ≤ rvHc S.dist Uπ_vec (fun ω => (Y1_u0 ω, (S.W_sub C1' ω, S.K_T Tset ω))) := by
        have h := rvHc_cond_comp_le S.dist Uπ_vec Cπ (fun t => (t.1 u0, t.2))
        have hfn : (fun ω => ((Cπ ω).1 u0, (Cπ ω).2)) = (fun ω => (Y1_u0 ω, (S.W_sub C1' ω, S.K_T Tset ω))) := by
          funext ω; refine Prod.ext ?_ rfl
          change S.Y1_rv u0 (A_r1 u0) ω = S.Y1_rv u0 {i_u u0} ω
          dsimp only [A_r1]; rw [ite_eq_right (huOf_notI π ⟨0, by omega⟩)]
        rwa [hfn] at h
      have hY1_lb : (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) ≤
          rvHc S.dist Y1_u0 (fun ω => (S.W_sub C1' ω, S.K_T Tset ω)) := by
        -- Relay-u0 privacy + local-sum injectivity on {i_u u0}!
        let P0 := mkPat π ⟨0, by omega⟩
        have hrel := hval.rel_priv P0 u0 Tset (by omega)
        let φY1 : ((Fin V → S.X1Type) ×
            (∀ _ : (Finset.univ.filter fun v : Fin V => (u0, v) ∈ P0.A_set), S.X2Type)) → S.Y1Type :=
          fun t => S.g1 u0 {i_u u0} (fun v => t.1 v.1)
        have hdp := rvIc_zero_of_comp_right S.dist S.W_all
          (fun ω => (S.X1_cluster u0 ω, S.X2_cluster u0 P0.A_set ω)) φY1 (S.K_T Tset) hrel
        have hfn : (fun ω => φY1 (S.X1_cluster u0 ω, S.X2_cluster u0 P0.A_set ω)) = Y1_u0 := rfl
        rw [hfn, rvIc_symm] at hdp
        have heq := rvHc_eq_of_rvIc_zero S.dist Y1_u0 S.W_all (S.K_T Tset) hdp
        have hle1 : rvHc S.dist Y1_u0 (fun ω => (S.W_all ω, S.K_T Tset ω)) ≤
            rvHc S.dist Y1_u0 (fun ω => (S.W_sub C1' ω, S.K_T Tset ω)) := by
          have h := rvHc_cond_comp_le S.dist Y1_u0 (fun ω => (S.W_all ω, S.K_T Tset ω))
            (fun t => (fun i : C1' => t.1 i.1, t.2))
          have hfn : (fun ω => (fun i : C1' => S.W_all ω i.1, S.K_T Tset ω)) =
              (fun ω => (S.W_sub C1' ω, S.K_T Tset ω)) := by
            funext ω; exact Prod.ext (funext fun _ => rfl) rfl
          rw [hfn] at h; exact h
        have hle2 : rvHc S.dist Y1_u0 (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω)) ≤
            rvHc S.dist Y1_u0 (S.K_T Tset) := by
          have h := rvHc_cond_comp_le S.dist Y1_u0 (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω))
            (fun t => (t.1, fun i : Tset => S.keyAssign i.1 t.2))
          have hfn : (fun ω => (S.W_sub Tset ω, fun i : Tset => S.keyAssign i.1 (S.ZSigma_rv ω))) = S.K_T Tset := rfl
          rw [hfn] at h; exact h
        have hinj := S.lem_round1_local_sum_inj hadm hval u0 {i_u u0} (by simp)
        have hW_ent := S.rvHc_W_sub_given_W_ZSigma {i0} Tset
        have hs : ({i0} : Finset (User U V)) \ Tset = {i0} :=
          Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_left.mpr fun h =>
            Finset.disjoint_left.mp hC1'_disj_T (Finset.mem_insert_self _ _) h)
        rw [hs, Finset.card_singleton, Nat.cast_one, one_mul] at hW_ent
        have hdetW : rvHc S.dist (S.W_sub {i0}) (fun ω => (Y1_u0 ω, (S.W_sub Tset ω, S.ZSigma_rv ω))) = 0 := by
          have hle := rvHc_cond_comp_le S.dist (S.sumSet (({i_u u0} : Finset (Fin V)).image (fun v => (u0, v))))
            (fun ω => (Y1_u0 ω, (S.W_sub Tset ω, S.ZSigma_rv ω))) (fun t => (t.2.2, t.1))
          have hfn3 : (fun ω => (S.ZSigma_rv ω, Y1_u0 ω)) = (fun ω => (S.ZSigma_rv ω, S.Y1_rv u0 {i_u u0} ω)) := rfl
          let eW : (∀ _ : ({i0} : Finset (User U V)), Fin S.L → S.Fq) ≃ (Fin S.L → S.Fq) :=
            { toFun := fun f => f ⟨i0, Finset.mem_singleton_self _⟩, invFun := fun w _ => w,
              left_inv := fun f => by funext ⟨x, hx⟩; cases Finset.mem_singleton.mp hx; rfl,
              right_inv := fun _ => rfl }
          have he := rvHc_equiv_left S.dist (S.W_sub {i0}) eW (fun ω => (Y1_u0 ω, (S.W_sub Tset ω, S.ZSigma_rv ω)))
          have hfe : (fun ω => eW (S.W_sub {i0} ω)) = S.sumSet (({i_u u0} : Finset (Fin V)).image (fun v => (u0, v))) := by
            funext ω l; simp [eW, Scheme.W_sub, Scheme.sumSet, i0]
          rw [hfe] at he
          linarith [rvHc_nonneg S.dist (S.W_sub {i0}) (fun ω => (Y1_u0 ω, (S.W_sub Tset ω, S.ZSigma_rv ω)))]
        have hc1 := rvHc_chain_rule S.dist Y1_u0 (S.W_sub {i0}) (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω))
        have hc2 := rvHc_chain_rule S.dist (S.W_sub {i0}) Y1_u0 (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω))
        have hsw := rvHc_equiv_left S.dist (fun ω => (Y1_u0 ω, S.W_sub {i0} ω)) (Equiv.prodComm _ _)
          (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω))
        dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
        have hnn := rvHc_nonneg S.dist Y1_u0 (fun ω => (S.W_sub {i0} ω, (S.W_sub Tset ω, S.ZSigma_rv ω)))
        linarith
      have hdet_YU : rvHc S.dist (fun ω => (Y1_u0 ω, Uπ_vec ω))
          (fun ω => (S.Z_rv i0 ω, (S.W_sub C1' ω, S.K_T Tset ω))) = 0 := by
        let φ : S.ZType i0 × ((∀ _ : C1', Fin S.L → S.Fq) ×
            ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) →
            (S.Y1Type × (∀ _ : (Finset.univ : Finset (Fin nN)), S.Y2Type)) := fun t =>
          (S.g1 u0 {i_u u0} (fun _ => S.f1 i0 (t.2.1 ⟨i0, Finset.mem_insert_self _ _⟩) t.1),
           fun ℓ => S.g2 u0 {i_u u0} (mkPat π ℓ.1).A_set (fun _ => S.f2 i0 (t.2.1 ⟨i0, Finset.mem_insert_self _ _⟩) t.1 (mkPat π ℓ.1).A_set))
        refine rvHc_eq_zero_of_det S.dist _ _ φ fun ω => ?_
        refine Prod.ext ?_ (funext fun ⟨ℓ, _⟩ => ?_)
        · simp only [φ, Y1_u0, Scheme.Y1_rv, Scheme.X1_rv, Scheme.W_sub, Scheme.Z_rv, i0]
          congr 1; funext ⟨v, hv⟩; have hvi : v = i_u u0 := Finset.mem_singleton.mp hv; subst hvi; rfl
        · simp only [φ, Uπ_vec, restrictRV, Uπ, Scheme.Y2_rv, Scheme.X2_rv, Scheme.W_sub, Scheme.Z_rv, i0]
          congr 1; funext ⟨v, hv⟩; have hvi : v = i_u u0 := Finset.mem_singleton.mp hv; subst hvi; rfl
      have hc1 := rvHc_chain_rule S.dist (S.Z_rv i0) (fun ω => (Y1_u0 ω, Uπ_vec ω)) (fun ω => (S.W_sub C1' ω, S.K_T Tset ω))
      have hc2 := rvHc_chain_rule S.dist (fun ω => (Y1_u0 ω, Uπ_vec ω)) (S.Z_rv i0) (fun ω => (S.W_sub C1' ω, S.K_T Tset ω))
      have hsw := rvHc_equiv_left S.dist (fun ω => (S.Z_rv i0 ω, (Y1_u0 ω, Uπ_vec ω)))
        (Equiv.prodComm _ _) (fun ω => (S.W_sub C1' ω, S.K_T Tset ω))
      dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
      have hnn := rvHc_nonneg S.dist (S.Z_rv i0) (fun ω => ((Y1_u0 ω, Uπ_vec ω), (S.W_sub C1' ω, S.K_T Tset ω)))
      have hcr_YU := rvHc_chain_rule S.dist Y1_u0 Uπ_vec (fun ω => (S.W_sub C1' ω, S.K_T Tset ω))
      have hZ_drop : rvHc S.dist (S.Z_rv i0) (fun ω => (S.W_sub C1' ω, S.K_T Tset ω)) ≤
          rvHc S.dist (S.Z_rv i0) (S.Z_sub Tset) := by
        have h := rvHc_cond_comp_le S.dist (S.Z_rv i0) (fun ω => (S.W_sub C1' ω, S.K_T Tset ω)) (fun t => t.2.2)
        have hfn : (fun ω => (S.K_T Tset ω).2) = S.Z_sub Tset := rfl
        rw [hfn] at h; exact h
      -- Combine hret with hper_ℓ!
      have hsum1 : ∑ ℓ : Fin nN, (rvHc S.dist (Uπ ℓ) Cπ - rvHc S.dist (Uπ ℓ) (fun ω => (S.sumSet (mkPat π ℓ).A_set ω, Cπ ω))) =
          ∑ ℓ : Fin nN, rvHc S.dist (Uπ ℓ) (fun ω => (Y_vec ω, S.K_T Tset ω)) -
          ∑ ℓ : Fin nN, rvHc S.dist (Uπ ℓ) (fun ω => (Y_vec ω, S.W_sub W_nc ω, S.K_T Tset ω)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun ℓ _ => by rw [(hper_ℓ ℓ).2.1, (hper_ℓ ℓ).2.2]
      have hsum2 : (1 / n) * ∑ ℓ : Fin nN, rvHc S.dist (Uπ ℓ) (fun ω => (Y_vec ω, S.W_sub W_nc ω, S.K_T Tset ω)) ≤
          (1 / n) * ∑ ℓ : Fin nN, rvHc S.dist (Uπ ℓ) (fun ω => (restrictRV (fun ℓ' : Fin nN => S.sumSet (mkPat π ℓ').A_set) Finset.univ ω, Cπ ω)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ => (hper_ℓ ℓ).1) (div_nonneg zero_le_one (le_of_lt hn_pos))
      linarith
    -- Now average hper_π over all π : Equiv.Perm (Fin mN)!
    -- Key symmetry: for each fixed ℓ and x ∈ D_ℓ ℓ, right-composing π by swap 0 x preserves (mkPat π ℓ).A_set!
    have hswap_symm : ∀ (ℓ : Fin nN) (F : Fin U → Finset (User U V) → ℝ),
        k * ∑ π : Equiv.Perm (Fin mN), F (uOf π ⟨0, by omega⟩) (mkPat π ℓ).A_set =
          ∑ π : Equiv.Perm (Fin mN), ∑ u ∈ (D_ℓ ℓ).image (uOf π), F u (mkPat π ℓ).A_set := by
      intro ℓ F
      have hper_x : ∀ x ∈ D_ℓ ℓ,
          ∑ π : Equiv.Perm (Fin mN), F (uOf π ⟨0, by omega⟩) (mkPat π ℓ).A_set =
            ∑ π : Equiv.Perm (Fin mN), F (uOf π x) (mkPat π ℓ).A_set := fun x hx => by
        let σ : Equiv.Perm (Fin mN) := Equiv.swap ⟨0, by omega⟩ x
        refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun π => ?_
        have hu : uOf (π * σ) x = uOf π ⟨0, by omega⟩ := by simp [uOf, σ]
        have hA : (mkPat (π * σ) ℓ).A_set = (mkPat π ℓ).A_set := by
          ext ⟨u, v⟩; simp only [AdmissiblePattern.A_set, mkPat, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_union, Finset.mem_image]
          have hB_eq : (∃ y ∈ insert ⟨0, by omega⟩ ((S_unimod ℓ).image emb), uOf (π * σ) y = u) ↔
              (∃ y ∈ insert ⟨0, by omega⟩ ((S_unimod ℓ).image emb), uOf π y = u) := by
            have hDsub : D_ℓ ℓ ⊆ insert ⟨0, by omega⟩ ((S_unimod ℓ).image emb) :=
              Finset.insert_subset_insert _ (Finset.image_subset_image (hStim_sub ℓ))
            have h0in : (⟨0, by omega⟩ : Fin mN) ∈ insert ⟨0, by omega⟩ ((S_unimod ℓ).image emb) :=
              Finset.mem_insert_self _ _
            have hxin : x ∈ insert ⟨0, by omega⟩ ((S_unimod ℓ).image emb) := hDsub hx
            constructor
            · rintro ⟨y, hy, rfl⟩; refine ⟨σ y, ?_, rfl⟩
              by_cases h1 : y = ⟨0, by omega⟩
              · subst h1; simpa [σ] using hxin
              · by_cases h2 : y = x
                · subst h2; simpa [σ] using h0in
                · simpa [σ, Equiv.swap_apply_of_ne_of_ne h1 h2] using hy
            · rintro ⟨y, hy, rfl⟩; refine ⟨σ y, ?_, by simp [uOf, σ]⟩
              by_cases h1 : y = ⟨0, by omega⟩
              · subst h1; simpa [σ] using hxin
              · by_cases h2 : y = x
                · subst h2; simpa [σ] using h0in
                · simpa [σ, Equiv.swap_apply_of_ne_of_ne h1 h2] using hy
          exact and_congr_left fun _ => or_congr_right hB_eq
        change F (uOf π ⟨0, by omega⟩) (mkPat π ℓ).A_set = F (uOf (π * σ) x) (mkPat (π * σ) ℓ).A_set
        rw [hu, hA]
      calc k * ∑ π : Equiv.Perm (Fin mN), F (uOf π ⟨0, by omega⟩) (mkPat π ℓ).A_set
          = ∑ _x ∈ D_ℓ ℓ, ∑ π : Equiv.Perm (Fin mN), F (uOf π ⟨0, by omega⟩) (mkPat π ℓ).A_set := by
            rw [Finset.sum_const, hDℓ_card ℓ, nsmul_eq_mul]
        _ = ∑ x ∈ D_ℓ ℓ, ∑ π : Equiv.Perm (Fin mN), F (uOf π x) (mkPat π ℓ).A_set :=
            Finset.sum_congr rfl hper_x
        _ = ∑ π : Equiv.Perm (Fin mN), ∑ x ∈ D_ℓ ℓ, F (uOf π x) (mkPat π ℓ).A_set := Finset.sum_comm
        _ = ∑ π : Equiv.Perm (Fin mN), ∑ u ∈ (D_ℓ ℓ).image (uOf π), F u (mkPat π ℓ).A_set :=
            Finset.sum_congr rfl fun π _ => (Finset.sum_image (f := fun u => F u (mkPat π ℓ).A_set) (fun _ _ _ _ h => huOf_inj π h)).symm
    -- Term 1 lower bound: ∑_π ∑_ℓ H(Uπ ℓ | Y_vec, K_T) ≥ (1/k) * Nperm * n * (1 + α_bar) * L log₂ q!
    have hterm1 : (1 / k) * (Nperm * n * (1 + α_bar)) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
        ∑ π : Equiv.Perm (Fin mN), ∑ ℓ : Fin nN,
          rvHc S.dist (S.Y2_rv (uOf π ⟨0, by omega⟩) {i_u (uOf π ⟨0, by omega⟩)} (mkPat π ℓ).A_set)
            (fun ω => (Y_vec ω, S.K_T Tset ω)) := by
      have hV_lb : ∀ (π : Equiv.Perm (Fin mN)) (ℓ : Fin nN),
          (1 + α_fn π ℓ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
            ∑ u ∈ (D_ℓ ℓ).image (uOf π),
              rvHc S.dist (S.Y2_rv u {i_u u} (mkPat π ℓ).A_set) (fun ω => (Y_vec ω, S.K_T Tset ω)) := fun π ℓ => by
        have hsub := rvHc_restrict_subadd S.dist (fun u => S.Y2_rv u {i_u u} (mkPat π ℓ).A_set)
          ((D_ℓ ℓ).image (uOf π)) (fun ω => (Y_vec ω, S.K_T Tset ω))
        -- H(V_DP π ℓ | Y_vec, K_T) ≥ L log₂ q + H(V_DP π ℓ | Y_vec, W_nc, K_T)!
        have hS_ent : rvHc S.dist (S.sumSet (mkPat π ℓ).A_set) (fun ω => (Y_vec ω, S.K_T Tset ω)) =
            (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) := by
          have hub := rvHc_le_log2_card S.dist (S.sumSet (mkPat π ℓ).A_set) (fun ω => (Y_vec ω, S.K_T Tset ω))
          rw [S.log2_card_vec] at hub
          -- Lower bound via rvHc_sum_blocks_indep on singleton {ℓ} (using B_n j0 for any j0 ∈ S_unimod ℓ)!
          have hSne : (S_unimod ℓ).Nonempty := Finset.card_pos.mp (by rcases hS_card ℓ with h1 | h2 <;> omega)
          obtain ⟨j0, hj0⟩ := hSne
          let uStar := uOf π (emb j0)
          let iStar : User U V := (uStar, i_u uStar)
          have hiStar_A : iStar ∈ (mkPat π ℓ).A_set := by
            simp only [AdmissiblePattern.A_set, mkPat, A_r1, Finset.mem_filter, Finset.mem_univ, true_and, iStar, uStar]
            exact ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨emb j0,
              Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j0, hj0, rfl⟩), rfl⟩),
              by rw [ite_eq_right (huOf_notI π (emb j0))]; exact Finset.mem_singleton_self _⟩
          have hiStar_notT : iStar ∉ Tset := by
            intro hmem; rcases Finset.mem_image.mp hmem with ⟨u, huI, heq⟩
            have h1 : u = uOf π (emb j0) := (Prod.mk.inj heq).1
            exact huOf_notI π (emb j0) (h1 ▸ huI)
          have h1 := rvHc_sum_blocks_indep S Tset (((mkPat π ℓ).A_set).erase iStar) Y_vec hprivY
            (fun _ : Unit => {iStar}) (fun _ => Finset.singleton_nonempty _)
            (fun _ => Finset.disjoint_singleton_left.mpr hiStar_notT)
            (fun _ => Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _))
            (fun _ _ hne => absurd rfl hne) (1 : Matrix Unit Unit S.Fq) (by simp) (fun _ => (mkPat π ℓ).A_set)
            (fun _ ω l => by
              simp only [Scheme.sumSet, Finset.univ_unique, Finset.sum_singleton, Matrix.one_apply_eq, one_mul]
              have hint : (mkPat π ℓ).A_set ∩ (((mkPat π ℓ).A_set).erase iStar ∪ Tset) = ((mkPat π ℓ).A_set).erase iStar := by
                ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_erase]
                constructor
                · rintro ⟨hxA, ⟨hne, _⟩ | hxT⟩
                  · exact ⟨hne, hxA⟩
                  · exact ⟨fun h => hiStar_notT (h ▸ hxT), hxA⟩
                · rintro ⟨hne, hxA⟩; exact ⟨hxA, Or.inl ⟨hne, hxA⟩⟩
              rw [hint, ← Finset.add_sum_erase _ (fun i => ω.1 i l) hiStar_A])
          have hle := rvHc_cond_comp_le S.dist (S.sumSet (mkPat π ℓ).A_set)
            (fun ω => (Y_vec ω, S.W_sub (((mkPat π ℓ).A_set).erase iStar) ω, S.K_T Tset ω))
            (fun t => (t.1, t.2.2))
          linarith [h1.1 ()]
        -- Decodability: S_{mkPat π ℓ} is deterministic given (V_DP π ℓ, Y_vec, K_T)!
        have hdet_S : rvHc S.dist (S.sumSet (mkPat π ℓ).A_set)
            (fun ω => (V_DP π ℓ ω, (Y_vec ω, S.K_T Tset ω))) = 0 := by
          have hdec := hval.dec (mkPat π ℓ)
          let φ : (∀ _ : (D_ℓ ℓ).image (uOf π), S.Y2Type) × ((Fin U → S.Y1Type) ×
              ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) →
              ((∀ _ : (mkPat π ℓ).B, S.Y1Type) × (∀ _ : (mkPat π ℓ).D, S.Y2Type)) := fun t =>
            (fun u => t.2.1 u.1,
             fun u =>
               if huI : u.1 ∈ I_T then
                 S.g2 u.1 {i_u u.1} (mkPat π ℓ).A_set (fun v =>
                   have hvT : (u.1, v.1) ∈ Tset := Finset.mem_image.mpr ⟨u.1, huI, Prod.ext rfl (Finset.mem_singleton.mp v.2).symm⟩
                   S.f2 (u.1, v.1) (t.2.2.1 ⟨(u.1, v.1), hvT⟩) (t.2.2.2 ⟨(u.1, v.1), hvT⟩) (mkPat π ℓ).A_set)
               else t.1 ⟨u.1, (Finset.mem_union.mp u.2).resolve_left huI⟩)
          have hle := rvHc_cond_comp_le S.dist (S.sumSet (mkPat π ℓ).A_set)
            (fun ω => (V_DP π ℓ ω, (Y_vec ω, S.K_T Tset ω))) φ
          have hfn : (fun ω => φ (V_DP π ℓ ω, (Y_vec ω, S.K_T Tset ω))) =
              (fun ω => (S.Y1_B (mkPat π ℓ) ω, S.Y2_D (mkPat π ℓ) ω)) := by
            funext ω; refine Prod.ext rfl (funext fun ⟨u, hu⟩ => ?_)
            simp only [φ, Scheme.Y2_D, V_DP, Scheme.Y2_rv, Scheme.X2_rv, Scheme.K_T, Scheme.W_sub, Scheme.Z_sub, Scheme.Z_rv]
            split_ifs with huI <;> rfl
          rw [hfn] at hle
          linarith [rvHc_nonneg S.dist (S.sumSet (mkPat π ℓ).A_set) (fun ω => (V_DP π ℓ ω, (Y_vec ω, S.K_T Tset ω)))]
        have hc1 := rvHc_chain_rule S.dist (V_DP π ℓ) (S.sumSet (mkPat π ℓ).A_set) (fun ω => (Y_vec ω, S.K_T Tset ω))
        have hc2 := rvHc_chain_rule S.dist (S.sumSet (mkPat π ℓ).A_set) (V_DP π ℓ) (fun ω => (Y_vec ω, S.K_T Tset ω))
        have hsw := rvHc_equiv_left S.dist (fun ω => (V_DP π ℓ ω, S.sumSet (mkPat π ℓ).A_set ω))
          (Equiv.prodComm _ _) (fun ω => (Y_vec ω, S.K_T Tset ω))
        dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
        have hle_W : rvHc S.dist (V_DP π ℓ) (fun ω => (Y_vec ω, S.W_sub W_nc ω, S.K_T Tset ω)) ≤
            rvHc S.dist (V_DP π ℓ) (fun ω => (S.sumSet (mkPat π ℓ).A_set ω, (Y_vec ω, S.K_T Tset ω))) := by
          let φS : ((Fin U → S.Y1Type) × (∀ _ : W_nc, Fin S.L → S.Fq) ×
              ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) →
              ((Fin S.L → S.Fq) × ((Fin U → S.Y1Type) ×
                ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)))) := fun t =>
            (fun l => ∑ i ∈ ((mkPat π ℓ).A_set).attach,
                if h : i.1 ∈ Tset then t.2.2.1 ⟨i.1, h⟩ l
                else t.2.1 ⟨i.1, by
                  have hi := i.2
                  simp only [AdmissiblePattern.A_set, mkPat, A_r1, Finset.mem_filter, Finset.mem_univ, true_and] at hi
                  by_cases huI : i.1.1 ∈ I_T
                  · rw [ite_eq_left huI, Finset.mem_insert, Finset.mem_singleton] at hi
                    rcases hi.2 with hv | hv
                    · exact absurd (show i.1 ∈ Tset from Finset.mem_image.mpr ⟨i.1.1, huI, Prod.ext rfl hv.symm⟩) h
                    · exact Finset.mem_image.mpr ⟨i.1.1, Finset.mem_univ _, by simp only [huI, ↓reduceIte]; exact Prod.ext rfl hv.symm⟩
                  · rw [ite_eq_right huI, Finset.mem_singleton] at hi
                    exact Finset.mem_image.mpr ⟨i.1.1, Finset.mem_univ _, by simp only [huI, ↓reduceIte]; exact Prod.ext rfl hi.2.symm⟩⟩ l,
             (t.1, t.2.2))
          have hle := rvHc_cond_comp_le S.dist (V_DP π ℓ) (fun ω => (Y_vec ω, S.W_sub W_nc ω, S.K_T Tset ω)) φS
          have hfn : (fun ω => φS (Y_vec ω, S.W_sub W_nc ω, S.K_T Tset ω)) =
              (fun ω => (S.sumSet (mkPat π ℓ).A_set ω, (Y_vec ω, S.K_T Tset ω))) := by
            funext ω; refine Prod.ext (funext fun l => ?_) rfl
            simp only [φS, Scheme.sumSet]
            rw [← Finset.sum_attach ((mkPat π ℓ).A_set) (fun i => ω.1 i l)]
            refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> rfl
          rwa [hfn] at hle
        have hα_eq : rvHc S.dist (V_DP π ℓ) (fun ω => (Y_vec ω, S.W_sub W_nc ω, S.K_T Tset ω)) =
            α_fn π ℓ * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
          dsimp only [α_fn]; exact (div_mul_cancel₀ _ (ne_of_gt hLpos)).symm
        have hV_eq : rvHc S.dist (V_DP π ℓ) (fun ω => (Y_vec ω, S.K_T Tset ω)) =
            rvHc S.dist (restrictRV (fun u => S.Y2_rv u {i_u u} (mkPat π ℓ).A_set) ((D_ℓ ℓ).image (uOf π)))
              (fun ω => (Y_vec ω, S.K_T Tset ω)) := rfl
        linarith
      rw [Finset.sum_comm]
      have hmul := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ Finset.univ) =>
        Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) => hV_lb π ℓ
      have hsym : ∀ ℓ : Fin nN,
          ∑ π : Equiv.Perm (Fin mN), ∑ u ∈ (D_ℓ ℓ).image (uOf π),
            rvHc S.dist (S.Y2_rv u {i_u u} (mkPat π ℓ).A_set) (fun ω => (Y_vec ω, S.K_T Tset ω)) =
          k * ∑ π : Equiv.Perm (Fin mN),
            rvHc S.dist (S.Y2_rv (uOf π ⟨0, by omega⟩) {i_u (uOf π ⟨0, by omega⟩)} (mkPat π ℓ).A_set)
              (fun ω => (Y_vec ω, S.K_T Tset ω)) := fun ℓ =>
        (hswap_symm ℓ (fun u A => rvHc S.dist (S.Y2_rv u {i_u u} A) (fun ω => (Y_vec ω, S.K_T Tset ω)))).symm
      simp_rw [hsym, ← Finset.mul_sum] at hmul
      have hlhs : ∑ ℓ : Fin nN, ∑ π : Equiv.Perm (Fin mN),
          (1 + α_fn π ℓ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) =
          Nperm * n * (1 + α_bar) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [α_bar]; field_simp [ne_of_gt hNperm_pos, ne_of_gt hn_pos]; ring
      rw [hlhs] at hmul
      have := div_le_div_of_nonneg_right hmul (le_of_lt hk_pos)
      rw [mul_div_cancel_left₀ _ (ne_of_gt hk_pos)] at this
      rw [one_div_mul_eq_div, div_mul_eq_mul_div]; linarith
    -- Term 2 upper bound: ∑_π ∑_ℓ H(Uπ ℓ | Y_vec, W_nc, K_T) ≤ Nperm * n * α_bar * L log₂ q!
    have hterm2 : ∑ π : Equiv.Perm (Fin mN), ∑ ℓ : Fin nN,
        rvHc S.dist (S.Y2_rv (uOf π ⟨0, by omega⟩) {i_u (uOf π ⟨0, by omega⟩)} (mkPat π ℓ).A_set)
          (fun ω => (Y_vec ω, S.W_sub W_nc ω, S.K_T Tset ω)) ≤
        Nperm * n * α_bar * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
      have hV_ub : ∀ (π : Equiv.Perm (Fin mN)) (ℓ : Fin nN),
          ∑ u ∈ (D_ℓ ℓ).image (uOf π),
            rvHc S.dist (S.Y2_rv u {i_u u} (mkPat π ℓ).A_set) (fun ω => (Y_vec ω, S.W_sub W_nc ω, S.K_T Tset ω)) ≤
            k * (α_fn π ℓ * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) := fun π ℓ => by
        calc _ ≤ ∑ _u ∈ (D_ℓ ℓ).image (uOf π),
              rvHc S.dist (V_DP π ℓ) (fun ω => (Y_vec ω, S.W_sub W_nc ω, S.K_T Tset ω)) := by
              refine Finset.sum_le_sum fun u hu => ?_
              exact rvHc_comp_le S.dist (V_DP π ℓ) (fun f => f ⟨u, hu⟩) _
          _ = k * (α_fn π ℓ * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) := by
              rw [Finset.sum_const, Finset.card_image_of_injective _ (huOf_inj π), hDℓ_card ℓ, nsmul_eq_mul]
              congr 1; dsimp only [α_fn]; exact (div_mul_cancel₀ _ (ne_of_gt hLpos)).symm
      rw [Finset.sum_comm]
      have hmul := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ Finset.univ) =>
        Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) => hV_ub π ℓ
      have hsym : ∀ ℓ : Fin nN,
          ∑ π : Equiv.Perm (Fin mN), ∑ u ∈ (D_ℓ ℓ).image (uOf π),
            rvHc S.dist (S.Y2_rv u {i_u u} (mkPat π ℓ).A_set) (fun ω => (Y_vec ω, S.W_sub W_nc ω, S.K_T Tset ω)) =
          k * ∑ π : Equiv.Perm (Fin mN),
            rvHc S.dist (S.Y2_rv (uOf π ⟨0, by omega⟩) {i_u (uOf π ⟨0, by omega⟩)} (mkPat π ℓ).A_set)
              (fun ω => (Y_vec ω, S.W_sub W_nc ω, S.K_T Tset ω)) := fun ℓ =>
        (hswap_symm ℓ (fun u A => rvHc S.dist (S.Y2_rv u {i_u u} A) (fun ω => (Y_vec ω, S.W_sub W_nc ω, S.K_T Tset ω)))).symm
      simp_rw [hsym, ← Finset.mul_sum] at hmul
      have hrhs : ∑ ℓ : Fin nN, ∑ π : Equiv.Perm (Fin mN),
          (α_fn π ℓ * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) =
          Nperm * n * α_bar * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
        rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul]
        dsimp only [α_bar]; field_simp [ne_of_gt hNperm_pos, ne_of_gt hn_pos]
      rw [hrhs] at hmul
      exact le_of_mul_le_mul_left hmul hk_pos
    -- Sum hper_π over all π : Equiv.Perm (Fin mN)!
    have hsum_π := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) => hper_π π
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum] at hsum_π
    have hrhs_π : ∑ π : Equiv.Perm (Fin mN),
        rvHc S.dist (S.Z_rv (uOf π ⟨0, by omega⟩, i_u (uOf π ⟨0, by omega⟩))) (S.Z_sub Tset) =
        Nperm * RZ_bar * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
      rw [hperm_symm (fun u => rvHc S.dist (S.Z_rv (u, i_u u)) (S.Z_sub Tset)) ⟨0, by omega⟩]
      dsimp only [RZ_bar, mN] at hm_pos ⊢
      have h1 : (S.L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp S.hL)
      have h2 : log2 (Fintype.card S.Fq : ℝ) ≠ 0 := by intro h; rw [h, mul_zero] at hLpos; exact lt_irrefl 0 hLpos
      field_simp [ne_of_gt hm_pos, h1, h2]
    rw [hrhs_π] at hsum_π
    have h1n_nn : 0 ≤ 1 - 1 / n := by
      have : (1 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast (by omega : 1 ≤ nN)
      rw [sub_nonneg, div_le_one hn_pos]; exact this
    have hcomb : Nperm * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) +
        (1 / k) * (Nperm * n * (1 + α_bar)) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) -
        (1 - 1 / n) * (Nperm * n * α_bar * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) ≤
        Nperm * RZ_bar * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
      have hm2 := mul_le_mul_of_nonneg_left hterm2 h1n_nn
      linarith
    have hfac : Nperm * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) +
        (1 / k) * (Nperm * n * (1 + α_bar)) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) -
        (1 - 1 / n) * (Nperm * n * α_bar * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) =
        Nperm * (1 + n / k - (n * (k - 1) - k) / k * α_bar) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
      field_simp [ne_of_gt hk_pos, ne_of_gt hn_pos]; ring
    rw [hfac] at hcomb
    have hpos_NL : 0 < Nperm * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := mul_pos hNperm_pos hLpos
    nlinarith
  -- Bound 3: When T = 0, α_bar ≤ S.R_Sigma - U!
  have hbound3 : T = 0 → α_bar ≤ S.R_Sigma - (U : ℝ) := by
    intro hT0
    -- For every (π, ℓ), H(Z_Σ) ≥ H(Y_vec, V_DP π ℓ | W_nc) ≥ U * L log₂ q + α_fn π ℓ * L log₂ q!
    have hper : ∀ (π : Equiv.Perm (Fin mN)) (ℓ : Fin nN), α_fn π ℓ ≤ S.R_Sigma - (U : ℝ) := fun π ℓ => by
      have hIT_emp : I_T = ∅ := Finset.card_eq_zero.mp (by rw [hIT_card, hT0])
      have hTset_emp : Tset = ∅ := by simp [Tset, hIT_emp]
      -- H(Y_vec, V_DP π ℓ | W_nc, K_T) ≤ H(Z_Σ | W_nc, K_T) = H(Z_Σ)!
      have hdet : rvHc S.dist (fun ω => (Y_vec ω, V_DP π ℓ ω))
          (fun ω => (S.ZSigma_rv ω, (S.W_sub W_nc ω, S.K_T Tset ω))) = 0 := by
        let φ : S.ZSigmaType × ((∀ _ : W_nc, Fin S.L → S.Fq) ×
            ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) →
            ((Fin U → S.Y1Type) × (∀ _ : (D_ℓ ℓ).image (uOf π), S.Y2Type)) := fun t =>
          (fun u =>
            have hu_notI : u ∉ I_T := by rw [hIT_emp]; exact Finset.notMem_empty u
            have huW : (u, i_u u) ∈ W_nc := Finset.mem_image.mpr ⟨u, Finset.mem_univ _, by simp [hu_notI]⟩
            S.g1 u (A_r1 u) (fun v =>
              S.f1 (u, v.1) (t.2.1 ⟨(u, i_u u), huW⟩) (S.keyAssign (u, v.1) t.1)),
           fun u =>
            have hu_notI : u.1 ∉ I_T := by rw [hIT_emp]; exact Finset.notMem_empty _
            have huW : (u.1, i_u u.1) ∈ W_nc := Finset.mem_image.mpr ⟨u.1, Finset.mem_univ _, by simp [hu_notI]⟩
            S.g2 u.1 {i_u u.1} (mkPat π ℓ).A_set (fun v =>
              S.f2 (u.1, v.1) (t.2.1 ⟨(u.1, i_u u.1), huW⟩) (S.keyAssign (u.1, v.1) t.1) (mkPat π ℓ).A_set))
        refine rvHc_eq_zero_of_det S.dist _ _ φ fun ω => ?_
        refine Prod.ext (funext fun u => ?_) (funext fun u => ?_)
        · have hu_notI : u ∉ I_T := by rw [hIT_emp]; exact Finset.notMem_empty u
          simp only [φ, Y_vec, Scheme.Y1_rv, Scheme.X1_rv, Scheme.W_sub, Scheme.Z_rv]
          congr 1; funext ⟨v, hv⟩; have hvi : v = i_u u := by simpa [A_r1, hu_notI] using hv
          subst hvi; rfl
        · simp only [φ, V_DP, Scheme.Y2_rv, Scheme.X2_rv, Scheme.W_sub, Scheme.Z_rv]
          congr 1; funext ⟨v, hv⟩; have hvi : v = i_u u.1 := Finset.mem_singleton.mp hv
          subst hvi; rfl
      have hc1 := rvHc_chain_rule S.dist S.ZSigma_rv (fun ω => (Y_vec ω, V_DP π ℓ ω)) (fun ω => (S.W_sub W_nc ω, S.K_T Tset ω))
      have hc2 := rvHc_chain_rule S.dist (fun ω => (Y_vec ω, V_DP π ℓ ω)) S.ZSigma_rv (fun ω => (S.W_sub W_nc ω, S.K_T Tset ω))
      have hsw := rvHc_equiv_left S.dist (fun ω => (S.ZSigma_rv ω, (Y_vec ω, V_DP π ℓ ω)))
        (Equiv.prodComm _ _) (fun ω => (S.W_sub W_nc ω, S.K_T Tset ω))
      dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
      have hnn := rvHc_nonneg S.dist S.ZSigma_rv (fun ω => ((Y_vec ω, V_DP π ℓ ω), (S.W_sub W_nc ω, S.K_T Tset ω)))
      have hZ_ub : rvHc S.dist S.ZSigma_rv (fun ω => (S.W_sub W_nc ω, S.K_T Tset ω)) ≤ rvH S.dist S.ZSigma_rv :=
        rvHc_le_rvH S.dist _ _
      have hcrYV := rvHc_chain_rule S.dist Y_vec (V_DP π ℓ) (fun ω => (S.W_sub W_nc ω, S.K_T Tset ω))
      -- H(Y_vec | W_nc, K_T) ≥ U * L log₂ q!
      have hne : ∀ u : Fin U, ((A_r1 u).image (fun v => (u, v)) \ Tset).Nonempty := fun u => by
        rw [hTset_emp, Finset.sdiff_empty]
        have hu_notI : u ∉ I_T := by rw [hIT_emp]; exact Finset.notMem_empty u
        exact ⟨(u, i_u u), Finset.mem_image.mpr ⟨i_u u, by simp [A_r1, hu_notI], rfl⟩⟩
      have hUL := S.lem_round1_UL_bounds hadm hval A_r1 hAr1_card Tset (by omega) hne
      have hpriv := S.lem_round1_server_privacy hadm hval A_r1 hAr1_card Tset (by omega)
      have hWnc_disj : Disjoint W_nc Tset := by rw [hTset_emp]; exact Finset.disjoint_empty_right _
      have hdp := rvIc_zero_of_comp_left S.dist (S.W_sub (Finset.univ \ Tset))
        (fun w (i : W_nc) => w ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => Finset.disjoint_left.mp hWnc_disj i.2 h⟩⟩)
        Y_vec (S.K_T Tset) hpriv
      rw [rvIc_symm] at hdp
      have heq := rvHc_eq_of_rvIc_zero S.dist Y_vec (S.W_sub W_nc) (S.K_T Tset) hdp
      have hRS_eq : rvH S.dist S.ZSigma_rv = S.R_Sigma * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
        unfold Scheme.R_Sigma; exact (div_mul_cancel₀ _ (ne_of_gt hLpos)).symm
      dsimp only [α_fn]; rw [div_le_iff₀ hLpos]; linarith [hUL.1, hUL.2.1]
    have hsum := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) =>
      Finset.sum_le_sum fun ℓ (_ : ℓ ∈ Finset.univ) => hper π ℓ
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    dsimp only [α_bar]; rw [div_le_iff₀ (mul_pos hNperm_pos hn_pos)]; linarith
  exact ⟨α_bar, hα_nn, hbound1, hbound2, hbound3⟩

/-- **Theorem 6, Part 2 (Converse for exact communication-optimum key rates at `V₀ = 1, T = 0`, Eq. 34)**:
    For every admissible `(U, U₀, V, 1, 0)` and every `p ∈ R_star U U₀ V 1 0` with `p 3 = 1 / U₀`
    (arbitrary `R_{X_1}, R_{Y_1} ≥ 1`), `1 + (U - 1)/U₀ ≤ p 4` and `U ≤ p 5`. -/
theorem thm_v01_exact_part2 (hadm : Admissible U U₀ V 1 0)
    (p : Fin 6 → ℝ) (hp : p ∈ R_star U U₀ V 1 0) (hy : p 3 = 1 / (U₀ : ℝ)) :
    1 + ((U - 1 : ℕ) : ℝ) / (U₀ : ℝ) ≤ p 4 ∧ (U : ℝ) ≤ p 5 := by
  have ⟨hU0, hUU0, _, hVV0, _⟩ := hadm
  have hU0_pos : (0 : ℝ) < (U₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcomm := thm_comm_achiev_part1 hadm p hp
  have hu := thm_unimodular_xy_part1 hadm p hp
  have hRS_ge : (U : ℝ) ≤ p 5 := by
    have h2 := hu.2.1
    have htr0 : tauR 1 0 = 0 := by unfold tauR; simp
    simp only [htr0, Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero] at h2
    exact h2
  have hB_ge : 1 + ((U - 1 : ℕ) : ℝ) / (U₀ : ℝ) ≤ B_r_xy U U₀ 1 0 (p 2) (p 3) := by
    unfold B_r_xy yEff posPart hParam aParam rParam
    simp only [Nat.zero_div, Nat.sub_zero, Nat.zero_mod, Nat.cast_one, div_one, one_mul]
    have hmin : min (p 3) (p 2) ≤ p 3 := min_le_left _ _
    have h1 : 1 - ((U₀ - 1 : ℕ) : ℝ) * (1 / (U₀ : ℝ)) = 1 / (U₀ : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp [ne_of_gt hU0_pos]; ring
    have h2 : 1 / (U₀ : ℝ) ≤ 1 - ((U₀ - 1 : ℕ) : ℝ) * min (p 3) (p 2) := by
      have hm := mul_le_mul_of_nonneg_left hmin (Nat.cast_nonneg (α := ℝ) (U₀ - 1))
      rw [hy] at hm ⊢; linarith
    have h3 : 1 / (U₀ : ℝ) ≤ max 0 (1 - ((U₀ - 1 : ℕ) : ℝ) * min (p 3) (p 2)) :=
      le_trans h2 (le_max_right _ _)
    have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) (U - 1))
    rw [mul_one_div] at h4; linarith
  exact ⟨le_trans hB_ge hu.1, hRS_ge⟩

/-- **Theorem 6, Part 3 (Source-coupled no-tradeoff bound Eq. 35 and sharpened unlimited-`(x, y)` converse Eq. 36)**:
    For every admissible `(U, U₀, V, 1, T)` and every `p ∈ R_star U U₀ V 1 T` with `p 1 = 1` (`R_{Y_1} = 1`):
    1. When `T = 0`, `1 + (U - 1)/U₀ - ((U - 1)*(U₀ - 1) - U₀)/U₀ * (p 5 - U) ≤ p 4`.
    2. For all `0 ≤ T ≤ U₀ - 2`, `R_Z_inf U U₀ T ≤ p 4` and `U + T * R_Z_inf U U₀ T ≤ p 5`. -/
theorem thm_v01_exact_part3 (hadm : Admissible U U₀ V 1 T)
    (p : Fin 6 → ℝ) (hp : p ∈ R_star U U₀ V 1 T) (hRY1 : p 1 = 1) :
    (T = 0 →
      1 + ((U - 1 : ℕ) : ℝ) / (U₀ : ℝ) -
        (((U - 1 : ℕ) : ℝ) * ((U₀ : ℝ) - 1) - (U₀ : ℝ)) / (U₀ : ℝ) * (p 5 - (U : ℝ)) ≤ p 4) ∧
    R_Z_inf U U₀ T ≤ p 4 ∧
    (U : ℝ) + (T : ℝ) * R_Z_inf U U₀ T ≤ p 5 := by
  have ⟨hU0, hUU0, _, hVV0, hT⟩ := hadm
  set kN := U₀ - T
  set nN := U - T - 1
  have hk2 : 2 ≤ kN := by omega
  have hn2 : 2 ≤ nN := by omega
  have hk_pos : (0 : ℝ) < (kN : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (nN : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Helper: eliminating α_bar ≥ 0 from the two inequalities in scheme_v01_perm_avg_step!
  have helim : ∀ (RZ η α_bar : ℝ), 0 ≤ α_bar →
      ((U : ℝ) + 1 - (U : ℝ) * η) / (kN : ℝ) + α_bar / (kN : ℝ) ≤ RZ →
      1 + (nN : ℝ) / (kN : ℝ) - ((nN : ℝ) * ((kN : ℝ) - 1) - (kN : ℝ)) / (kN : ℝ) * α_bar ≤ RZ →
      R_Z_inf U U₀ T - ((U : ℝ) / (kN : ℝ)) * posPart η ≤ RZ := by
    intro RZ η α_bar hα h1 h2
    have hη_le : η ≤ posPart η := le_max_right 0 η
    have h1' : ((U : ℝ) + 1) / (kN : ℝ) - ((U : ℝ) / (kN : ℝ)) * posPart η + α_bar / (kN : ℝ) ≤ RZ := by
      have : ((U : ℝ) + 1 - (U : ℝ) * η) / (kN : ℝ) = ((U : ℝ) + 1) / (kN : ℝ) - ((U : ℝ) / (kN : ℝ)) * η := by
        field_simp [ne_of_gt hk_pos]
      have hmul := mul_le_mul_of_nonneg_left hη_le (div_nonneg (Nat.cast_nonneg U) (le_of_lt hk_pos))
      linarith
    unfold R_Z_inf; dsimp only
    change ((U + 1 : ℕ) : ℝ) / (kN : ℝ) +
      posPart ((kN : ℝ) - (T : ℝ) - 2) / ((kN : ℝ) * ((U - T - 2 : ℕ) : ℝ) * ((kN - 1 : ℕ) : ℝ)) -
      (U : ℝ) / (kN : ℝ) * posPart η ≤ RZ
    have hUplus1 : ((U + 1 : ℕ) : ℝ) = (U : ℝ) + 1 := by push_cast; ring
    have hkN_sub1 : ((kN - 1 : ℕ) : ℝ) = (kN : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hUplus1, hkN_sub1]
    by_cases hcase : (kN : ℝ) - (T : ℝ) - 2 ≤ 0
    · unfold posPart; rw [max_eq_left hcase, zero_div, add_zero]
      have hαk : 0 ≤ α_bar / (kN : ℝ) := div_nonneg hα (le_of_lt hk_pos)
      have hη_eq : max 0 η = posPart η := rfl
      rw [hη_eq]; linarith
    · push Not at hcase
      have hpos_val : posPart ((kN : ℝ) - (T : ℝ) - 2) = (kN : ℝ) - (T : ℝ) - 2 :=
        max_eq_right (le_of_lt hcase)
      rw [hpos_val]
      -- Weight w1 = (nN*(kN - 1) - kN) > 0, w2 = 1 > 0, w1 + w2 = (nN - 1)*(kN - 1) = (U - T - 2)*(kN - 1) > 0!
      have hn1_pos : (0 : ℝ) < ((U - T - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk1_pos : (0 : ℝ) < (kN : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (kN : ℝ) := by exact_mod_cast hk2
        linarith
      have hden_pos : (0 : ℝ) < ((U - T - 2 : ℕ) : ℝ) * ((kN : ℝ) - 1) := mul_pos hn1_pos hk1_pos
      have hn_cast : (nN : ℝ) - 1 = ((U - T - 2 : ℕ) : ℝ) := by
        have hnat : (U - T - 2 : ℕ) + 1 = nN := by dsimp [nN]; omega
        have hcast : ((U - T - 2 : ℕ) : ℝ) + 1 = (nN : ℝ) := by exact_mod_cast hnat
        linarith
      have hw1_nn : 0 ≤ (nN : ℝ) * ((kN : ℝ) - 1) - (kN : ℝ) := by
        have h1_eq : (nN : ℝ) * ((kN : ℝ) - 1) - (kN : ℝ) = ((nN : ℝ) - 1) * ((kN : ℝ) - 1) - 1 := by ring
        have hge2 : (2 : ℝ) ≤ (nN : ℝ) := by exact_mod_cast hn2
        have hge2k : (2 : ℝ) ≤ (kN : ℝ) := by exact_mod_cast hk2
        nlinarith
      have hw_sum : ((nN : ℝ) * ((kN : ℝ) - 1) - (kN : ℝ)) + 1 = ((U - T - 2 : ℕ) : ℝ) * ((kN : ℝ) - 1) := by
        rw [← hn_cast]; ring
      have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1' hw1_nn) h2
      have hw1_le : (nN : ℝ) * ((kN : ℝ) - 1) - (kN : ℝ) ≤ ((U - T - 2 : ℕ) : ℝ) * ((kN : ℝ) - 1) := by linarith
      have hη_nn : 0 ≤ ((U : ℝ) / (kN : ℝ)) * posPart η :=
        mul_nonneg (div_nonneg (Nat.cast_nonneg U) (le_of_lt hk_pos)) (le_max_left 0 η)
      have hcomb2 : (((nN : ℝ) * ((kN : ℝ) - 1) - (kN : ℝ)) * (((U : ℝ) + 1) / (kN : ℝ)) +
          (1 + (nN : ℝ) / (kN : ℝ))) -
          (((U - T - 2 : ℕ) : ℝ) * ((kN : ℝ) - 1)) * (((U : ℝ) / (kN : ℝ)) * posPart η) ≤
          (((U - T - 2 : ℕ) : ℝ) * ((kN : ℝ) - 1)) * RZ := by
        have hα_cancel : ((nN : ℝ) * ((kN : ℝ) - 1) - (kN : ℝ)) * (α_bar / (kN : ℝ)) -
            ((nN : ℝ) * ((kN : ℝ) - 1) - (kN : ℝ)) / (kN : ℝ) * α_bar = 0 := by ring
        have hη_bound : ((nN : ℝ) * ((kN : ℝ) - 1) - (kN : ℝ)) * (((U : ℝ) / (kN : ℝ)) * posPart η) ≤
            (((U - T - 2 : ℕ) : ℝ) * ((kN : ℝ) - 1)) * (((U : ℝ) / (kN : ℝ)) * posPart η) :=
          mul_le_mul_of_nonneg_right hw1_le hη_nn
        have hRZ_eq : ((nN : ℝ) * ((kN : ℝ) - 1) - (kN : ℝ)) * RZ + RZ =
            (((U - T - 2 : ℕ) : ℝ) * ((kN : ℝ) - 1)) * RZ := by linear_combination RZ * hw_sum
        linarith
      have hU_eq : (nN : ℝ) = (U : ℝ) - (T : ℝ) - 1 := by
        have hnat : nN + T + 1 = U := by dsimp [nN]; omega
        have hcast : (nN : ℝ) + (T : ℝ) + 1 = (U : ℝ) := by exact_mod_cast hnat
        linarith
      have hident : (((nN : ℝ) * ((kN : ℝ) - 1) - (kN : ℝ)) * (((U : ℝ) + 1) / (kN : ℝ)) +
          (1 + (nN : ℝ) / (kN : ℝ))) / (((U - T - 2 : ℕ) : ℝ) * ((kN : ℝ) - 1)) =
          ((U : ℝ) + 1) / (kN : ℝ) + ((kN : ℝ) - (T : ℝ) - 2) / ((kN : ℝ) * ((U - T - 2 : ℕ) : ℝ) * ((kN : ℝ) - 1)) := by
        field_simp [ne_of_gt hk_pos, ne_of_gt hn1_pos, ne_of_gt hk1_pos]
        rw [← hn_cast, hU_eq]; ring
      have hdiv := div_le_div_of_nonneg_right hcomb2 (le_of_lt hden_pos)
      rw [sub_div, mul_div_cancel_left₀ _ (ne_of_gt hden_pos), mul_div_cancel_left₀ _ (ne_of_gt hden_pos), hident] at hdiv
      have hmul_assoc : ((kN : ℝ) * ((U - T - 2 : ℕ) : ℝ) * ((kN : ℝ) - 1)) =
          (kN : ℝ) * ((U - T - 2 : ℕ) : ℝ) * ((kN : ℝ) - 1) := rfl
      exact hdiv
  -- Standard i_u = 0, j_u = 1!
  let i0_v : Fin V := ⟨0, by omega⟩
  let j0_v : Fin V := ⟨1, by omega⟩
  have hji0 : j0_v ≠ i0_v := fun h => by have := congrArg Fin.val h; simp [i0_v, j0_v] at this
  -- Part 3a: T = 0 source-coupled bound
  have hpart3a : T = 0 →
      1 + ((U - 1 : ℕ) : ℝ) / (U₀ : ℝ) -
        (((U - 1 : ℕ) : ℝ) * ((U₀ : ℝ) - 1) - (U₀ : ℝ)) / (U₀ : ℝ) * (p 5 - (U : ℝ)) ≤ p 4 := by
    intro hT0
    subst hT0
    have hcoeff_nn : 0 ≤ (((U - 1 : ℕ) : ℝ) * ((U₀ : ℝ) - 1) - (U₀ : ℝ)) / (U₀ : ℝ) := by
      have h1 : (2 : ℝ) ≤ (U₀ : ℝ) := by exact_mod_cast hU0
      have h2 : (2 : ℝ) ≤ ((U - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ U - 1)
      refine div_nonneg (by nlinarith) (by linarith)
    have hmono := R_star_of_continuous_monotone (U := U) (U₀ := U₀) (V := V) (V₀ := 1) (T := 0)
      (fun q => q 4 - (1 + ((U - 1 : ℕ) : ℝ) / (U₀ : ℝ) -
        (((U - 1 : ℕ) : ℝ) * ((U₀ : ℝ) - 1) - (U₀ : ℝ)) / (U₀ : ℝ) * (q 5 - (U : ℝ))))
      ((continuous_apply 4).sub (continuous_const.sub (continuous_const.mul ((continuous_apply 5).sub continuous_const))))
      (fun q' q hle => by
        have hm := mul_le_mul_of_nonneg_left (by linarith [hle 5] : q' 5 - (U : ℝ) ≤ q 5 - (U : ℝ)) hcoeff_nn
        linarith [hle 4])
      (by
        rintro _ ⟨S, hval, rfl⟩
        obtain ⟨α_bar, hα_nn, _, h2, h3⟩ := scheme_v01_perm_avg_step S hadm hval ∅ rfl (fun _ => i0_v) (fun _ => j0_v) (fun _ h => absurd h (Finset.notMem_empty _))
        have hRZ_ub : (∑ u ∈ Finset.univ \ (∅ : Finset (Fin U)), rvHc S.dist (S.Z_rv (u, i0_v)) (S.Z_sub ((∅ : Finset (Fin U)).image (fun u => (u, i0_v))))) /
            (((U - 0 : ℕ) : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) ≤ S.R_Z := by
          have hsum : ∑ u ∈ Finset.univ \ (∅ : Finset (Fin U)), rvHc S.dist (S.Z_rv (u, i0_v)) (S.Z_sub ((∅ : Finset (Fin U)).image (fun u => (u, i0_v)))) ≤
              (U : ℝ) * (S.R_Z * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) := by
            calc _ ≤ ∑ _u ∈ Finset.univ \ (∅ : Finset (Fin U)), S.R_Z * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) :=
                  Finset.sum_le_sum fun u _ => S.rvHc_Z_le_R_Z (u, i0_v) _
              _ = _ := by rw [Finset.sum_const, Finset.sdiff_empty, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [Nat.sub_zero, div_le_iff₀ (mul_pos (Nat.cast_pos.mpr (by omega)) S.L_log2_pos)]
          linarith
        have hα_ub := h3 rfl
        have hm := mul_le_mul_of_nonneg_left hα_ub hcoeff_nn
        dsimp [Scheme.rateTuple] at *
        linarith) p hp
    linarith
  -- Part 3b: R_Z ≥ R_Z_inf U U₀ T on R_{Y_1} = 1
  have hcont_posPart : Continuous (fun q : Fin 6 → ℝ => posPart (q 1 - 1)) :=
    continuous_const.max ((continuous_apply (1 : Fin 6)).sub continuous_const)
  have hpart3b : R_Z_inf U U₀ T ≤ p 4 := by
    have hmono := R_star_of_continuous_monotone (U := U) (U₀ := U₀) (V := V) (V₀ := 1) (T := T)
      (fun q => q 4 - (R_Z_inf U U₀ T - ((U : ℝ) / (kN : ℝ)) * posPart (q 1 - 1)))
      ((continuous_apply (4 : Fin 6)).sub (continuous_const.sub (continuous_const.mul hcont_posPart)))
      (fun q' q hle => by
        have hm := mul_le_mul_of_nonneg_left (max_le_max_left 0 (by linarith [hle 1] : q' 1 - 1 ≤ q 1 - 1))
          (div_nonneg (Nat.cast_nonneg U) (le_of_lt hk_pos))
        unfold posPart; linarith [hle 4])
      (by
        rintro _ ⟨S, hval, rfl⟩
        let I_T : Finset (Fin U) := Finset.univ.filter fun u : Fin U => 0 ≤ u.1 ∧ u.1 < T
        have hIT_card : I_T.card = T := by rw [card_fin_range_filter 0 T (Nat.zero_le T) (by omega)]; exact Nat.sub_zero T
        obtain ⟨α_bar, hα_nn, h1, h2, _⟩ := scheme_v01_perm_avg_step S hadm hval I_T hIT_card
          (fun _ => i0_v) (fun _ => j0_v) (fun _ _ => hji0)
        have hRZ_ub : (∑ u ∈ Finset.univ \ I_T, rvHc S.dist (S.Z_rv (u, i0_v)) (S.Z_sub (I_T.image (fun u => (u, i0_v))))) /
            (((U - T : ℕ) : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) ≤ S.R_Z := by
          have hcard : (Finset.univ \ I_T : Finset (Fin U)).card = U - T := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hIT_card]
          have hsum : ∑ u ∈ Finset.univ \ I_T, rvHc S.dist (S.Z_rv (u, i0_v)) (S.Z_sub (I_T.image (fun u => (u, i0_v)))) ≤
              ((U - T : ℕ) : ℝ) * (S.R_Z * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) := by
            calc _ ≤ ∑ _u ∈ Finset.univ \ I_T, S.R_Z * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) :=
                  Finset.sum_le_sum fun u _ => S.rvHc_Z_le_R_Z (u, i0_v) _
              _ = _ := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
          rw [div_le_iff₀ (mul_pos (Nat.cast_pos.mpr (by omega)) S.L_log2_pos)]
          linarith
        have he := helim _ (S.R_Y1 - 1) α_bar hα_nn h1 h2
        dsimp [Scheme.rateTuple] at *; linarith) p hp
    have hp0 : posPart (p 1 - 1) = 0 := by rw [hRY1]; norm_num [posPart]
    rw [hp0, mul_zero, sub_zero] at hmono; linarith
  -- Part 3c: R_Σ ≥ U + T * R_Z_inf U U₀ T on R_{Y_1} = 1 (greedy T-step chaining across T distinct relays!)
  have hpart3c : (U : ℝ) + (T : ℝ) * R_Z_inf U U₀ T ≤ p 5 := by
    have hmono := R_star_of_continuous_monotone (U := U) (U₀ := U₀) (V := V) (V₀ := 1) (T := T)
      (fun q => q 5 - ((U : ℝ) + (T : ℝ) * (R_Z_inf U U₀ T - ((U : ℝ) / (kN : ℝ)) * posPart (q 1 - 1))))
      ((continuous_apply (5 : Fin 6)).sub (continuous_const.add (continuous_const.mul
        (continuous_const.sub (continuous_const.mul hcont_posPart)))))
      (fun q' q hle => by
        have hm := mul_le_mul_of_nonneg_left (max_le_max_left 0 (by linarith [hle 1] : q' 1 - 1 ≤ q 1 - 1))
          (div_nonneg (Nat.cast_nonneg U) (le_of_lt hk_pos))
        have hm2 := mul_le_mul_of_nonneg_left (by unfold posPart; linarith :
          R_Z_inf U U₀ T - (U : ℝ) / (kN : ℝ) * posPart (q 1 - 1) ≤
          R_Z_inf U U₀ T - (U : ℝ) / (kN : ℝ) * posPart (q' 1 - 1)) (Nat.cast_nonneg T)
        linarith [hle 5])
      (by
        rintro _ ⟨S, hval, rfl⟩
        -- Greedy chaining across m ≤ T distinct relays I ⊆ Finset.univ!
        have hT_lt_U : T < U := by omega
        have hUT_posN : 0 < U - T := Nat.sub_pos_of_lt hT_lt_U
        let lb : ℝ := R_Z_inf U U₀ T - ((U : ℝ) / (kN : ℝ)) * posPart (S.R_Y1 - 1)
        have hgreedy : ∀ m ≤ T, ∃ I : Finset (Fin U), I.card = m ∧
            (m : ℝ) * lb * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
              rvH S.dist (S.Z_sub (I.image (fun u => (u, i0_v)))) := by
          intro m hm
          induction m with
          | zero =>
            refine ⟨∅, rfl, ?_⟩; simp only [Nat.cast_zero, zero_mul]; exact rvH_nonneg S.dist _
          | succ m ih =>
            obtain ⟨I, hIcard, hIH⟩ := ih (Nat.le_of_succ_le hm)
            have hrem : T - m ≤ (Finset.univ \ I : Finset (Fin U)).card := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
                Finset.card_univ, Fintype.card_fin, hIcard]
              exact Nat.sub_le_sub_right (le_of_lt hT_lt_U) m
            obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hrem
            let I_T := I ∪ E
            have hIE_disj : Disjoint I E := Disjoint.mono_right hEsub disjoint_sdiff_self_right
            have hIT_card : I_T.card = T := by
              rw [Finset.card_union_of_disjoint hIE_disj, hIcard, hEcard]
              exact Nat.add_sub_of_le (Nat.le_of_succ_le hm)
            obtain ⟨α_bar, hα_nn, h1, h2, _⟩ := scheme_v01_perm_avg_step S hadm hval I_T hIT_card
              (fun _ => i0_v) (fun _ => j0_v) (fun _ _ => hji0)
            have he := helim _ (S.R_Y1 - 1) α_bar hα_nn h1 h2
            have hrem_card : (Finset.univ \ I_T : Finset (Fin U)).card = U - T := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
                Finset.card_univ, Fintype.card_fin, hIT_card]
            have hrem_ne : (Finset.univ \ I_T : Finset (Fin U)).Nonempty :=
              Finset.card_pos.mp (by rw [hrem_card]; exact hUT_posN)
            have hsum_lb : ((U - T : ℕ) : ℝ) * (lb * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) ≤
                ∑ u ∈ Finset.univ \ I_T, rvHc S.dist (S.Z_rv (u, i0_v)) (S.Z_sub (I_T.image (fun u => (u, i0_v)))) := by
              have hUT_pos : (0 : ℝ) < ((U - T : ℕ) : ℝ) := Nat.cast_pos.mpr hUT_posN
              rw [le_div_iff₀ (mul_pos hUT_pos S.L_log2_pos)] at he
              dsimp only [lb]; linarith
            have hex : ∃ u ∈ Finset.univ \ I_T, lb * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
                rvHc S.dist (S.Z_rv (u, i0_v)) (S.Z_sub (I_T.image (fun u => (u, i0_v)))) := by
              by_contra hno; push Not at hno
              have hlt := Finset.sum_lt_sum_of_nonempty hrem_ne hno
              rw [Finset.sum_const, hrem_card, nsmul_eq_mul] at hlt; linarith
            obtain ⟨uStar, huStar, hu_lb⟩ := hex
            have hu_notI : uStar ∉ I := fun h => (Finset.mem_sdiff.mp huStar).2 (Finset.mem_union_left E h)
            have hsub_img : I.image (fun u => (u, i0_v)) ⊆ I_T.image (fun u => (u, i0_v)) :=
              Finset.image_subset_image Finset.subset_union_left
            have hcond := rvHc_Z_sub_mono_cond S (S.Z_rv (uStar, i0_v)) hsub_img
            have hdisj_u : Disjoint {(uStar, i0_v)} (I.image (fun u => (u, i0_v))) := by
              rw [Finset.disjoint_singleton_left]; intro hmem
              rcases Finset.mem_image.mp hmem with ⟨u, huI, heq⟩
              exact hu_notI ((Prod.mk.inj heq).1 ▸ huI)
            have hcr := rvH_Z_sub_union_of_disjoint S {(uStar, i0_v)} (I.image (fun u => (u, i0_v))) hdisj_u
            have heq_img : (insert uStar I).image (fun u => (u, i0_v)) = {(uStar, i0_v)} ∪ I.image (fun u => (u, i0_v)) := by
              rw [Finset.image_insert, Finset.singleton_union]
            let e1 : (∀ i : ({(uStar, i0_v)} : Finset (User U V)), S.ZType i.1) ≃ S.ZType (uStar, i0_v) :=
              { toFun := fun f => f ⟨(uStar, i0_v), Finset.mem_singleton_self _⟩
                invFun := fun z ⟨i, hi⟩ => (Finset.mem_singleton.mp hi) ▸ z
                left_inv := fun f => by funext ⟨i, hi⟩; cases Finset.mem_singleton.mp hi; rfl
                right_inv := fun _ => rfl }
            have he1 := rvHc_equiv_left S.dist (S.Z_sub {(uStar, i0_v)}) e1 (S.Z_sub (I.image (fun u => (u, i0_v))))
            have hf1 : (fun ω => e1 (S.Z_sub {(uStar, i0_v)} ω)) = S.Z_rv (uStar, i0_v) := rfl
            rw [hf1] at he1
            refine ⟨insert uStar I, by rw [Finset.card_insert_of_notMem hu_notI, hIcard], ?_⟩
            rw [heq_img]; push_cast; linarith
        obtain ⟨IT, hIT_card, hIT_H⟩ := hgreedy T le_rfl
        let Tset := IT.image (fun u => (u, i0_v))
        have hTcard : Tset.card = T := by
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), hIT_card]
        have hne : ∀ u : Fin U, (cluster u \ Tset).Nonempty := fun u =>
          ⟨(u, j0_v), Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨j0_v, Finset.mem_univ _, rfl⟩, by
            intro hmem; rcases Finset.mem_image.mp hmem with ⟨u', _, heq⟩
            exact hji0 (Prod.mk.inj heq).2.symm⟩⟩
        have hU_ge := (S.lem_round1_UL_bounds hadm hval (fun _ => Finset.univ) (fun _ => by simp; omega) Tset (by rw [hTcard]) hne).2.2
        have hZ_split : rvH S.dist S.ZSigma_rv = rvH S.dist (S.Z_sub Tset) + rvHc S.dist S.ZSigma_rv (S.Z_sub Tset) := by
          have hdet : rvHc S.dist (S.Z_sub Tset) S.ZSigma_rv = 0 :=
            rvHc_eq_zero_of_det S.dist _ _ (fun z i => S.keyAssign i.1 z) fun _ => rfl
          unfold rvHc at hdet ⊢; have hsw := rvH_pair_comm S.dist S.ZSigma_rv (S.Z_sub Tset); linarith
        have hRS_eq : rvH S.dist S.ZSigma_rv = S.R_Sigma * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
          unfold Scheme.R_Sigma; exact (div_mul_cancel₀ _ (ne_of_gt S.L_log2_pos)).symm
        dsimp [Scheme.rateTuple] at *; nlinarith [S.L_log2_pos]) p hp
    have hp0 : posPart (p 1 - 1) = 0 := by rw [hRY1]; norm_num [posPart]
    rw [hp0, mul_zero, sub_zero] at hmono; linarith
  exact ⟨hpart3a, hpart3b, hpart3c⟩

/-- **Theorem 6, Part 1 (Converse for exact 4D orthant at `U₀ = 2, V₀ = 1, T = 0`, Eq. 33)**:
    Every `p ∈ R_star U 2 V 1 0` with `p 0 = 1` and `p 1 = 1` satisfies
    `x ≥ 1/2, y ≥ 1/2, R_Z ≥ (U + 1)/2, R_Σ ≥ U`. -/
theorem thm_v01_exact_part1 {U V : ℕ} (hadm : Admissible U 2 V 1 0)
    (p : Fin 6 → ℝ) (hp : p ∈ R_star U 2 V 1 0) (hRY1 : p 1 = 1) :
    1 / 2 ≤ p 2 ∧ 1 / 2 ≤ p 3 ∧ ((U : ℝ) + 1) / 2 ≤ p 4 ∧ (U : ℝ) ≤ p 5 := by
  have hcomm := thm_comm_achiev_part1 hadm p hp
  have hp3 := thm_v01_exact_part3 hadm p hp hRY1
  have h1 : 1 / 2 ≤ p 2 := by have := hcomm.2.2.1; unfold kParam at this; norm_num at this; linarith
  have h2 : 1 / 2 ≤ p 3 := by have := hcomm.2.2.2.1; unfold hParam aParam at this; norm_num at this; linarith
  have hRZ : ((U : ℝ) + 1) / 2 ≤ p 4 := by
    have := hp3.2.1
    unfold R_Z_inf posPart at this
    norm_num at this
    linarith
  have hRS : (U : ℝ) ≤ p 5 := by have := hp3.2.2; norm_num at this; linarith
  exact ⟨h1, h2, hRZ, hRS⟩

end Theorem6V01Exact

end InfoTheory.PaperProofs.HierarchicalSecureAggregationDropouts
