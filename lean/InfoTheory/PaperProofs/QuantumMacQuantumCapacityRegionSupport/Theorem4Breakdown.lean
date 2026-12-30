import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.Theorem3Switch

/-!
# Theorem 4: Unbounded Breakdown of Pointwise Subadditivity

Formalizes **Theorem 4 (`thm:breakdown`)** and **Appendix B**:
1. Concrete self-complementary two-qubit-to-qutrit QMAC `ℳ₀`: Stinespring isometry `V_M0`,
   exact isometry `V_M0_isometry`, and exact self-complementarity `V_M0_self_complementary`.
2. Step 1 (Single-use marginal): exact `2 × 2` block `M₂(p)` trace `(1 + 2p - 3p²)/2`,
   determinant `p²(1 - p)²`, and asymptotic expansion
   `∑_{t=1}^n f₁(t) = (4/n) ε² log₂(1/ε) + O_n(ε²)`.
3. Step 3 (Exact `n`-letter Schur-complement algebra for ALL `n ≥ 2`):
   exact vector cancellation `|w₁(b)⟩ - K₀†|a₁(b)⟩ = -(ε/n)/2^{(n-2)/2} N₂(b) |b̄⟩`
   and exact binomial second moment `∑_{e ∈ {1,2}^n} s_e = 1 + 1/n`.
4. Step 4 (Spectral transfer & asymptotic ratio):
   `F₁(ε) = (2 + 2/n) ε² log₂(1/ε) + O_n(ε²)`, eventual strict violation `F₁ > ∑ f₁(t)`,
   exact limit `lim_{ε ↓ 0} F₁ / ∑ f₁(t) = (n + 1)/2 → ∞`, and the isometry and degradability
   of `𝒩₁ = 𝒵_{1/2} ⊗ id`. The capacity extension itself remains outside this proof.
-/

open scoped BigOperators
open Set Filter Topology

namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion

/-! ### Concrete self-complementary QMAC `ℳ₀` (eq. (45)) -/

/-- Stinespring isometry `V_M0 : (Fin 2 × Fin 2) → (Fin 3 × Fin 3) → ℂ` of `ℳ₀`:
    `V|00⟩ = (|12⟩ + |21⟩)/√2`, `V|01⟩ = |22⟩`, `V|10⟩ = |11⟩`, `V|11⟩ = |00⟩`. -/
noncomputable def V_M0 (xy : Fin 2 × Fin 2) (be : Fin 3 × Fin 3) : ℂ :=
  match xy with
  | (0, 0) => if be = (1, 2) ∨ be = (2, 1) then (1 / Real.sqrt 2 : ℝ) else 0
  | (0, 1) => if be = (2, 2) then 1 else 0
  | (1, 0) => if be = (1, 1) then 1 else 0
  | (1, 1) => if be = (0, 0) then 1 else 0

/-- Exact isometry verification `V_M0† V_M0 = I₄`. -/
theorem V_M0_isometry (xy xy' : Fin 2 × Fin 2) :
    ∑ be : Fin 3 × Fin 3, star (V_M0 xy' be) * V_M0 xy be =
      if xy = xy' then 1 else 0 := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rcases xy with ⟨x, y⟩
  rcases xy' with ⟨x', y'⟩
  fin_cases x <;> fin_cases y <;> fin_cases x' <;> fin_cases y' <;>
    simp only [V_M0, Fintype.sum_prod_type, Fin.sum_univ_three] <;>
    norm_num [hsq]

/-- Exact self-complementarity `SWAP_{B,E} ∘ V_M0 = V_M0`, hence `ℳ₀ᶜ = ℳ₀` (degradable with `𝒟 = id`). -/
theorem V_M0_self_complementary (xy : Fin 2 × Fin 2) (b e : Fin 3) :
    V_M0 xy (e, b) = V_M0 xy (b, e) := by
  rcases xy with ⟨x, y⟩
  fin_cases x <;> fin_cases y <;> fin_cases b <;> fin_cases e <;> simp [V_M0]

/-! ### Elementary 2nd-order entropy perturbation lemmas -/

/-- Exact 2nd-order bound for `negPLogP` around any positive point `c > 0`:
    for `c / 2 ≤ x ≤ 3 * c / 2`,
    `|negPLogP x - (negPLogP c + (-log2 c - 1 / Real.log 2) * (x - c))| ≤ (2 / (c * Real.log 2)) * (x - c)²`. -/
lemma negPLogP_taylor_bound {c x : ℝ} (hc : 0 < c)
    (hx_lo : c / 2 ≤ x) (hx_hi : x ≤ 3 * c / 2) :
    |negPLogP x - (negPLogP c + (-log2 c - 1 / Real.log 2) * (x - c))| ≤
      (2 / (c * Real.log 2)) * (x - c) ^ 2 := by
  have hx_pos : 0 < x := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnegx : negPLogP x = -x * Real.log x / Real.log 2 := by
    simp [negPLogP, log2, not_le.mpr hx_pos]; ring
  have hnegc : negPLogP c = -c * Real.log c / Real.log 2 := by
    simp [negPLogP, log2, not_le.mpr hc]; ring
  rw [hnegx, hnegc]
  let t : ℝ := (x - c) / c
  have ht_lo : -1 / 2 ≤ t := by dsimp only [t]; rw [le_div_iff₀ hc]; linarith
  have ht_hi : t ≤ 1 / 2 := by dsimp only [t]; rw [div_le_iff₀ hc]; linarith
  have h1t_pos : 0 < 1 + t := by linarith
  have hx_eq : x = c * (1 + t) := by dsimp only [t]; field_simp [hc.ne']; ring
  have hident :
      -x * Real.log x / Real.log 2 -
        (-c * Real.log c / Real.log 2 + (-log2 c - 1 / Real.log 2) * (x - c)) =
      -(c / Real.log 2) * ((1 + t) * Real.log (1 + t) - t) := by
    rw [hx_eq, Real.log_mul hc.ne' h1t_pos.ne']
    unfold log2
    have hxc : c * (1 + t) - c = c * t := by ring
    rw [hxc]
    field_simp [hlog2_pos.ne']
    ring
  rw [hident, abs_mul, abs_neg, abs_of_pos (div_pos hc hlog2_pos)]
  have hlog_ub : Real.log (1 + t) ≤ t := by
    have := Real.log_le_sub_one_of_pos h1t_pos; linarith
  have hlog_lb : t / (1 + t) ≤ Real.log (1 + t) := by
    have hinv : 0 < (1 + t)⁻¹ := inv_pos.mpr h1t_pos
    have h1 := Real.log_le_sub_one_of_pos hinv
    rw [Real.log_inv] at h1
    have h2 : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp [h1t_pos.ne']; ring
    linarith
  have hnonneg : 0 ≤ (1 + t) * Real.log (1 + t) - t := by
    have hmul := mul_le_mul_of_nonneg_left hlog_lb h1t_pos.le
    rw [mul_div_cancel₀ _ h1t_pos.ne'] at hmul
    linarith
  have hub : (1 + t) * Real.log (1 + t) - t ≤ 2 * t ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hlog_ub h1t_pos.le
    nlinarith [sq_nonneg t]
  rw [abs_of_nonneg hnonneg]
  have ht_sq : t ^ 2 = (x - c) ^ 2 / c ^ 2 := by dsimp only [t]; rw [div_pow]
  calc (c / Real.log 2) * ((1 + t) * Real.log (1 + t) - t)
      ≤ (c / Real.log 2) * (2 * t ^ 2) := mul_le_mul_of_nonneg_left hub (by positivity)
    _ = (2 / (c * Real.log 2)) * (x - c) ^ 2 := by
        rw [ht_sq]; field_simp [hc.ne', hlog2_pos.ne']

/-- Asymptotic bound for a small eigenvalue `λ(ε)` with `|λ(ε) - s * ε²| ≤ C * ε^{5/2}`:
    `∃ K > 0, ∃ ε₁ > 0, ∀ ε ∈ (0, ε₁), |negPLogP (λ ε) - 2 * s * ε² * log2 (1 / ε)| ≤ K * ε²`. -/
lemma small_eig_negPLogP_asymp {s C ε₀ : ℝ} (hs : 0 ≤ s) (hC : 0 < C) (hε₀ : 0 < ε₀)
    (lam : ℝ → ℝ) (hlam_nn : ∀ ε, 0 < ε → ε < 1 → 0 ≤ lam ε)
    (happrox : ∀ ε, 0 < ε → ε < ε₀ → |lam ε - s * ε ^ 2| ≤ C * ε ^ 2 * Real.sqrt ε) :
    ∃ K > 0, ∃ ε₁ > 0, ∀ ε, 0 < ε → ε < ε₁ →
      |negPLogP (lam ε) - 2 * s * ε ^ 2 * log2 (1 / ε)| ≤ K * ε ^ 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hs0 : s = 0
  · subst hs0
    simp only [mul_zero, zero_mul, sub_zero] at happrox ⊢
    let ε₁ : ℝ := min ε₀ (min (1 / 2) (1 / (C ^ 2 + 1)))
    have hε₁_pos : 0 < ε₁ := lt_min hε₀ (lt_min (by norm_num) (by positivity))
    refine ⟨8 * (C + 1) / Real.log 2 + 1, by positivity, ε₁, hε₁_pos, fun ε hε0 hε1 => ?_⟩
    have hε_lt_ε₀ : ε < ε₀ := lt_of_lt_of_le hε1 (min_le_left _ _)
    have hε_lt_half : ε < 1 / 2 := lt_of_lt_of_le hε1 ((min_le_right _ _).trans (min_le_left _ _))
    have hε_lt_C : ε < 1 / (C ^ 2 + 1) := lt_of_lt_of_le hε1 ((min_le_right _ _).trans (min_le_right _ _))
    have hlam0 : 0 ≤ lam ε := hlam_nn ε hε0 (by linarith)
    have hlam_ub : lam ε ≤ C * ε ^ 2 * Real.sqrt ε := by
      have := happrox ε hε0 hε_lt_ε₀
      rwa [abs_of_nonneg hlam0] at this
    by_cases hy0 : lam ε = 0
    · rw [hy0]; simp [negPLogP]; positivity
    · have hy_pos : 0 < lam ε := lt_of_le_of_ne hlam0 (Ne.symm hy0)
      have hCsqrt : C * Real.sqrt ε ≤ 1 := by
        have h1 : (C * Real.sqrt ε) ^ 2 = C ^ 2 * ε := by rw [mul_pow, Real.sq_sqrt hε0.le]
        have h2 : C ^ 2 * ε < 1 := by
          have hlt := mul_lt_mul_of_pos_left hε_lt_C (sq_pos_of_pos hC)
          have hle : C ^ 2 * (1 / (C ^ 2 + 1)) ≤ 1 := by
            rw [mul_one_div, div_le_one (by positivity)]; linarith
          linarith
        nlinarith [mul_nonneg hC.le (Real.sqrt_nonneg ε)]
      have hy_lt1 : lam ε < 1 := by nlinarith
      have hneg_pos : 0 ≤ negPLogP (lam ε) := by
        simp only [negPLogP, not_le.mpr hy_pos, ↓reduceIte, log2]
        have hlog_neg : Real.log (lam ε) ≤ 0 := Real.log_nonpos hy_pos.le hy_lt1.le
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (div_nonpos_of_nonpos_of_nonneg hlog_neg hlog2_pos.le)
      rw [abs_of_nonneg hneg_pos]
      -- Let `w = √(√(√(lam ε))) > 0`, so `w^8 = lam ε`, and `-y ln y ≤ 8 * w^7`.
      let w : ℝ := Real.sqrt (Real.sqrt (Real.sqrt (lam ε)))
      have hw_pos : 0 < w := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hy_pos))
      have hw8 : w ^ 8 = lam ε := by
        have h1 : w ^ 2 = Real.sqrt (Real.sqrt (lam ε)) := Real.sq_sqrt (Real.sqrt_nonneg _)
        have h2 : (w ^ 2) ^ 2 = Real.sqrt (lam ε) := by rw [h1, Real.sq_sqrt (Real.sqrt_nonneg _)]
        have h3 : ((w ^ 2) ^ 2) ^ 2 = lam ε := by rw [h2, Real.sq_sqrt hy_pos.le]
        linarith [show w ^ 8 = ((w ^ 2) ^ 2) ^ 2 by ring]
      have hlog_ub : -lam ε * Real.log (lam ε) ≤ 8 * w ^ 7 := by
        have h1 : -Real.log (lam ε) = 8 * Real.log (1 / w) := by
          rw [← hw8, Real.log_pow, Real.log_div one_ne_zero hw_pos.ne', Real.log_one]; ring
        have h2 : Real.log (1 / w) ≤ 1 / w := by
          have := Real.log_le_sub_one_of_pos (div_pos one_pos hw_pos); linarith
        have h3 : -lam ε * Real.log (lam ε) = lam ε * (8 * Real.log (1 / w)) := by
          calc -lam ε * Real.log (lam ε) = lam ε * (-Real.log (lam ε)) := by ring
            _ = lam ε * (8 * Real.log (1 / w)) := by rw [h1]
        rw [h3]
        calc lam ε * (8 * Real.log (1 / w))
            ≤ lam ε * (8 * (1 / w)) := by
              apply mul_le_mul_of_nonneg_left (by linarith) hy_pos.le
          _ = 8 * w ^ 7 := by rw [← hw8]; field_simp [hw_pos.ne']
      -- Show `w^7 ≤ (C + 1) * ε²` by comparing 8th powers!
      have hw7_le : w ^ 7 ≤ (C + 1) * ε ^ 2 := by
        have h8 : (w ^ 7) ^ 8 ≤ ((C + 1) * ε ^ 2) ^ 8 := by
          have hlhs : (w ^ 7) ^ 8 = (lam ε) ^ 7 := by rw [← pow_mul, mul_comm 7 8, pow_mul, hw8]
          rw [hlhs]
          have hstep1 : (lam ε) ^ 7 ≤ (C * ε ^ 2 * Real.sqrt ε) ^ 7 :=
            pow_le_pow_left₀ hy_pos.le hlam_ub 7
          have hstep2 : (C * ε ^ 2 * Real.sqrt ε) ^ 7 =
              C ^ 7 * (ε ^ 16 * (ε * Real.sqrt ε)) := by
            have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε0.le
            have h7 : Real.sqrt ε ^ 7 = ε ^ 3 * Real.sqrt ε := by
              calc Real.sqrt ε ^ 7 = (Real.sqrt ε ^ 2) ^ 3 * Real.sqrt ε := by ring
                _ = ε ^ 3 * Real.sqrt ε := by rw [hsq]
            rw [mul_pow, mul_pow, h7]; ring
          have hC7 : C ^ 7 ≤ (C + 1) ^ 8 := by
            calc C ^ 7 ≤ (C + 1) ^ 7 := pow_le_pow_left₀ hC.le (by linarith) 7
              _ ≤ (C + 1) ^ 8 := by
                  rw [pow_succ]; nlinarith [pow_nonneg (show 0 ≤ C + 1 by linarith) 7]
          have hε_le : ε * Real.sqrt ε ≤ 1 := by
            have : Real.sqrt ε ≤ 1 := by
              rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
            nlinarith
          have hstep3 : C ^ 7 * (ε ^ 16 * (ε * Real.sqrt ε)) ≤ (C + 1) ^ 8 * ε ^ 16 := by
            have : ε ^ 16 * (ε * Real.sqrt ε) ≤ ε ^ 16 * 1 :=
              mul_le_mul_of_nonneg_left hε_le (by positivity)
            rw [mul_one] at this
            exact mul_le_mul hC7 this (by positivity) (by positivity)
          have hrhs : ((C + 1) * ε ^ 2) ^ 8 = (C + 1) ^ 8 * ε ^ 16 := by ring
          linarith
        exact le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) (by positivity) h8
      have hneg_eq : negPLogP (lam ε) = (-lam ε * Real.log (lam ε)) / Real.log 2 := by
        simp [negPLogP, log2, not_le.mpr hy_pos]; ring
      rw [hneg_eq]
      calc (-lam ε * Real.log (lam ε)) / Real.log 2
          ≤ (8 * w ^ 7) / Real.log 2 := div_le_div_of_nonneg_right hlog_ub hlog2_pos.le
        _ ≤ (8 * ((C + 1) * ε ^ 2)) / Real.log 2 :=
            div_le_div_of_nonneg_right (by linarith) hlog2_pos.le
        _ ≤ (8 * (C + 1) / Real.log 2 + 1) * ε ^ 2 := by
            have : (8 * ((C + 1) * ε ^ 2)) / Real.log 2 = (8 * (C + 1) / Real.log 2) * ε ^ 2 := by ring
            nlinarith [sq_nonneg ε]
  · -- Case `s > 0`
    have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    let ε₁ : ℝ := min ε₀ (min (1 / 2) (s ^ 2 / (4 * C ^ 2 + 1)))
    have hε₁_pos : 0 < ε₁ := lt_min hε₀ (lt_min (by norm_num) (by positivity))
    let K : ℝ := 4 * C / Real.log 2 + (3 / 2) * s * (|log2 s| + 1) + 1
    have hK_pos : 0 < K := by positivity
    refine ⟨K, hK_pos, ε₁, hε₁_pos, fun ε hε0 hε1 => ?_⟩
    have hε_lt_ε₀ : ε < ε₀ := lt_of_lt_of_le hε1 (min_le_left _ _)
    have hε_lt_half : ε < 1 / 2 := lt_of_lt_of_le hε1 ((min_le_right _ _).trans (min_le_left _ _))
    have hε_lt_s : ε < s ^ 2 / (4 * C ^ 2 + 1) :=
      lt_of_lt_of_le hε1 ((min_le_right _ _).trans (min_le_right _ _))
    let r : ℝ := (lam ε - s * ε ^ 2) / (s * ε ^ 2)
    have hr_bound : |r| ≤ (C / s) * Real.sqrt ε := by
      dsimp only [r]
      rw [abs_div, abs_of_pos (show 0 < s * ε ^ 2 by positivity), div_le_iff₀ (show 0 < s * ε ^ 2 by positivity)]
      have h1 := happrox ε hε0 hε_lt_ε₀
      have h2 : (C / s) * Real.sqrt ε * (s * ε ^ 2) = C * ε ^ 2 * Real.sqrt ε := by
        field_simp [hs_pos.ne']
      linarith
    have hr_half : |r| ≤ 1 / 2 := by
      have h1 : ((C / s) * Real.sqrt ε) ^ 2 ≤ (1 / 2) ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt hε0.le]
        have hlt := mul_lt_mul_of_pos_left hε_lt_s (show 0 < C ^ 2 / s ^ 2 by positivity)
        have hle : C ^ 2 / s ^ 2 * (s ^ 2 / (4 * C ^ 2 + 1)) ≤ 1 / 4 := by
          have : C ^ 2 / s ^ 2 * (s ^ 2 / (4 * C ^ 2 + 1)) = C ^ 2 / (4 * C ^ 2 + 1) := by
            field_simp [hs_pos.ne']
          rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith
      have h2 : (C / s) * Real.sqrt ε ≤ 1 / 2 := by
        nlinarith [show 0 ≤ (C / s) * Real.sqrt ε by positivity]
      exact hr_bound.trans h2
    have h1r_lo : 1 / 2 ≤ 1 + r := by linarith [(abs_le.mp hr_half).1]
    have h1r_hi : 1 + r ≤ 3 / 2 := by linarith [(abs_le.mp hr_half).2]
    have hlam_eq : lam ε = s * ε ^ 2 * (1 + r) := by
      dsimp only [r]; field_simp [hs_pos.ne', hε0.ne']; ring
    have hlam_pos : 0 < lam ε := by rw [hlam_eq]; positivity
    -- Expand `negPLogP (lam ε) - 2 * s * ε² * log2 (1 / ε)`:
    have hlog_lam : log2 (lam ε) = log2 s - 2 * log2 (1 / ε) + log2 (1 + r) := by
      unfold log2
      rw [hlam_eq, Real.log_mul (by positivity) (by linarith),
          Real.log_mul hs_pos.ne' (by positivity), Real.log_pow,
          Real.log_div one_ne_zero hε0.ne', Real.log_one]
      push_cast
      field_simp [hlog2_pos.ne']
      ring
    have hexpand : negPLogP (lam ε) - 2 * s * ε ^ 2 * log2 (1 / ε) =
        2 * s * r * ε ^ 2 * log2 (1 / ε) - s * ε ^ 2 * (1 + r) * (log2 s + log2 (1 + r)) := by
      simp only [negPLogP, not_le.mpr hlam_pos, ↓reduceIte]
      rw [hlog_lam, hlam_eq]; ring
    rw [hexpand]
    -- Bound term 1: `|2 * s * r * ε² * log2 (1 / ε)| ≤ (4 * C / Real.log 2) * ε²`
    have hsqrt_log : Real.sqrt ε * log2 (1 / ε) ≤ 2 / Real.log 2 := by
      unfold log2
      have h1 : Real.log (1 / ε) = 2 * Real.log (1 / Real.sqrt ε) := by
        have hsq : (1 / Real.sqrt ε) ^ 2 = 1 / ε := by
          rw [div_pow, one_pow, Real.sq_sqrt hε0.le]
        rw [← hsq, Real.log_pow]; norm_num
      have h2 : Real.log (1 / Real.sqrt ε) ≤ 1 / Real.sqrt ε := by
        have := Real.log_le_sub_one_of_pos (div_pos one_pos (Real.sqrt_pos.mpr hε0)); linarith
      have h3 : Real.sqrt ε * Real.log (1 / ε) ≤ 2 := by
        rw [h1]
        calc Real.sqrt ε * (2 * Real.log (1 / Real.sqrt ε))
            ≤ Real.sqrt ε * (2 * (1 / Real.sqrt ε)) := by
              apply mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg ε)
          _ = 2 := by field_simp [(Real.sqrt_pos.mpr hε0).ne']
      calc Real.sqrt ε * (Real.log (1 / ε) / Real.log 2)
          = (Real.sqrt ε * Real.log (1 / ε)) / Real.log 2 := by ring
        _ ≤ 2 / Real.log 2 := div_le_div_of_nonneg_right h3 hlog2_pos.le
    have hlog_inv_nn : 0 ≤ log2 (1 / ε) := by
      unfold log2
      exact div_nonneg (Real.log_nonneg (by rw [one_le_div hε0]; linarith)) hlog2_pos.le
    have hterm1 : |2 * s * r * ε ^ 2 * log2 (1 / ε)| ≤ (4 * C / Real.log 2) * ε ^ 2 := by
      have h1 : |2 * s * r * ε ^ 2 * log2 (1 / ε)| =
          2 * s * |r| * ε ^ 2 * log2 (1 / ε) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hs_pos,
            abs_of_pos (sq_pos_of_pos hε0), abs_of_nonneg hlog_inv_nn]
      rw [h1]
      calc 2 * s * |r| * ε ^ 2 * log2 (1 / ε)
          ≤ 2 * s * ((C / s) * Real.sqrt ε) * ε ^ 2 * log2 (1 / ε) := by
            have : 0 ≤ 2 * s * ε ^ 2 * log2 (1 / ε) := by positivity
            nlinarith [hr_bound]
        _ = 2 * C * ε ^ 2 * (Real.sqrt ε * log2 (1 / ε)) := by field_simp [hs_pos.ne']
        _ ≤ 2 * C * ε ^ 2 * (2 / Real.log 2) :=
            mul_le_mul_of_nonneg_left hsqrt_log (by positivity)
        _ = (4 * C / Real.log 2) * ε ^ 2 := by ring
    -- Bound term 2: `|log2 (1 + r)| ≤ 1` since `1/2 ≤ 1 + r ≤ 2`.
    have hlog1r : |log2 (1 + r)| ≤ 1 := by
      unfold log2
      rw [abs_div, abs_of_pos hlog2_pos, div_le_one hlog2_pos, abs_le]
      constructor
      · have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) h1r_lo
        rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at h1
        exact h1
      · exact Real.log_le_log (by linarith) (by linarith)
    have hterm2 : |s * ε ^ 2 * (1 + r) * (log2 s + log2 (1 + r))| ≤
        ((3 / 2) * s * (|log2 s| + 1)) * ε ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hs_pos, abs_of_pos (sq_pos_of_pos hε0),
          abs_of_pos (by linarith : 0 < 1 + r)]
      have htri : |log2 s + log2 (1 + r)| ≤ |log2 s| + 1 :=
        (abs_add_le _ _).trans (by linarith)
      have hmul : (1 + r) * |log2 s + log2 (1 + r)| ≤ (3 / 2) * (|log2 s| + 1) :=
        mul_le_mul h1r_hi htri (abs_nonneg _) (by norm_num)
      nlinarith [show 0 < s * ε ^ 2 by positivity]
    calc |2 * s * r * ε ^ 2 * log2 (1 / ε) - s * ε ^ 2 * (1 + r) * (log2 s + log2 (1 + r))|
        ≤ |2 * s * r * ε ^ 2 * log2 (1 / ε)| + |s * ε ^ 2 * (1 + r) * (log2 s + log2 (1 + r))| :=
          abs_sub _ _
      _ ≤ (4 * C / Real.log 2) * ε ^ 2 + ((3 / 2) * s * (|log2 s| + 1)) * ε ^ 2 :=
          add_le_add hterm1 hterm2
      _ ≤ K * ε ^ 2 := by dsimp only [K]; nlinarith [sq_nonneg ε]

/-! ### Step 1: Single-use marginal `M₂(p)` and `∑_{t=1}^n f₁(t) = (4/n) ε² log₂(1/ε) + O_n(ε²)` -/

/-- Trace of the `2 × 2` block `M₂(p)` (eq. (49)): `Tr(M₂) = (1 + 2p - 3p²) / 2`. -/
noncomputable def M2_tr (p : ℝ) : ℝ := (1 + 2 * p - 3 * p ^ 2) / 2

/-- Determinant of the `2 × 2` block `M₂(p)`: `det(M₂) = p² (1 - p)²`. -/
def M2_det (p : ℝ) : ℝ := p ^ 2 * (1 - p) ^ 2

/-- Exact algebraic verification of `Tr(M₂)` and `det(M₂)` from the matrix entries of eq. (49). -/
theorem M2_trace_and_det (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let a := (1 - p ^ 2) / 2
    let d := p * (1 - p)
    let b := (1 - p) * Real.sqrt (1 - p) * Real.sqrt p / Real.sqrt 2
    a + d = M2_tr p ∧ a * d - b ^ 2 = M2_det p := by
  intro a d b
  constructor
  · dsimp only [a, d, M2_tr]; ring
  · dsimp only [a, d, b, M2_det]
    have hsq1 : Real.sqrt (1 - p) ^ 2 = 1 - p := Real.sq_sqrt (by linarith)
    have hsq2 : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0
    have hsq3 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [div_pow, mul_pow, mul_pow, hsq1, hsq2, hsq3]
    ring

/-- Larger and smaller eigenvalues of `M₂(p)`. -/
noncomputable def M2_lamPlus (p : ℝ) : ℝ :=
  (M2_tr p + Real.sqrt ((M2_tr p) ^ 2 - 4 * M2_det p)) / 2

noncomputable def M2_lamMinus (p : ℝ) : ℝ :=
  (M2_tr p - Real.sqrt ((M2_tr p) ^ 2 - 4 * M2_det p)) / 2

/-- Exact single-use individual cut `f₁(p) = H(R'₁ E₁) - H(E₁)` for `ℳ₀` with `ρ₁ = ρ₂ = diag(1-p, p)`. -/
noncomputable def f1_M0_single (p : ℝ) : ℝ :=
  negPLogP ((1 - p) ^ 2 / 2) + negPLogP (M2_lamPlus p) + negPLogP (M2_lamMinus p) -
  2 * negPLogP ((1 - p ^ 2) / 2)

set_option maxHeartbeats 400000 in
/-- **Theorem 4 (Step 1, eq. (47a))**: For fixed `n ≥ 1`,
    `∑_{t=1}^n f₁(t) = n * f₁(ε/n) = (4 / n) ε² log₂(1 / ε) + O_n(ε²)` as `ε ↓ 0`. -/
theorem theorem4_step1_single_use_asymp (n : ℕ) (hn : 0 < n) :
    ∃ C > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      |(n : ℝ) * f1_M0_single (ε / (n : ℝ)) - (4 / (n : ℝ)) * ε ^ 2 * log2 (1 / ε)| ≤ C * ε ^ 2 := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  -- First establish bounds on `M2_lamPlus p` and `M2_lamMinus p` for `0 < p < 1/10`:
  have hlamP : ∀ p : ℝ, 0 < p → p < 1 / 10 → |M2_lamPlus p - (1 / 2 + p)| ≤ 6 * p ^ 2 := by
    intro p hp0 hp1
    unfold M2_lamPlus M2_tr M2_det
    set D := ((1 + 2 * p - 3 * p ^ 2) / 2) ^ 2 - 4 * (p ^ 2 * (1 - p) ^ 2)
    have hD_lo : (1 / 2 + p - 6 * p ^ 2) ^ 2 ≤ D := by
      have hfac : D - (1 / 2 + p - 6 * p ^ 2) ^ 2 =
          p ^ 2 * (1 / 2 + 17 * p - 151 / 4 * p ^ 2) := by dsimp only [D]; ring
      have hpos : 0 ≤ 1 / 2 + 17 * p - 151 / 4 * p ^ 2 := by nlinarith
      have hp2 : 0 ≤ p ^ 2 := sq_nonneg p
      nlinarith
    have hD_hi : D ≤ (1 / 2 + p) ^ 2 := by
      have hfac : (1 / 2 + p) ^ 2 - D = p ^ 2 * (11 / 2 - 5 * p + 7 / 4 * p ^ 2) := by
        dsimp only [D]; ring
      have hpos : 0 ≤ 11 / 2 - 5 * p + 7 / 4 * p ^ 2 := by nlinarith
      have hp2 : 0 ≤ p ^ 2 := sq_nonneg p
      nlinarith
    have hsqrt_lo : 1 / 2 + p - 6 * p ^ 2 ≤ Real.sqrt D := by
      rw [← Real.sqrt_sq (by nlinarith : 0 ≤ 1 / 2 + p - 6 * p ^ 2)]
      exact Real.sqrt_le_sqrt hD_lo
    have hsqrt_hi : Real.sqrt D ≤ 1 / 2 + p := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 / 2 + p)]
      exact Real.sqrt_le_sqrt hD_hi
    rw [abs_le]; constructor <;> linarith
  have hlamM_nn : ∀ p : ℝ, 0 < p → p < 1 → 0 ≤ M2_lamMinus p := by
    intro p hp0 hp1
    unfold M2_lamMinus M2_tr M2_det
    have htr : 0 ≤ (1 + 2 * p - 3 * p ^ 2) / 2 := by nlinarith
    have hdet : 0 ≤ 4 * (p ^ 2 * (1 - p) ^ 2) := by positivity
    have hsqrt : Real.sqrt (((1 + 2 * p - 3 * p ^ 2) / 2) ^ 2 - 4 * (p ^ 2 * (1 - p) ^ 2)) ≤
        (1 + 2 * p - 3 * p ^ 2) / 2 := by
      calc Real.sqrt (((1 + 2 * p - 3 * p ^ 2) / 2) ^ 2 - 4 * (p ^ 2 * (1 - p) ^ 2))
          ≤ Real.sqrt (((1 + 2 * p - 3 * p ^ 2) / 2) ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = (1 + 2 * p - 3 * p ^ 2) / 2 := Real.sqrt_sq htr
    linarith
  have hlamM_approx : ∀ p : ℝ, 0 < p → p < 1 / 10 →
      |M2_lamMinus p - 2 * p ^ 2| ≤ 16 * p ^ 2 * Real.sqrt p := by
    intro p hp0 hp1
    have hprod : M2_lamPlus p * M2_lamMinus p = M2_det p := by
      unfold M2_lamPlus M2_lamMinus
      have hD : 0 ≤ (M2_tr p) ^ 2 - 4 * M2_det p := by
        unfold M2_tr M2_det; nlinarith
      have hsq : Real.sqrt ((M2_tr p) ^ 2 - 4 * M2_det p) ^ 2 = (M2_tr p) ^ 2 - 4 * M2_det p :=
        Real.sq_sqrt hD
      nlinarith
    have hP_lo : 1 / 2 ≤ M2_lamPlus p := by
      have := (abs_le.mp (hlamP p hp0 hp1)).1; nlinarith
    have hP_hi : M2_lamPlus p ≤ 1 / 2 + 2 * p := by
      have := (abs_le.mp (hlamP p hp0 hp1)).2; nlinarith
    have hM_diff : |M2_lamMinus p - 2 * p ^ 2| ≤ 16 * p ^ 3 := by
      -- `M2_lamPlus * (M2_lamMinus - 2 p²) = p²(1-p)² - 2 p² M2_lamPlus`
      have hident : M2_lamPlus p * (M2_lamMinus p - 2 * p ^ 2) =
          p ^ 2 * ((1 - p) ^ 2 - 2 * M2_lamPlus p) := by
        unfold M2_det at hprod; linarith
      have hfac : |(1 - p) ^ 2 - 2 * M2_lamPlus p| ≤ 8 * p := by
        rw [abs_le]; constructor <;> nlinarith
      have h1 : (1 / 2) * |M2_lamMinus p - 2 * p ^ 2| ≤
          |M2_lamPlus p * (M2_lamMinus p - 2 * p ^ 2)| := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < M2_lamPlus p)]
        exact mul_le_mul_of_nonneg_right hP_lo (abs_nonneg _)
      rw [hident, abs_mul, abs_of_pos (sq_pos_of_pos hp0)] at h1
      nlinarith
    have hp_le_sqrt : p ≤ Real.sqrt p := by
      have : p ^ 2 ≤ p := by nlinarith
      calc p = Real.sqrt (p ^ 2) := (Real.sqrt_sq hp0.le).symm
        _ ≤ Real.sqrt p := Real.sqrt_le_sqrt this
    calc |M2_lamMinus p - 2 * p ^ 2| ≤ 16 * p ^ 3 := hM_diff
      _ = 16 * p ^ 2 * p := by ring
      _ ≤ 16 * p ^ 2 * Real.sqrt p := mul_le_mul_of_nonneg_left hp_le_sqrt (by positivity)
  -- Apply `small_eig_negPLogP_asymp` to `M2_lamMinus` with `s = 2`:
  obtain ⟨Km, hKm_pos, p₁, hp₁_pos, hKm⟩ :=
    small_eig_negPLogP_asymp (s := 2) (by norm_num) (by norm_num : (0 : ℝ) < 16)
      (by norm_num : (0 : ℝ) < 1 / 10) M2_lamMinus hlamM_nn hlamM_approx
  -- Combine with `negPLogP_taylor_bound` at `c = 1/2` for the three `O(1)` eigenvalues!
  let p₀ : ℝ := min p₁ (1 / 20)
  have hp₀_pos : 0 < p₀ := lt_min hp₁_pos (by norm_num)
  let hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let cLin : ℝ := -log2 (1 / 2) - 1 / Real.log 2
  let Kbig : ℝ := (4 / Real.log 2) * (1 + 4 + 2) + 8 * |cLin| + Km + 4 * |log2 (n : ℝ)| + 1
  refine ⟨Kbig / (n : ℝ) + 1, by positivity, (n : ℝ) * p₀, by positivity, fun ε hε0 hε1 => ?_⟩
  let p : ℝ := ε / (n : ℝ)
  have hp0 : 0 < p := div_pos hε0 hnR
  have hp_lt_p₀ : p < p₀ := (div_lt_iff₀ hnR).mpr (by linarith)
  have hp_lt_p₁ : p < p₁ := lt_of_lt_of_le hp_lt_p₀ (min_le_left _ _)
  have hp_lt_20 : p < 1 / 20 := lt_of_lt_of_le hp_lt_p₀ (min_le_right _ _)
  -- Taylor bounds at `c = 1/2`:
  have ht1 := negPLogP_taylor_bound (c := 1 / 2) (x := (1 - p) ^ 2 / 2) (by norm_num)
    (by nlinarith) (by nlinarith)
  have ht2 := negPLogP_taylor_bound (c := 1 / 2) (x := M2_lamPlus p) (by norm_num)
    (by have := (abs_le.mp (hlamP p hp0 (by linarith))).1; nlinarith)
    (by have := (abs_le.mp (hlamP p hp0 (by linarith))).2; nlinarith)
  have ht3 := negPLogP_taylor_bound (c := 1 / 2) (x := (1 - p ^ 2) / 2) (by norm_num)
    (by nlinarith) (by nlinarith)
  -- The `negPLogP (1/2)` terms cancel (`1 + 1 - 2 = 0`), and the linear `O(p)` shifts cancel (`-p + p = 0`)!
  have hlin_sum : ((1 - p) ^ 2 / 2 - 1 / 2) + (M2_lamPlus p - 1 / 2) -
      2 * ((1 - p ^ 2) / 2 - 1 / 2) = (M2_lamPlus p - (1 / 2 + p)) + (3 / 2) * p ^ 2 := by ring
  have hlin_abs : |((1 - p) ^ 2 / 2 - 1 / 2) + (M2_lamPlus p - 1 / 2) -
      2 * ((1 - p ^ 2) / 2 - 1 / 2)| ≤ 8 * p ^ 2 := by
    rw [hlin_sum]
    have hP := hlamP p hp0 (by linarith)
    calc |M2_lamPlus p - (1 / 2 + p) + 3 / 2 * p ^ 2|
        ≤ |M2_lamPlus p - (1 / 2 + p)| + |3 / 2 * p ^ 2| := abs_add_le _ _
      _ ≤ 6 * p ^ 2 + (3 / 2) * p ^ 2 := by
          rw [abs_of_pos (show 0 < (3 / 2 : ℝ) * p ^ 2 by positivity)]; linarith
      _ ≤ 8 * p ^ 2 := by nlinarith
  have hsq1 : ((1 - p) ^ 2 / 2 - 1 / 2) ^ 2 ≤ p ^ 2 := by nlinarith
  have hsq2 : (M2_lamPlus p - 1 / 2) ^ 2 ≤ 4 * p ^ 2 := by
    have hP := abs_le.mp (hlamP p hp0 (by linarith))
    nlinarith
  have hsq3 : ((1 - p ^ 2) / 2 - 1 / 2) ^ 2 ≤ p ^ 2 := by nlinarith
  have hconst : (2 : ℝ) / ((1 / 2 : ℝ) * Real.log 2) = 4 / Real.log 2 := by ring
  rw [hconst] at ht1 ht2 ht3
  have hm_bound := hKm p hp0 hp_lt_p₁
  -- Combine everything for `|f1_M0_single p - 4 * p² * log2 (1 / p)|`:
  have hsplit : f1_M0_single p - 4 * p ^ 2 * log2 (1 / p) =
      (negPLogP ((1 - p) ^ 2 / 2) - (negPLogP (1 / 2) + cLin * ((1 - p) ^ 2 / 2 - 1 / 2))) +
      (negPLogP (M2_lamPlus p) - (negPLogP (1 / 2) + cLin * (M2_lamPlus p - 1 / 2))) -
      2 * (negPLogP ((1 - p ^ 2) / 2) - (negPLogP (1 / 2) + cLin * ((1 - p ^ 2) / 2 - 1 / 2))) +
      cLin * (((1 - p) ^ 2 / 2 - 1 / 2) + (M2_lamPlus p - 1 / 2) - 2 * ((1 - p ^ 2) / 2 - 1 / 2)) +
      (negPLogP (M2_lamMinus p) - 2 * 2 * p ^ 2 * log2 (1 / p)) := by
    unfold f1_M0_single; ring
  have hf1_p : |f1_M0_single p - 4 * p ^ 2 * log2 (1 / p)| ≤
      ((4 / Real.log 2) * (1 + 4 + 2) + 8 * |cLin| + Km) * p ^ 2 := by
    set e1 := negPLogP ((1 - p) ^ 2 / 2) - (negPLogP (1 / 2) + cLin * ((1 - p) ^ 2 / 2 - 1 / 2))
    set e2 := negPLogP (M2_lamPlus p) - (negPLogP (1 / 2) + cLin * (M2_lamPlus p - 1 / 2))
    set e3 := negPLogP ((1 - p ^ 2) / 2) - (negPLogP (1 / 2) + cLin * ((1 - p ^ 2) / 2 - 1 / 2))
    set e4 := cLin * (((1 - p) ^ 2 / 2 - 1 / 2) + (M2_lamPlus p - 1 / 2) - 2 * ((1 - p ^ 2) / 2 - 1 / 2))
    set e5 := negPLogP (M2_lamMinus p) - 2 * 2 * p ^ 2 * log2 (1 / p)
    rw [hsplit]
    change |e1 + e2 - 2 * e3 + e4 + e5| ≤ _
    have ha1 := abs_add_le (e1 + e2 - 2 * e3 + e4) e5
    have ha2 := abs_add_le (e1 + e2 - 2 * e3) e4
    have ha3 := abs_sub (e1 + e2) (2 * e3)
    have ha4 := abs_add_le e1 e2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha3
    have he4 : |e4| ≤ 8 * |cLin| * p ^ 2 := by
      dsimp only [e4]
      rw [abs_mul]
      calc |cLin| * |((1 - p) ^ 2 / 2 - 1 / 2) + (M2_lamPlus p - 1 / 2) -
            2 * ((1 - p ^ 2) / 2 - 1 / 2)|
          ≤ |cLin| * (8 * p ^ 2) := mul_le_mul_of_nonneg_left hlin_abs (abs_nonneg _)
        _ = 8 * |cLin| * p ^ 2 := by ring
    have h4l : 0 ≤ 4 / Real.log 2 := by positivity
    have ht1' : |e1| ≤ (4 / Real.log 2) * p ^ 2 := by
      calc |e1| ≤ (4 / Real.log 2) * ((1 - p) ^ 2 / 2 - 1 / 2) ^ 2 := ht1
        _ ≤ (4 / Real.log 2) * p ^ 2 := mul_le_mul_of_nonneg_left hsq1 h4l
    have ht2' : |e2| ≤ (4 / Real.log 2) * (4 * p ^ 2) := by
      calc |e2| ≤ (4 / Real.log 2) * (M2_lamPlus p - 1 / 2) ^ 2 := ht2
        _ ≤ (4 / Real.log 2) * (4 * p ^ 2) := mul_le_mul_of_nonneg_left hsq2 h4l
    have ht3' : |e3| ≤ (4 / Real.log 2) * p ^ 2 := by
      calc |e3| ≤ (4 / Real.log 2) * ((1 - p ^ 2) / 2 - 1 / 2) ^ 2 := ht3
        _ ≤ (4 / Real.log 2) * p ^ 2 := mul_le_mul_of_nonneg_left hsq3 h4l
    have he5 : |e5| ≤ Km * p ^ 2 := hm_bound
    linarith only [ht1', ht2', ht3', he4, he5, ha1, ha2, ha3, ha4]
  -- Convert `4 * p² * log2 (1 / p)` to `(4 / n²) * ε² * log2 (1 / ε) + (4 * log2 n / n²) * ε²` and multiply by `n`:
  have hlog_p : log2 (1 / p) = log2 (1 / ε) + log2 (n : ℝ) := by
    unfold log2
    have h1 : 1 / p = (1 / ε) * (n : ℝ) := by dsimp only [p]; field_simp [hε0.ne', hnR.ne']
    rw [h1, Real.log_mul (by positivity) hnR.ne', add_div]
  have hconv : (n : ℝ) * f1_M0_single p - (4 / (n : ℝ)) * ε ^ 2 * log2 (1 / ε) =
      (n : ℝ) * (f1_M0_single p - 4 * p ^ 2 * log2 (1 / p)) +
      (4 * log2 (n : ℝ) / (n : ℝ)) * ε ^ 2 := by
    rw [hlog_p]; dsimp only [p]; field_simp [hnR.ne']; ring
  rw [hconv]
  have hp2 : (n : ℝ) * p ^ 2 = ε ^ 2 / (n : ℝ) := by dsimp only [p]; field_simp [hnR.ne']
  calc |(n : ℝ) * (f1_M0_single p - 4 * p ^ 2 * log2 (1 / p)) + (4 * log2 (n : ℝ) / (n : ℝ)) * ε ^ 2|
      ≤ |(n : ℝ) * (f1_M0_single p - 4 * p ^ 2 * log2 (1 / p))| +
        |(4 * log2 (n : ℝ) / (n : ℝ)) * ε ^ 2| := abs_add_le _ _
    _ = (n : ℝ) * |f1_M0_single p - 4 * p ^ 2 * log2 (1 / p)| +
        (4 * |log2 (n : ℝ)| / (n : ℝ)) * ε ^ 2 := by
        rw [abs_mul, abs_of_pos hnR, abs_mul, abs_div, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hnR, abs_of_pos (sq_pos_of_pos hε0)]
    _ ≤ (n : ℝ) * (((4 / Real.log 2) * (1 + 4 + 2) + 8 * |cLin| + Km) * p ^ 2) +
        (4 * |log2 (n : ℝ)| / (n : ℝ)) * ε ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hf1_p hnR.le) le_rfl
    _ = (((4 / Real.log 2) * (1 + 4 + 2) + 8 * |cLin| + Km + 4 * |log2 (n : ℝ)|) / (n : ℝ)) * ε ^ 2 := by
        have hmul : (n : ℝ) * (((4 / Real.log 2) * (1 + 4 + 2) + 8 * |cLin| + Km) * p ^ 2) =
            ((4 / Real.log 2) * (1 + 4 + 2) + 8 * |cLin| + Km) * ((n : ℝ) * p ^ 2) := by ring
        rw [hmul, hp2]; ring
    _ ≤ (Kbig / (n : ℝ) + 1) * ε ^ 2 := by
        have hle : ((4 / Real.log 2) * (1 + 4 + 2) + 8 * |cLin| + Km + 4 * |log2 (n : ℝ)|) / (n : ℝ) ≤
            Kbig / (n : ℝ) + 1 := by
          dsimp only [Kbig]
          have : 0 ≤ (1 : ℝ) / (n : ℝ) := by positivity
          have hdiv : ((4 / Real.log 2) * (1 + 4 + 2) + 8 * |cLin| + Km + 4 * |log2 (n : ℝ)| + 1) / (n : ℝ) =
              ((4 / Real.log 2) * (1 + 4 + 2) + 8 * |cLin| + Km + 4 * |log2 (n : ℝ)|) / (n : ℝ) + 1 / (n : ℝ) := by
            ring
          linarith
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg ε)

/-! ### Step 3: Exact `n`-letter Schur-complement cancellation and binomial second moment (ALL `n ≥ 2`) -/

/-- String complement `b̄` on `{1, 2}^n` (`false` = symbol `1`, `true` = symbol `2`). -/
def flipAll {n : ℕ} (b : Fin n → Bool) : Fin n → Bool := fun j => !(b j)

/-- Single-coordinate flip `e^{⊕ j}`. -/
def flipAt {n : ℕ} (e : Fin n → Bool) (j : Fin n) : Fin n → Bool :=
  Function.update e j !(e j)

/-- Count `N₂(b) = |{j : b_j = 2}|` (where `true` represents symbol `2`). -/
def count2 {n : ℕ} (b : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin n => b j = true).card

lemma count2_eq_count1_flipAll {n : ℕ} (b : Fin n → Bool) :
    count2 b = count1 (flipAll b) := by
  unfold count2 count1 flipAll
  congr 1; ext j; cases b j <;> simp

/-- Exact vector `|a₁(b)⟩` (eq. (51a)) on `{1, 2}^n`. -/
noncomputable def vec_a1 {n : ℕ} (ε : ℝ) (b : Fin n → Bool) (e : Fin n → Bool) : ℝ :=
  (Real.sqrt ((1 - ε) * ε / (n : ℝ)) / Real.sqrt ((2 : ℝ) ^ (n - 1))) *
    ∑ k : Fin n, if b k = true ∧ e = flipAt (flipAll b) k then (1 : ℝ) else 0

/-- Exact vector `|w₁(b)⟩` (eq. (51b)) on `{1, 2}^n`. -/
noncomputable def vec_w1 {n : ℕ} (ε : ℝ) (b : Fin n → Bool) (e : Fin n → Bool) : ℝ :=
  ((ε / (n : ℝ)) / Real.sqrt ((2 : ℝ) ^ (n - 2))) *
    ∑ j : Fin n, ∑ k : Fin n,
      if b j = false ∧ b k = true ∧ e = flipAt (flipAt (flipAll b) j) k then (1 : ℝ) else 0

/-- Exact action of `K₀†` (eq. (54)):
    `(K₀† v)(e) = √(2ε / ((1 - ε) n)) ∑_{j : e_j = 1} v(e^{⊕ j})`
    (Wait: `K₀†|e'⟩ = √(2ε/((1-ε)n)) ∑_{j : e'_j = 2} |e'^{⊕ j}⟩`, so the `e`-th coordinate of
    `K₀† v` is `∑_{e'} v(e') ⟨e | K₀† | e'⟩ = √(2ε/((1-ε)n)) ∑_{j : e_j = 1} v(e^{⊕ j})`
    since `e = e'^{⊕ j}` with `e'_j = 2` iff `e' = e^{⊕ j}` with `e_j = 1`!). -/
noncomputable def apply_K0_adj {n : ℕ} (ε : ℝ) (v : (Fin n → Bool) → ℝ) (e : Fin n → Bool) : ℝ :=
  Real.sqrt (2 * ε / ((1 - ε) * (n : ℝ))) *
    ∑ j : Fin n, if e j = false then v (flipAt e j) else 0

/-- **Theorem 4 (Step 3, eq. (56))**: Exact Schur-complement vector cancellation for ALL `n ≥ 2`,
    ALL `ε ∈ (0, 1)`, ALL `b ∈ {1, 2}^n`, and ALL `e ∈ {1, 2}^n`:
    `vec_w1 ε b e - apply_K0_adj ε (vec_a1 ε b) e = -(ε/n) / √(2^{n-2}) * N₂(b) * δ_{e, b̄}`. -/
theorem M0_exact_vector_cancellation {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (b e : Fin n → Bool) :
    vec_w1 ε b e - apply_K0_adj ε (vec_a1 ε b) e =
      if e = flipAll b then -((ε / (n : ℝ)) / Real.sqrt ((2 : ℝ) ^ (n - 2))) * (count2 b : ℝ)
      else 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1ε_pos : 0 < 1 - ε := by linarith
  -- First simplify the prefactor product:
  -- `√(2ε/((1-ε)n)) * √((1-ε)ε/n) / √(2^{n-1}) = (ε/n) / √(2^{n-2})`.
  have hpref :
      Real.sqrt (2 * ε / ((1 - ε) * (n : ℝ))) *
        (Real.sqrt ((1 - ε) * ε / (n : ℝ)) / Real.sqrt ((2 : ℝ) ^ (n - 1))) =
      (ε / (n : ℝ)) / Real.sqrt ((2 : ℝ) ^ (n - 2)) := by
    have hpow : (2 : ℝ) ^ (n - 1) = 2 * (2 : ℝ) ^ (n - 2) := by
      have hsub : n - 1 = (n - 2) + 1 := by omega
      rw [hsub, pow_succ, mul_comm]
    rw [hpow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← mul_div_assoc, ← Real.sqrt_mul (by positivity)]
    have hrad : 2 * ε / ((1 - ε) * (n : ℝ)) * ((1 - ε) * ε / (n : ℝ)) = 2 * (ε / (n : ℝ)) ^ 2 := by
      field_simp [h1ε_pos.ne', hn_pos.ne']
    rw [hrad, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (by positivity)]
    have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [hs2]
  unfold vec_w1 apply_K0_adj vec_a1
  have hpull :
      Real.sqrt (2 * ε / ((1 - ε) * (n : ℝ))) *
        ∑ j : Fin n,
          (if e j = false then
            Real.sqrt ((1 - ε) * ε / (n : ℝ)) / Real.sqrt ((2 : ℝ) ^ (n - 1)) *
              ∑ k : Fin n, if b k = true ∧ flipAt e j = flipAt (flipAll b) k then (1 : ℝ) else 0
          else 0) =
      ((ε / (n : ℝ)) / Real.sqrt ((2 : ℝ) ^ (n - 2))) *
        ∑ j : Fin n, ∑ k : Fin n,
          if e j = false ∧ b k = true ∧ flipAt e j = flipAt (flipAll b) k then (1 : ℝ) else 0 := by
    have hite : ∀ j : Fin n,
        (if e j = false then
          Real.sqrt ((1 - ε) * ε / (n : ℝ)) / Real.sqrt ((2 : ℝ) ^ (n - 1)) *
            ∑ k : Fin n, if b k = true ∧ flipAt e j = flipAt (flipAll b) k then (1 : ℝ) else 0
        else 0) =
        (Real.sqrt ((1 - ε) * ε / (n : ℝ)) / Real.sqrt ((2 : ℝ) ^ (n - 1))) *
          ∑ k : Fin n, if e j = false ∧ b k = true ∧ flipAt e j = flipAt (flipAll b) k then (1 : ℝ) else 0 := by
      intro j
      by_cases hj : e j = false <;> simp [hj]
    simp_rw [hite, ← Finset.mul_sum, ← mul_assoc, hpref]
  rw [hpull, ← mul_sub]
  -- Now prove the purely combinatorial identity:
  -- `(∑ j, ∑ k, 1_{b j = false ∧ b k = true ∧ e = b̄^{⊕ j ⊕ k}}) -
  --  (∑ j, ∑ k, 1_{e j = false ∧ b k = true ∧ e^{⊕ j} = b̄^{⊕ k}}) =
  --  -(if e = b̄ then count2 b else 0)`.
  have hcomb :
      (∑ j : Fin n, ∑ k : Fin n,
        if b j = false ∧ b k = true ∧ e = flipAt (flipAt (flipAll b) j) k then (1 : ℝ) else 0) -
      (∑ j : Fin n, ∑ k : Fin n,
        if e j = false ∧ b k = true ∧ flipAt e j = flipAt (flipAll b) k then (1 : ℝ) else 0) =
      if e = flipAll b then -(count2 b : ℝ) else 0 := by
    -- Split the second sum into `j = k` and `j ≠ k`!
    -- For `j = k`: `e_k = false ∧ b_k = true ∧ e^{⊕ k} = b̄^{⊕ k}` iff `b_k = true ∧ e = b̄`!
    -- For `j ≠ k`: `e_j = false ∧ b_k = true ∧ e^{⊕ j} = b̄^{⊕ k}` iff `b_j = false ∧ b_k = true ∧ e = b̄^{⊕ j ⊕ k}`!
    have hflip_inv : ∀ (f : Fin n → Bool) (j : Fin n), flipAt (flipAt f j) j = f := by
      intro f j; funext i; unfold flipAt; by_cases hi : i = j <;> simp [hi]
    have hflip_comm : ∀ (f : Fin n → Bool) (j k : Fin n),
        flipAt (flipAt f j) k = flipAt (flipAt f k) j := by
      intro f j k; funext i; unfold flipAt
      by_cases hij : i = j
      · subst hij
        by_cases hjk : i = k
        · subst hjk; simp
        · simp [hjk]
      · by_cases hik : i = k
        · subst hik; simp [hij]
        · simp [hij, hik]
    have hdiag_iff : ∀ k : Fin n,
        (e k = false ∧ b k = true ∧ flipAt e k = flipAt (flipAll b) k) ↔
        (b k = true ∧ e = flipAll b) := by
      intro k
      constructor
      · rintro ⟨_, hbk, heq⟩
        refine ⟨hbk, ?_⟩
        have := congrArg (fun f => flipAt f k) heq
        rwa [hflip_inv, hflip_inv] at this
      · rintro ⟨hbk, rfl⟩
        exact ⟨by simp [flipAll, hbk], hbk, rfl⟩
    have hoff_iff : ∀ j k : Fin n, j ≠ k →
        ((e j = false ∧ b k = true ∧ flipAt e j = flipAt (flipAll b) k) ↔
         (b j = false ∧ b k = true ∧ e = flipAt (flipAt (flipAll b) j) k)) := by
      intro j k hjk
      constructor
      · rintro ⟨hej, hbk, heq⟩
        have he_eq : e = flipAt (flipAt (flipAll b) j) k := by
          have := congrArg (fun f => flipAt f j) heq
          rw [hflip_inv, hflip_comm] at this
          exact this
        have hbj : b j = false := by
          have := congrFun he_eq j
          simp only [flipAt, flipAll, Function.update_of_ne hjk, Function.update_self] at this
          cases h : b j <;> simp [h] at this hej <;> rw [this] at hej <;> simp at hej
        exact ⟨hbj, hbk, he_eq⟩
      · rintro ⟨hbj, hbk, rfl⟩
        refine ⟨?_, hbk, ?_⟩
        · simp [flipAt, flipAll, Function.update_of_ne hjk, hbj]
        · rw [hflip_comm, hflip_inv]
    -- Also in the first sum, `b j = false ∧ b k = true` already forces `j ≠ k`!
    have hsum1_split : ∀ j k : Fin n,
        (if b j = false ∧ b k = true ∧ e = flipAt (flipAt (flipAll b) j) k then (1 : ℝ) else 0) -
        (if e j = false ∧ b k = true ∧ flipAt e j = flipAt (flipAll b) k then (1 : ℝ) else 0) =
        if j = k ∧ b k = true ∧ e = flipAll b then -(1 : ℝ) else 0 := by
      intro j k
      by_cases hjk : j = k
      · subst hjk
        have h1 : ¬ (b j = false ∧ b j = true ∧ e = flipAt (flipAt (flipAll b) j) j) := by
          rintro ⟨h1, h2, _⟩; rw [h1] at h2; contradiction
        rw [if_neg h1, zero_sub]
        by_cases h2 : b j = true ∧ e = flipAll b
        · rw [if_pos ((hdiag_iff j).mpr h2), if_pos ⟨rfl, h2⟩]
        · rw [if_neg (fun h => h2 ((hdiag_iff j).mp h)), if_neg (by tauto), neg_zero]
      · have hrhs : (if j = k ∧ b k = true ∧ e = flipAll b then -(1 : ℝ) else 0) = 0 :=
          if_neg (fun h => hjk h.1)
        rw [hrhs]
        by_cases h : b j = false ∧ b k = true ∧ e = flipAt (flipAt (flipAll b) j) k
        · rw [if_pos h, if_pos ((hoff_iff j k hjk).mpr h), sub_self]
        · rw [if_neg h, if_neg (fun h' => h ((hoff_iff j k hjk).mp h')), sub_self]
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib, hsum1_split]
    by_cases he : e = flipAll b
    · subst he
      rw [if_pos rfl]
      have hinner : ∀ j : Fin n,
          (∑ k : Fin n, if j = k ∧ b k = true ∧ flipAll b = flipAll b then -(1 : ℝ) else 0) =
          if b j = true then -(1 : ℝ) else 0 := by
        intro j
        rw [Finset.sum_eq_single j]
        · by_cases hbj : b j = true <;> simp [hbj]
        · intro k _ hkj; simp [Ne.symm hkj]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hsum_eq : (∑ j : Fin n, ∑ k : Fin n,
          if j = k ∧ b k = true ∧ flipAll b = flipAll b then -(1 : ℝ) else 0) =
          ∑ j : Fin n, if b j = true then -(1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun j _ => hinner j
      rw [hsum_eq]
      unfold count2
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      ring
    · rw [if_neg he]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
      simp [he]
  rw [hcomb]
  split_ifs <;> ring

/-- Exact binomial second moment: `∑_{e : Fin n → Bool} (N₁(e))² = n * (n + 1) * 2^{n - 2}`
    (stated cleanly as `4 * ∑ (N₁ e)² = n * (n + 1) * 2^n` for ALL `n : ℕ`!). -/
theorem sum_count1_sq (n : ℕ) :
    4 * ∑ e : Fin n → Bool, ((count1 e : ℝ) ^ 2) = (n : ℝ) * ((n : ℝ) + 1) * (2 : ℝ) ^ n := by
  -- Express `count1 e = ∑ j : Fin n, indicator (e j = false)` and expand the square!
  have hcount : ∀ e : Fin n → Bool,
      (count1 e : ℝ) = ∑ j : Fin n, if e j = false then (1 : ℝ) else 0 := by
    intro e; unfold count1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hswap :
      (∑ e : Fin n → Bool, ((count1 e : ℝ) ^ 2)) =
      ∑ j : Fin n, ∑ k : Fin n, ∑ e : Fin n → Bool,
        if e j = false ∧ e k = false then (1 : ℝ) else 0 := by
    simp_rw [hcount, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun e _ => ?_
    by_cases hj : e j = false <;> by_cases hk : e k = false <;> simp [hj, hk]
  rw [hswap]
  -- For `j = k`: `∑_e 1_{e j = false} = 2^{n - 1}` (so `4 * sum = 2 * 2^n`).
  -- For `j ≠ k`: `∑_e 1_{e j = false ∧ e k = false} = 2^{n - 2}` (so `4 * sum = 2^n`).
  have hdiag : ∀ j : Fin n,
      4 * ∑ e : Fin n → Bool, (if e j = false ∧ e j = false then (1 : ℝ) else 0) = 2 * (2 : ℝ) ^ n := by
    intro j
    -- Bijection `e ↦ Function.update e j (!e j)` pairs `e j = false` with `e j = true`.
    have hsplit : (∑ e : Fin n → Bool, (if e j = false then (1 : ℝ) else 0)) +
        (∑ e : Fin n → Bool, (if e j = true then (1 : ℝ) else 0)) = (2 : ℝ) ^ n := by
      rw [← Finset.sum_add_distrib]
      have : ∀ e : Fin n → Bool,
          (if e j = false then (1 : ℝ) else 0) + (if e j = true then (1 : ℝ) else 0) = 1 := by
        intro e; cases e j <;> simp
      simp_rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    have heq : (∑ e : Fin n → Bool, (if e j = false then (1 : ℝ) else 0)) =
        (∑ e : Fin n → Bool, (if e j = true then (1 : ℝ) else 0)) := by
      refine Fintype.sum_equiv (Function.Involutive.toPerm (fun e => flipAt e j) (fun e => by
        funext i; unfold flipAt; by_cases hi : i = j <;> simp [hi])) _ _ fun e => ?_
      simp [flipAt]
    simp only [and_self]
    linarith
  have hoff : ∀ j k : Fin n, j ≠ k →
      4 * ∑ e : Fin n → Bool, (if e j = false ∧ e k = false then (1 : ℝ) else 0) = (2 : ℝ) ^ n := by
    intro j k hjk
    have hsum4 :
        (∑ e : Fin n → Bool, (if e j = false ∧ e k = false then (1 : ℝ) else 0)) +
        (∑ e : Fin n → Bool, (if e j = false ∧ e k = true then (1 : ℝ) else 0)) +
        (∑ e : Fin n → Bool, (if e j = true ∧ e k = false then (1 : ℝ) else 0)) +
        (∑ e : Fin n → Bool, (if e j = true ∧ e k = true then (1 : ℝ) else 0)) = (2 : ℝ) ^ n := by
      simp_rw [← Finset.sum_add_distrib]
      have : ∀ e : Fin n → Bool,
          (if e j = false ∧ e k = false then (1 : ℝ) else 0) +
          (if e j = false ∧ e k = true then (1 : ℝ) else 0) +
          (if e j = true ∧ e k = false then (1 : ℝ) else 0) +
          (if e j = true ∧ e k = true then (1 : ℝ) else 0) = 1 := by
        intro e; cases e j <;> cases e k <;> simp
      simp_rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    have hflip_k : (∑ e : Fin n → Bool, (if e j = false ∧ e k = false then (1 : ℝ) else 0)) =
        (∑ e : Fin n → Bool, (if e j = false ∧ e k = true then (1 : ℝ) else 0)) := by
      refine Fintype.sum_equiv (Function.Involutive.toPerm (fun e => flipAt e k) (fun e => by
        funext i; unfold flipAt; by_cases hi : i = k <;> simp [hi])) _ _ fun e => ?_
      simp [flipAt, Function.update_of_ne hjk]
    have hflip_j : (∑ e : Fin n → Bool, (if e j = false ∧ e k = false then (1 : ℝ) else 0)) =
        (∑ e : Fin n → Bool, (if e j = true ∧ e k = false then (1 : ℝ) else 0)) := by
      refine Fintype.sum_equiv (Function.Involutive.toPerm (fun e => flipAt e j) (fun e => by
        funext i; unfold flipAt; by_cases hi : i = j <;> simp [hi])) _ _ fun e => ?_
      simp [flipAt, Function.update_of_ne (Ne.symm hjk)]
    have hflip_jk : (∑ e : Fin n → Bool, (if e j = true ∧ e k = false then (1 : ℝ) else 0)) =
        (∑ e : Fin n → Bool, (if e j = true ∧ e k = true then (1 : ℝ) else 0)) := by
      refine Fintype.sum_equiv (Function.Involutive.toPerm (fun e => flipAt e k) (fun e => by
        funext i; unfold flipAt; by_cases hi : i = k <;> simp [hi])) _ _ fun e => ?_
      simp [flipAt, Function.update_of_ne hjk]
    linarith
  rw [Finset.mul_sum]
  have hinner : ∀ j : Fin n,
      4 * ∑ k : Fin n, ∑ e : Fin n → Bool, (if e j = false ∧ e k = false then (1 : ℝ) else 0) =
      ((n : ℝ) + 1) * (2 : ℝ) ^ n := by
    intro j
    rw [Finset.mul_sum]
    have hterm : ∀ k : Fin n,
        4 * ∑ e : Fin n → Bool, (if e j = false ∧ e k = false then (1 : ℝ) else 0) =
        (2 : ℝ) ^ n + if k = j then (2 : ℝ) ^ n else 0 := by
      intro k
      by_cases hkj : k = j
      · subst hkj; rw [if_pos rfl, hdiag k]; ring
      · rw [if_neg hkj, add_zero, hoff j k (Ne.symm hkj)]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Corollary: `∑_{e : Fin n → Bool} s_e = 1 + 1 / n` for all `n ≥ 1`, where
    `s_e = 4 * N₁(e)² / (n² * 2^n)`. -/
theorem M0_exact_binomial_second_moment {n : ℕ} (hn : 0 < n) :
    ∑ e : Fin n → Bool, (4 * ((count1 e : ℝ) ^ 2)) / ((n : ℝ) ^ 2 * (2 : ℝ) ^ n) =
      1 + 1 / (n : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [← Finset.sum_div, ← Finset.mul_sum, sum_count1_sq n]
  field_simp [hnR.ne', h2n.ne']

/-! ### Step 4: Spectral transfer and exact asymptotic breakdown `(n + 1) / 2 → ∞` -/

/-- **Theorem 4 (`thm:breakdown`, eqs. (47)–(48))**: Given `n ≥ 2` and the Ostrowski/Weyl/Cauchy
    spectral perturbation data `sp : SpectralPerturbationInputs n`, with coefficients fixed by the binary strings:
    1. `F₁(ε) = (2 + 2/n) ε² log₂(1/ε) + O_n(ε²)` as `ε ↓ 0`.
    2. `∑_{t=1}^n f₁(t) = (4/n) ε² log₂(1/ε) + O_n(ε²)` as `ε ↓ 0`.
    3. Eventually `∑_{t=1}^n f₁(t) < F₁(ε)` as `ε ↓ 0`.
    4. Exact limit `lim_{ε ↓ 0} F₁(ε) / ∑_{t=1}^n f₁(t) = (n + 1) / 2`.
    5. `(n + 1) / 2 → ∞` as `n → ∞`. -/
theorem theorem4_breakdown_asymptotics {n : ℕ} (hn : 2 ≤ n)
    (sp : SpectralPerturbationInputs n) :
    (∃ C > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      |sp.F1 ε - (2 + 2 / (n : ℝ)) * ε ^ 2 * log2 (1 / ε)| ≤ C * ε ^ 2) ∧
    (∃ C > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      |(n : ℝ) * f1_M0_single (ε / (n : ℝ)) - (4 / (n : ℝ)) * ε ^ 2 * log2 (1 / ε)| ≤ C * ε ^ 2) ∧
    (∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), (n : ℝ) * f1_M0_single (ε / (n : ℝ)) < sp.F1 ε) ∧
    Tendsto (fun ε : ℝ => sp.F1 ε / ((n : ℝ) * f1_M0_single (ε / (n : ℝ))))
      (nhdsWithin 0 (Ioi 0)) (nhds (((n : ℝ) + 1) / 2)) := by
  have hn_pos : 0 < n := by omega
  have hs_sum : ∑ k : Fin (2 ^ n), schurCoeff n k = 1 + 1 / (n : ℝ) :=
    ((binaryIndex n).sum_comp
      (fun e => (4 * ((count1 e : ℝ) ^ 2)) / ((n : ℝ) ^ 2 * (2 : ℝ) ^ n))).trans
      (M0_exact_binomial_second_moment hn_pos)
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Step A: Small eigenvalues sum `= 2 * (1 + 1/n) * ε² * log2(1/ε) + O(ε²)`.
  obtain ⟨Cs, hCs_pos, εs, hεs_pos, hsmall_apx⟩ := sp.ostrowski_weyl_small
  have hsmall_each : ∀ k : Fin (2 ^ n),
      ∃ K > 0, ∃ ε₁ > 0, ∀ ε, 0 < ε → ε < ε₁ →
        |negPLogP (sp.lamSmall ε k) - 2 * schurCoeff n k * ε ^ 2 * log2 (1 / ε)| ≤ K * ε ^ 2 :=
    fun k => small_eig_negPLogP_asymp (schurCoeff_nonneg n k) hCs_pos hεs_pos
      (fun ε => sp.lamSmall ε k) (fun ε h0 h1 => sp.hSmall_nonneg ε h0 h1 k)
      (fun ε h0 h1 => hsmall_apx ε h0 h1 k)
  choose Kk hKk_pos εk hεk_pos hKk_bound using hsmall_each
  let Ksmall : ℝ := ∑ k : Fin (2 ^ n), Kk k
  have hKsmall_pos : 0 < Ksmall :=
    Finset.sum_pos (fun k _ => hKk_pos k) ⟨⟨0, by positivity⟩, Finset.mem_univ _⟩
  let εsmall : ℝ := (Finset.univ.inf' ⟨⟨0, by positivity⟩, Finset.mem_univ _⟩ εk)
  have hεsmall_pos : 0 < εsmall :=
    (Finset.lt_inf'_iff _).mpr fun k _ => hεk_pos k
  have hsmall_sum : ∀ ε, 0 < ε → ε < εsmall →
      |(∑ k : Fin (2 ^ n), negPLogP (sp.lamSmall ε k)) -
        (2 + 2 / (n : ℝ)) * ε ^ 2 * log2 (1 / ε)| ≤ Ksmall * ε ^ 2 := by
    intro ε hε0 hε1
    have h2 : (2 + 2 / (n : ℝ)) * ε ^ 2 * log2 (1 / ε) =
        ∑ k : Fin (2 ^ n), 2 * schurCoeff n k * ε ^ 2 * log2 (1 / ε) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, hs_sum]; ring
    rw [h2, ← Finset.sum_sub_distrib]
    calc |∑ k : Fin (2 ^ n), (negPLogP (sp.lamSmall ε k) - 2 * schurCoeff n k * ε ^ 2 * log2 (1 / ε))|
        ≤ ∑ k : Fin (2 ^ n), |negPLogP (sp.lamSmall ε k) - 2 * schurCoeff n k * ε ^ 2 * log2 (1 / ε)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin (2 ^ n), Kk k * ε ^ 2 := by
          refine Finset.sum_le_sum fun k _ => hKk_bound k ε hε0
            (lt_of_lt_of_le hε1 (Finset.inf'_le εk (Finset.mem_univ k)))
      _ = Ksmall * ε ^ 2 := by rw [← Finset.sum_mul]
  -- Step B: Large eigenvalues & `muE` both equal `n + O(ε²)`.
  obtain ⟨Cb, hCb_pos, εb, hεb_pos, hbig_apx⟩ := sp.cauchy_interlacing_big
  obtain ⟨Ce, hCe_pos, εe, hεe_pos, henv_apx⟩ := sp.weyl_env
  let c0 : ℝ := (2 : ℝ)⁻¹ ^ n
  have hc0_pos : 0 < c0 := by positivity
  have hc0_sum : ∑ _k : Fin (2 ^ n), c0 = 1 := by
    simp only [c0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, inv_pow, mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ n ≠ 0)]
  have hc0_ent : ∑ _k : Fin (2 ^ n), negPLogP c0 = (n : ℝ) := by
    have h1 : negPLogP c0 = (n : ℝ) * c0 := by
      simp only [negPLogP, not_le.mpr hc0_pos, ↓reduceIte, log2, c0, Real.log_pow, Real.log_inv]
      field_simp [hlog2_pos.ne']
    simp_rw [h1, ← Finset.mul_sum, hc0_sum, mul_one]
  let cLin : ℝ := -log2 c0 - 1 / Real.log 2
  -- Bound `∑ (lamBig k - c0) = -ε²/n - ∑ lamSmall k`:
  have hsum_small_ub : ∀ ε, 0 < ε → ε < min εs 1 →
      |∑ k : Fin (2 ^ n), sp.lamSmall ε k| ≤ (1 + 1 / (n : ℝ) + (2 : ℝ) ^ n * Cs) * ε ^ 2 := by
    intro ε hε0 hε1
    have hε_s : ε < εs := lt_of_lt_of_le hε1 (min_le_left _ _)
    have hε_1 : ε < 1 := lt_of_lt_of_le hε1 (min_le_right _ _)
    have hnn : 0 ≤ ∑ k : Fin (2 ^ n), sp.lamSmall ε k :=
      Finset.sum_nonneg fun k _ => sp.hSmall_nonneg ε hε0 hε_1 k
    rw [abs_of_nonneg hnn]
    have hsq1 : Real.sqrt ε ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hε_1.le
    calc ∑ k : Fin (2 ^ n), sp.lamSmall ε k
        ≤ ∑ k : Fin (2 ^ n), (schurCoeff n k * ε ^ 2 + Cs * ε ^ 2 * Real.sqrt ε) := by
          refine Finset.sum_le_sum fun k _ => ?_
          linarith [(abs_le.mp (hsmall_apx ε hε0 hε_s k)).2]
      _ = (∑ k : Fin (2 ^ n), schurCoeff n k) * ε ^ 2 + (2 : ℝ) ^ n * (Cs * ε ^ 2 * Real.sqrt ε) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ (1 + 1 / (n : ℝ)) * ε ^ 2 + (2 : ℝ) ^ n * (Cs * ε ^ 2 * 1) := by
          rw [hs_sum]
          have : Cs * ε ^ 2 * Real.sqrt ε ≤ Cs * ε ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hsq1 (by positivity)
          nlinarith [show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
      _ = (1 + 1 / (n : ℝ) + (2 : ℝ) ^ n * Cs) * ε ^ 2 := by ring
  -- Now apply `negPLogP_taylor_bound` to `lamBig` and `muE` on `0 < ε < εall`:
  let εall : ℝ := min εsmall (min (min εs 1) (min (min εb (c0 / (2 * Cb))) (min εe (c0 / (2 * Ce)))))
  have hεall_pos : 0 < εall :=
    lt_min hεsmall_pos (lt_min (lt_min hεs_pos one_pos)
      (lt_min (lt_min hεb_pos (by positivity)) (lt_min hεe_pos (by positivity))))
  let Kbig : ℝ := |cLin| * (1 / (n : ℝ) + (1 + 1 / (n : ℝ) + (2 : ℝ) ^ n * Cs)) +
      (2 : ℝ) ^ n * (2 / (c0 * Real.log 2)) * Cb ^ 2
  let Kenv : ℝ := |cLin| * (1 / (n : ℝ)) +
      (2 : ℝ) ^ n * (2 / (c0 * Real.log 2)) * Ce ^ 2
  have hF1_asymp : ∀ ε, 0 < ε → ε < εall →
      |sp.F1 ε - (2 + 2 / (n : ℝ)) * ε ^ 2 * log2 (1 / ε)| ≤
        (Ksmall + Kbig + Kenv) * ε ^ 2 := by
    intro ε hε0 hε1
    have hε_small : ε < εsmall := lt_of_lt_of_le hε1 (min_le_left _ _)
    have hε_s1 : ε < min εs 1 := lt_of_lt_of_le hε1 ((min_le_right _ _).trans (min_le_left _ _))
    have hε_lt1 : ε < 1 := lt_of_lt_of_le hε_s1 (min_le_right _ _)
    have hε_b : ε < εb :=
      lt_of_lt_of_le hε1 ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
    have hε_b2 : ε < c0 / (2 * Cb) :=
      lt_of_lt_of_le hε1 ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
    have hε_e : ε < εe :=
      lt_of_lt_of_le hε1 ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have hε_e2 : ε < c0 / (2 * Ce) :=
      lt_of_lt_of_le hε1 ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    -- Bound `|∑ negPLogP (lamBig ε k) - n| ≤ Kbig * ε²`
    have hbig_ent : |(∑ k : Fin (2 ^ n), negPLogP (sp.lamBig ε k)) - (n : ℝ)| ≤ Kbig * ε ^ 2 := by
      have hCbε : Cb * ε ≤ c0 / 2 := by
        have := (lt_div_iff₀ (show 0 < 2 * Cb by positivity)).mp hε_b2; linarith
      have hsum_delta : ∑ k : Fin (2 ^ n), (sp.lamBig ε k - c0) =
          -(ε ^ 2 / (n : ℝ)) - ∑ k : Fin (2 ^ n), sp.lamSmall ε k := by
        rw [Finset.sum_sub_distrib, hc0_sum]
        linarith [sp.hTraceM ε hε0 hε_lt1]
      have hdelta_abs : |∑ k : Fin (2 ^ n), (sp.lamBig ε k - c0)| ≤
          (1 / (n : ℝ) + (1 + 1 / (n : ℝ) + (2 : ℝ) ^ n * Cs)) * ε ^ 2 := by
        rw [hsum_delta]
        have hs_ub := hsum_small_ub ε hε0 hε_s1
        calc |-(ε ^ 2 / (n : ℝ)) - ∑ k : Fin (2 ^ n), sp.lamSmall ε k|
            ≤ |-(ε ^ 2 / (n : ℝ))| + |∑ k : Fin (2 ^ n), sp.lamSmall ε k| := abs_sub _ _
          _ = (1 / (n : ℝ)) * ε ^ 2 + |∑ k : Fin (2 ^ n), sp.lamSmall ε k| := by
              rw [abs_neg, abs_of_pos (by positivity)]; ring
          _ ≤ (1 / (n : ℝ)) * ε ^ 2 + (1 + 1 / (n : ℝ) + (2 : ℝ) ^ n * Cs) * ε ^ 2 :=
              add_le_add le_rfl hs_ub
          _ = (1 / (n : ℝ) + (1 + 1 / (n : ℝ) + (2 : ℝ) ^ n * Cs)) * ε ^ 2 := by ring
      have hdecomp : (∑ k : Fin (2 ^ n), negPLogP (sp.lamBig ε k)) - (n : ℝ) =
          (∑ k : Fin (2 ^ n), (negPLogP (sp.lamBig ε k) -
            (negPLogP c0 + cLin * (sp.lamBig ε k - c0)))) +
          cLin * ∑ k : Fin (2 ^ n), (sp.lamBig ε k - c0) := by
        rw [← hc0_ent, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hdecomp]
      have hrem : |∑ k : Fin (2 ^ n), (negPLogP (sp.lamBig ε k) -
          (negPLogP c0 + cLin * (sp.lamBig ε k - c0)))| ≤
          (2 : ℝ) ^ n * (2 / (c0 * Real.log 2)) * Cb ^ 2 * ε ^ 2 := by
        calc |∑ k : Fin (2 ^ n), (negPLogP (sp.lamBig ε k) -
              (negPLogP c0 + cLin * (sp.lamBig ε k - c0)))|
            ≤ ∑ k : Fin (2 ^ n), |negPLogP (sp.lamBig ε k) -
              (negPLogP c0 + cLin * (sp.lamBig ε k - c0))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k : Fin (2 ^ n), (2 / (c0 * Real.log 2)) * (sp.lamBig ε k - c0) ^ 2 := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hkb : -(Cb * ε) ≤ sp.lamBig ε k - c0 ∧ sp.lamBig ε k - c0 ≤ Cb * ε :=
                abs_le.mp (hbig_apx ε hε0 hε_b k)
              exact negPLogP_taylor_bound hc0_pos (by linarith only [hkb.1, hCbε]) (by linarith only [hkb.2, hCbε])
          _ ≤ ∑ _k : Fin (2 ^ n), (2 / (c0 * Real.log 2)) * (Cb * ε) ^ 2 := by
              refine Finset.sum_le_sum fun k _ => ?_
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rw [← sq_abs (sp.lamBig ε k - c0)]
              have hkb' : |sp.lamBig ε k - c0| ≤ Cb * ε := hbig_apx ε hε0 hε_b k
              exact sq_le_sq' (by linarith only [abs_nonneg (sp.lamBig ε k - c0), hkb']) hkb'
          _ = (2 : ℝ) ^ n * (2 / (c0 * Real.log 2)) * Cb ^ 2 * ε ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_pow, Nat.cast_ofNat]; ring
      calc |(∑ k : Fin (2 ^ n), (negPLogP (sp.lamBig ε k) -
            (negPLogP c0 + cLin * (sp.lamBig ε k - c0)))) +
            cLin * ∑ k : Fin (2 ^ n), (sp.lamBig ε k - c0)|
          ≤ |∑ k : Fin (2 ^ n), (negPLogP (sp.lamBig ε k) -
            (negPLogP c0 + cLin * (sp.lamBig ε k - c0)))| +
            |cLin * ∑ k : Fin (2 ^ n), (sp.lamBig ε k - c0)| := abs_add_le _ _
        _ ≤ (2 : ℝ) ^ n * (2 / (c0 * Real.log 2)) * Cb ^ 2 * ε ^ 2 +
            |cLin| * ((1 / (n : ℝ) + (1 + 1 / (n : ℝ) + (2 : ℝ) ^ n * Cs)) * ε ^ 2) := by
            rw [abs_mul]
            exact add_le_add hrem (mul_le_mul_of_nonneg_left hdelta_abs (abs_nonneg _))
        _ = Kbig * ε ^ 2 := by dsimp only [Kbig]; ring
    -- Bound `|∑ negPLogP (muE ε k) - n| ≤ Kenv * ε²`
    have henv_ent : |(∑ k : Fin (2 ^ n), negPLogP (sp.muE ε k)) - (n : ℝ)| ≤ Kenv * ε ^ 2 := by
      have hCeε : Ce * ε ≤ c0 / 2 := by
        have := (lt_div_iff₀ (show 0 < 2 * Ce by positivity)).mp hε_e2; linarith
      have hsum_delta : ∑ k : Fin (2 ^ n), (sp.muE ε k - c0) = -(ε ^ 2 / (n : ℝ)) := by
        rw [Finset.sum_sub_distrib, hc0_sum]; linarith [sp.hTraceE ε hε0 hε_lt1]
      have hdecomp : (∑ k : Fin (2 ^ n), negPLogP (sp.muE ε k)) - (n : ℝ) =
          (∑ k : Fin (2 ^ n), (negPLogP (sp.muE ε k) -
            (negPLogP c0 + cLin * (sp.muE ε k - c0)))) +
          cLin * (-(ε ^ 2 / (n : ℝ))) := by
        rw [← hsum_delta, ← hc0_ent, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hdecomp]
      have hrem : |∑ k : Fin (2 ^ n), (negPLogP (sp.muE ε k) -
          (negPLogP c0 + cLin * (sp.muE ε k - c0)))| ≤
          (2 : ℝ) ^ n * (2 / (c0 * Real.log 2)) * Ce ^ 2 * ε ^ 2 := by
        calc |∑ k : Fin (2 ^ n), (negPLogP (sp.muE ε k) -
              (negPLogP c0 + cLin * (sp.muE ε k - c0)))|
            ≤ ∑ k : Fin (2 ^ n), |negPLogP (sp.muE ε k) -
              (negPLogP c0 + cLin * (sp.muE ε k - c0))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k : Fin (2 ^ n), (2 / (c0 * Real.log 2)) * (sp.muE ε k - c0) ^ 2 := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hke : -(Ce * ε) ≤ sp.muE ε k - c0 ∧ sp.muE ε k - c0 ≤ Ce * ε :=
                abs_le.mp (henv_apx ε hε0 hε_e k)
              exact negPLogP_taylor_bound hc0_pos (by linarith only [hke.1, hCeε]) (by linarith only [hke.2, hCeε])
          _ ≤ ∑ _k : Fin (2 ^ n), (2 / (c0 * Real.log 2)) * (Ce * ε) ^ 2 := by
              refine Finset.sum_le_sum fun k _ => ?_
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rw [← sq_abs (sp.muE ε k - c0)]
              have hke' : |sp.muE ε k - c0| ≤ Ce * ε := henv_apx ε hε0 hε_e k
              exact sq_le_sq' (by linarith only [abs_nonneg (sp.muE ε k - c0), hke']) hke'
          _ = (2 : ℝ) ^ n * (2 / (c0 * Real.log 2)) * Ce ^ 2 * ε ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_pow, Nat.cast_ofNat]; ring
      calc |(∑ k : Fin (2 ^ n), (negPLogP (sp.muE ε k) -
            (negPLogP c0 + cLin * (sp.muE ε k - c0)))) + cLin * -(ε ^ 2 / (n : ℝ))|
          ≤ |∑ k : Fin (2 ^ n), (negPLogP (sp.muE ε k) -
            (negPLogP c0 + cLin * (sp.muE ε k - c0)))| + |cLin * -(ε ^ 2 / (n : ℝ))| := abs_add_le _ _
        _ ≤ (2 : ℝ) ^ n * (2 / (c0 * Real.log 2)) * Ce ^ 2 * ε ^ 2 +
            |cLin| * (1 / (n : ℝ) * ε ^ 2) := by
            rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < ε ^ 2 / (n : ℝ))]
            have : ε ^ 2 / (n : ℝ) = 1 / (n : ℝ) * ε ^ 2 := by ring
            rw [this]
            exact add_le_add hrem le_rfl
        _ = Kenv * ε ^ 2 := by dsimp only [Kenv]; ring
    -- Combine small, big, and env via `sp.hF1_eq`:
    rw [sp.hF1_eq ε hε0 hε_lt1]
    have hrearr :
        (∑ k : Fin (2 ^ n), negPLogP (sp.lamSmall ε k)) +
        (∑ k : Fin (2 ^ n), negPLogP (sp.lamBig ε k)) -
        (∑ k : Fin (2 ^ n), negPLogP (sp.muE ε k)) -
        (2 + 2 / (n : ℝ)) * ε ^ 2 * log2 (1 / ε) =
        ((∑ k : Fin (2 ^ n), negPLogP (sp.lamSmall ε k)) - (2 + 2 / (n : ℝ)) * ε ^ 2 * log2 (1 / ε)) +
        ((∑ k : Fin (2 ^ n), negPLogP (sp.lamBig ε k)) - (n : ℝ)) -
        ((∑ k : Fin (2 ^ n), negPLogP (sp.muE ε k)) - (n : ℝ)) := by ring
    rw [hrearr]
    have h1 := hsmall_sum ε hε0 hε_small
    calc |((∑ k : Fin (2 ^ n), negPLogP (sp.lamSmall ε k)) - (2 + 2 / (n : ℝ)) * ε ^ 2 * log2 (1 / ε)) +
          ((∑ k : Fin (2 ^ n), negPLogP (sp.lamBig ε k)) - (n : ℝ)) -
          ((∑ k : Fin (2 ^ n), negPLogP (sp.muE ε k)) - (n : ℝ))|
        ≤ |((∑ k : Fin (2 ^ n), negPLogP (sp.lamSmall ε k)) - (2 + 2 / (n : ℝ)) * ε ^ 2 * log2 (1 / ε)) +
           ((∑ k : Fin (2 ^ n), negPLogP (sp.lamBig ε k)) - (n : ℝ))| +
          |(∑ k : Fin (2 ^ n), negPLogP (sp.muE ε k)) - (n : ℝ)| := abs_sub _ _
      _ ≤ |(∑ k : Fin (2 ^ n), negPLogP (sp.lamSmall ε k)) - (2 + 2 / (n : ℝ)) * ε ^ 2 * log2 (1 / ε)| +
          |(∑ k : Fin (2 ^ n), negPLogP (sp.lamBig ε k)) - (n : ℝ)| +
          |(∑ k : Fin (2 ^ n), negPLogP (sp.muE ε k)) - (n : ℝ)| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (Ksmall + Kbig + Kenv) * ε ^ 2 := by linarith
  have hKtot_pos : 0 < Ksmall + Kbig + Kenv := by
    have : 0 ≤ Kbig := by dsimp only [Kbig]; positivity
    have : 0 ≤ Kenv := by dsimp only [Kenv]; positivity
    linarith
  obtain ⟨Cf1, hCf1_pos, εf1, hεf1_pos, hf1_asymp⟩ := theorem4_step1_single_use_asymp n hn_pos
  -- Step C: Deduce eventual strict violation and exact limit `(n + 1) / 2`!
  have hlog_tendsto : Tendsto (fun ε : ℝ => log2 (1 / ε)) (nhdsWithin 0 (Ioi 0)) atTop := by
    have hinv : Tendsto (fun ε : ℝ => (1 : ℝ) / ε) (nhdsWithin 0 (Ioi 0)) atTop := by
      simpa [one_div] using tendsto_inv_nhdsGT_zero
    have hlog := Real.tendsto_log_atTop.comp hinv
    unfold log2
    exact Filter.Tendsto.atTop_div_const hlog2_pos hlog
  have hratio_tendsto : Tendsto (fun ε : ℝ => sp.F1 ε / ((n : ℝ) * f1_M0_single (ε / (n : ℝ))))
      (nhdsWithin 0 (Ioi 0)) (nhds (((n : ℝ) + 1) / 2)) := by
    -- Divide numerator and denominator by `ε² * log2 (1 / ε)`:
    have hnum : Tendsto (fun ε : ℝ => sp.F1 ε / (ε ^ 2 * log2 (1 / ε)))
        (nhdsWithin 0 (Ioi 0)) (nhds (2 + 2 / (n : ℝ))) := by
      have hzero : Tendsto (fun ε : ℝ => (Ksmall + Kbig + Kenv) / log2 (1 / ε))
          (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
        tendsto_const_nhds.div_atTop hlog_tendsto
      refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
      filter_upwards [Ioo_mem_nhdsGT hεall_pos,
        hlog_tendsto.eventually (eventually_gt_atTop (0 : ℝ)),
        hzero.eventually (Iio_mem_nhds hδ)] with ε hε hlogp hlt
      rw [Real.dist_eq]
      have hdiv_eq : sp.F1 ε / (ε ^ 2 * log2 (1 / ε)) - (2 + 2 / (n : ℝ)) =
          (sp.F1 ε - (2 + 2 / (n : ℝ)) * ε ^ 2 * log2 (1 / ε)) / (ε ^ 2 * log2 (1 / ε)) := by
        field_simp [hε.1.ne', hlogp.ne']
      rw [hdiv_eq, abs_div, abs_of_pos (mul_pos (sq_pos_of_pos hε.1) hlogp)]
      calc |sp.F1 ε - (2 + 2 / (n : ℝ)) * ε ^ 2 * log2 (1 / ε)| / (ε ^ 2 * log2 (1 / ε))
          ≤ ((Ksmall + Kbig + Kenv) * ε ^ 2) / (ε ^ 2 * log2 (1 / ε)) :=
            div_le_div_of_nonneg_right (hF1_asymp ε hε.1 hε.2) (mul_pos (sq_pos_of_pos hε.1) hlogp).le
        _ = (Ksmall + Kbig + Kenv) / log2 (1 / ε) := by field_simp [hε.1.ne']
        _ < δ := hlt
    have hden : Tendsto (fun ε : ℝ => ((n : ℝ) * f1_M0_single (ε / (n : ℝ))) / (ε ^ 2 * log2 (1 / ε)))
        (nhdsWithin 0 (Ioi 0)) (nhds (4 / (n : ℝ))) := by
      have hzero : Tendsto (fun ε : ℝ => Cf1 / log2 (1 / ε))
          (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
        tendsto_const_nhds.div_atTop hlog_tendsto
      refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
      filter_upwards [Ioo_mem_nhdsGT hεf1_pos,
        hlog_tendsto.eventually (eventually_gt_atTop (0 : ℝ)),
        hzero.eventually (Iio_mem_nhds hδ)] with ε hε hlogp hlt
      rw [Real.dist_eq]
      have hdiv_eq : ((n : ℝ) * f1_M0_single (ε / (n : ℝ))) / (ε ^ 2 * log2 (1 / ε)) - (4 / (n : ℝ)) =
          ((n : ℝ) * f1_M0_single (ε / (n : ℝ)) - (4 / (n : ℝ)) * ε ^ 2 * log2 (1 / ε)) /
          (ε ^ 2 * log2 (1 / ε)) := by
        field_simp [hε.1.ne', hlogp.ne']
      rw [hdiv_eq, abs_div, abs_of_pos (mul_pos (sq_pos_of_pos hε.1) hlogp)]
      calc |(n : ℝ) * f1_M0_single (ε / (n : ℝ)) - (4 / (n : ℝ)) * ε ^ 2 * log2 (1 / ε)| /
            (ε ^ 2 * log2 (1 / ε))
          ≤ (Cf1 * ε ^ 2) / (ε ^ 2 * log2 (1 / ε)) :=
            div_le_div_of_nonneg_right (hf1_asymp ε hε.1 hε.2) (mul_pos (sq_pos_of_pos hε.1) hlogp).le
        _ = Cf1 / log2 (1 / ε) := by field_simp [hε.1.ne']
        _ < δ := hlt
    have hlim_div := hnum.div hden (by positivity : (4 : ℝ) / (n : ℝ) ≠ 0)
    have hval : (2 + 2 / (n : ℝ)) / (4 / (n : ℝ)) = ((n : ℝ) + 1) / 2 := by
      field_simp [hnR.ne']; ring
    rw [hval] at hlim_div
    refine hlim_div.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hlog_tendsto.eventually (eventually_gt_atTop (0 : ℝ))] with ε hε hlogp
    have hne : ε ^ 2 * log2 (1 / ε) ≠ 0 := (mul_pos (sq_pos_of_pos hε) hlogp).ne'
    simp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ hne]
  have hevent_strict : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
      (n : ℝ) * f1_M0_single (ε / (n : ℝ)) < sp.F1 ε := by
    have hgt1 : 1 < ((n : ℝ) + 1) / 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hden_pos : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
        0 < (n : ℝ) * f1_M0_single (ε / (n : ℝ)) := by
      filter_upwards [Ioo_mem_nhdsGT hεf1_pos,
        hlog_tendsto.eventually (eventually_gt_atTop (Cf1 * (n : ℝ) / 4))] with ε hε hlog_big
      have h1 := (abs_le.mp (hf1_asymp ε hε.1 hε.2)).1
      have h2 : Cf1 < (4 / (n : ℝ)) * log2 (1 / ε) := by
        have hlt4 := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 4)).mp hlog_big
        rw [div_mul_eq_mul_div, lt_div_iff₀ hnR]
        linarith only [hlt4]
      nlinarith only [h1, h2, sq_pos_of_pos hε.1]
    filter_upwards [hratio_tendsto.eventually (Ioi_mem_nhds hgt1), hden_pos] with ε hrat hpos
    exact (one_lt_div hpos).mp hrat
  exact ⟨⟨Ksmall + Kbig + Kenv, hKtot_pos, εall, hεall_pos, hF1_asymp⟩,
         ⟨Cf1, hCf1_pos, εf1, hεf1_pos, hf1_asymp⟩,
         hevent_strict,
         hratio_tendsto⟩

/-- The asymptotic breakdown ratio `(n + 1) / 2` diverges to `∞` as `n → ∞`. -/
theorem breakdown_ratio_tendsto_atTop :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) / 2) atTop atTop := by
  exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const (by norm_num)

/-! ### Positive-capacity extension `ℳ₀ ⊗ 𝒩₁` (`𝒩₁ = 𝒵_{1/2} ⊗ id`) -/

/-- Stinespring isometry `V_N1 : (Fin 2 × Fin 2) → ((Fin 2 × Fin 2) × Fin 2) → ℂ` of
    `𝒩₁ = 𝒵_{1/2} ⊗ id`: `V₁|x, y⟩ = |x⟩_{B₁} |y⟩_{B₂} |x⟩_E`. -/
def V_N1 (xy : Fin 2 × Fin 2) (be : (Fin 2 × Fin 2) × Fin 2) : ℂ :=
  if be.1 = xy ∧ be.2 = xy.1 then 1 else 0

/-- Exact isometry verification `V_N1† V_N1 = I₄`. -/
theorem V_N1_isometry (xy xy' : Fin 2 × Fin 2) :
    ∑ be : (Fin 2 × Fin 2) × Fin 2, star (V_N1 xy' be) * V_N1 xy be =
      if xy = xy' then 1 else 0 := by
  rcases xy with ⟨x, y⟩
  rcases xy' with ⟨x', y'⟩
  fin_cases x <;> fin_cases y <;> fin_cases x' <;> fin_cases y' <;>
    simp [V_N1, Fintype.sum_prod_type]

/-- Degradability of `𝒩₁ = 𝒵_{1/2} ⊗ id` via `𝒟₁ = Tr_{B₂}`: tracing out `B₂` from the
    output `𝒩₁(|x,y⟩⟨x',y'|)` yields exactly the complementary channel `𝒩₁ᶜ(|x,y⟩⟨x',y'|)`. -/
theorem V_N1_degradable (xy xy' : Fin 2 × Fin 2) (e e' : Fin 2) :
    (∑ b2 : Fin 2, ∑ e0 : Fin 2, V_N1 xy ((e, b2), e0) * star (V_N1 xy' ((e', b2), e0))) =
      ∑ b : Fin 2 × Fin 2, V_N1 xy (b, e) * star (V_N1 xy' (b, e')) := by
  rcases xy with ⟨x, y⟩
  rcases xy' with ⟨x', y'⟩
  fin_cases x <;> fin_cases y <;> fin_cases x' <;> fin_cases y' <;>
    fin_cases e <;> fin_cases e' <;>
    simp [V_N1, Fintype.sum_prod_type]

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion
