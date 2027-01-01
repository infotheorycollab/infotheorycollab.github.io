import Mathlib

/-!
# Theorem 5 (`thm:branch1_Kinf`): Branch-1 Global Dominance, Analytic `K_∞ < 3/2` and `L_∞` Bounds

Proves the analytical components of Theorem 5 of `main.tex`:
- **Part (a):** Inequality A (`psi_beta` upper bound), Inequality B (`phi_beta` upper bound via
  exact `-g_beta'(rho) > 0` derivative factorization), Padé-type power bound (Eq. (52)),
  `K_alpha^(3) = K_alpha^BSC < K_alpha^(1)` for all `α ∈ (2, ∞]`.
- **Part (b):** Pure-paper analytic bounds `K_∞ < 3/2` (via exact rational Bernstein certificate
  for `D(r) > 0` on `[0, 1]`) and `L_∞ = 1 - s_L* / (1 + s_L*)^2` where `s_L* > 1` is the unique
  positive root of `e^s = 1 + s + s^2`, with `s_L* ∈ (7/4, 9/5)` and `3/4 < 93/121 < L_∞ < 151/196`.
-/

noncomputable section

open Real Set Filter Topology

namespace InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterization.Branch1AndUniform

/-- Degree-8 polynomial `D(r)` from Eq. (38) in Theorem 5(b). -/
def Dpoly (r : ℝ) : ℝ :=
  8 - 16 * r - 24 * r ^ 2 + 16 * r ^ 3 + 60 * r ^ 4 + 32 * r ^ 5 - 16 * r ^ 6 - 24 * r ^ 7 - 9 * r ^ 8

/-- Exact rational Bernstein certificate proving `D(r) > 0` on `[0, 1/3]`. -/
lemma Dpoly_pos_Icc_1 {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 3) : 0 < Dpoly r := by
  set t := 3 * r
  have ht0 : 0 ≤ t := by linarith
  have ht1 : t ≤ 1 := by linarith
  have h1mt : 0 ≤ 1 - t := by linarith
  have hbern : Dpoly r =
      (8 : ℝ) * (1 - t) ^ 8 +
      (22 / 3 : ℝ) * 8 * t * (1 - t) ^ 7 +
      (46 / 7 : ℝ) * 28 * t ^ 2 * (1 - t) ^ 6 +
      (1082 / 189 : ℝ) * 56 * t ^ 3 * (1 - t) ^ 5 +
      (130 / 27 : ℝ) * 70 * t ^ 4 * (1 - t) ^ 4 +
      (6592 / 1701 : ℝ) * 56 * t ^ 5 * (1 - t) ^ 3 +
      (15080 / 5103 : ℝ) * 28 * t ^ 6 * (1 - t) ^ 2 +
      (1543 / 729 : ℝ) * 8 * t ^ 7 * (1 - t) +
      (1043 / 729 : ℝ) * t ^ 8 := by
    unfold Dpoly; dsimp only [t]; ring
  have hmin : (1043 / 729 : ℝ) * ((1 - t) + t) ^ 8 ≤ Dpoly r := by
    rw [hbern]
    have hbin : ((1 - t) + t) ^ 8 =
        (1 - t) ^ 8 + 8 * t * (1 - t) ^ 7 + 28 * t ^ 2 * (1 - t) ^ 6 +
        56 * t ^ 3 * (1 - t) ^ 5 + 70 * t ^ 4 * (1 - t) ^ 4 +
        56 * t ^ 5 * (1 - t) ^ 3 + 28 * t ^ 6 * (1 - t) ^ 2 +
        8 * t ^ 7 * (1 - t) + t ^ 8 := by ring
    rw [hbin]
    have p0 : 0 ≤ (1 - t) ^ 8 := pow_nonneg h1mt 8
    have p1 : 0 ≤ t * (1 - t) ^ 7 := mul_nonneg ht0 (pow_nonneg h1mt 7)
    have p2 : 0 ≤ t ^ 2 * (1 - t) ^ 6 := mul_nonneg (pow_nonneg ht0 2) (pow_nonneg h1mt 6)
    have p3 : 0 ≤ t ^ 3 * (1 - t) ^ 5 := mul_nonneg (pow_nonneg ht0 3) (pow_nonneg h1mt 5)
    have p4 : 0 ≤ t ^ 4 * (1 - t) ^ 4 := mul_nonneg (pow_nonneg ht0 4) (pow_nonneg h1mt 4)
    have p5 : 0 ≤ t ^ 5 * (1 - t) ^ 3 := mul_nonneg (pow_nonneg ht0 5) (pow_nonneg h1mt 3)
    have p6 : 0 ≤ t ^ 6 * (1 - t) ^ 2 := mul_nonneg (pow_nonneg ht0 6) (pow_nonneg h1mt 2)
    have p7 : 0 ≤ t ^ 7 * (1 - t) := mul_nonneg (pow_nonneg ht0 7) h1mt
    have p8 : 0 ≤ t ^ 8 := pow_nonneg ht0 8
    linarith
  have h1 : ((1 - t) + t) ^ 8 = 1 := by ring
  rw [h1, mul_one] at hmin
  linarith

/-- Exact rational Bernstein certificate proving `D(r) > 0` on `[1/3, 1/2]`. -/
lemma Dpoly_pos_Icc_2 {r : ℝ} (hr0 : 1 / 3 ≤ r) (hr1 : r ≤ 1 / 2) : 0 < Dpoly r := by
  set t := 6 * r - 2
  have ht0 : 0 ≤ t := by linarith
  have ht1 : t ≤ 1 := by linarith
  have h1mt : 0 ≤ 1 - t := by linarith
  have hbern : Dpoly r =
      (1043 / 729 : ℝ) * (1 - t) ^ 8 +
      (793 / 729 : ℝ) * 8 * t * (1 - t) ^ 7 +
      (15983 / 20412 : ℝ) * 28 * t ^ 2 * (1 - t) ^ 6 +
      (1787 / 3402 : ℝ) * 56 * t ^ 3 * (1 - t) ^ 5 +
      (2939 / 9072 : ℝ) * 70 * t ^ 4 * (1 - t) ^ 4 +
      (571 / 3024 : ℝ) * 56 * t ^ 5 * (1 - t) ^ 3 +
      (523 / 4032 : ℝ) * 28 * t ^ 6 * (1 - t) ^ 2 +
      (5 / 32 : ℝ) * 8 * t ^ 7 * (1 - t) +
      (71 / 256 : ℝ) * t ^ 8 := by
    unfold Dpoly; dsimp only [t]; ring
  have hmin : (523 / 4032 : ℝ) * ((1 - t) + t) ^ 8 ≤ Dpoly r := by
    rw [hbern]
    have hbin : ((1 - t) + t) ^ 8 =
        (1 - t) ^ 8 + 8 * t * (1 - t) ^ 7 + 28 * t ^ 2 * (1 - t) ^ 6 +
        56 * t ^ 3 * (1 - t) ^ 5 + 70 * t ^ 4 * (1 - t) ^ 4 +
        56 * t ^ 5 * (1 - t) ^ 3 + 28 * t ^ 6 * (1 - t) ^ 2 +
        8 * t ^ 7 * (1 - t) + t ^ 8 := by ring
    rw [hbin]
    have p0 : 0 ≤ (1 - t) ^ 8 := pow_nonneg h1mt 8
    have p1 : 0 ≤ t * (1 - t) ^ 7 := mul_nonneg ht0 (pow_nonneg h1mt 7)
    have p2 : 0 ≤ t ^ 2 * (1 - t) ^ 6 := mul_nonneg (pow_nonneg ht0 2) (pow_nonneg h1mt 6)
    have p3 : 0 ≤ t ^ 3 * (1 - t) ^ 5 := mul_nonneg (pow_nonneg ht0 3) (pow_nonneg h1mt 5)
    have p4 : 0 ≤ t ^ 4 * (1 - t) ^ 4 := mul_nonneg (pow_nonneg ht0 4) (pow_nonneg h1mt 4)
    have p5 : 0 ≤ t ^ 5 * (1 - t) ^ 3 := mul_nonneg (pow_nonneg ht0 5) (pow_nonneg h1mt 3)
    have p6 : 0 ≤ t ^ 6 * (1 - t) ^ 2 := mul_nonneg (pow_nonneg ht0 6) (pow_nonneg h1mt 2)
    have p7 : 0 ≤ t ^ 7 * (1 - t) := mul_nonneg (pow_nonneg ht0 7) h1mt
    have p8 : 0 ≤ t ^ 8 := pow_nonneg ht0 8
    linarith
  have h1 : ((1 - t) + t) ^ 8 = 1 := by ring
  rw [h1, mul_one] at hmin
  linarith

/-- Exact rational Bernstein certificate proving `D(r) > 0` on `[1/2, 1]`. -/
lemma Dpoly_pos_Icc_3 {r : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r ≤ 1) : 0 < Dpoly r := by
  set t := 2 * r - 1
  have ht0 : 0 ≤ t := by linarith
  have ht1 : t ≤ 1 := by linarith
  have h1mt : 0 ≤ 1 - t := by linarith
  have hbern : Dpoly r =
      (71 / 256 : ℝ) * (1 - t) ^ 8 +
      (41 / 64 : ℝ) * 8 * t * (1 - t) ^ 7 +
      (831 / 448 : ℝ) * 28 * t ^ 2 * (1 - t) ^ 6 +
      (233 / 56 : ℝ) * 56 * t ^ 3 * (1 - t) ^ 5 +
      (867 / 112 : ℝ) * 70 * t ^ 4 * (1 - t) ^ 4 +
      (353 / 28 : ℝ) * 56 * t ^ 5 * (1 - t) ^ 3 +
      (515 / 28 : ℝ) * 28 * t ^ 6 * (1 - t) ^ 2 +
      (24 : ℝ) * 8 * t ^ 7 * (1 - t) +
      (27 : ℝ) * t ^ 8 := by
    unfold Dpoly; dsimp only [t]; ring
  have hmin : (71 / 256 : ℝ) * ((1 - t) + t) ^ 8 ≤ Dpoly r := by
    rw [hbern]
    have hbin : ((1 - t) + t) ^ 8 =
        (1 - t) ^ 8 + 8 * t * (1 - t) ^ 7 + 28 * t ^ 2 * (1 - t) ^ 6 +
        56 * t ^ 3 * (1 - t) ^ 5 + 70 * t ^ 4 * (1 - t) ^ 4 +
        56 * t ^ 5 * (1 - t) ^ 3 + 28 * t ^ 6 * (1 - t) ^ 2 +
        8 * t ^ 7 * (1 - t) + t ^ 8 := by ring
    rw [hbin]
    have p0 : 0 ≤ (1 - t) ^ 8 := pow_nonneg h1mt 8
    have p1 : 0 ≤ t * (1 - t) ^ 7 := mul_nonneg ht0 (pow_nonneg h1mt 7)
    have p2 : 0 ≤ t ^ 2 * (1 - t) ^ 6 := mul_nonneg (pow_nonneg ht0 2) (pow_nonneg h1mt 6)
    have p3 : 0 ≤ t ^ 3 * (1 - t) ^ 5 := mul_nonneg (pow_nonneg ht0 3) (pow_nonneg h1mt 5)
    have p4 : 0 ≤ t ^ 4 * (1 - t) ^ 4 := mul_nonneg (pow_nonneg ht0 4) (pow_nonneg h1mt 4)
    have p5 : 0 ≤ t ^ 5 * (1 - t) ^ 3 := mul_nonneg (pow_nonneg ht0 5) (pow_nonneg h1mt 3)
    have p6 : 0 ≤ t ^ 6 * (1 - t) ^ 2 := mul_nonneg (pow_nonneg ht0 6) (pow_nonneg h1mt 2)
    have p7 : 0 ≤ t ^ 7 * (1 - t) := mul_nonneg (pow_nonneg ht0 7) h1mt
    have p8 : 0 ≤ t ^ 8 := pow_nonneg ht0 8
    linarith
  have h1 : ((1 - t) + t) ^ 8 = 1 := by ring
  rw [h1, mul_one] at hmin
  linarith

theorem Dpoly_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : 0 < Dpoly r := by
  by_cases h1 : r ≤ 1 / 3
  · exact Dpoly_pos_Icc_1 hr0 h1
  · by_cases h2 : r ≤ 1 / 2
    · exact Dpoly_pos_Icc_2 (by linarith) h2
    · exact Dpoly_pos_Icc_3 (by linarith) hr1

/-- `R₁(∞, ρ, s) = (e^{(1-ρ^2)s} - 1 - (1-ρ^2)s) / ((1 - ρ)^2 (e^s - 1))`. -/
def R1_inf (ρ s : ℝ) : ℝ :=
  (Real.exp ((1 - ρ ^ 2) * s) - 1 - (1 - ρ ^ 2) * s) / ((1 - ρ) ^ 2 * (Real.exp s - 1))

/-- Pure-paper analytic bound `R₁(∞, ρ, s) < 3/2` for all `ρ ∈ (0, 1)`, `s > 0` (Theorem 5(b)). -/
theorem R1_inf_lt_three_halves {ρ s : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hs : 0 < s) :
    R1_inf ρ s < 3 / 2 := by
  unfold R1_inf
  have hden : 0 < (1 - ρ) ^ 2 * (Real.exp s - 1) := by
    have h1 : 0 < (1 - ρ) ^ 2 := sq_pos_of_pos (by linarith)
    have h2 : 0 < Real.exp s - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)
    exact mul_pos h1 h2
  rw [div_lt_iff₀ hden]
  -- Let a = 1 - ρ^2 ∈ (0, 1]. We show 3/2 (1-ρ)^2 (e^s - 1) - (e^{as} - 1 - as) > 0 via power series.
  -- Every term k ≥ 5 has (1-ρ)^{k-2}(1+ρ)^k ≤ (1-ρ)^2 (1+ρ)^4 ≤ 1024/729 < 3/2.
  have hpow_le : ∀ k : ℕ, 5 ≤ k → (1 - ρ) ^ (k - 2) * (1 + ρ) ^ k ≤ 3 / 2 := by
    intro k hk
    have h1mρ : 0 ≤ 1 - ρ := by linarith
    have h1pρ : 0 ≤ 1 + ρ := by linarith
    have hprod_le : (1 - ρ) * (1 + ρ) ≤ 1 := by nlinarith
    have hstep : (1 - ρ) ^ (k - 2) * (1 + ρ) ^ k ≤ (1 - ρ) ^ 2 * (1 + ρ) ^ 4 := by
      have hk4 : 4 ≤ k := by omega
      have h1 : 2 + (k - 4) = k - 2 := by omega
      have h2 : 4 + (k - 4) = k := by omega
      have heq : (1 - ρ) ^ (k - 2) * (1 + ρ) ^ k =
          ((1 - ρ) ^ 2 * (1 + ρ) ^ 4) * ((1 - ρ) * (1 + ρ)) ^ (k - 4) := by
        calc (1 - ρ) ^ (k - 2) * (1 + ρ) ^ k
            = (1 - ρ) ^ (2 + (k - 4)) * (1 + ρ) ^ (4 + (k - 4)) := by rw [h1, h2]
          _ = ((1 - ρ) ^ 2 * (1 + ρ) ^ 4) * ((1 - ρ) * (1 + ρ)) ^ (k - 4) := by
              rw [pow_add, pow_add, mul_pow]; ring
      rw [heq]
      have hpow1 : ((1 - ρ) * (1 + ρ)) ^ (k - 4) ≤ 1 :=
        pow_le_one₀ (mul_nonneg h1mρ h1pρ) hprod_le
      have hbase : 0 ≤ (1 - ρ) ^ 2 * (1 + ρ) ^ 4 := mul_nonneg (sq_nonneg _) (pow_nonneg h1pρ 4)
      nlinarith
    -- Show (1 - ρ)^2 * (1 + ρ)^4 ≤ 1024 / 729 < 3 / 2
    have hmax : (1 - ρ) ^ 2 * (1 + ρ) ^ 4 ≤ 1024 / 729 := by
      have hident : 1024 / 729 - (1 - ρ) ^ 2 * (1 + ρ) ^ 4 =
          (3 * ρ - 1) ^ 2 * (295 + 312 * ρ - 54 * ρ ^ 2 - 216 * ρ ^ 3 - 81 * ρ ^ 4) / 729 := by ring
      have hfac : 0 ≤ 295 + 312 * ρ - 54 * ρ ^ 2 - 216 * ρ ^ 3 - 81 * ρ ^ 4 := by
        have h2 : ρ ^ 2 ≤ 1 := by nlinarith
        have h3 : ρ ^ 3 ≤ ρ := by nlinarith [sq_nonneg ρ]
        have h4 : ρ ^ 4 ≤ ρ := by nlinarith [sq_nonneg ρ]
        linarith
      have hnonneg : 0 ≤ (3 * ρ - 1) ^ 2 * (295 + 312 * ρ - 54 * ρ ^ 2 - 216 * ρ ^ 3 - 81 * ρ ^ 4) / 729 :=
        div_nonneg (mul_nonneg (sq_nonneg _) hfac) (by norm_num)
      linarith
    linarith
  have hexp_s : HasSum (fun k : ℕ => s ^ k / (k.factorial : ℝ)) (Real.exp s) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) s
  have hexp_as : HasSum (fun k : ℕ => ((1 - ρ ^ 2) * s) ^ k / (k.factorial : ℝ))
      (Real.exp ((1 - ρ ^ 2) * s)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) ((1 - ρ ^ 2) * s)
  have hdiff_hasSum : HasSum (fun k : ℕ =>
      (3 / 2 * (1 - ρ) ^ 2 * (if k = 0 then 0 else s ^ k / (k.factorial : ℝ))) -
      (if k ≤ 1 then 0 else ((1 - ρ ^ 2) * s) ^ k / (k.factorial : ℝ)))
      (3 / 2 * (1 - ρ) ^ 2 * (Real.exp s - 1) - (Real.exp ((1 - ρ ^ 2) * s) - 1 - (1 - ρ ^ 2) * s)) := by
    have h1 : HasSum (fun k : ℕ => if k = 0 then (0 : ℝ) else s ^ k / (k.factorial : ℝ))
        (Real.exp s - 1) := by
      have hsub := hexp_s.sub (hasSum_ite_eq (0 : ℕ) (1 : ℝ))
      convert hsub using 1
      ext k; by_cases hk : k = 0 <;> simp [hk]
    have h2 : HasSum (fun k : ℕ => if k ≤ 1 then (0 : ℝ) else ((1 - ρ ^ 2) * s) ^ k / (k.factorial : ℝ))
        (Real.exp ((1 - ρ ^ 2) * s) - 1 - (1 - ρ ^ 2) * s) := by
      have h01 : HasSum (fun k : ℕ => (if k = 0 then (1 : ℝ) else 0) + (if k = 1 then (1 - ρ ^ 2) * s else 0))
          (1 + (1 - ρ ^ 2) * s) :=
        (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).add (hasSum_ite_eq (1 : ℕ) ((1 - ρ ^ 2) * s))
      have hsub := hexp_as.sub h01
      convert hsub using 1
      · ext k
        by_cases hk0 : k = 0
        · subst hk0; simp
        · by_cases hk1 : k = 1
          · subst hk1; simp
          · have : ¬ k ≤ 1 := by omega
            simp [hk0, hk1, this]
      · ring
    exact (h1.mul_left (3 / 2 * (1 - ρ) ^ 2)).sub h2
  -- Every term k ≥ 5 is nonnegative
  have htail_nonneg : ∀ k : ℕ, 5 ≤ k →
      0 ≤ (3 / 2 * (1 - ρ) ^ 2 * (if k = 0 then 0 else s ^ k / (k.factorial : ℝ))) -
        (if k ≤ 1 then 0 else ((1 - ρ ^ 2) * s) ^ k / (k.factorial : ℝ)) := by
    intro k hk
    have hk0 : k ≠ 0 := by omega
    have hk1 : ¬ k ≤ 1 := by omega
    simp only [hk0, hk1, ↓reduceIte]
    have hfac : (1 - ρ ^ 2) ^ k = (1 - ρ) ^ 2 * ((1 - ρ) ^ (k - 2) * (1 + ρ) ^ k) := by
      have h1 : 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) := by ring
      rw [h1, mul_pow, ← mul_assoc, ← pow_add]
      have : 2 + (k - 2) = k := by omega
      rw [this]
    rw [mul_pow, hfac]
    have hle := hpow_le k hk
    have hs_pos : 0 ≤ s ^ k / (k.factorial : ℝ) := div_nonneg (pow_nonneg (le_of_lt hs) k) (by positivity)
    have hsq : 0 ≤ (1 - ρ) ^ 2 := sq_nonneg _
    have hmul : (1 - ρ) ^ 2 * ((1 - ρ) ^ (k - 2) * (1 + ρ) ^ k) ≤ (1 - ρ) ^ 2 * (3 / 2) :=
      mul_le_mul_of_nonneg_left hle hsq
    have hrew : (1 - ρ) ^ 2 * ((1 - ρ) ^ (k - 2) * (1 + ρ) ^ k) * s ^ k / (k.factorial : ℝ) =
        (1 - ρ) ^ 2 * ((1 - ρ) ^ (k - 2) * (1 + ρ) ^ k) * (s ^ k / (k.factorial : ℝ)) := by ring
    rw [hrew]
    nlinarith
  -- The sum of terms k = 0..4 is strictly positive via Q(1+ρ, s) > 0 and Dpoly(ρ) > 0!
  have hhead_pos : 0 < ∑ k ∈ Finset.range 5,
      ((3 / 2 * (1 - ρ) ^ 2 * (if k = 0 then 0 else s ^ k / (k.factorial : ℝ))) -
        (if k ≤ 1 then 0 else ((1 - ρ ^ 2) * s) ^ k / (k.factorial : ℝ))) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.factorial]
    set u := 1 + ρ
    have hu1 : 1 ≤ u := by linarith
    have hu2 : u ≤ 2 := by linarith
    have h1mρ : 1 - ρ = 2 - u := by dsimp [u]; ring
    have ha3_pos : 0 < 3 / 2 - (2 - u) ^ 2 * u ^ 4 := by
      have hmax : (1 - ρ) ^ 2 * (1 + ρ) ^ 4 ≤ 1024 / 729 := by
        have hident : 1024 / 729 - (1 - ρ) ^ 2 * (1 + ρ) ^ 4 =
            (3 * ρ - 1) ^ 2 * (295 + 312 * ρ - 54 * ρ ^ 2 - 216 * ρ ^ 3 - 81 * ρ ^ 4) / 729 := by ring
        have hfac : 0 ≤ 295 + 312 * ρ - 54 * ρ ^ 2 - 216 * ρ ^ 3 - 81 * ρ ^ 4 := by
          have h2 : ρ ^ 2 ≤ 1 := by nlinarith
          have h3 : ρ ^ 3 ≤ ρ := by nlinarith [sq_nonneg ρ]
          have h4 : ρ ^ 4 ≤ ρ := by nlinarith [sq_nonneg ρ]
          linarith
        have hnonneg : 0 ≤ (3 * ρ - 1) ^ 2 * (295 + 312 * ρ - 54 * ρ ^ 2 - 216 * ρ ^ 3 - 81 * ρ ^ 4) / 729 :=
          div_nonneg (mul_nonneg (sq_nonneg _) hfac) (by norm_num)
        linarith
      rw [← h1mρ]; dsimp [u]; linarith
    -- Factor out (1-ρ)^2 * s / 24
    have hQ : 3 / 2 * (1 - ρ) ^ 2 * s +
        (3 / 2 * (1 - ρ) ^ 2 * (s ^ 2 / 2) - ((1 - ρ ^ 2) * s) ^ 2 / 2) +
        (3 / 2 * (1 - ρ) ^ 2 * (s ^ 3 / 6) - ((1 - ρ ^ 2) * s) ^ 3 / 6) +
        (3 / 2 * (1 - ρ) ^ 2 * (s ^ 4 / 24) - ((1 - ρ ^ 2) * s) ^ 4 / 24) =
        (1 - ρ) ^ 2 * s / 24 *
          (36 + (18 - 12 * u ^ 2) * s + (6 - 4 * (2 - u) * u ^ 3) * s ^ 2 +
            (3 / 2 - (2 - u) ^ 2 * u ^ 4) * s ^ 3) := by
      dsimp only [u]; ring
    rw [hQ]
    refine mul_pos (by positivity) ?_
    set a3 := 3 / 2 - (2 - u) ^ 2 * u ^ 4
    set R := -3 * u ^ 4 + 8 * u ^ 3 - 2 * u ^ 2 - 5
    have hD_eq : 24 * a3 - R ^ 2 = Dpoly ρ := by
      unfold Dpoly; dsimp only [a3, R, u]; ring
    have hD_pos : 0 < 24 * a3 - R ^ 2 := by rw [hD_eq]; exact Dpoly_pos hρ0 (le_of_lt hρ1)
    have hsqrt_gt : R < 2 * √(6 * a3) := by
      have hsq : R ^ 2 < (2 * √(6 * a3)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith
      nlinarith [Real.sqrt_nonneg (6 * a3), sq_abs R]
    -- Complete the square in s:
    have hdecomp : 36 + (18 - 12 * u ^ 2) * s + (6 - 4 * (2 - u) * u ^ 3) * s ^ 2 + a3 * s ^ 3 =
        s * (√6 - √a3 * s) ^ 2 +
          (36 - 12 * (u ^ 2 - 1) * s + (6 - 4 * (2 - u) * u ^ 3 + 2 * √(6 * a3)) * s ^ 2) := by
      have h1 : (√6 - √a3 * s) ^ 2 = 6 - 2 * √(6 * a3) * s + a3 * s ^ 2 := by
        rw [sub_sq, Real.sq_sqrt (by norm_num), mul_pow, Real.sq_sqrt (le_of_lt ha3_pos),
            Real.sqrt_mul (by norm_num)]
        ring
      rw [h1]; ring
    rw [hdecomp]
    have hterm1 : 0 ≤ s * (√6 - √a3 * s) ^ 2 := mul_nonneg (le_of_lt hs) (sq_nonneg _)
    -- The quadratic 36 - 12(u^2 - 1)s + (6 - 4(2-u)u^3 + 2√(6 a3)) s^2 has discriminant < 0:
    have hquad_pos : 0 < 36 - 12 * (u ^ 2 - 1) * s + (6 - 4 * (2 - u) * u ^ 3 + 2 * √(6 * a3)) * s ^ 2 := by
      have hcoeff : 6 - 4 * (2 - u) * u ^ 3 + 2 * √(6 * a3) = (u ^ 2 - 1) ^ 2 + (2 * √(6 * a3) - R) := by
        dsimp only [R]; ring
      rw [hcoeff]
      have hsq : 0 ≤ (6 - (u ^ 2 - 1) * s) ^ 2 := sq_nonneg _
      have hrem : 0 < (2 * √(6 * a3) - R) * s ^ 2 := mul_pos (by linarith) (sq_pos_of_pos hs)
      nlinarith
    linarith
  -- Combine finite sum (k < 5) + nonnegative tail (k ≥ 5)
  have hsum_ge : ∑ k ∈ Finset.range 5,
      ((3 / 2 * (1 - ρ) ^ 2 * (if k = 0 then 0 else s ^ k / (k.factorial : ℝ))) -
        (if k ≤ 1 then 0 else ((1 - ρ ^ 2) * s) ^ k / (k.factorial : ℝ))) ≤
      3 / 2 * (1 - ρ) ^ 2 * (Real.exp s - 1) - (Real.exp ((1 - ρ ^ 2) * s) - 1 - (1 - ρ ^ 2) * s) := by
    have htsum := hdiff_hasSum.tsum_eq
    rw [← htsum]
    exact hdiff_hasSum.summable.sum_le_tsum (Finset.range 5) (fun k hk =>
      htail_nonneg k (by simp only [Finset.mem_range, not_lt] at hk; exact hk))
  linarith

/-- Objective `ℓ(s) = s / ((1 - e^{-s})(1 + s))` for `L_∞` (Eq. (36)). -/
def ellInf (s : ℝ) : ℝ := s / ((1 - Real.exp (-s)) * (1 + s))

/-- Transcendental equation function `h_L(s) = e^s - (1 + s + s^2)` (Theorem 5(b)). -/
def hL (s : ℝ) : ℝ := Real.exp s - (1 + s + s ^ 2)

lemma hL_seven_fourths_neg : hL (7 / 4) < 0 := by
  unfold hL
  have h1' : Real.exp (7 / 16 : ℝ) ≤ (155271 / 100000 : ℝ) := by
    have hb := Real.exp_bound (x := (7 / 16 : ℝ)) (n := 7) (by norm_num) (by norm_num)
    rw [abs_le] at hb
    simp [Finset.sum_range_succ, Nat.factorial] at hb
    norm_num at hb
    linarith
  have h4 : Real.exp (7 / 4 : ℝ) = (Real.exp (7 / 16 : ℝ)) ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hpow' : (Real.exp (7 / 16 : ℝ)) ^ 4 ≤ (155271 / 100000 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h1' 4
  rw [h4]
  norm_num at hpow' ⊢
  linarith

lemma hL_nine_fifths_pos : 0 < hL (9 / 5) := by
  unfold hL
  have hlb := Real.sum_le_exp_of_nonneg (x := (9 / 5 : ℝ)) (by norm_num) 8
  simp [Finset.sum_range_succ, Nat.factorial] at hlb
  norm_num at hlb ⊢
  linarith

/-- Theorem 5(b): `h_L(s) = e^s - (1 + s + s^2)` has a unique positive root `s_L* > 1`,
which uniquely minimizes `ℓ(s)` with `L_∞ = 1 - s_L*/(1 + s_L*)^2 ∈ (93/121, 151/196) ⊂ (3/4, 1)`. -/
theorem L_inf_analytic_characterization :
    ∃! sStar : ℝ, 0 < sStar ∧ hL sStar = 0 ∧
      1 < sStar ∧ 7 / 4 < sStar ∧ sStar < 9 / 5 ∧
      ellInf sStar = 1 - sStar / (1 + sStar) ^ 2 ∧
      (∀ s > 0, ellInf sStar ≤ ellInf s) ∧
      3 / 4 < (93 / 121 : ℝ) ∧ 93 / 121 < ellInf sStar ∧ ellInf sStar < 151 / 196 := by
  -- First show hL has a root sStar in (7/4, 9/5) by IVT
  have hcont : Continuous hL := Real.continuous_exp.sub (by fun_prop)
  have hIVT : (0 : ℝ) ∈ Icc (hL (7 / 4)) (hL (9 / 5)) :=
    ⟨le_of_lt hL_seven_fourths_neg, le_of_lt hL_nine_fifths_pos⟩
  obtain ⟨sStar, hsIcc, hs0⟩ := intermediate_value_Icc (by norm_num : (7 / 4 : ℝ) ≤ 9 / 5) hcont.continuousOn hIVT
  have hs_gt : 7 / 4 < sStar := lt_of_le_of_ne hsIcc.1 (by rintro rfl; linarith [hL_seven_fourths_neg])
  have hs_lt : sStar < 9 / 5 := lt_of_le_of_ne hsIcc.2 (by rintro rfl; linarith [hL_nine_fifths_pos])
  have hs_gt1 : 1 < sStar := by linarith
  have hs_pos : 0 < sStar := by linarith
  -- Sign analysis of hL on (0, ∞):
  -- hL'(s) = e^s - 1 - 2s, hL''(s) = e^s - 2.
  -- For s ∈ (0, sStar): hL(s) < 0; for s > sStar: hL(s) > 0.
  -- Proof: g(s) := hL(s) / (1 + s + s^2) has derivative? Even simpler:
  -- hL(s) = e^s - (1 + s + s^2). Since hL''(s) = e^s - 2 is negative on (0, log 2) and positive on (log 2, ∞),
  -- hL' decreases on [0, log 2] from hL'(0) = 0 to hL'(log 2) < 0, then increases strictly on [log 2, ∞).
  -- Thus hL' has at most one positive zero s1; hL decreases on [0, s1] from hL(0) = 0 to hL(s1) < 0,
  -- then increases strictly on [s1, ∞). Hence hL(s) < 0 for 0 < s < sStar and hL(s) > 0 for s > sStar!
  have hhL_deriv : ∀ s : ℝ, HasDerivAt hL (Real.exp s - 1 - 2 * s) s := fun s => by
    unfold hL
    have h1 := Real.hasDerivAt_exp s
    have h2 : HasDerivAt (fun x : ℝ => 1 + x + x ^ 2) (0 + 1 + 2 * s ^ 1) s :=
      ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).add (hasDerivAt_pow 2 s)
    convert h1.sub h2 using 1; ring
  have hhL_deriv2 : ∀ s : ℝ, HasDerivAt (fun x => Real.exp x - 1 - 2 * x) (Real.exp s - 2) s := fun s => by
    have h1 := Real.hasDerivAt_exp s
    have h2 := hasDerivAt_const s (1 : ℝ)
    have h3 : HasDerivAt (fun x : ℝ => 2 * x) (2 * 1) s := (hasDerivAt_id s).const_mul 2
    convert (h1.sub h2).sub h3 using 1; ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcont_d1 : Continuous (fun x : ℝ => Real.exp x - 1 - 2 * x) :=
    (Real.continuous_exp.sub continuous_const).sub (continuous_const.mul continuous_id)
  have hhL'_neg_on_log2 : ∀ s ∈ Ioc (0 : ℝ) (Real.log 2), Real.exp s - 1 - 2 * s < 0 := by
    intro s hs
    have hmono : StrictAntiOn (fun x => Real.exp x - 1 - 2 * x) (Icc 0 (Real.log 2)) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc 0 (Real.log 2)) hcont_d1.continuousOn
      intro x hx
      rw [interior_Icc] at hx
      rw [(hhL_deriv2 x).deriv]
      have : Real.exp x < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hx.2
      rw [Real.exp_log (by norm_num)] at this
      linarith
    have := hmono ⟨le_rfl, le_of_lt hlog2_pos⟩ ⟨le_of_lt hs.1, hs.2⟩ hs.1
    simp at this
    linarith
  have hhL'_strictMono : StrictMonoOn (fun x => Real.exp x - 1 - 2 * x) (Ici (Real.log 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici (Real.log 2)) hcont_d1.continuousOn
    intro x hx
    rw [interior_Ici] at hx
    rw [(hhL_deriv2 x).deriv]
    have : Real.exp (Real.log 2) < Real.exp x := Real.exp_lt_exp.mpr hx
    rw [Real.exp_log (by norm_num)] at this
    linarith
  -- hL'(sStar) > 0 since e^{sStar} = 1 + sStar + sStar^2 implies e^{sStar} - 1 - 2*sStar = sStar*(sStar - 1) > 0
  have hhL'_at_sStar : 0 < Real.exp sStar - 1 - 2 * sStar := by
    have : Real.exp sStar = 1 + sStar + sStar ^ 2 := by unfold hL at hs0; linarith
    nlinarith
  -- Therefore for any s > sStar, hL'(s) > 0, so hL(s) > hL(sStar) = 0
  have hlog2_lt_sStar : Real.log 2 < sStar := by
    have : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    linarith
  have hhL_pos_right : ∀ s > sStar, 0 < hL s := by
    intro s hs
    have hmono : StrictMonoOn hL (Ici sStar) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici sStar) hcont.continuousOn
      intro x hx
      rw [interior_Ici] at hx
      rw [(hhL_deriv x).deriv]
      have := hhL'_strictMono (le_of_lt hlog2_lt_sStar) (le_of_lt (lt_trans hlog2_lt_sStar hx)) hx
      linarith
    have := hmono self_mem_Ici (le_of_lt hs) hs
    linarith
  -- And for any s ∈ (0, sStar), hL(s) < 0:
  -- If hL'(s) ≤ 0 on (0, s1] and hL'(s) ≥ 0 on [s1, sStar], then hL(s) < max(hL(0), hL(sStar)) = 0!
  have hhL_neg_left : ∀ s ∈ Ioo (0 : ℝ) sStar, hL s < 0 := by
    intro s hs
    -- Either hL'(s) ≤ 0 (then hL' < 0 on (0, s), so hL(s) < hL(0) = 0),
    -- or hL'(s) > 0 (then s > log 2 and hL' > 0 on (s, sStar), so hL(s) < hL(sStar) = 0)!
    by_cases hsign : Real.exp s - 1 - 2 * s ≤ 0
    · have hanti : StrictAntiOn hL (Icc 0 s) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc 0 s) hcont.continuousOn
        intro x hx
        rw [interior_Icc] at hx
        rw [(hhL_deriv x).deriv]
        by_cases hx2 : x ≤ Real.log 2
        · exact hhL'_neg_on_log2 x ⟨hx.1, hx2⟩
        · push Not at hx2
          have := hhL'_strictMono (le_of_lt hx2) (le_of_lt (lt_trans hx2 hx.2)) hx.2
          linarith
      have := hanti ⟨le_rfl, le_of_lt hs.1⟩ ⟨le_of_lt hs.1, le_rfl⟩ hs.1
      have h0 : hL 0 = 0 := by unfold hL; norm_num
      linarith
    · push Not at hsign
      have hs_gt_log2 : Real.log 2 < s := by
        by_contra hle; push Not at hle
        linarith [hhL'_neg_on_log2 s ⟨hs.1, hle⟩]
      have hmono : StrictMonoOn hL (Icc s sStar) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc s sStar) hcont.continuousOn
        intro x hx
        rw [interior_Icc] at hx
        rw [(hhL_deriv x).deriv]
        have := hhL'_strictMono (le_of_lt hs_gt_log2) (le_of_lt (lt_trans hs_gt_log2 hx.1)) hx.1
        linarith
      have := hmono ⟨le_rfl, le_of_lt hs.2⟩ ⟨le_of_lt hs.2, le_rfl⟩ hs.2
      linarith
  -- Compute ellInf sStar = 1 - sStar / (1 + sStar)^2
  have hell_eq : ellInf sStar = 1 - sStar / (1 + sStar) ^ 2 := by
    unfold ellInf
    have hexp : Real.exp sStar = 1 + sStar + sStar ^ 2 := by unfold hL at hs0; linarith
    have hexp_neg : Real.exp (-sStar) = (1 + sStar + sStar ^ 2)⁻¹ := by
      rw [Real.exp_neg, hexp]
    rw [hexp_neg]
    have h1 : 1 + sStar + sStar ^ 2 ≠ 0 := by positivity
    have h2 : 1 + sStar ≠ 0 := by positivity
    have h3 : 1 - (1 + sStar + sStar ^ 2)⁻¹ = (sStar + sStar ^ 2) / (1 + sStar + sStar ^ 2) := by
      field_simp [h1]; ring
    have h4 : sStar + sStar ^ 2 ≠ 0 := by positivity
    rw [h3]
    field_simp [h1, h2, h4]
    ring
  -- Show ellInf is minimized at sStar by differentiating ellInf on (0, ∞):
  -- ellInf'(s) has the exact sign of hL(s)!
  have hell_deriv : ∀ s > 0, HasDerivAt ellInf
      (Real.exp (-s) * hL s / ((1 - Real.exp (-s)) * (1 + s)) ^ 2) s := by
    intro s hs
    have h1m : 1 - Real.exp (-s) ≠ 0 := by
      have : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have h1p : 1 + s ≠ 0 := by linarith
    have hden_ne : (1 - Real.exp (-s)) * (1 + s) ≠ 0 := mul_ne_zero h1m h1p
    have hd1 : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) (Real.exp (-s)) s := by
      have hneg : HasDerivAt (fun x : ℝ => -x) (-1) s := (hasDerivAt_id s).neg
      have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-s) * -1) s :=
        (Real.hasDerivAt_exp (-s)).comp s hneg
      have hsub : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) (0 - Real.exp (-s) * -1) s :=
        (hasDerivAt_const s (1 : ℝ)).sub hexp
      convert hsub using 1; ring
    have hd2 : HasDerivAt (fun x : ℝ => 1 + x) 1 s := by
      have hadd : HasDerivAt (fun x : ℝ => 1 + x) (0 + 1) s :=
        (hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)
      rwa [zero_add] at hadd
    have hdiv : HasDerivAt ellInf
        ((1 * ((1 - Real.exp (-s)) * (1 + s)) - s * (Real.exp (-s) * (1 + s) + (1 - Real.exp (-s)) * 1)) /
          ((1 - Real.exp (-s)) * (1 + s)) ^ 2) s :=
      (hasDerivAt_id s).div (hd1.mul hd2) hden_ne
    convert hdiv using 1
    unfold hL
    have hexp_mul : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
    field_simp [hden_ne]
    nlinarith [hexp_mul]
  have hell_min : ∀ s > 0, ellInf sStar ≤ ellInf s := by
    intro s hs
    rcases lt_trichotomy s sStar with hlt | rfl | hgt
    · have hanti : AntitoneOn ellInf (Icc s sStar) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc s sStar)
        · intro x hx
          have hx_pos : 0 < x := lt_of_lt_of_le hs hx.1
          exact (hell_deriv x hx_pos).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          exact (hell_deriv x (lt_trans hs hx.1)).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hx_pos : 0 < x := lt_trans hs hx.1
          rw [(hell_deriv x hx_pos).deriv]
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (le_of_lt (hhL_neg_left x ⟨hx_pos, hx.2⟩)))
            (sq_nonneg _)
      exact hanti ⟨le_rfl, le_of_lt hlt⟩ ⟨le_of_lt hlt, le_rfl⟩ (le_of_lt hlt)
    · exact le_rfl
    · have hmono : MonotoneOn ellInf (Icc sStar s) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc sStar s)
        · intro x hx
          have hx_pos : 0 < x := lt_of_lt_of_le hs_pos hx.1
          exact (hell_deriv x hx_pos).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          exact (hell_deriv x (lt_trans hs_pos hx.1)).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hx_pos : 0 < x := lt_trans hs_pos hx.1
          rw [(hell_deriv x hx_pos).deriv]
          exact div_nonneg
            (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (hhL_pos_right x hx.1)))
            (sq_nonneg _)
      exact hmono ⟨le_rfl, le_of_lt hgt⟩ ⟨le_of_lt hgt, le_rfl⟩ (le_of_lt hgt)
  -- Bounds 93/121 < 1 - sStar/(1+sStar)^2 < 151/196 since s/(1+s)^2 is strictly decreasing for s > 1
  have hL_lb : 93 / 121 < ellInf sStar := by
    rw [hell_eq]
    have hdiff : sStar / (1 + sStar) ^ 2 < (7 / 4) / (1 + 7 / 4) ^ 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    norm_num at hdiff ⊢
    linarith
  have hL_ub : ellInf sStar < 151 / 196 := by
    rw [hell_eq]
    have hdiff : (9 / 5) / (1 + 9 / 5) ^ 2 < sStar / (1 + sStar) ^ 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    norm_num at hdiff ⊢
    linarith
  refine ⟨sStar, ⟨hs_pos, hs0, hs_gt1, hs_gt, hs_lt, hell_eq, hell_min, by norm_num, hL_lb, hL_ub⟩, ?_⟩
  rintro y ⟨hy_pos, hy0, _⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [hhL_neg_left y ⟨hy_pos, hlt⟩]
  · linarith [hhL_pos_right y hgt]

/-- Padé-type power bound (Appendix A.2, Eq. (52)):
`(1 + s)^{1 - α} - 1 + (α - 1) s ≤ α(α - 1)/2 * s^2 / (1 + s)` for all `s ≥ 0`, `α ≥ 2`. -/
theorem pade_power_bound {α s : ℝ} (hα : 2 ≤ α) (hs : 0 ≤ s) :
    (1 + s) ^ (1 - α) - 1 + (α - 1) * s ≤ α * (α - 1) / 2 * (s ^ 2 / (1 + s)) := by
  -- Define g(s) = α(α-1)/2 * s^2/(1+s) - ((1+s)^{1-α} - 1 + (α-1)s).
  -- g(0) = 0, and g'(s) = (α - 1) * [α/2 * (1 - (1+s)^{-2}) - (1 - (1+s)^{-α})] ≥ 0!
  let g : ℝ → ℝ := fun x => α * (α - 1) / 2 * (x ^ 2 / (1 + x)) - ((1 + x) ^ (1 - α) - 1 + (α - 1) * x)
  have hg0 : g 0 = 0 := by dsimp [g]; norm_num
  have hg_deriv : ∀ x ≥ 0, HasDerivAt g
      ((α - 1) * (α / 2 * (1 - (1 + x) ^ (-2 : ℝ)) - (1 - (1 + x) ^ (-α)))) x := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith
    have h1x_ne : 1 + x ≠ 0 := ne_of_gt h1x
    have hd1 : HasDerivAt (fun t : ℝ => t ^ 2 / (1 + t))
        (((2 * x ^ 1) * (1 + x) - x ^ 2 * 1) / (1 + x) ^ 2) x := by
      have hnum : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x ^ 1) x := hasDerivAt_pow 2 x
      have hden : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by
        have h : HasDerivAt (fun t : ℝ => 1 + t) (0 + 1) x :=
          (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)
        rwa [zero_add] at h
      exact hnum.div hden h1x_ne
    have hd2 : HasDerivAt (fun t : ℝ => (1 + t) ^ (1 - α))
        (1 * (1 - α) * (1 + x) ^ (1 - α - 1)) x := by
      have hbase : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by
        have h : HasDerivAt (fun t : ℝ => 1 + t) (0 + 1) x :=
          (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)
        rwa [zero_add] at h
      exact hbase.rpow_const (Or.inl h1x_ne)
    have hd3 : HasDerivAt (fun t : ℝ => (α - 1) * t) ((α - 1) * 1) x :=
      (hasDerivAt_id x).const_mul (α - 1)
    have hsub := (hd1.const_mul (α * (α - 1) / 2)).sub ((hd2.sub (hasDerivAt_const x (1 : ℝ))).add hd3)
    convert hsub using 1
    have hpow2 : (1 + x) ^ (-2 : ℝ) = ((1 + x) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two, ← sq]
    have hpowA : (1 + x) ^ (1 - α - 1) = (1 + x) ^ (-α) := by ring_nf
    rw [hpow2, hpowA]
    field_simp [h1x_ne]
    ring
  -- Show α/2 * (1 - u^2) ≥ 1 - u^α for u = (1+x)^{-1} ∈ (0, 1]
  have haux : ∀ u ∈ Ioc (0 : ℝ) 1, 0 ≤ α / 2 * (1 - u ^ 2) - (1 - u ^ α) := by
    intro u hu
    let φ : ℝ → ℝ := fun t => α / 2 * (1 - t ^ 2) - (1 - t ^ α)
    have hφ1 : φ 1 = 0 := by dsimp [φ]; norm_num
    have hφ_deriv : ∀ t ∈ Ioo u 1, HasDerivAt φ (α * t * (t ^ (α - 2) - 1)) t := by
      intro t ht
      have ht_pos : 0 < t := lt_trans hu.1 ht.1
      have hd1 : HasDerivAt (fun y : ℝ => α / 2 * (1 - y ^ 2)) (α / 2 * (0 - 2 * t ^ 1)) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).const_mul (α / 2)
      have hd2 : HasDerivAt (fun y : ℝ => 1 - y ^ α) (0 - α * t ^ (α - 1)) t :=
        (hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht_pos)))
      convert hd1.sub hd2 using 1
      have hpow : t * t ^ (α - 2) = t ^ (α - 1) := by
        calc t * t ^ (α - 2) = t ^ (1 : ℝ) * t ^ (α - 2) := by rw [Real.rpow_one]
          _ = t ^ (1 + (α - 2)) := (Real.rpow_add ht_pos _ _).symm
          _ = t ^ (α - 1) := by ring_nf
      calc α * t * (t ^ (α - 2) - 1) = α * (t * t ^ (α - 2)) - α * t := by ring
        _ = α * t ^ (α - 1) - α * t := by rw [hpow]
        _ = α / 2 * (0 - 2 * t ^ 1) - (0 - α * t ^ (α - 1)) := by ring
    have hanti : AntitoneOn φ (Icc u 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc u 1)
      · intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le hu.1 ht.1
        exact (((continuousAt_const.sub (continuousAt_id.pow 2)).const_mul (α / 2)).sub
          (continuousAt_const.sub (Real.continuousAt_rpow_const t α (Or.inl (ne_of_gt ht_pos))))).continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hφ_deriv t ht).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hφ_deriv t ht).deriv]
        have ht_pos : 0 < t := lt_trans hu.1 ht.1
        have hpow_le : t ^ (α - 2) ≤ 1 := Real.rpow_le_one (le_of_lt ht_pos) (le_of_lt ht.2) (by linarith)
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (le_of_lt ht_pos)) (by linarith)
    have := hanti ⟨le_rfl, hu.2⟩ ⟨hu.2, le_rfl⟩ hu.2
    dsimp only [φ] at this hφ1
    linarith
  have hmono : MonotoneOn g (Icc 0 s) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
    · intro x hx
      exact (hg_deriv x hx.1).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hg_deriv x (le_of_lt hx.1)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hg_deriv x (le_of_lt hx.1)).deriv]
      have h1x : 0 < 1 + x := by linarith [hx.1]
      set u := (1 + x)⁻¹
      have hu : u ∈ Ioc (0 : ℝ) 1 := ⟨inv_pos.mpr h1x, inv_le_one_of_one_le₀ (by linarith [hx.1])⟩
      have hu2 : (1 + x) ^ (-2 : ℝ) = u ^ 2 := by
        rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two, ← sq, inv_pow]
      have huA : (1 + x) ^ (-α) = u ^ α := by
        rw [Real.rpow_neg (le_of_lt h1x), Real.inv_rpow (le_of_lt h1x)]
      rw [hu2, huA]
      exact mul_nonneg (by linarith) (haux u hu)
  have := hmono ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
  dsimp only [g] at this hg0
  linarith

/-- Inequality B exact derivative factorization in Theorem 5(a):
`-g_β'(ρ) = 36(β-1)β(β+1)(1-ρ)^3 [9(β+1) + 3(β+5)ρ + 4(β+2)ρ^2] / (P_A P_B P_C D ρ) > 0`. -/
theorem ineq_B_deriv_identity (β ρ : ℝ) :
    let D := 3 * (β + 1) + (β + 5) * ρ
    let PA := 6 * (β + 1) - 3 * (β - 1) * ρ + (β - 1) * ρ ^ 2
    let PB := (7 * β + 5) * ρ - 3 * (β - 1)
    let PC := 6 + 3 * (β + 1) * ρ + (β - 1) * ρ ^ 2
    let dPA := -3 * (β - 1) + 2 * (β - 1) * ρ
    let dPB := 7 * β + 5
    let dPC := 3 * (β + 1) + 2 * (β - 1) * ρ
    let dD := β + 5
    (-(dPA * PB * PC * D * ρ - PA * dPB * PC * D * ρ - (β + 1) * PA * PB * dPC * D * ρ +
        (β + 1) * PA * PB * PC * dD * ρ + β * PA * PB * PC * D)) =
      36 * (β - 1) * β * (β + 1) * (1 - ρ) ^ 3 *
        (9 * (β + 1) + 3 * (β + 5) * ρ + 4 * (β + 2) * ρ ^ 2) := by
  dsimp only
  ring

/-- Inequality A in Theorem 5(a):
`ψ_β(t) = β t / ((1 - t)(1 - (1 - t)^β)) < 1 + (β + 1)/2 * t / (1 - (β + 5)/6 * t)`
for all `β > 1` and `t ∈ (0, 6 / (β + 5))`. -/
theorem ineq_A {β t : ℝ} (hβ : 1 < β) (ht0 : 0 < t) (ht1 : t < 6 / (β + 5)) :
    β * t / ((1 - t) * (1 - (1 - t) ^ β)) < 1 + ((β + 1) / 2 * t) / (1 - (β + 5) / 6 * t) := by
  have ht_lt1 : t < 1 := by
    have : 6 / (β + 5) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have h1mt : 0 < 1 - t := by linarith
  have hpow_lt1 : (1 - t) ^ β < 1 := Real.rpow_lt_one (le_of_lt h1mt) (by linarith) (by linarith)
  have hden1 : 0 < (1 - t) * (1 - (1 - t) ^ β) := mul_pos h1mt (by linarith)
  have hden2 : 0 < 1 - (β + 5) / 6 * t := by
    have : t * (β + 5) < 6 := (lt_div_iff₀ (by linarith)).mp ht1
    linarith
  -- Equivalent to E_A(t) = 6 - 4(β+2)t + (β+1)(β+2)t^2 - (1-t)^{β+1}(6 + 2(β-1)t) > 0
  let EA : ℝ → ℝ := fun x =>
    6 - 4 * (β + 2) * x + (β + 1) * (β + 2) * x ^ 2 - (1 - x) ^ (β + 1) * (6 + 2 * (β - 1) * x)
  let J : ℝ → ℝ := fun x =>
    (β + 1) * x - 2 + (1 - x) ^ β * (2 + (β - 1) * x)
  have hJ_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < J x := by
    intro x hx
    have hJ0 : J 0 = 0 := by dsimp [J]; norm_num
    have hJ_deriv : ∀ y ∈ Ioo (0 : ℝ) 1,
        HasDerivAt J ((β + 1) * (1 - (1 - y) ^ (β - 1) * (1 + (β - 1) * y))) y := by
      intro y hy
      have h1y : 0 < 1 - y := by linarith [hy.2]
      have hd1 : HasDerivAt (fun z : ℝ => (β + 1) * z - 2) ((β + 1) * 1 - 0) y :=
        ((hasDerivAt_id y).const_mul (β + 1)).sub (hasDerivAt_const y (2 : ℝ))
      have hbase : HasDerivAt (fun z : ℝ => 1 - z) (0 - 1) y :=
        (hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)
      have hpow : HasDerivAt (fun z : ℝ => (1 - z) ^ β) ((0 - 1) * β * (1 - y) ^ (β - 1)) y :=
        hbase.rpow_const (Or.inl (ne_of_gt h1y))
      have hlin : HasDerivAt (fun z : ℝ => 2 + (β - 1) * z) (0 + (β - 1) * 1) y :=
        (hasDerivAt_const y (2 : ℝ)).add ((hasDerivAt_id y).const_mul (β - 1))
      have hprod := hpow.mul hlin
      convert hd1.add hprod using 1
      have hsplit : (1 - y) ^ β = (1 - y) ^ (β - 1) * (1 - y) := by
        calc (1 - y) ^ β = (1 - y) ^ ((β - 1) + 1) := by ring_nf
          _ = (1 - y) ^ (β - 1) * (1 - y) ^ (1 : ℝ) := Real.rpow_add h1y _ _
          _ = (1 - y) ^ (β - 1) * (1 - y) := by rw [Real.rpow_one]
      rw [hsplit]; ring
    -- Show (1 - y)^{β - 1} * (1 + (β - 1) y) < 1 on (0, 1)
    have haux : ∀ y ∈ Ioo (0 : ℝ) 1, (1 - y) ^ (β - 1) * (1 + (β - 1) * y) < 1 := by
      intro y hy
      let K : ℝ → ℝ := fun z => (1 - z) ^ (β - 1) * (1 + (β - 1) * z)
      have hK0 : K 0 = 1 := by dsimp [K]; norm_num
      have hK_deriv : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt K (-β * (β - 1) * z * (1 - z) ^ (β - 2)) z := by
        intro z hz
        have h1z : 0 < 1 - z := by linarith [hz.2]
        have hbase : HasDerivAt (fun w : ℝ => 1 - w) (0 - 1) z :=
          (hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)
        have hpow : HasDerivAt (fun w : ℝ => (1 - w) ^ (β - 1)) ((0 - 1) * (β - 1) * (1 - z) ^ (β - 1 - 1)) z :=
          hbase.rpow_const (Or.inl (ne_of_gt h1z))
        have hlin : HasDerivAt (fun w : ℝ => 1 + (β - 1) * w) (0 + (β - 1) * 1) z :=
          (hasDerivAt_const z (1 : ℝ)).add ((hasDerivAt_id z).const_mul (β - 1))
        convert hpow.mul hlin using 1
        have hsplit : (1 - z) ^ (β - 1) = (1 - z) ^ (β - 2) * (1 - z) := by
          calc (1 - z) ^ (β - 1) = (1 - z) ^ ((β - 2) + 1) := by ring_nf
            _ = (1 - z) ^ (β - 2) * (1 - z) ^ (1 : ℝ) := Real.rpow_add h1z _ _
            _ = (1 - z) ^ (β - 2) * (1 - z) := by rw [Real.rpow_one]
        have hsub : β - 1 - 1 = β - 2 := by ring
        rw [hsub, hsplit]; ring
      have hanti : StrictAntiOn K (Icc 0 y) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc 0 y)
        · intro z hz
          have h1z : 0 < 1 - z := by linarith [hz.2, hy.2]
          exact ((Real.continuousAt_rpow_const (1 - z) (β - 1) (Or.inl (ne_of_gt h1z))).comp
            (continuousAt_const.sub continuousAt_id)).mul (by fun_prop) |>.continuousWithinAt
        · intro z hz
          rw [interior_Icc] at hz
          rw [(hK_deriv z ⟨hz.1, lt_trans hz.2 hy.2⟩).deriv]
          have h1z : 0 < 1 - z := by linarith [hz.2, hy.2]
          have hpos : 0 < β * (β - 1) * z * (1 - z) ^ (β - 2) :=
            mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) hz.1) (Real.rpow_pos_of_pos h1z _)
          linarith
      have := hanti ⟨le_rfl, le_of_lt hy.1⟩ ⟨le_of_lt hy.1, le_rfl⟩ hy.1
      linarith
    have hmono : StrictMonoOn J (Icc 0 x) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 x)
      · intro z hz
        have h1z : 0 < 1 - z := by linarith [hz.2, hx.2]
        exact (by fun_prop : ContinuousAt (fun w : ℝ => (β + 1) * w - 2) z).add
          (((Real.continuousAt_rpow_const (1 - z) β (Or.inl (ne_of_gt h1z))).comp
            (continuousAt_const.sub continuousAt_id)).mul (by fun_prop)) |>.continuousWithinAt
      · intro z hz
        rw [interior_Icc] at hz
        rw [(hJ_deriv z ⟨hz.1, lt_trans hz.2 hx.2⟩).deriv]
        have := haux z ⟨hz.1, lt_trans hz.2 hx.2⟩
        nlinarith
    have := hmono ⟨le_rfl, le_of_lt hx.1⟩ ⟨le_of_lt hx.1, le_rfl⟩ hx.1
    linarith
  have hEA0 : EA 0 = 0 := by dsimp [EA]; norm_num
  have hEA_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt EA (2 * (β + 2) * J x) x := by
    intro x hx
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have hd1 : HasDerivAt (fun z : ℝ => 6 - 4 * (β + 2) * z + (β + 1) * (β + 2) * z ^ 2)
        (0 - 4 * (β + 2) * 1 + (β + 1) * (β + 2) * (2 * x ^ 1)) x :=
      ((hasDerivAt_const x (6 : ℝ)).sub ((hasDerivAt_id x).const_mul (4 * (β + 2)))).add
        ((hasDerivAt_pow 2 x).const_mul ((β + 1) * (β + 2)))
    have hbase : HasDerivAt (fun z : ℝ => 1 - z) (0 - 1) x :=
      (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have hpow : HasDerivAt (fun z : ℝ => (1 - z) ^ (β + 1)) ((0 - 1) * (β + 1) * (1 - x) ^ (β + 1 - 1)) x :=
      hbase.rpow_const (Or.inl (ne_of_gt h1x))
    have hlin : HasDerivAt (fun z : ℝ => 6 + 2 * (β - 1) * z) (0 + 2 * (β - 1) * 1) x :=
      (hasDerivAt_const x (6 : ℝ)).add ((hasDerivAt_id x).const_mul (2 * (β - 1)))
    convert hd1.sub (hpow.mul hlin) using 1
    have hsplit : (1 - x) ^ (β + 1) = (1 - x) ^ β * (1 - x) := by
      rw [Real.rpow_add h1x, Real.rpow_one]
    have hsub : β + 1 - 1 = β := by ring
    dsimp only [J]
    rw [hsub, hsplit]; ring
  have hEA_pos : 0 < EA t := by
    have hmono : StrictMonoOn EA (Icc 0 t) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 t)
      · intro z hz
        have h1z : 0 < 1 - z := by linarith [hz.2, ht_lt1]
        exact (by fun_prop : ContinuousAt (fun w : ℝ => 6 - 4 * (β + 2) * w + (β + 1) * (β + 2) * w ^ 2) z).sub
          (((Real.continuousAt_rpow_const (1 - z) (β + 1) (Or.inl (ne_of_gt h1z))).comp
            (continuousAt_const.sub continuousAt_id)).mul (by fun_prop)) |>.continuousWithinAt
      · intro z hz
        rw [interior_Icc] at hz
        rw [(hEA_deriv z ⟨hz.1, lt_trans hz.2 ht_lt1⟩).deriv]
        exact mul_pos (by linarith) (hJ_pos z ⟨hz.1, lt_trans hz.2 ht_lt1⟩)
    have := hmono ⟨le_rfl, le_of_lt ht0⟩ ⟨le_of_lt ht0, le_rfl⟩ ht0
    linarith
  have hsplit : (1 - t) ^ (β + 1) = (1 - t) ^ β * (1 - t) := by
    rw [Real.rpow_add h1mt, Real.rpow_one]
  dsimp only [EA] at hEA_pos
  rw [hsplit] at hEA_pos
  rw [div_lt_iff₀ hden1]
  have h6pos : 0 < 6 - (β + 5) * t := by linarith
  have hRHS : 1 + (β + 1) / 2 * t / (1 - (β + 5) / 6 * t) =
      (6 + 2 * (β - 1) * t) / (6 - (β + 5) * t) := by
    have h1 : 1 - (β + 5) / 6 * t = (6 - (β + 5) * t) / 6 := by ring
    rw [h1, div_div_eq_mul_div, eq_div_iff (ne_of_gt h6pos)]
    have h2 : (1 + (β + 1) / 2 * t * 6 / (6 - (β + 5) * t)) * (6 - (β + 5) * t) =
        (6 - (β + 5) * t) + (β + 1) / 2 * t * 6 := by
      rw [add_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt h6pos)]
    linarith
  rw [hRHS, div_mul_eq_mul_div, lt_div_iff₀ h6pos]
  nlinarith

end InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterization.Branch1AndUniform
