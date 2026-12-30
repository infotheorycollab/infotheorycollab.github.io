import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.Theorem2Final

/-! Simultaneous injective-projection thresholds with overlapping alphabets. -/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

/-- Quantitative overlapping-alphabet upper-bound tail for a single `(n, k)` (Eq. (13) of `main.tex`):
    For `δ > 0`, `m = ⌈(1 + δ) 2 k ln n / λ_k⌉`, if `k ln(k m) + (λ_k / (2 k)) (1 + k C(k, 2)) ≤ (δ / 2) ln n`,
    then `P[A_k(T_n) ≥ m] ≤ (k m) * exp(-(δ / 2) m ln n)`. -/
theorem overlapping_upper_quantitative {n k m : ℕ} {δ : ℝ}
    (hn : 2 ≤ n) (hk : 2 ≤ k) (hm : 1 ≤ m) (hδ : 0 < δ)
    (hm_ge : (1 + δ) * (2 * (k : ℝ) * Real.log (n : ℝ) / lambdaK k) ≤ (m : ℝ))
    (herr : (k : ℝ) * Real.log ((k * m : ℕ) : ℝ) +
      (lambdaK k / (2 * (k : ℝ))) * (1 + (k : ℝ) * (k.choose 2 : ℝ)) ≤ (δ / 2) * Real.log (n : ℝ)) :
    randomTournamentProb n (fun ori => m ≤ injectiveSpernerMax (tournamentOfBits n ori) k) ≤
      ((k * m : ℕ) : ℝ) * Real.exp (-((δ / 2) * (m : ℝ) * Real.log (n : ℝ))) := by
  have hL_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hlam_pos : 0 < lambdaK k := lambdaK_pos hk
  have h1 := injectiveSpernerMax_upper_prob_le (show 1 ≤ n by omega) hk hm
  refine h1.trans ?_
  have hinner_neg : Real.log (n : ℝ) + (k : ℝ) * Real.log ((k * m : ℕ) : ℝ) -
      (lambdaK k / (2 * (k : ℝ))) * ((m : ℝ) - 1 - (k : ℝ) * (k.choose 2 : ℝ)) ≤
      -((δ / 2) * Real.log (n : ℝ)) := by
    have hlam_m : (1 + δ) * Real.log (n : ℝ) ≤ (lambdaK k / (2 * (k : ℝ))) * (m : ℝ) := by
      calc (1 + δ) * Real.log (n : ℝ)
          = (lambdaK k / (2 * (k : ℝ))) * ((1 + δ) * (2 * (k : ℝ) * Real.log (n : ℝ) / lambdaK k)) := by
              field_simp [hlam_pos.ne', hk_pos.ne']
        _ ≤ (lambdaK k / (2 * (k : ℝ))) * (m : ℝ) :=
              mul_le_mul_of_nonneg_left hm_ge (by positivity)
    linarith
  have hterm : ∀ b ∈ Finset.Icc m (min n (k * m)),
      Real.exp ((b : ℝ) * (Real.log (n : ℝ) + (k : ℝ) * Real.log ((k * m : ℕ) : ℝ) -
        (lambdaK k / (2 * (k : ℝ))) * ((m : ℝ) - 1 - (k : ℝ) * (k.choose 2 : ℝ)))) ≤
      Real.exp (-((δ / 2) * (m : ℝ) * Real.log (n : ℝ))) := by
    intro b hb
    apply Real.exp_le_exp.mpr
    have hbm : (m : ℝ) ≤ (b : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hb).1
    nlinarith [mul_pos hδ hL_pos]
  calc ∑ b ∈ Finset.Icc m (min n (k * m)), _
      ≤ ∑ _b ∈ Finset.Icc m (min n (k * m)), Real.exp (-((δ / 2) * (m : ℝ) * Real.log (n : ℝ))) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Icc m (min n (k * m))).card : ℝ) * Real.exp (-((δ / 2) * (m : ℝ) * Real.log (n : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((k * m : ℕ) : ℝ) * Real.exp (-((δ / 2) * (m : ℝ) * Real.log (n : ℝ))) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        have hcard : (Finset.Icc m (min n (k * m))).card ≤ k * m := by
          rw [Nat.card_Icc]; omega
        exact_mod_cast hcard

set_option maxHeartbeats 2000000 in
/-- **Theorem 2, Part 2 (Simultaneous Overlapping-Alphabet Threshold, `2 ≤ k ≤ K(n) = o(√(ln n))`):** -/
theorem thm2_part2_overlapping_threshold (K : ℕ → ℕ)
    (hK2 : ∀ᶠ n in Filter.atTop, 2 ≤ K n)
    (hK_o : Filter.Tendsto (fun n : ℕ => (K n : ℝ) / Real.sqrt (Real.log (n : ℝ))) Filter.atTop (nhds 0))
    {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      randomTournamentProb n (fun ori =>
        ∀ k : ℕ, 2 ≤ k → k ≤ K n →
          |(injectiveSpernerMax (tournamentOfBits n ori) k : ℝ) /
            (2 * (k : ℝ) * Real.log (n : ℝ) / lambdaK k) - 1| ≤ η) ≥ 1 - ε := by
  set δ := min η (1 / 2) / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ η / 2 := by dsimp [δ]; linarith [min_le_left η (1 / 2)]
  have hδ_quarter : δ ≤ 1 / 4 := by dsimp [δ]; linarith [min_le_right η (1 / 2)]
  have hev_K_small : ∀ᶠ n : ℕ in Filter.atTop,
      (K n : ℝ) ≤ (δ / 16) * Real.sqrt (Real.log (n : ℝ)) := by
    have h := Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hK_o (δ / 16) (by positivity))
    filter_upwards [h, Filter.eventually_ge_atTop 3] with n hn hn3
    have hsqrt_pos : 0 < Real.sqrt (Real.log (n : ℝ)) :=
      Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hsqrt_pos] at hn
    exact hn.le
  have hev_log_big : ∀ᶠ n : ℕ in Filter.atTop,
      100 ≤ n ∧ (16 / δ + 100) ≤ Real.log (n : ℝ) ∧
      (16 / ε + 16) * (Real.log (n : ℝ)) ^ 6 ≤ (n : ℝ) ^ (δ / 4) ∧
      Real.log (Real.log (n : ℝ)) ≤ (Real.sqrt (Real.log (n : ℝ))) ∧
      (16 / ε + 16) * (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (δ / 2) := by
    have hL := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (16 / δ + 100)
    have h1 : Filter.Tendsto (fun x : ℝ => Real.log x ^ 6 / x ^ (δ / 4)) Filter.atTop (nhds 0) := by
      simpa only [← Real.rpow_natCast, Nat.cast_ofNat] using (isLittleO_log_rpow_rpow_atTop (6 : ℝ) (show 0 < δ / 4 by positivity)).tendsto_div_nhds_zero
    have h2 := Filter.eventually_atTop.mpr
      (Metric.tendsto_atTop.mp (h1.comp tendsto_natCast_atTop_atTop) (1 / (16 / ε + 16)) (by positivity))
    have h3 : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) Filter.atTop (nhds 0) := by
      simpa only [Real.rpow_one] using (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have h4 := Filter.eventually_atTop.mpr
      (Metric.tendsto_atTop.mp (h3.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)) 1 zero_lt_one)
    filter_upwards [Filter.eventually_ge_atTop 100, hL, h2, h4] with n hn100 hLb hlog6 hll
    change 16 / δ + 100 ≤ Real.log (n : ℝ) at hLb
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hL_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hL1 : 1 ≤ Real.log (n : ℝ) := by linarith [show 0 < 16 / δ by positivity]
    have h6 : (16 / ε + 16) * (Real.log (n : ℝ)) ^ 6 ≤ (n : ℝ) ^ (δ / 4) := by
      rw [Function.comp_apply, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity),
        div_lt_iff₀ (Real.rpow_pos_of_pos hnpos _)] at hlog6
      have hpos : (0 : ℝ) < 16 / ε + 16 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hlog6.le hpos.le
      rwa [← mul_assoc, mul_one_div_cancel hpos.ne', one_mul] at hmul
    have hll' : Real.log (Real.log (n : ℝ)) ≤ Real.sqrt (Real.log (n : ℝ)) := by
      rw [Function.comp_apply, Function.comp_apply, Real.dist_eq, sub_zero,
        abs_of_nonneg (div_nonneg (Real.log_nonneg hL1) (by positivity)),
        div_lt_one (Real.rpow_pos_of_pos hL_pos _), ← Real.sqrt_eq_rpow] at hll
      exact hll.le
    have h3' : (16 / ε + 16) * (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (δ / 2) := by
      have hpow : (Real.log (n : ℝ)) ^ 3 ≤ (Real.log (n : ℝ)) ^ 6 := pow_le_pow_right₀ hL1 (by omega)
      have hrp : (n : ℝ) ^ (δ / 4) ≤ (n : ℝ) ^ (δ / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by linarith)
      nlinarith [show 0 < 16 / ε + 16 by positivity]
    exact ⟨hn100, hLb, h6, hll', h3'⟩
  filter_upwards [hK2, hev_K_small, hev_log_big] with n hK2n hK_small ⟨hn100, hLb, hlog6, hll, hlog3⟩
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hL_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hL1 : 1 ≤ Real.log (n : ℝ) := by linarith [show 0 < 16 / δ by positivity]
  have hsqrt_le_L : Real.sqrt (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
    rw [Real.sqrt_le_left hL_pos.le]; nlinarith
  have hK_le_L : (K n : ℝ) ≤ Real.log (n : ℝ) := by
    have : (δ / 16) ≤ 1 := by linarith
    nlinarith [Real.sqrt_nonneg (Real.log (n : ℝ))]
  -- Union bound over `k ∈ Finset.Icc 2 (K n)`: for each `k`, lower failure `≤ ε / (2 K n)` and upper failure `≤ ε / (2 K n)`!
  let Bad (k : ℕ) (ori : TournamentBits n) : Prop :=
    ¬ (|(injectiveSpernerMax (tournamentOfBits n ori) k : ℝ) /
      (2 * (k : ℝ) * Real.log (n : ℝ) / lambdaK k) - 1| ≤ η)
  have hbad_k : ∀ k ∈ Finset.Icc 2 (K n), randomTournamentProb n (Bad k) ≤ ε / (K n : ℝ) := by
    intro k hk_mem
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk_mem).1
    have hkK : k ≤ K n := (Finset.mem_Icc.mp hk_mem).2
    have hk_le_K : (k : ℝ) ≤ (K n : ℝ) := by exact_mod_cast hkK
    have hk_small : (k : ℝ) ≤ (δ / 16) * Real.log (n : ℝ) := by nlinarith
    have hk_sqrt : (k : ℝ) ≤ (δ / 16) * Real.sqrt (Real.log (n : ℝ)) := by linarith
    set thresh := 2 * (k : ℝ) * Real.log (n : ℝ) / lambdaK k
    have hlam_pos : 0 < lambdaK k := lambdaK_pos hk2
    have hlam_b := lambdaK_bounds hk2
    have hthresh_pos : 0 < thresh := by positivity
    -- Lower bound failure via `disjoint_lower_uniform_step` (since `d_k ≤ A_k`!):
    have hlow_k : randomTournamentProb n (fun ori =>
        ¬ ((1 - η) * thresh ≤ (injectiveSpernerMax (tournamentOfBits n ori) k : ℝ))) ≤
        ε / (2 * (K n : ℝ)) := by
      have hsub : randomTournamentProb n (fun ori =>
          ¬ ((1 - η) * thresh ≤ (injectiveSpernerMax (tournamentOfBits n ori) k : ℝ))) ≤
          randomTournamentProb n (fun ori =>
            ¬ ∃ C : Finset (Fin k → Fin n),
              IsDisjointInjectiveSpernerCode (tournamentOfBits n ori) k C ∧
              (1 - η) * thresh ≤ (C.card : ℝ) ∧
              ∀ x ∈ C, ∀ i : Fin k, i.1 * (n / k) ≤ (x i).1 ∧ (x i).1 < (i.1 + 1) * (n / k)) := by
        apply threshold_prob_mono
        rintro ori hnot ⟨C, hC, hCge, _⟩
        apply hnot
        have hle : C.card ≤ injectiveSpernerMax (tournamentOfBits n ori) k := by
          unfold injectiveSpernerMax
          have hsup := Finset.le_sup (f := fun C' : Finset (Fin k → Fin n) =>
            if IsInjectiveSpernerCode (tournamentOfBits n ori) k C' then C'.card else 0) (Finset.mem_univ C)
          rwa [if_pos hC.1] at hsup
        exact hCge.trans (by exact_mod_cast hle)
      have hlog5 : 16 * (Real.log (n : ℝ)) ^ 5 ≤ (n : ℝ) ^ (δ / 4) := by
        have hpow : (Real.log (n : ℝ)) ^ 5 ≤ (Real.log (n : ℝ)) ^ 6 :=
          pow_le_pow_right₀ hL1 (by omega)
        exact (mul_le_mul
          (show (16 : ℝ) ≤ 16 / ε + 16 by linarith only [show 0 < 16 / ε by positivity])
          hpow (pow_nonneg hL_pos.le _) (by positivity)).trans hlog6
      have hstep := disjoint_lower_uniform_step hn100 hk2 hη hδ hδ_le hδ_quarter hk_small hLb hlog5
      refine hsub.trans (hstep.trans ?_)
      have hKpos : (0 : ℝ) < (K n : ℝ) := by exact_mod_cast (show 0 < K n by omega)
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hnpos _) (by positivity)]
      have h1 : 8 * (Real.log (n : ℝ)) ^ 5 * (2 * (K n : ℝ)) ≤ 16 * (Real.log (n : ℝ)) ^ 6 := by
        have : (Real.log (n : ℝ)) ^ 5 * (K n : ℝ) ≤ (Real.log (n : ℝ)) ^ 6 := by
          rw [pow_succ]; exact mul_le_mul_of_nonneg_left hK_le_L (by positivity)
        linarith
      have h2 : 16 * (Real.log (n : ℝ)) ^ 6 ≤ ε * (n : ℝ) ^ (δ / 4) := by
        have h3 := mul_le_mul_of_nonneg_left hlog6 hε.le
        have h4 : ε * ((16 / ε + 16) * (Real.log (n : ℝ)) ^ 6) =
            16 * (Real.log (n : ℝ)) ^ 6 + 16 * ε * (Real.log (n : ℝ)) ^ 6 := by
          field_simp [hε.ne'] <;> ring
        nlinarith [pow_nonneg hL_pos.le 6]
      linarith
    -- Upper bound failure via `overlapping_upper_quantitative` at `m_hi := Nat.floor ((1 + δ) * thresh) + 1`:
    set m_hi := Nat.floor ((1 + δ) * thresh) + 1
    have hm_hi_gt : (1 + δ) * thresh < (m_hi : ℝ) := by dsimp [m_hi]; push_cast; exact Nat.lt_floor_add_one _
    have hm_hi_1 : 1 ≤ m_hi := by omega
    have hinv_lam : 1 / lambdaK k ≤ (2 : ℝ) ^ (k - 1) := by
      rw [div_le_iff₀ hlam_pos]
      have h1 : (2 : ℝ) ^ (1 - (k : ℤ)) * (2 : ℝ) ^ (k - 1) = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num), show 1 - (k : ℤ) + ((k - 1 : ℕ) : ℤ) = 0 by omega, zpow_zero]
      have h := mul_le_mul_of_nonneg_right hlam_b.1 (show 0 ≤ (2 : ℝ) ^ (k - 1) by positivity)
      rw [h1, mul_comm (lambdaK k)] at h
      exact h
    have hthresh_ub : thresh ≤ (k : ℝ) * Real.log (n : ℝ) * (2 : ℝ) ^ k := by
      dsimp [thresh]
      have h2eq : 2 * (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ k := by
        have : k = (k - 1) + 1 := by omega
        conv_rhs => rw [this, pow_succ']
      calc 2 * (k : ℝ) * Real.log (n : ℝ) / lambdaK k
          = 2 * (k : ℝ) * Real.log (n : ℝ) * (1 / lambdaK k) := by ring
        _ ≤ 2 * (k : ℝ) * Real.log (n : ℝ) * (2 : ℝ) ^ (k - 1) :=
            mul_le_mul_of_nonneg_left hinv_lam (by positivity)
        _ = (k : ℝ) * Real.log (n : ℝ) * (2 : ℝ) ^ k := by rw [← h2eq]; ring
    have hm_hi_ub : (m_hi : ℝ) ≤ 2 * (k : ℝ) * Real.log (n : ℝ) * (2 : ℝ) ^ k := by
      have hfl : (m_hi : ℝ) ≤ (1 + δ) * thresh + 1 := by
        dsimp [m_hi]; push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ (1 + δ) * thresh)]
      have h2k_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
        have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
        norm_num at this; exact_mod_cast this
      have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      let q := (k : ℝ) * Real.log (n : ℝ) * (2 : ℝ) ^ k
      have hq : 2 ≤ q :=
        (hk_ge2.trans (le_mul_of_one_le_right (Nat.cast_nonneg k) hL1)).trans
          (le_mul_of_one_le_right (by positivity) (by linarith only [h2k_ge4]))
      have hthresh_le_q : thresh ≤ q := hthresh_ub
      calc
        _ ≤ (1 + δ) * thresh + 1 := hfl
        _ ≤ (1 + δ) * q + 1 := by
          have h := mul_le_mul_of_nonneg_left hthresh_le_q (show 0 ≤ 1 + δ by positivity)
          linarith only [h]
        _ ≤ (1 + 1 / 4) * q + 1 := by
          have h := mul_le_mul_of_nonneg_right
            (show 1 + δ ≤ 1 + 1 / 4 by linarith only [hδ_quarter])
            ((by norm_num : (0 : ℝ) ≤ 2).trans hq)
          linarith only [h]
        _ ≤ 2 * q := by linarith only [hq]
        _ = _ := by dsimp [q]; ring
    have hkm_log : Real.log ((k * m_hi : ℕ) : ℝ) ≤ (k : ℝ) + 4 * Real.sqrt (Real.log (n : ℝ)) := by
      have hkm_le : ((k * m_hi : ℕ) : ℝ) ≤ 2 * (Real.log (n : ℝ)) ^ 3 * (2 : ℝ) ^ k := by
        rw [Nat.cast_mul]
        have hk_le_L : (k : ℝ) ≤ Real.log (n : ℝ) := by nlinarith
        have h1 : (k : ℝ) * (m_hi : ℝ) ≤ (k : ℝ) * (2 * (k : ℝ) * Real.log (n : ℝ) * (2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hm_hi_ub (Nat.cast_nonneg k)
        have h2 : (k : ℝ) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le_L 2
        calc
          _ ≤ (k : ℝ) * (2 * (k : ℝ) * Real.log (n : ℝ) * (2 : ℝ) ^ k) := h1
          _ = (2 * Real.log (n : ℝ) * (k : ℝ) ^ 2) * (2 : ℝ) ^ k := by ring
          _ ≤ (2 * Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ 2) * (2 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
          _ = _ := by ring
      have hlog1 : Real.log ((k * m_hi : ℕ) : ℝ) ≤ Real.log (2 * (Real.log (n : ℝ)) ^ 3 * (2 : ℝ) ^ k) :=
        Real.log_le_log (by exact_mod_cast (show 0 < k * m_hi by nlinarith)) hkm_le
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
        Real.log_pow, Real.log_pow] at hlog1
      have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      have hsqrt_ge1 : 1 ≤ Real.sqrt (Real.log (n : ℝ)) := by
        rw [Real.le_sqrt (by norm_num) hL_pos.le]; linarith
      push_cast at hlog1
      have hklog : (k : ℝ) * Real.log 2 ≤ (k : ℝ) :=
        mul_le_of_le_one_right (Nat.cast_nonneg _) hlog2_lt1.le
      rw [Nat.cast_mul]
      linarith only [hlog1, hklog, hll, hsqrt_ge1, hlog2_lt1]
    have herr_const : (lambdaK k / (2 * (k : ℝ))) * (1 + (k : ℝ) * (k.choose 2 : ℝ)) ≤ 2 := by
      have hcho : (k.choose 2 : ℝ) ≤ (k : ℝ) ^ 2 / 2 := by
        rw [Nat.choose_two_right]
        have hdiv : k * (k - 1) / 2 * 2 = k * (k - 1) := Nat.div_mul_cancel (Nat.even_mul_pred_self k).two_dvd
        have h1 : ((k * (k - 1) / 2 : ℕ) : ℝ) * 2 ≤ (k : ℝ) * (k : ℝ) := by
          have : k * (k - 1) ≤ k * k := Nat.mul_le_mul_left k (Nat.sub_le k 1)
          have h2 : (k * (k - 1) / 2) * 2 ≤ k * k := by omega
          exact_mod_cast h2
        nlinarith
      -- `2^{2 - k} * (1 + k^3 / 2) / (2 k) ≤ 2` for all `k ≥ 2`!
      -- Check: `1 + k^3 / 2 ≤ 2 * k * 2^{k - 1} = k * 2^k` for all `k ≥ 2`?
      -- Wait: `k = 2`: `1 + 4 = 5 ≤ 8`; `k = 3`: `1 + 13.5 = 14.5 ≤ 24`; `k = 4`: `1 + 32 = 33 ≤ 64`;
      -- In general `k^2 ≤ 2^k` for `k = 2` (4≤4), `k = 3` (9>8, but `1 + 27/2 = 14.5 ≤ 24`!), `k ≥ 4` (`k^2 ≤ 2^k`)!
      have hpoly_le : 1 + (k : ℝ) * ((k : ℝ) ^ 2 / 2) ≤ (k : ℝ) * (2 : ℝ) ^ k := by
        have hnat : ∀ j : ℕ, 2 ≤ j → 2 + j ^ 3 ≤ 2 * j * 2 ^ j := by
          intro j hj
          induction j, hj using Nat.le_induction with
          | base => norm_num
          | succ j hj ih =>
            by_cases hj2 : j = 2
            · subst hj2; norm_num
            · by_cases hj3 : j = 3
              · subst hj3; norm_num
              · have hj4 : 4 ≤ j := by omega
                calc
                  2 + (j + 1) ^ 3 ≤ 2 * (2 + j ^ 3) := by
                    nlinarith only [Nat.mul_le_mul_left (j ^ 2) hj4,
                      Nat.mul_le_mul_left j (show 3 ≤ j by omega)]
                  _ ≤ 2 * (2 * j * 2 ^ j) := Nat.mul_le_mul_left 2 ih
                  _ = 2 * j * 2 ^ (j + 1) := by rw [pow_succ]; ring
                  _ ≤ 2 * (j + 1) * 2 ^ (j + 1) :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.le_succ j))
        have hR : (2 : ℝ) + (k : ℝ) ^ 3 ≤ 2 * (k : ℝ) * (2 : ℝ) ^ k := by exact_mod_cast hnat k hk2
        linarith
      have hlam_mul : (lambdaK k / (2 * (k : ℝ))) * (1 + (k : ℝ) * (k.choose 2 : ℝ)) ≤
          ((2 : ℝ) ^ (2 - (k : ℤ)) / (2 * (k : ℝ))) * ((k : ℝ) * (2 : ℝ) ^ k) := by
        apply mul_le_mul (div_le_div_of_nonneg_right hlam_b.2 (by positivity))
          (by nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]) (by positivity) (by positivity)
      have hsimp : ((2 : ℝ) ^ (2 - (k : ℤ)) / (2 * (k : ℝ))) * ((k : ℝ) * (2 : ℝ) ^ k) = 2 := by
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
        have hpow : (2 : ℝ) ^ (2 - (k : ℤ)) * (2 : ℝ) ^ k = 4 := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num), show 2 - (k : ℤ) + (k : ℤ) = 2 by ring]; norm_num
        field_simp [hkpos.ne']
        linarith
      linarith
    have herr : (k : ℝ) * Real.log ((k * m_hi : ℕ) : ℝ) +
        (lambdaK k / (2 * (k : ℝ))) * (1 + (k : ℝ) * (k.choose 2 : ℝ)) ≤ (δ / 2) * Real.log (n : ℝ) := by
      have hk_sq : (k : ℝ) * ((k : ℝ) + 4 * Real.sqrt (Real.log (n : ℝ))) ≤
          (δ / 16) * Real.sqrt (Real.log (n : ℝ)) * ((δ / 16 + 4) * Real.sqrt (Real.log (n : ℝ))) := by
        apply mul_le_mul hk_sqrt (by linarith) (by positivity) (by positivity)
      have hsq_eq : Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) = Real.log (n : ℝ) :=
        Real.mul_self_sqrt hL_pos.le
      have h1 : (k : ℝ) * Real.log ((k * m_hi : ℕ) : ℝ) ≤ (δ / 3) * Real.log (n : ℝ) := by
        have h2 : (k : ℝ) * Real.log ((k * m_hi : ℕ) : ℝ) ≤
            (k : ℝ) * ((k : ℝ) + 4 * Real.sqrt (Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hkm_log (Nat.cast_nonneg k)
        have h3 : (δ / 16) * Real.sqrt (Real.log (n : ℝ)) * ((δ / 16 + 4) * Real.sqrt (Real.log (n : ℝ))) =
            (δ / 16) * (δ / 16 + 4) * Real.log (n : ℝ) := by
          calc
            _ = (δ / 16) * (δ / 16 + 4) *
                (Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ))) := by ring
            _ = _ := by rw [hsq_eq]
        have h4 : (δ / 16) * (δ / 16 + 4) ≤ δ / 3 := by
          nlinarith only [hδ.le, mul_le_mul_of_nonneg_left hδ_quarter hδ.le]
        exact ((h2.trans hk_sq).trans_eq h3).trans (mul_le_mul_of_nonneg_right h4 hL_pos.le)
      have h2 : (2 : ℝ) ≤ (δ / 6) * Real.log (n : ℝ) := by
        have h16 := mul_le_mul_of_nonneg_left (show 16 / δ ≤ Real.log (n : ℝ) by linarith) hδ.le
        rw [mul_div_cancel₀ _ hδ.ne'] at h16; linarith
      linarith
    have hup_k : randomTournamentProb n (fun ori =>
        ¬ ((injectiveSpernerMax (tournamentOfBits n ori) k : ℝ) ≤ (1 + η) * thresh)) ≤
        ε / (2 * (K n : ℝ)) := by
      have hsub : randomTournamentProb n (fun ori =>
          ¬ ((injectiveSpernerMax (tournamentOfBits n ori) k : ℝ) ≤ (1 + η) * thresh)) ≤
          randomTournamentProb n (fun ori => m_hi ≤ injectiveSpernerMax (tournamentOfBits n ori) k) := by
        apply threshold_prob_mono
        intro ori hnot
        have hgt : (1 + δ) * thresh < (injectiveSpernerMax (tournamentOfBits n ori) k : ℝ) := by
          have : (1 + η) * thresh < (injectiveSpernerMax (tournamentOfBits n ori) k : ℝ) := lt_of_not_ge hnot
          nlinarith
        have hfl : Nat.floor ((1 + δ) * thresh) < injectiveSpernerMax (tournamentOfBits n ori) k :=
          (Nat.floor_lt (by positivity)).mpr hgt
        omega
      refine hsub.trans ((overlapping_upper_quantitative (by omega) hk2 hm_hi_1 hδ hm_hi_gt.le herr).trans ?_)
      -- Bound `(k * m_hi) * exp(-(δ / 2) * m_hi * ln n) ≤ ε / (2 K n)`:
      have hm_hi_ge2 : (2 : ℝ) ≤ (m_hi : ℝ) := by
        have hlam_le1 : lambdaK k ≤ 1 := hlam_b.2.trans (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
        have : 4 * Real.log (n : ℝ) ≤ thresh := by
          dsimp [thresh]
          rw [le_div_iff₀ hlam_pos]
          calc
            4 * Real.log (n : ℝ) * lambdaK k ≤ 4 * Real.log (n : ℝ) :=
              mul_le_of_le_one_right (by positivity) hlam_le1
            _ ≤ 2 * (k : ℝ) * Real.log (n : ℝ) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast (show 4 ≤ 2 * k by omega)) hL_pos.le
        calc
          2 ≤ 4 * Real.log (n : ℝ) := by linarith only [hL1]
          _ ≤ thresh := this
          _ ≤ (1 + δ) * thresh := le_mul_of_one_le_left hthresh_pos.le (by linarith only [hδ])
          _ ≤ _ := hm_hi_gt.le
      have h2k : (2 : ℝ) ^ k ≤ (n : ℝ) ^ (δ / 16) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hnpos]
        apply Real.exp_le_exp.mpr
        have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
        nlinarith only [hk_small, mul_le_mul_of_nonneg_right hlog2_lt1.le (Nat.cast_nonneg k)]
      have hkm_direct : ((k * m_hi : ℕ) : ℝ) ≤ 2 * (Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ (δ / 16) := by
        rw [Nat.cast_mul]
        have hk_le_L := hk_le_K.trans hK_le_L
        have hsquare : (k : ℝ) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le_L 2
        calc
          _ ≤ (k : ℝ) * (2 * (k : ℝ) * Real.log (n : ℝ) * (2 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left hm_hi_ub (Nat.cast_nonneg k)
          _ = (2 * Real.log (n : ℝ) * (k : ℝ) ^ 2) * (2 : ℝ) ^ k := by ring
          _ ≤ (2 * Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ 2) * (n : ℝ) ^ (δ / 16) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsquare (by positivity)) h2k (by positivity) (by positivity)
          _ = _ := by ring
      have hexp_le : Real.exp (-((δ / 2) * (m_hi : ℝ) * Real.log (n : ℝ))) ≤ (n : ℝ) ^ (-δ) := by
        rw [Real.rpow_def_of_pos hnpos]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_pos hδ hL_pos]
      have hKpos : (0 : ℝ) < (K n : ℝ) := by exact_mod_cast (show 0 < K n by omega)
      have hprod_le : ((k * m_hi : ℕ) : ℝ) * (n : ℝ) ^ (-δ) ≤ ε / (2 * (K n : ℝ)) := by
        have hnum : ((k * m_hi : ℕ) : ℝ) * (2 * (K n : ℝ)) ≤
            4 * (Real.log (n : ℝ)) ^ 4 * (n : ℝ) ^ (δ / 16) := by
          calc
            _ ≤ (2 * (Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ (δ / 16)) *
                (2 * Real.log (n : ℝ)) :=
              mul_le_mul hkm_direct (mul_le_mul_of_nonneg_left hK_le_L (by norm_num)) (by positivity) (by positivity)
            _ = _ := by ring
        have hlog4 : 4 * (Real.log (n : ℝ)) ^ 4 ≤ ε * (n : ℝ) ^ (δ / 4) := by
          have hcoef : (4 : ℝ) ≤ ε * (16 / ε + 16) := by
            have hcancel : ε * (16 / ε) = 16 := by rw [mul_comm, div_mul_cancel₀ _ hε.ne']
            rw [mul_add, hcancel]
            linarith only [hε]
          calc
            _ ≤ 4 * (Real.log (n : ℝ)) ^ 6 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by norm_num)) (by norm_num)
            _ ≤ (ε * (16 / ε + 16)) * (Real.log (n : ℝ)) ^ 6 :=
              mul_le_mul_of_nonneg_right hcoef (by positivity)
            _ = ε * ((16 / ε + 16) * (Real.log (n : ℝ)) ^ 6) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hlog6 hε.le
        have hrpow : (n : ℝ) ^ (δ / 4) * (n : ℝ) ^ (δ / 16) ≤ (n : ℝ) ^ δ := by
          rw [← Real.rpow_add hnpos]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by linarith)
        rw [Real.rpow_neg hnpos.le, ← div_eq_mul_inv,
          div_le_div_iff₀ (Real.rpow_pos_of_pos hnpos δ) (by positivity)]
        calc
          _ ≤ 4 * (Real.log (n : ℝ)) ^ 4 * (n : ℝ) ^ (δ / 16) := hnum
          _ ≤ (ε * (n : ℝ) ^ (δ / 4)) * (n : ℝ) ^ (δ / 16) :=
            mul_le_mul_of_nonneg_right hlog4 (by positivity)
          _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrpow hε.le
      exact (mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg _)).trans hprod_le
    -- Combine `hlow_k` and `hup_k` for `Bad k`:
    have hsum_k : randomTournamentProb n (Bad k) ≤
        randomTournamentProb n (fun ori => ¬ ((1 - η) * thresh ≤ (injectiveSpernerMax (tournamentOfBits n ori) k : ℝ))) +
        randomTournamentProb n (fun ori => ¬ ((injectiveSpernerMax (tournamentOfBits n ori) k : ℝ) ≤ (1 + η) * thresh)) := by
      apply threshold_prob_le_sum_of_two
      intro ori hbad
      by_contra hbounds
      simp only [not_or, not_not] at hbounds
      apply hbad
      rw [abs_le]
      constructor
      · rw [le_sub_iff_add_le, le_div_iff₀ hthresh_pos]; linarith only [hbounds.1]
      · rw [sub_le_iff_le_add, div_le_iff₀ hthresh_pos]; linarith only [hbounds.2]
    have hKpos : (K n : ℝ) ≠ 0 := by exact_mod_cast (show K n ≠ 0 by omega)
    calc
      _ ≤ _ := hsum_k
      _ ≤ ε / (2 * (K n : ℝ)) + ε / (2 * (K n : ℝ)) := add_le_add hlow_k hup_k
      _ = _ := by field_simp [hKpos] <;> ring
  -- Union bound over all `k ∈ Finset.Icc 2 (K n)`!
  have hall_bad : randomTournamentProb n (fun ori =>
      ¬ ∀ k : ℕ, 2 ≤ k → k ≤ K n →
        |(injectiveSpernerMax (tournamentOfBits n ori) k : ℝ) /
          (2 * (k : ℝ) * Real.log (n : ℝ) / lambdaK k) - 1| ≤ η) ≤ ε := by
    have hunion : randomTournamentProb n (fun ori =>
        ¬ ∀ k : ℕ, 2 ≤ k → k ≤ K n →
          |(injectiveSpernerMax (tournamentOfBits n ori) k : ℝ) /
            (2 * (k : ℝ) * Real.log (n : ℝ) / lambdaK k) - 1| ≤ η) ≤
        ∑ k ∈ Finset.Icc 2 (K n), randomTournamentProb n (Bad k) := by
      apply probability_le_sum_of_cover
      intro ori hnot
      push_neg at hnot
      obtain ⟨k, hk2, hkK, hbad⟩ := hnot
      exact ⟨k, Finset.mem_Icc.mpr ⟨hk2, hkK⟩, not_le.mpr hbad⟩
    refine hunion.trans ?_
    calc ∑ k ∈ Finset.Icc 2 (K n), randomTournamentProb n (Bad k)
        ≤ ∑ _k ∈ Finset.Icc 2 (K n), (ε / (K n : ℝ)) := Finset.sum_le_sum hbad_k
      _ = ((Finset.Icc 2 (K n)).card : ℝ) * (ε / (K n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K n : ℝ) * (ε / (K n : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : (Finset.Icc 2 (K n)).card ≤ K n := by rw [Nat.card_Icc]; omega
          exact_mod_cast this
      _ = ε := mul_div_cancel₀ ε (by exact_mod_cast (show K n ≠ 0 by omega))
  have hcomp := threshold_prob_add_compl (fun ori : TournamentBits n => ∀ k : ℕ, 2 ≤ k → k ≤ K n →
    |(injectiveSpernerMax (tournamentOfBits n ori) k : ℝ) /
      (2 * (k : ℝ) * Real.log (n : ℝ) / lambdaK k) - 1| ≤ η)
  linarith only [hcomp, hall_bad]

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
