import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.Theorem2Asymptotics

/-!
# Theorem 2 asymptotic threshold for disjoint alphabets

The finite probability bounds give the disjoint-alphabet threshold
`thm2_part1_disjoint_threshold`. The overlapping-alphabet threshold and the
growing-length cutoff are in separate modules.
-/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

/-! ### Elementary analytic helpers for Theorem 2 asymptotics -/

theorem lambdaK_pos {k : ℕ} (hk : 2 ≤ k) : 0 < lambdaK k := by
  unfold lambdaK; rw [neg_pos]; exact Real.log_neg (pkParam_pos hk) (pkParam_lt_one hk)

theorem threshold_prob_mono {n : ℕ} {P Q : TournamentBits n → Prop}
    (h : ∀ ω, P ω → Q ω) : randomTournamentProb n P ≤ randomTournamentProb n Q := by
  simpa only [Finset.sum_singleton] using
    probability_le_sum_of_cover ({()} : Finset Unit) P (fun _ => Q)
      (fun ω hω => ⟨(), Finset.mem_singleton_self _, h ω hω⟩)

theorem threshold_prob_le_sum_of_two {n : ℕ} {P Q R : TournamentBits n → Prop}
    (h : ∀ ω, P ω → Q ω ∨ R ω) :
    randomTournamentProb n P ≤ randomTournamentProb n Q + randomTournamentProb n R := by
  let events : Bool → TournamentBits n → Prop
    | false => R
    | true => Q
  have bound := probability_le_sum_of_cover (Finset.univ : Finset Bool) P events (by
    intro ω hω
    rcases h ω hω with hQ | hR
    · exact ⟨true, Finset.mem_univ _, hQ⟩
    · exact ⟨false, Finset.mem_univ _, hR⟩)
  simpa [Fintype.sum_bool, events, add_comm] using bound

theorem threshold_prob_add_compl {n : ℕ} (P : TournamentBits n → Prop) :
    randomTournamentProb n P + randomTournamentProb n (fun ω => ¬ P ω) = 1 := by
  have h := @Finset.card_filter_add_card_filter_not (TournamentBits n) Finset.univ P
    (fun ω => Classical.propDecidable (P ω)) (fun ω => Classical.propDecidable (¬ P ω))
  unfold randomTournamentProb
  rw [← add_div, ← Nat.cast_add, h, Finset.card_univ,
    div_self (by positivity : (Fintype.card (TournamentBits n) : ℝ) ≠ 0)]

/-- For `0 ≤ r ≤ 1/2` and `k ≥ 1` with `k * r ≤ 1/2`, `(1 - r)^{-k} - 1 ≤ 4 * k * r`. -/
theorem one_sub_r_zpow_neg_sub_one_le {r : ℝ} {k : ℕ} (hr0 : 0 ≤ r) (hrhalf : r ≤ 1 / 2)
    (hkr : (k : ℝ) * r ≤ 1 / 2) :
    (1 - r) ^ (-(k : ℤ)) - 1 ≤ 4 * (k : ℝ) * r := by
  have hbern : 1 - (k : ℝ) * r ≤ (1 - r) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : (k : ℝ) * r ≤ 1 / 2 := by
        have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
        nlinarith
      have h1 := ih hk_le
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      have hkr_nn : 0 ≤ (k : ℝ) * r ^ 2 := by positivity
      nlinarith
  rw [zpow_neg, zpow_natCast]
  have hinv : ((1 - r) ^ k)⁻¹ ≤ (1 - (k : ℝ) * r)⁻¹ :=
    inv_anti₀ (by linarith) hbern
  have hkr_nn : 0 ≤ (k : ℝ) * r := mul_nonneg (Nat.cast_nonneg k) hr0
  have hsub : (1 - (k : ℝ) * r)⁻¹ - 1 ≤ 2 * ((k : ℝ) * r) := by
    have hden : 0 < 1 - (k : ℝ) * r := by linarith
    have hid : (1 - (k : ℝ) * r)⁻¹ - 1 = ((k : ℝ) * r) / (1 - (k : ℝ) * r) := by
      field_simp [hden.ne']; ring
    rw [hid, div_le_iff₀ hden]
    calc
      (k : ℝ) * r = ((k : ℝ) * r) * 1 := (mul_one _).symm
      _ ≤ ((k : ℝ) * r) * (2 * (1 - (k : ℝ) * r)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hkr]) hkr_nn
      _ = _ := by ring
  linarith only [hinv, hsub, hkr_nn]

/-- Quantitative disjoint-alphabet lower-bound tail:
    if `k ≥ 2`, `1 ≤ m < N = n / k`, `N ≥ 2 m`, `λ_k m / (2 k) ≤ (1 - δ) ln N`,
    and `2 k m² ≤ N^δ / 2`, then the prescribed-block lower-bound failure probability
    is at most `8 k m² / N^δ`. -/
theorem disjoint_lower_quantitative {n k m : ℕ} {δ : ℝ}
    (hk : 2 ≤ k) (hm1 : 1 ≤ m) (h2m : 2 * m ≤ n / k) (hδ : 0 < δ)
    (hlam_m : lambdaK k * (m : ℝ) / (2 * (k : ℝ)) ≤ (1 - δ) * Real.log ((n / k : ℕ) : ℝ))
    (hsmall : 2 * (k : ℝ) * (m : ℝ) ^ 2 ≤ ((n / k : ℕ) : ℝ) ^ δ / 2) :
    let N := n / k
    randomTournamentProb n (fun ori =>
      ¬ ∃ C : Finset (Fin k → Fin n),
        IsDisjointInjectiveSpernerCode (tournamentOfBits n ori) k C ∧ C.card = m ∧
        ∀ x ∈ C, ∀ i : Fin k, i.1 * N ≤ (x i).1 ∧ (x i).1 < (i.1 + 1) * N) ≤
      8 * (k : ℝ) * (m : ℝ) ^ 2 / ((N : ℝ) ^ δ) := by
  intro N
  have hmN : m < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNm_ge : (N : ℝ) / 2 ≤ (N : ℝ) - (m : ℝ) := by
    have : 2 * (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2m
    linarith
  set r := ((m : ℝ) ^ 2 / ((N : ℝ) - (m : ℝ))) * Real.exp (lambdaK k * (m : ℝ) / (2 * (k : ℝ)))
  have hr0 : 0 ≤ r := by
    exact mul_nonneg (div_nonneg (sq_nonneg _) (by linarith only [hNm_ge, hNpos]))
      (Real.exp_pos _).le
  have hr_le : r ≤ 2 * (m : ℝ) ^ 2 / ((N : ℝ) ^ δ) := by
    dsimp [r]
    have hexp : Real.exp (lambdaK k * (m : ℝ) / (2 * (k : ℝ))) ≤ (N : ℝ) ^ (1 - δ) := by
      rw [Real.rpow_def_of_pos hNpos]
      exact Real.exp_le_exp.mpr (by linarith)
    have hdiv : (m : ℝ) ^ 2 / ((N : ℝ) - (m : ℝ)) ≤ 2 * (m : ℝ) ^ 2 / (N : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) hNpos]
      nlinarith
    have hmul := mul_le_mul hdiv hexp (Real.exp_pos _).le (by positivity)
    refine hmul.trans_eq ?_
    rw [Real.rpow_sub hNpos, Real.rpow_one]
    field_simp [hNpos.ne', (Real.rpow_pos_of_pos hNpos δ).ne']
  have hkr : (k : ℝ) * r ≤ 1 / 2 := by
    have h1 : (k : ℝ) * r ≤ 2 * (k : ℝ) * (m : ℝ) ^ 2 / ((N : ℝ) ^ δ) := by
      calc (k : ℝ) * r ≤ (k : ℝ) * (2 * (m : ℝ) ^ 2 / ((N : ℝ) ^ δ)) :=
            mul_le_mul_of_nonneg_left hr_le (Nat.cast_nonneg k)
        _ = 2 * (k : ℝ) * (m : ℝ) ^ 2 / ((N : ℝ) ^ δ) := by ring
    have h2 : 2 * (k : ℝ) * (m : ℝ) ^ 2 / ((N : ℝ) ^ δ) ≤ 1 / 2 := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hNpos δ)]
      linarith
    exact h1.trans h2
  have hr_half : r ≤ 1 / 2 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    exact (le_mul_of_one_le_left hr0 hk1).trans hkr
  have hr_lt1 : r < 1 := by linarith
  have hlow := disjoint_lower_prob_le hk hm1 hmN hr_lt1
  have hbern := one_sub_r_zpow_neg_sub_one_le hr0 hr_half hkr
  refine hlow.trans (hbern.trans ?_)
  calc 4 * (k : ℝ) * r ≤ 4 * (k : ℝ) * (2 * (m : ℝ) ^ 2 / ((N : ℝ) ^ δ)) :=
        mul_le_mul_of_nonneg_left hr_le (by positivity)
    _ = 8 * (k : ℝ) * (m : ℝ) ^ 2 / ((N : ℝ) ^ δ) := by ring

/-- Helper: `randomTournamentProb` of a conjunction of two events `E₁ ∧ E₂` is at least
    `1 - P(¬ E₁) - P(¬ E₂)`. -/
theorem randomTournamentProb_and_ge {n : ℕ} (E₁ E₂ : TournamentBits n → Prop) {p₁ p₂ : ℝ}
    (h1 : randomTournamentProb n (fun ori => ¬ E₁ ori) ≤ p₁)
    (h2 : randomTournamentProb n (fun ori => ¬ E₂ ori) ≤ p₂) :
    1 - p₁ - p₂ ≤ randomTournamentProb n (fun ori => E₁ ori ∧ E₂ ori) := by
  have hbad : randomTournamentProb n (fun ori => ¬ (E₁ ori ∧ E₂ ori)) ≤
      randomTournamentProb n (fun ori => ¬ E₁ ori) + randomTournamentProb n (fun ori => ¬ E₂ ori) :=
    threshold_prob_le_sum_of_two (fun _ h => not_and_or.mp h)
  have hcomp := threshold_prob_add_compl (fun ori => E₁ ori ∧ E₂ ori)
  linarith only [h1, h2, hbad, hcomp]

set_option maxHeartbeats 2000000 in
/-- Helper: uniform lower-bound failure probability for a single `(n, k)` satisfying
    `2 ≤ k ≤ (δ/16) ln n`, `n ≥ 100`, `ln n ≥ 100`, `16 * (ln n)^5 ≤ n^(δ/4)`. -/
theorem disjoint_lower_uniform_step {n k : ℕ} {η δ : ℝ}
    (hn100 : 100 ≤ n) (hk2 : 2 ≤ k) (hη : 0 < η) (hδ : 0 < δ) (hδ_le : δ ≤ η / 2)
    (hδ_quarter : δ ≤ 1 / 4)
    (hk_small : (k : ℝ) ≤ (δ / 16) * Real.log (n : ℝ))
    (hL_big : 16 / δ + 100 ≤ Real.log (n : ℝ))
    (hlog5 : 16 * (Real.log (n : ℝ)) ^ 5 ≤ (n : ℝ) ^ (δ / 4)) :
    let thresh := 2 * (k : ℝ) * Real.log (n : ℝ) / lambdaK k
    let N := n / k
    randomTournamentProb n (fun ori =>
      ¬ ∃ C : Finset (Fin k → Fin n),
        IsDisjointInjectiveSpernerCode (tournamentOfBits n ori) k C ∧
        (1 - η) * thresh ≤ (C.card : ℝ) ∧
        ∀ x ∈ C, ∀ i : Fin k, i.1 * N ≤ (x i).1 ∧ (x i).1 < (i.1 + 1) * N) ≤
      8 * (Real.log (n : ℝ)) ^ 5 / ((n : ℝ) ^ (δ / 4)) := by
  intro thresh N
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hL_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hL_ge100 : 100 ≤ Real.log (n : ℝ) := by linarith [show 0 < 16 / δ by positivity]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hlam_pos : 0 < lambdaK k := lambdaK_pos hk2
  have hlam_b := lambdaK_bounds hk2
  have hlam_le1 : lambdaK k ≤ 1 :=
    hlam_b.2.trans (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
  have hthresh_ge : 2 * (k : ℝ) * Real.log (n : ℝ) ≤ thresh := by
    dsimp [thresh]
    exact (le_div_iff₀ hlam_pos).mpr (mul_le_of_le_one_right (by positivity) hlam_le1)
  have hk_le_L : (k : ℝ) ≤ Real.log (n : ℝ) :=
    hk_small.trans (mul_le_of_le_one_left hL_pos.le (by linarith only [hδ_quarter]))
  have hthresh_pos : 0 < thresh := by nlinarith
  set m_lo := Nat.floor ((1 - δ) * thresh)
  have hm_lo_le : (m_lo : ℝ) ≤ (1 - δ) * thresh := Nat.floor_le (by nlinarith)
  have hm_lo_ge : (1 - η) * thresh ≤ (m_lo : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((1 - δ) * thresh)
    have h1 : 1 ≤ δ * Real.log (n : ℝ) := by
      have h16 := mul_le_mul_of_nonneg_left (show 16 / δ ≤ Real.log (n : ℝ) by linarith) hδ.le
      rw [mul_div_cancel₀ _ hδ.ne'] at h16; linarith
    have hgap : 1 ≤ (η - δ) * thresh := by
      have : (4 : ℝ) * Real.log (n : ℝ) ≤ thresh := by nlinarith [show (2 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk2]
      nlinarith
    linarith
  have hm_lo_1 : 1 ≤ m_lo := by
    have hfl := Nat.lt_floor_add_one ((1 - δ) * thresh)
    have h2 : 2 ≤ (1 - δ) * thresh := by
      nlinarith [show (4 : ℝ) * Real.log (n : ℝ) ≤ thresh by nlinarith [show (2 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk2]]
    have : (1 : ℝ) ≤ (m_lo : ℝ) := by linarith
    exact_mod_cast this
  have hN_ge_half : (n : ℝ) / (2 * Real.log (n : ℝ)) ≤ (N : ℝ) := by
    have hN_ge : (n : ℝ) / Real.log (n : ℝ) - 1 ≤ (N : ℝ) := by
      have hdiv := Nat.div_add_mod n k
      have hmod : n % k < k := Nat.mod_lt n (by omega)
      have hR : (k : ℝ) * (N : ℝ) + ((n % k : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hdiv
      have hmodR : ((n % k : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast hmod
      have h1 : (n : ℝ) / (k : ℝ) - 1 ≤ (N : ℝ) := by
        rw [sub_le_iff_le_add, div_le_iff₀ hk_pos]; nlinarith
      exact (sub_le_sub_right (div_le_div_of_nonneg_left hnpos.le hk_pos hk_le_L) 1).trans h1
    have h2L_le_n : 2 * Real.log (n : ℝ) ≤ (n : ℝ) := by
      have hL1 : 1 ≤ Real.log (n : ℝ) := by linarith
      have h1 : 2 * Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 5 := by
        nlinarith [pow_le_pow_right₀ hL1 (show 1 ≤ 4 by omega)]
      have h2 : (n : ℝ) ^ (δ / 4) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by linarith)
      have h3 : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        rw [Real.sqrt_le_left hnpos.le]; nlinarith [show (100 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn100]
      linarith
    have h1 : 1 ≤ (n : ℝ) / (2 * Real.log (n : ℝ)) := (one_le_div (by positivity)).mpr h2L_le_n
    have h3 : (n : ℝ) / Real.log (n : ℝ) - 1 = (n : ℝ) / (2 * Real.log (n : ℝ)) + ((n : ℝ) / (2 * Real.log (n : ℝ)) - 1) := by ring
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith [show 0 < (n : ℝ) / (2 * Real.log (n : ℝ)) by positivity]
  have hlogN_ge : (1 - δ / 2) * Real.log (n : ℝ) ≤ Real.log (N : ℝ) := by
    have h2L : 2 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (δ / 2) := by
      have hL1 : 1 ≤ Real.log (n : ℝ) := by linarith
      have h1 : 2 * Real.log (n : ℝ) ≤ 16 * (Real.log (n : ℝ)) ^ 5 := by
        nlinarith [pow_le_pow_right₀ hL1 (show 1 ≤ 4 by omega)]
      have h2 : (n : ℝ) ^ (δ / 4) ≤ (n : ℝ) ^ (δ / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by linarith)
      linarith
    have hN_lb : (n : ℝ) ^ (1 - δ / 2) ≤ (N : ℝ) := by
      calc (n : ℝ) ^ (1 - δ / 2) = (n : ℝ) / (n : ℝ) ^ (δ / 2) := by rw [Real.rpow_sub hnpos, Real.rpow_one]
        _ ≤ (n : ℝ) / (2 * Real.log (n : ℝ)) := div_le_div_of_nonneg_left hnpos.le (by positivity) h2L
        _ ≤ (N : ℝ) := hN_ge_half
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hnpos _) hN_lb
    rwa [Real.log_rpow hnpos] at hlog
  have hlam_mlo : lambdaK k * (m_lo : ℝ) / (2 * (k : ℝ)) ≤ (1 - δ / 2) * Real.log (N : ℝ) := by
    have h1 : lambdaK k * (m_lo : ℝ) / (2 * (k : ℝ)) ≤ (1 - δ) * Real.log (n : ℝ) := by
      calc lambdaK k * (m_lo : ℝ) / (2 * (k : ℝ))
          ≤ lambdaK k * ((1 - δ) * thresh) / (2 * (k : ℝ)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm_lo_le hlam_pos.le) (by positivity)
        _ = (1 - δ) * Real.log (n : ℝ) := by dsimp [thresh]; field_simp [hlam_pos.ne', hk_pos.ne']
    have h2 : (1 - δ) ≤ (1 - δ / 2) * (1 - δ / 2) := by nlinarith
    nlinarith [hlogN_ge]
  have hmlo_ub : (m_lo : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (δ / 16) := by
    have h2k : (2 : ℝ) ^ k ≤ (n : ℝ) ^ (δ / 16) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.rpow_def_of_pos hnpos]
      apply Real.exp_le_exp.mpr
      have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      nlinarith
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
    calc (m_lo : ℝ) ≤ (1 - δ) * thresh := hm_lo_le
      _ ≤ thresh := by nlinarith
      _ ≤ (k : ℝ) * Real.log (n : ℝ) * (2 : ℝ) ^ k := hthresh_ub
      _ ≤ Real.log (n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (δ / 16) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hk_le_L hL_pos.le) h2k (by positivity) (by positivity)
      _ = (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (δ / 16) := by ring
  have hN_pow_ge : (n : ℝ) ^ (3 * δ / 8) ≤ (N : ℝ) ^ (δ / 2) := by
    rw [Real.rpow_def_of_pos hnpos, Real.rpow_def_of_pos hN_pos]
    apply Real.exp_le_exp.mpr
    have h1 : 3 * δ / 8 ≤ (δ / 2) * (1 - δ / 2) := by nlinarith
    nlinarith [hlogN_ge]
  have hkm2_ub : (k : ℝ) * (m_lo : ℝ) ^ 2 ≤ (Real.log (n : ℝ)) ^ 5 * (n : ℝ) ^ (δ / 8) := by
    have hk_le_L : (k : ℝ) ≤ Real.log (n : ℝ) := by linarith
    have hsq : (m_lo : ℝ) ^ 2 ≤ (Real.log (n : ℝ)) ^ 4 * (n : ℝ) ^ (δ / 8) := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hmlo_ub 2
      rw [mul_pow, ← pow_mul, ← Real.rpow_natCast ((n : ℝ) ^ (δ / 16)) 2,
        ← Real.rpow_mul hnpos.le] at h
      convert h using 2; ring
    have h1 := mul_le_mul hk_le_L hsq (sq_nonneg _) hL_pos.le
    linarith
  have hsmall : 2 * (k : ℝ) * (m_lo : ℝ) ^ 2 ≤ (N : ℝ) ^ (δ / 2) / 2 := by
    have hprod : (n : ℝ) ^ (δ / 8) * (n : ℝ) ^ (δ / 4) = (n : ℝ) ^ (3 * δ / 8) := by
      rw [← Real.rpow_add hnpos]; congr 1; ring
    calc 2 * (k : ℝ) * (m_lo : ℝ) ^ 2
        ≤ 2 * ((Real.log (n : ℝ)) ^ 5 * (n : ℝ) ^ (δ / 8)) := by linarith
      _ ≤ (1 / 2 : ℝ) * ((n : ℝ) ^ (δ / 4) * (n : ℝ) ^ (δ / 8)) := by
            have h1 : 4 * (Real.log (n : ℝ)) ^ 5 ≤ (n : ℝ) ^ (δ / 4) :=
              (mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 16)
                (pow_nonneg hL_pos.le 5)).trans hlog5
            calc
              _ = (1 / 2 : ℝ) * (4 * (Real.log (n : ℝ)) ^ 5 * (n : ℝ) ^ (δ / 8)) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hnpos.le _)) (by norm_num)
      _ = (n : ℝ) ^ (3 * δ / 8) / 2 := by rw [mul_comm ((n : ℝ) ^ (δ / 4)), hprod]; ring
      _ ≤ (N : ℝ) ^ (δ / 2) / 2 := by linarith
  have h2m_le_N : 2 * m_lo ≤ N := by
    have hR : 2 * (m_lo : ℝ) ≤ (N : ℝ) := by
      have h1 : 2 * (m_lo : ℝ) ≤ 2 * (k : ℝ) * (m_lo : ℝ) ^ 2 := by
        have hm1R : (1 : ℝ) ≤ (m_lo : ℝ) := by exact_mod_cast hm_lo_1
        have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
        nlinarith
      have h2 : (N : ℝ) ^ (δ / 2) ≤ (N : ℝ) := by
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
          have : 1 ≤ (n : ℝ) ^ (3 * δ / 8) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by positivity)
          have hpow1 : 1 ≤ (N : ℝ) ^ (δ / 2) := this.trans hN_pow_ge
          by_contra hlt; push_neg at hlt
          have := Real.rpow_lt_one hN_pos.le hlt (by positivity : 0 < δ / 2)
          linarith
        calc (N : ℝ) ^ (δ / 2) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
          _ = (N : ℝ) := Real.rpow_one _
      linarith
    exact_mod_cast hR
  -- Apply `disjoint_lower_quantitative`!
  have hq := disjoint_lower_quantitative hk2 hm_lo_1 h2m_le_N (by positivity : 0 < δ / 2) hlam_mlo hsmall
  have hmono : randomTournamentProb n (fun ori =>
      ¬ ∃ C : Finset (Fin k → Fin n),
        IsDisjointInjectiveSpernerCode (tournamentOfBits n ori) k C ∧
        (1 - η) * thresh ≤ (C.card : ℝ) ∧
        ∀ x ∈ C, ∀ i : Fin k, i.1 * N ≤ (x i).1 ∧ (x i).1 < (i.1 + 1) * N) ≤
      randomTournamentProb n (fun ori =>
      ¬ ∃ C : Finset (Fin k → Fin n),
        IsDisjointInjectiveSpernerCode (tournamentOfBits n ori) k C ∧ C.card = m_lo ∧
        ∀ x ∈ C, ∀ i : Fin k, i.1 * N ≤ (x i).1 ∧ (x i).1 < (i.1 + 1) * N) := by
    apply threshold_prob_mono
    rintro _ hnot ⟨C, hC, hCcard, hCblk⟩
    exact hnot ⟨C, hC, by rw [hCcard]; exact hm_lo_ge, hCblk⟩
  refine hmono.trans (hq.trans ?_)
  have hprod : (n : ℝ) ^ (δ / 8) * (n : ℝ) ^ (δ / 4) = (n : ℝ) ^ (3 * δ / 8) := by
    rw [← Real.rpow_add hnpos]; congr 1; ring
  calc 8 * (k : ℝ) * (m_lo : ℝ) ^ 2 / (N : ℝ) ^ (δ / 2)
      ≤ 8 * ((Real.log (n : ℝ)) ^ 5 * (n : ℝ) ^ (δ / 8)) / (n : ℝ) ^ (3 * δ / 8) :=
        div_le_div₀ (by positivity) (by linarith) (Real.rpow_pos_of_pos hnpos _) hN_pow_ge
    _ = 8 * (Real.log (n : ℝ)) ^ 5 / (n : ℝ) ^ (δ / 4) := by
        rw [← hprod]; field_simp [(Real.rpow_pos_of_pos hnpos _).ne']

set_option maxHeartbeats 2000000 in
/-- **Theorem 2, Part 1 (Disjoint-Alphabet Threshold, `k(n) = o(ln n)`):** -/
theorem thm2_part1_disjoint_threshold (k : ℕ → ℕ)
    (hk2 : ∀ᶠ n in Filter.atTop, 2 ≤ k n)
    (hk_o : Filter.Tendsto (fun n : ℕ => (k n : ℝ) / Real.log (n : ℝ)) Filter.atTop (nhds 0))
    {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let thresh := 2 * (k n : ℝ) * Real.log (n : ℝ) / lambdaK (k n)
      let N := n / k n
      randomTournamentProb n (fun ori =>
        |(disjointInjectiveSpernerMax (tournamentOfBits n ori) (k n) : ℝ) / thresh - 1| ≤ η ∧
        ∃ C : Finset (Fin (k n) → Fin n),
          IsDisjointInjectiveSpernerCode (tournamentOfBits n ori) (k n) C ∧
          (1 - η) * thresh ≤ (C.card : ℝ) ∧
          ∀ x ∈ C, ∀ i : Fin (k n), i.1 * N ≤ (x i).1 ∧ (x i).1 < (i.1 + 1) * N) ≥ 1 - ε := by
  set δ := min η (1 / 2) / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ η / 2 := by dsimp [δ]; linarith [min_le_left η (1 / 2)]
  have hδ_quarter : δ ≤ 1 / 4 := by dsimp [δ]; linarith [min_le_right η (1 / 2)]
  have hev_k_small : ∀ᶠ n : ℕ in Filter.atTop, (k n : ℝ) ≤ (δ / 16) * Real.log (n : ℝ) := by
    have h := Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hk_o (δ / 16) (by positivity))
    filter_upwards [h, Filter.eventually_ge_atTop 3] with n hn hn3
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hlog_pos] at hn
    exact hn.le
  have hev_log_big : ∀ᶠ n : ℕ in Filter.atTop,
      (16 / δ) * Real.log (2 / ε + 2) + 16 / δ + 100 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hev_log5 : ∀ᶠ n : ℕ in Filter.atTop,
      100 ≤ n ∧ (16 / ε + 16) * (Real.log (n : ℝ)) ^ 5 ≤ (n : ℝ) ^ (δ / 4) := by
    have h1 : Filter.Tendsto (fun x : ℝ => Real.log x ^ 5 / x ^ (δ / 4)) Filter.atTop (nhds 0) := by
      have h := isLittleO_log_rpow_rpow_atTop (5 : ℝ) (show 0 < δ / 4 by positivity)
      simpa [Real.rpow_natCast] using h.tendsto_div_nhds_zero
    have h2 := Filter.eventually_atTop.mpr
      (Metric.tendsto_atTop.mp (h1.comp tendsto_natCast_atTop_atTop) (1 / (16 / ε + 16)) (by positivity))
    filter_upwards [h2, Filter.eventually_ge_atTop 100] with n hn hn100
    refine ⟨hn100, ?_⟩
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    rw [Function.comp_apply, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity),
      div_lt_iff₀ (Real.rpow_pos_of_pos hnpos _)] at hn
    have hpos : (0 : ℝ) < 16 / ε + 16 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hn.le hpos.le
    rwa [← mul_assoc, mul_one_div_cancel hpos.ne', one_mul] at hmul
  filter_upwards [hk2, hev_k_small, hev_log_big, hev_log5] with n hk2n hk_small hlog_big ⟨hn100, hlog5⟩
  intro thresh N
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hL_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hk_pos : (0 : ℝ) < (k n : ℝ) := by exact_mod_cast (show 0 < k n by omega)
  have hlam_pos : 0 < lambdaK (k n) := lambdaK_pos hk2n
  have hlam_le1 : lambdaK (k n) ≤ 1 :=
    (lambdaK_bounds hk2n).2.trans (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
  have hthresh_ge : 2 * (k n : ℝ) * Real.log (n : ℝ) ≤ thresh := by
    dsimp [thresh]
    exact (le_div_iff₀ hlam_pos).mpr (mul_le_of_le_one_right (by positivity) hlam_le1)
  have hthresh_pos : 0 < thresh := by nlinarith
  have hlog_eps_nn : 0 ≤ (16 / δ) * Real.log (2 / ε + 2) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by linarith [show 0 < 2 / ε by positivity]))
  -- Lower bound failure probability `≤ ε / 2`:
  have hlow_prob : randomTournamentProb n (fun ori =>
      ¬ ∃ C : Finset (Fin (k n) → Fin n),
        IsDisjointInjectiveSpernerCode (tournamentOfBits n ori) (k n) C ∧
        (1 - η) * thresh ≤ (C.card : ℝ) ∧
        ∀ x ∈ C, ∀ i : Fin (k n), i.1 * N ≤ (x i).1 ∧ (x i).1 < (i.1 + 1) * N) ≤ ε / 2 := by
    have h1 := disjoint_lower_uniform_step hn100 hk2n hη hδ hδ_le hδ_quarter hk_small
      (by linarith only [hlog_big, hlog_eps_nn])
      ((mul_le_mul_of_nonneg_right
        (show (16 : ℝ) ≤ 16 / ε + 16 by linarith only [show 0 < 16 / ε by positivity])
        (pow_nonneg hL_pos.le 5)).trans hlog5)
    refine h1.trans ?_
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hnpos _)]
    have h2 : (16 / ε) * (Real.log (n : ℝ)) ^ 5 ≤ (n : ℝ) ^ (δ / 4) := by
      nlinarith [pow_nonneg hL_pos.le 5]
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ ε / 2 by positivity)
    have h4 : (ε / 2) * ((16 / ε) * (Real.log (n : ℝ)) ^ 5) = 8 * (Real.log (n : ℝ)) ^ 5 := by
      field_simp [hε.ne']; ring
    linarith
  -- Upper bound failure probability `≤ ε / 2`:
  set m_hi := Nat.floor ((1 + η) * thresh) + 1
  have hm_hi_gt : (1 + η) * thresh < (m_hi : ℝ) := by dsimp [m_hi]; push_cast; exact Nat.lt_floor_add_one _
  have hm_hi_1 : 1 ≤ m_hi := by omega
  have hup_prob : randomTournamentProb n (fun ori =>
      ¬ ((disjointInjectiveSpernerMax (tournamentOfBits n ori) (k n) : ℝ) ≤ (1 + η) * thresh)) ≤ ε / 2 := by
    have hsub : randomTournamentProb n (fun ori =>
        ¬ ((disjointInjectiveSpernerMax (tournamentOfBits n ori) (k n) : ℝ) ≤ (1 + η) * thresh)) ≤
        randomTournamentProb n (fun ori => m_hi ≤ disjointInjectiveSpernerMax (tournamentOfBits n ori) (k n)) := by
      apply threshold_prob_mono
      intro ori hnot
      have hgt : (1 + η) * thresh < (disjointInjectiveSpernerMax (tournamentOfBits n ori) (k n) : ℝ) :=
        lt_of_not_ge hnot
      have hfl : Nat.floor ((1 + η) * thresh) < disjointInjectiveSpernerMax (tournamentOfBits n ori) (k n) :=
        (Nat.floor_lt (by positivity)).mpr hgt
      omega
    refine hsub.trans ((disjointInjectiveSpernerMax_upper_prob_le (n := n) hk2n hm_hi_1).trans ?_)
    have hrew : (n : ℝ) ^ (k n * m_hi) * (pkParam (k n)) ^ (m_hi.choose 2) =
        Real.exp ((m_hi : ℝ) * ((k n : ℝ) * Real.log (n : ℝ) - lambdaK (k n) * ((m_hi : ℝ) - 1) / 2)) := by
      rw [← Real.rpow_natCast (n : ℝ), Real.rpow_def_of_pos hnpos,
        ← Real.rpow_natCast (pkParam (k n)), Real.rpow_def_of_pos (pkParam_pos hk2n), ← Real.exp_add]
      congr 1
      have hcho : (m_hi.choose 2 : ℝ) = (m_hi : ℝ) * ((m_hi : ℝ) - 1) / 2 := by
        rw [Nat.choose_two_right]
        have hdiv : m_hi * (m_hi - 1) / 2 * 2 = m_hi * (m_hi - 1) :=
          Nat.div_mul_cancel (Nat.even_mul_pred_self m_hi).two_dvd
        have hR : ((m_hi * (m_hi - 1) / 2 : ℕ) : ℝ) * 2 = (m_hi : ℝ) * ((m_hi : ℝ) - 1) := by
          have : ((m_hi * (m_hi - 1) : ℕ) : ℝ) = (m_hi : ℝ) * ((m_hi : ℝ) - 1) := by
            rw [Nat.cast_mul, Nat.cast_sub hm_hi_1, Nat.cast_one]
          rw [← this]; exact_mod_cast hdiv
        linarith
      rw [hcho, Nat.cast_mul]; unfold lambdaK; ring
    rw [hrew]
    have hδL : 16 ≤ δ * Real.log (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left (show 16 / δ ≤ Real.log (n : ℝ) by linarith) hδ.le
      rwa [mul_div_cancel₀ _ hδ.ne'] at h1
    have hδL_eps : 16 * Real.log (2 / ε) ≤ δ * Real.log (n : ℝ) := by
      have hlog_le : Real.log (2 / ε) ≤ Real.log (2 / ε + 2) := Real.log_le_log (by positivity) (by linarith)
      have h1 : (16 / δ) * Real.log (2 / ε) ≤ Real.log (n : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hlog_le (show 0 ≤ 16 / δ by positivity)
        linarith only [h, hlog_big, show 0 ≤ 16 / δ by positivity]
      have h2 := mul_le_mul_of_nonneg_left h1 hδ.le
      rwa [← mul_assoc, mul_div_cancel₀ _ hδ.ne'] at h2
    have hk1 : (1 : ℝ) ≤ (k n : ℝ) := by exact_mod_cast (show 1 ≤ k n by omega)
    have hL_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      linarith only [hlog_big, hlog_eps_nn, show 0 ≤ 16 / δ by positivity]
    have hlam_m_ge : (1 + δ) * (k n : ℝ) * Real.log (n : ℝ) ≤ lambdaK (k n) * ((m_hi : ℝ) - 1) / 2 := by
      have h1' : lambdaK (k n) * ((1 + η) * thresh - 1) / 2 =
          (1 + η) * (k n : ℝ) * Real.log (n : ℝ) - lambdaK (k n) / 2 := by
        dsimp [thresh]; field_simp [hlam_pos.ne']
      have hroom : lambdaK (k n) / 2 ≤ (η - δ) * (k n : ℝ) * Real.log (n : ℝ) := by
        calc
          _ ≤ (1 / 2 : ℝ) := by linarith only [hlam_le1]
          _ ≤ δ * Real.log (n : ℝ) := by linarith only [hδL]
          _ ≤ (k n : ℝ) * (δ * Real.log (n : ℝ)) := le_mul_of_one_le_left (by positivity) hk1
          _ = δ * (k n : ℝ) * Real.log (n : ℝ) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith only [hδ_le]) hk_pos.le) hL_pos.le
      calc
        _ ≤ (1 + η) * (k n : ℝ) * Real.log (n : ℝ) - lambdaK (k n) / 2 := by
          linarith only [hroom]
        _ = _ := h1'.symm
        _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sub_le_sub_right hm_hi_gt.le 1) hlam_pos.le) (by norm_num)
    have hm_ge2 : (2 : ℝ) ≤ (m_hi : ℝ) := by
      calc
        2 ≤ 2 * (k n : ℝ) := by linarith only [hk1]
        _ ≤ 2 * (k n : ℝ) * Real.log (n : ℝ) := le_mul_of_one_le_right (by positivity) hL_ge1
        _ ≤ thresh := hthresh_ge
        _ ≤ (1 + η) * thresh := le_mul_of_one_le_left hthresh_pos.le (by linarith only [hη])
        _ ≤ _ := hm_hi_gt.le
    have hexp_le : (m_hi : ℝ) * ((k n : ℝ) * Real.log (n : ℝ) - lambdaK (k n) * ((m_hi : ℝ) - 1) / 2) ≤
        -Real.log (2 / ε) := by
      have hgap : (k n : ℝ) * Real.log (n : ℝ) - lambdaK (k n) * ((m_hi : ℝ) - 1) / 2 ≤
          -(δ * (k n : ℝ) * Real.log (n : ℝ)) := by linarith only [hlam_m_ge]
      have hscale : δ * Real.log (n : ℝ) ≤ (m_hi : ℝ) * (δ * (k n : ℝ) * Real.log (n : ℝ)) := by
        calc
          _ ≤ (k n : ℝ) * (δ * Real.log (n : ℝ)) := le_mul_of_one_le_left (by positivity) hk1
          _ = δ * (k n : ℝ) * Real.log (n : ℝ) := by ring
          _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith only [hm_ge2])
      have hlog : Real.log (2 / ε) ≤ δ * Real.log (n : ℝ) := by
        linarith only [hδL_eps, hδL]
      exact (mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg _)).trans
        (by rw [mul_neg]; exact neg_le_neg (hlog.trans hscale))
    calc Real.exp ((m_hi : ℝ) * ((k n : ℝ) * Real.log (n : ℝ) - lambdaK (k n) * ((m_hi : ℝ) - 1) / 2))
        ≤ Real.exp (-Real.log (2 / ε)) := Real.exp_le_exp.mpr hexp_le
      _ = ε / 2 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  -- Combine upper and lower events via `randomTournamentProb_and_ge`!
  have hcomb := randomTournamentProb_and_ge
    (fun ori => (disjointInjectiveSpernerMax (tournamentOfBits n ori) (k n) : ℝ) ≤ (1 + η) * thresh)
    (fun ori => ∃ C : Finset (Fin (k n) → Fin n),
      IsDisjointInjectiveSpernerCode (tournamentOfBits n ori) (k n) C ∧
      (1 - η) * thresh ≤ (C.card : ℝ) ∧
      ∀ x ∈ C, ∀ i : Fin (k n), i.1 * N ≤ (x i).1 ∧ (x i).1 < (i.1 + 1) * N)
    hup_prob hlow_prob
  have hmono : randomTournamentProb n (fun ori =>
      ((disjointInjectiveSpernerMax (tournamentOfBits n ori) (k n) : ℝ) ≤ (1 + η) * thresh) ∧
      (∃ C : Finset (Fin (k n) → Fin n),
        IsDisjointInjectiveSpernerCode (tournamentOfBits n ori) (k n) C ∧
        (1 - η) * thresh ≤ (C.card : ℝ) ∧
        ∀ x ∈ C, ∀ i : Fin (k n), i.1 * N ≤ (x i).1 ∧ (x i).1 < (i.1 + 1) * N)) ≤
      randomTournamentProb n (fun ori =>
        |(disjointInjectiveSpernerMax (tournamentOfBits n ori) (k n) : ℝ) / thresh - 1| ≤ η ∧
        ∃ C : Finset (Fin (k n) → Fin n),
          IsDisjointInjectiveSpernerCode (tournamentOfBits n ori) (k n) C ∧
          (1 - η) * thresh ≤ (C.card : ℝ) ∧
          ∀ x ∈ C, ∀ i : Fin (k n), i.1 * N ≤ (x i).1 ∧ (x i).1 < (i.1 + 1) * N) := by
    apply threshold_prob_mono
    rintro ori ⟨hup, ⟨C, hC, hCge, hCblk⟩⟩
    refine ⟨?_, ⟨C, hC, hCge, hCblk⟩⟩
    have hdk_ge : (C.card : ℝ) ≤ (disjointInjectiveSpernerMax (tournamentOfBits n ori) (k n) : ℝ) := by
      have hsup := Finset.le_sup (f := fun C' : Finset (Fin (k n) → Fin n) =>
        if IsDisjointInjectiveSpernerCode (tournamentOfBits n ori) (k n) C' then C'.card else 0) (Finset.mem_univ C)
      rw [if_pos hC] at hsup
      exact_mod_cast hsup
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hthresh_pos]; linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hthresh_pos]; linarith
  linarith

/-! ### Part 2: Overlapping-alphabet simultaneous threshold (`2 ≤ k ≤ K(n) = o(√(ln n))`) -/

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
