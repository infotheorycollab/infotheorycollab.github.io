import InfoTheory.PaperProofs.LdpIndependenceInteractivitySupport.SmallAlphaRegime
import InfoTheory.PaperProofs.LdpIndependenceInteractivitySupport.LargeF
import InfoTheory.PaperProofs.LdpIndependenceInteractivitySupport.NiUpperBound
import InfoTheory.PaperProofs.LdpIndependenceInteractivitySupport.FourSwapMartingale
import InfoTheory.PaperProofs.LdpIndependenceInteractivitySupport.DMatching

/-!
# Main Theorems: Universal NI–SI Collapse (Theorem 1) and Five-Regime Evaluation (Theorem 2)

Assembles all five regimes of the manuscript into:
- **Theorem 1** (`universal_ni_si_collapse`): There exist universal constants `0 < c₁ ≤ C₁` such that
  for every `k ≥ 2`, every feasible `α ∈ (0, 1)` (`h(k) ≤ F(k, α)`), and every `ε ∈ (0, 1]`,
    `c₁ / (ε² R(k, α)) ≤ n_SI(k, α, ε) ≤ n_NI(k, α, ε) ≤ C₁ / (ε² R(k, α))`.
- **Theorem 2** (`five_regime_variational_eval`): There exist universal constants `K₀ ≥ 2`, `c > 0`, `C > 0`,
  and positive two-sided asymptotic constants such that for every `k ≥ K₀` and every feasible `α ∈ (0, 1)`,
  `1 / R(k, α)` satisfies all five regime bounds:
  1. Small-distance (`α ≤ 1/6`): `1 / R ≍ k² / α²`
  2. Large-`F` (`α ≥ 1/6`, `F ≥ 100 √k`): `1 / R ≍ k F`
  3. Intermediate near-one (`F ≤ 100 √k`, `g ≥ C √(√k log k)`): `1 / R ≍ k g`
  4. Extreme near-one (`F ≤ 100 √k`, `g ≤ c √(√k)`): `1 / R ≍ k`
  5. Transition window (`c √(√k) < g < C √(√k log k)`): `k ≲ 1 / R ≲ k g`.
-/

namespace InfoTheory.PaperProofs.LdpIndependenceInteractivity

open scoped BigOperators
open InfoTheory

/-- Helper: for any `C > 0`, choosing `K_gap := (Nat.ceil (5 * C) + 1) ^ 24`, every `k ≥ K_gap`
    satisfies `C * √(√k * log k) ≤ k ^ (1/3)`. -/
private lemma gap_overlap_bound {C : ℝ} (hC : 0 < C) :
    ∃ K_gap : ℕ, 2 ≤ K_gap ∧
      ∀ {k : ℕ}, K_gap ≤ k →
        C * Real.sqrt (Real.sqrt (k : ℝ) * Real.log (k : ℝ)) ≤ (k : ℝ) ^ ((1 : ℝ) / 3) := by
  let M : ℕ := Nat.ceil (5 * C) + 1
  refine ⟨max 2 (M ^ 24), le_max_left _ _, ?_⟩
  intro k hk
  have hk2 : 2 ≤ k := le_trans (le_max_left _ _) hk
  have hkM : M ^ 24 ≤ k := le_trans (le_max_right _ _) hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  set r : ℝ := (k : ℝ) ^ ((1 : ℝ) / 24)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hk_pos _
  have hr24 : r ^ 24 = (k : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]
    norm_num
  have hr12 : r ^ 12 = Real.sqrt (k : ℝ) := by
    have h1 : (r ^ 12) ^ 2 = (k : ℝ) := by rw [← pow_mul, hr24]
    have h2 := congrArg Real.sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  have hr8 : r ^ 8 = (k : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]
    norm_num
  have hr_ge_M : (M : ℝ) ≤ r := by
    have h1 : (M : ℝ) ^ 24 ≤ (k : ℝ) := by exact_mod_cast hkM
    have h2 : (M : ℝ) ^ 24 ≤ r ^ 24 := by linarith [hr24]
    by_contra hlt; push Not at hlt
    have := pow_lt_pow_left₀ hlt hr_pos.le (by norm_num : 24 ≠ 0)
    linarith
  have hr_ge_1 : (1 : ℝ) ≤ r := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by dsimp [M]; omega)
    linarith
  have hr_ge_5C : 5 * C ≤ r := by
    have h1 : 5 * C ≤ (Nat.ceil (5 * C) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (5 * C) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (show Nat.ceil (5 * C) ≤ M by dsimp [M]; omega)
    linarith
  have hlogk : Real.log (k : ℝ) ≤ 24 * r := by
    have h1 : Real.log (k : ℝ) = 24 * Real.log r := by
      rw [← hr24, Real.log_pow]; ring
    have h2 : Real.log r ≤ r := (Real.log_le_sub_one_of_pos hr_pos).trans (by linarith)
    linarith
  have hsq_le : Real.sqrt (Real.sqrt (k : ℝ) * Real.log (k : ℝ)) ≤ 5 * r ^ 7 := by
    have h1 : Real.sqrt (k : ℝ) * Real.log (k : ℝ) ≤ (5 * r ^ 7) ^ 2 := by
      have h2 : Real.sqrt (k : ℝ) * Real.log (k : ℝ) ≤ r ^ 12 * (24 * r) := by
        rw [← hr12]
        exact mul_le_mul_of_nonneg_left hlogk (by positivity)
      have hr13_le : r ^ 13 ≤ r ^ 14 := by
        have := mul_le_mul_of_nonneg_left hr_ge_1 (pow_nonneg hr_pos.le 13)
        linarith [show r ^ 13 * r = r ^ 14 by ring]
      have hr13_nn : 0 ≤ r ^ 13 := pow_nonneg hr_pos.le 13
      linarith [show r ^ 12 * (24 * r) = 24 * r ^ 13 by ring,
        show (5 * r ^ 7) ^ 2 = 25 * r ^ 14 by ring]
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  calc C * Real.sqrt (Real.sqrt (k : ℝ) * Real.log (k : ℝ))
      ≤ C * (5 * r ^ 7) := mul_le_mul_of_nonneg_left hsq_le hC.le
    _ = (5 * C) * r ^ 7 := by ring
    _ ≤ r * r ^ 7 := mul_le_mul_of_nonneg_right hr_ge_5C (pow_nonneg hr_pos.le 7)
    _ = r ^ 8 := by ring
    _ = (k : ℝ) ^ ((1 : ℝ) / 3) := hr8

/-- **Theorem 1 (Universal Collapse of SI vs. NI Sample Complexity)**:
    There exist universal constants `0 < c₁ ≤ C₁` such that for every `k ≥ 2`, every feasible
    `α ∈ (0, 1)` (`h(k) ≤ F(k, α)`), and every `ε ∈ (0, 1]`,
      `c₁ / (ε² R(k, α)) ≤ n_SI(k, α, ε) ≤ n_NI(k, α, ε) ≤ C₁ / (ε² R(k, α))`. -/
theorem universal_ni_si_collapse :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ c₁ ≤ C₁ ∧
      ∀ {k : ℕ} {α ε : ℝ}, 2 ≤ k → 0 < α → α < 1 →
        hParam k ≤ FParam k α → 0 < ε → ε ≤ 1 →
        c₁ / (ε ^ 2 * variationalK k α) ≤ (nSI k α ε : ℝ) ∧
        nSI k α ε ≤ nNI k α ε ∧
        (nNI k α ε : ℝ) ≤ C₁ / (ε ^ 2 * variationalK k α) := by
  obtain ⟨C₁, hC₁_pos, hNI_ub⟩ := ni_upper_bound
  obtain ⟨K₁_coll, c₂, _c_coll, _hK₁_106, hc₂_pos, _, hcoll⟩ := layer_cake_collision_and_greedy_pairing
  obtain ⟨K₁_sw, c₃, _hKsw_106, hc₃_pos, hsw⟩ := four_swap_si_converse
  obtain ⟨K₂, c₁_dm, C_dm, hK₂_10, hc₁dm_pos, hCdm_pos, hdm⟩ := pseudorandom_d_matching
  obtain ⟨K_gap, _hKgap2, hgap⟩ := gap_overlap_bound hCdm_pos
  let K₀ : ℕ := max (max K₁_coll K₁_sw) (max K₂ K_gap)
  have hK₀_pos : 0 < K₀ := by
    have : 2 ≤ K₀ := le_trans _hKgap2 (le_trans (le_max_right _ _) (le_max_right _ _))
    omega
  have he_pos : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos)
  let c_i : ℝ := 8 / (729 * (Real.exp 1 - 1) ^ 2)
  let c_ii : ℝ := 2 / (81 * (K₀ : ℝ) * (Real.exp 1 - 1) ^ 2)
  let c_iii : ℝ := 1 / (2673 * (Real.exp 1 - 1) ^ 2)
  let c_v : ℝ := (c₁_dm * c₂) / (36 * (Real.exp 1 - 1) ^ 2)
  let c₁ : ℝ := min C₁ (min (min c_i c_ii) (min c_iii (min c₃ c_v)))
  have hc₁_pos : 0 < c₁ := by
    have hci : 0 < c_i := by dsimp [c_i]; positivity
    have hcii : 0 < c_ii := by dsimp [c_ii]; positivity
    have hciii : 0 < c_iii := by dsimp [c_iii]; positivity
    have hcv : 0 < c_v := by dsimp [c_v]; positivity
    exact lt_min hC₁_pos (lt_min (lt_min hci hcii) (lt_min hciii (lt_min hc₃_pos hcv)))
  have hc₁_le_C₁ : c₁ ≤ C₁ := min_le_left _ _
  refine ⟨c₁, C₁, hc₁_pos, hc₁_le_C₁, ?_⟩
  intro k α ε hk hα0 hα1 hF_lo hε0 hε1
  have hkpos : 0 < k := by omega
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hkpos
  have hR_env := variational_attainment_and_envelope hk hα0 hF_lo
  set R : ℝ := variationalK k α
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) hR_env.2.1
  -- NI upper bound gives an achievable NI protocol, hence both nSI ≤ nNI and nNI ≤ C₁/(ε² R)
  obtain ⟨n₀, hn₀_pos, hNI_ach, hn₀_ub⟩ := hNI_ub k hk α ε hα0 hα1 hF_lo hε0 hε1
  have hSI_le_NI : nSI k α ε ≤ nNI k α ε := nSI_le_nNI k α ε ⟨n₀, hn₀_pos, hNI_ach⟩
  have hNI_le : (nNI k α ε : ℝ) ≤ C₁ / (ε ^ 2 * R) := by
    have hle : nNI k α ε ≤ n₀ := Nat.sInf_le ⟨hn₀_pos, hNI_ach⟩
    exact (show (nNI k α ε : ℝ) ≤ (n₀ : ℝ) by exact_mod_cast hle).trans hn₀_ub
  -- Per-protocol SI lower bound across all 5 regimes
  have hSI_proto : ∀ (n : ℕ) (mU mZ : ℕ) (proto : PublicCoinSIProtocol k n ε (Fin mU) (Fin mZ)),
      SolvesIndependenceTesting proto α → c₁ / (ε ^ 2 * R) ≤ (n : ℝ) := by
    intro n mU mZ proto hsol
    by_cases hα6 : α ≤ 1 / 6
    · -- Regime (i): α ≤ 1/6
      have hsm := small_alpha_regime hk hα0 hα6
      have hn_lb := hsm.2.2.2 hε0 hε1 proto hsol
      have hci_ge : c₁ ≤ c_i := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
      have hstep : c₁ / (ε ^ 2 * R) ≤ 2 * (k : ℝ) ^ 2 / (729 * (Real.exp 1 - 1) ^ 2 * ε ^ 2 * α ^ 2) := by
        calc c₁ / (ε ^ 2 * R)
            ≤ c_i / (ε ^ 2 * R) := div_le_div_of_nonneg_right hci_ge (by positivity)
          _ ≤ c_i / (ε ^ 2 * (4 * α ^ 2 / (k : ℝ) ^ 2)) :=
              div_le_div_of_nonneg_left (by dsimp [c_i]; positivity) (by positivity)
                (mul_le_mul_of_nonneg_left hsm.2.1 (sq_nonneg ε))
          _ = 2 * (k : ℝ) ^ 2 / (729 * (Real.exp 1 - 1) ^ 2 * ε ^ 2 * α ^ 2) := by
              dsimp [c_i]; field_simp [he_pos.ne', hε0.ne', hα0.ne', hkR.ne']; ring
      exact hstep.trans hn_lb
    · push Not at hα6
      by_cases hk_lt : k < K₀
      · -- Regime (ii): k < K₀ and α > 1/6
        have hdiag_alt : AlternativeK k α (uniformDiag k hkpos) :=
          (scaledOverlap_le_FParam_iff hkpos _ α).mp (by rw [scaledOverlap_uniformDiag k (by omega)]; exact hF_lo)
        have hn_lb := universal_diag_si_converse hk hε0 hε1 proto hsol hdiag_alt
        have hR_ge : 1 / (9 * (k : ℝ) ^ 2) ≤ R := by
          have h1 : (1 / 36 : ℝ) ≤ α ^ 2 := by nlinarith
          have h2 : 4 * (1 / 36 : ℝ) / (k : ℝ) ^ 2 ≤ 4 * α ^ 2 / (k : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
          exact (show 1 / (9 * (k : ℝ) ^ 2) = 4 * (1 / 36 : ℝ) / (k : ℝ) ^ 2 by ring).trans_le
            (h2.trans hR_env.2.1)
        have hcii_ge : c₁ ≤ c_ii := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
        have hkK0 : (k : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hk_lt.le
        have hstep : c₁ / (ε ^ 2 * R) ≤ 2 * (k : ℝ) / (9 * (Real.exp 1 - 1) ^ 2 * ε ^ 2) := by
          calc c₁ / (ε ^ 2 * R)
              ≤ c_ii / (ε ^ 2 * R) := div_le_div_of_nonneg_right hcii_ge (by positivity)
            _ ≤ c_ii / (ε ^ 2 * (1 / (9 * (k : ℝ) ^ 2))) :=
                div_le_div_of_nonneg_left (by dsimp [c_ii]; positivity) (by positivity)
                  (mul_le_mul_of_nonneg_left hR_ge (sq_nonneg ε))
            _ = (2 * (k : ℝ) / (9 * (Real.exp 1 - 1) ^ 2 * ε ^ 2)) * ((k : ℝ) / (K₀ : ℝ)) := by
                dsimp [c_ii]; field_simp [he_pos.ne', hε0.ne', hkR.ne', (Nat.cast_pos.mpr hK₀_pos).ne']; ring
            _ ≤ (2 * (k : ℝ) / (9 * (Real.exp 1 - 1) ^ 2 * ε ^ 2)) * 1 :=
                mul_le_mul_of_nonneg_left (div_le_one_of_le₀ hkK0 (by positivity)) (by positivity)
            _ = 2 * (k : ℝ) / (9 * (Real.exp 1 - 1) ^ 2 * ε ^ 2) := mul_one _
        exact hstep.trans hn_lb
      · push Not at hk_lt
        by_cases hF100 : 100 * Real.sqrt (k : ℝ) ≤ FParam k α
        · -- Regime (iii): k ≥ K₀, α > 1/6, F ≥ 100 √k
          have hR_ge : 1 / (36 * (k : ℝ) * FParam k α) ≤ R :=
            variationalK_ge_largeF hk hα6.le hα1 hF_lo
          have hlg := large_F_upper_and_converse hk hα6.le hα1 hF100
          have hn_lb := hlg.2.2 hε0 hε1 proto hsol
          have hF_pos : 0 < FParam k α := lt_of_lt_of_le (by positivity) hF100
          have hciii_ge : c₁ ≤ c_iii := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
          have hstep : c₁ / (ε ^ 2 * R) ≤ 4 * (k : ℝ) * FParam k α / (297 * (Real.exp 1 - 1) ^ 2 * ε ^ 2) := by
            calc c₁ / (ε ^ 2 * R)
                ≤ c_iii / (ε ^ 2 * R) := div_le_div_of_nonneg_right hciii_ge (by positivity)
              _ ≤ c_iii / (ε ^ 2 * (1 / (36 * (k : ℝ) * FParam k α))) :=
                  div_le_div_of_nonneg_left (by dsimp [c_iii]; positivity) (by positivity)
                    (mul_le_mul_of_nonneg_left hR_ge (sq_nonneg ε))
              _ = 4 * (k : ℝ) * FParam k α / (297 * (Real.exp 1 - 1) ^ 2 * ε ^ 2) := by
                  dsimp [c_iii]; field_simp [he_pos.ne', hε0.ne', hkR.ne', hF_pos.ne']; ring
          exact hstep.trans hn_lb
        · push Not at hF100
          by_cases hg_cube : gParam k α ≤ (k : ℝ) ^ ((1 : ℝ) / 3)
          · -- Regime (iv): k ≥ K₀, F ≤ 100 √k, g ≤ k^(1/3)
            have hk_sw : K₁_sw ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk_lt
            have hn_lb := hsw hk_sw hF_lo hF100.le hg_cube hε0 hε1 proto hsol
            have hc3_ge : c₁ ≤ c₃ :=
              (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
            exact (div_le_div_of_nonneg_right hc3_ge (by positivity)).trans hn_lb
          · -- Regime (v): k ≥ K₀, F ≤ 100 √k, k^(1/3) < g (hence C_dm √(√k log k) ≤ g)
            push Not at hg_cube
            have hk_K₂ : K₂ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk_lt
            have hk_gap : K_gap ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk_lt
            have hk_coll : K₁_coll ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk_lt
            have hg_dm : C_dm * Real.sqrt (Real.sqrt (k : ℝ) * Real.log (k : ℝ)) ≤ gParam k α :=
              (hgap hk_gap).trans hg_cube.le
            set d : ℕ := Nat.floor (c₁_dm * gParam k α)
            obtain ⟨hd, ω, hfst, hsnd, _, hP_alt, hP_frob⟩ := hdm hk_K₂ hF_lo hF100.le hg_dm
            let PG := matchingDist (by omega) hd ω
            have hsub : IsUniformSubsquare k PG := by
              refine ⟨fun i j hij => ?_, fun i => ?_, fun j => ?_⟩
              · rcases hij with hi | hj <;> omega
              · dsimp only [PG]; rw [hfst i, if_pos i.2]
              · dsimp only [PG]; rw [hsnd j, if_pos j.2]
            have hfrob_pos : 0 < frobeniusSqK PG := by
              have hle : R ≤ frobeniusSqK PG :=
                csInf_le ⟨0, by rintro _ ⟨Q, _, rfl⟩; exact frobeniusSqK_nonneg Q⟩ ⟨PG, hP_alt, rfl⟩
              exact lt_of_lt_of_le hR_pos hle
            have hn_lb := subsquare_si_converse_small_eps hk le_rfl hε0 hε1 proto hsol PG hP_alt hsub hfrob_pos
            have hR_ge : c₂ / ((k : ℝ) * gParam k α) ≤ R := (hcoll hk_coll hF_lo hF100.le).1
            have hg_pos : 0 < gParam k α := by
              dsimp [gParam]; linarith [le_max_right (FParam k α - Real.sqrt (k : ℝ)) 0]
            have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
            have hc1g_lt_2d : c₁_dm * gParam k α ≤ 2 * (d : ℝ) := by
              have hlt : c₁_dm * gParam k α < (d : ℝ) + 1 := Nat.lt_floor_add_one _
              have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
              linarith
            have hfrob_ub : frobeniusSqK PG ≤ 8 / (c₁_dm * (k : ℝ) * gParam k α) := by
              refine hP_frob.trans ?_
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [hc1g_lt_2d, hkR]
            have hcv_ge : c₁ ≤ c_v :=
              (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
            have hstep : c₁ / (ε ^ 2 * R) ≤ 2 / (9 * (Real.exp 1 - 1) ^ 2 * ε ^ 2 * frobeniusSqK PG) := by
              calc c₁ / (ε ^ 2 * R)
                  ≤ c_v / (ε ^ 2 * R) := div_le_div_of_nonneg_right hcv_ge (by positivity)
                _ ≤ c_v / (ε ^ 2 * (c₂ / ((k : ℝ) * gParam k α))) :=
                    div_le_div_of_nonneg_left (by dsimp [c_v]; positivity) (by positivity)
                      (mul_le_mul_of_nonneg_left hR_ge (sq_nonneg ε))
                _ = 2 / (9 * (Real.exp 1 - 1) ^ 2 * ε ^ 2 * (8 / (c₁_dm * (k : ℝ) * gParam k α))) := by
                    dsimp [c_v]; field_simp [he_pos.ne', hε0.ne', hkR.ne', hg_pos.ne', hc₁dm_pos.ne', hc₂_pos.ne']; ring
                _ ≤ 2 / (9 * (Real.exp 1 - 1) ^ 2 * ε ^ 2 * frobeniusSqK PG) :=
                    div_le_div_of_nonneg_left (by norm_num) (by positivity)
                      (mul_le_mul_of_nonneg_left hfrob_ub (by positivity))
            exact hstep.trans hn_lb
  -- Convert per-protocol lower bound to nSI k α ε via Nat.sInf_mem
  have hSI_ne : ({ n : ℕ | 1 ≤ n ∧ AchievableSI k n α ε }).Nonempty := by
    obtain ⟨mU, mZ, proto, _, hsol⟩ := hNI_ach
    exact ⟨n₀, hn₀_pos, mU, mZ, proto, hsol⟩
  have hSI_mem := Nat.sInf_mem hSI_ne
  obtain ⟨_, mU, mZ, proto, hsol⟩ := hSI_mem
  exact ⟨hSI_proto (nSI k α ε) mU mZ proto hsol, hSI_le_NI, hNI_le⟩

/-- **Theorem 1 (General Alphabet Form)**: Universal NI–SI collapse over all countable-output,
    arbitrary-public-randomness public-coin SI and NI `ε`-LDP protocols (`nSI_general`,
    `nNI_general`), obtained via Remark 1 (`finite_alphabet_compression`). -/
theorem universal_ni_si_collapse_general :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ c₁ ≤ C₁ ∧
      ∀ {k : ℕ} {α ε : ℝ}, 2 ≤ k → 0 < α → α < 1 →
        hParam k ≤ FParam k α → 0 < ε → ε ≤ 1 →
        c₁ / (ε ^ 2 * variationalK k α) ≤ (nSI_general k α ε : ℝ) ∧
        nSI_general k α ε ≤ nNI_general k α ε ∧
        (nNI_general k α ε : ℝ) ≤ C₁ / (ε ^ 2 * variationalK k α) := by
  obtain ⟨c₁, C₁, hc₁, hc₁C₁, hcol⟩ := universal_ni_si_collapse
  obtain ⟨_, _, hNI_ub⟩ := ni_upper_bound
  refine ⟨c₁, C₁, hc₁, hc₁C₁, ?_⟩
  intro k α ε hk hα0 hα1 hF_lo hε0 hε1
  have hfin := hcol hk hα0 hα1 hF_lo hε0 hε1
  have heq : nSI_general k α ε = nSI k α ε := nSI_general_eq_nSI (by omega) hε0.le
  obtain ⟨n₀, hn₀_pos, hNI_ach, _⟩ := hNI_ub k hk α ε hα0 hα1 hF_lo hε0 hε1
  have hSI_le_NI : nSI_general k α ε ≤ nNI_general k α ε :=
    nSI_general_le_nNI_general k α ε ⟨n₀, hn₀_pos, achievableNI_imp_generalAchievableNI hNI_ach⟩
  have hNI_le : nNI_general k α ε ≤ nNI k α ε :=
    nNI_general_le_nNI k α ε ⟨n₀, hn₀_pos, hNI_ach⟩
  refine ⟨?_, hSI_le_NI, ?_⟩
  · rw [heq]; exact hfin.1
  · exact (show (nNI_general k α ε : ℝ) ≤ (nNI k α ε : ℝ) by exact_mod_cast hNI_le).trans hfin.2.2

/-- **Theorem 2 (Asymptotic Evaluation of `1 / R(k, α)` Across Feasible Regimes)**:
    There exist universal constants `K₀ ≥ 2`, `c > 0`, `C > 0`, and positive two-sided constants
    `a₁ ≤ b₁`, `a₂ ≤ b₂`, `a₃ ≤ b₃`, `a₄ ≤ b₄`, `a₅ ≤ b₅` such that for every `k ≥ K₀` and every
    feasible `α ∈ (0, 1)` (`h(k) ≤ F(k, α)`):
    1. Small-distance (`α ≤ 1/6`): `a₁ * (k² / α²) ≤ 1 / R ≤ b₁ * (k² / α²)`;
    2. Large-`F` (`α ≥ 1/6` and `F ≥ 100 √k`): `a₂ * (k F) ≤ 1 / R ≤ b₂ * (k F)`;
    3. Intermediate near-one (`F ≤ 100 √k` and `g ≥ C √(√k log k)`): `a₃ * (k g) ≤ 1 / R ≤ b₃ * (k g)`;
    4. Extreme near-one (`F ≤ 100 √k` and `g ≤ c √(√k)`): `a₄ * k ≤ 1 / R ≤ b₄ * k`;
    5. Transition window (`F ≤ 100 √k` and `c √(√k) < g < C √(√k log k)`): `a₅ * k ≤ 1 / R ≤ b₅ * (k g)`. -/
theorem five_regime_variational_eval :
    ∃ (K₀ : ℕ) (c C a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅ : ℝ),
      2 ≤ K₀ ∧ 0 < c ∧ 0 < C ∧
      0 < a₁ ∧ a₁ ≤ b₁ ∧ 0 < a₂ ∧ a₂ ≤ b₂ ∧ 0 < a₃ ∧ a₃ ≤ b₃ ∧
      0 < a₄ ∧ a₄ ≤ b₄ ∧ 0 < a₅ ∧ a₅ ≤ b₅ ∧
      ∀ {k : ℕ} {α : ℝ}, K₀ ≤ k → 0 < α → α < 1 → hParam k ≤ FParam k α →
        let R := variationalK k α
        let F := FParam k α
        let s := Real.sqrt (k : ℝ)
        let g := gParam k α
        -- Regime 1: Small-distance (α ≤ 1/6)
        (α ≤ 1 / 6 → a₁ * ((k : ℝ) ^ 2 / α ^ 2) ≤ 1 / R ∧ 1 / R ≤ b₁ * ((k : ℝ) ^ 2 / α ^ 2)) ∧
        -- Regime 2: Large-F (α ≥ 1/6 and F ≥ 100 s)
        (1 / 6 ≤ α → 100 * s ≤ F → a₂ * ((k : ℝ) * F) ≤ 1 / R ∧ 1 / R ≤ b₂ * ((k : ℝ) * F)) ∧
        -- Regime 3: Intermediate near-one (F ≤ 100 s and g ≥ C √(s log k))
        (F ≤ 100 * s → C * Real.sqrt (s * Real.log (k : ℝ)) ≤ g →
          a₃ * ((k : ℝ) * g) ≤ 1 / R ∧ 1 / R ≤ b₃ * ((k : ℝ) * g)) ∧
        -- Regime 4: Extreme near-one (F ≤ 100 s and g ≤ c √s)
        (F ≤ 100 * s → g ≤ c * Real.sqrt s →
          a₄ * (k : ℝ) ≤ 1 / R ∧ 1 / R ≤ b₄ * (k : ℝ)) ∧
        -- Regime 5: Transition window (F ≤ 100 s and c √s < g < C √(s log k))
        (F ≤ 100 * s → c * Real.sqrt s < g → g < C * Real.sqrt (s * Real.log (k : ℝ)) →
          a₅ * (k : ℝ) ≤ 1 / R ∧ 1 / R ≤ b₅ * ((k : ℝ) * g)) := by
  obtain ⟨K₁, c₂, c_coll, hK₁_106, hc₂_pos, hc_coll_pos, hcoll⟩ := layer_cake_collision_and_greedy_pairing
  obtain ⟨K₂, c₁_dm, C_dm, hK₂_10, hc₁dm_pos, hCdm_pos, hdm⟩ := pseudorandom_d_matching
  -- Choose K₀ = max K₁ K₂ and explicit constants matching all 5 regimes
  let K₀ : ℕ := max K₁ K₂
  have hK₀_2 : 2 ≤ K₀ := by
    have : 1000000 ≤ K₀ := le_trans hK₁_106 (le_max_left _ _)
    omega
  -- Note a₃ = min (c₁_dm / 8) (1 / c₂) and b₃ = max (c₁_dm / 8) (1 / c₂) guarantees a₃ ≤ b₃ cleanly
  -- Even simpler: c₁_dm = 1/10^9 ≤ 8/c₂, wait we don't know c₂'s exact value outside the existential,
  -- so use a₃ := min (c₁_dm / 8) (1 / c₂) and b₃ := max (c₁_dm / 8) (1 / c₂) (and b₅ := max 1 (1 / c₂))!
  let a₃ : ℝ := min (c₁_dm / 8) (1 / c₂)
  let b₃ : ℝ := max (c₁_dm / 8) (1 / c₂)
  let b₅ : ℝ := max 1 (1 / c₂)
  refine ⟨K₀, c_coll, C_dm, 1 / 81, 1 / 4, 1 / 660, 36, a₃, b₃, 1, 10, 1, b₅,
    hK₀_2, hc_coll_pos, hCdm_pos,
    by norm_num, by norm_num, by norm_num, by norm_num,
    lt_min (by positivity) (by positivity), le_trans (min_le_left _ _) (le_max_left _ _),
    by norm_num, by norm_num, by norm_num, le_max_left _ _, ?_⟩
  intro k α hk hα0 hα1 hF_lo
  have hk2 : 2 ≤ k := le_trans hK₀_2 hk
  have hk_K₁ : K₁ ≤ k := le_trans (le_max_left _ _) hk
  have hk_K₂ : K₂ ≤ k := le_trans (le_max_right _ _) hk
  have hkpos : 0 < k := by omega
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hkpos
  have hR_env := variational_attainment_and_envelope hk2 hα0 hF_lo
  set R : ℝ := variationalK k α
  set F : ℝ := FParam k α
  set s : ℝ := Real.sqrt (k : ℝ)
  set g : ℝ := gParam k α
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) hR_env.2.1
  have hR_lt_invk : R < 1 / (k : ℝ) := lt_of_le_of_lt hR_env.2.2.1 hR_env.2.2.2
  have hk_le_invR : (k : ℝ) ≤ 1 / R := by
    rw [le_div_iff₀ hR_pos]
    have := mul_lt_mul_of_pos_left hR_lt_invk hkR
    rw [mul_one_div_cancel hkR.ne'] at this
    linarith
  have hg_pos : 0 < g := by dsimp [g, gParam]; linarith [le_max_right (F - s) 0]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Regime 1: α ≤ 1/6
    intro hα6
    have hsm := small_alpha_regime hk2 hα0 hα6
    constructor
    · calc (1 / 81 : ℝ) * ((k : ℝ) ^ 2 / α ^ 2)
          = 1 / (81 * α ^ 2 / (k : ℝ) ^ 2) := by field_simp [hkR.ne', hα0.ne']
        _ ≤ 1 / R := one_div_le_one_div_of_le hR_pos hsm.2.2.1
    · calc 1 / R ≤ 1 / (4 * α ^ 2 / (k : ℝ) ^ 2) := one_div_le_one_div_of_le (by positivity) hsm.2.1
        _ = (1 / 4 : ℝ) * ((k : ℝ) ^ 2 / α ^ 2) := by field_simp [hkR.ne', hα0.ne']
  · -- Regime 2: α ≥ 1/6 and F ≥ 100 s
    intro hα6 hF100
    have hF_pos : 0 < F := lt_of_lt_of_le (by positivity) hF100
    have hR_ge : 1 / (36 * (k : ℝ) * F) ≤ R := variationalK_ge_largeF hk2 hα6 hα1 hF_lo
    have hR_le : R ≤ 660 / ((k : ℝ) * F) := (large_F_upper_and_converse hk2 hα6 hα1 hF100).2.1
    constructor
    · calc (1 / 660 : ℝ) * ((k : ℝ) * F) = 1 / (660 / ((k : ℝ) * F)) := by field_simp [hkR.ne', hF_pos.ne']
        _ ≤ 1 / R := one_div_le_one_div_of_le hR_pos hR_le
    · calc 1 / R ≤ 1 / (1 / (36 * (k : ℝ) * F)) := one_div_le_one_div_of_le (by positivity) hR_ge
        _ = 36 * ((k : ℝ) * F) := by field_simp [hkR.ne', hF_pos.ne']
  · -- Regime 3: F ≤ 100 s and g ≥ C_dm √(s log k)
    intro hF_hi hg_dm
    have hR_ge : c₂ / ((k : ℝ) * g) ≤ R := (hcoll hk_K₁ hF_lo hF_hi).1
    set d : ℕ := Nat.floor (c₁_dm * g)
    obtain ⟨hd, ω, _, _, _, hP_alt, hP_frob⟩ := hdm hk_K₂ hF_lo hF_hi hg_dm
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hc1g_le_2d : c₁_dm * g ≤ 2 * (d : ℝ) := by
      have hlt : c₁_dm * g < (d : ℝ) + 1 := Nat.lt_floor_add_one _
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hR_le : R ≤ 8 / (c₁_dm * (k : ℝ) * g) := by
      have h1 : R ≤ frobeniusSqK (matchingDist (by omega) hd ω) :=
        csInf_le ⟨0, by rintro _ ⟨Q, _, rfl⟩; exact frobeniusSqK_nonneg Q⟩ ⟨_, hP_alt, rfl⟩
      refine h1.trans (hP_frob.trans ?_)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hc1g_le_2d, hkR]
    constructor
    · calc a₃ * ((k : ℝ) * g) ≤ (c₁_dm / 8) * ((k : ℝ) * g) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ = 1 / (8 / (c₁_dm * (k : ℝ) * g)) := by field_simp [hc₁dm_pos.ne', hkR.ne', hg_pos.ne']
        _ ≤ 1 / R := one_div_le_one_div_of_le hR_pos hR_le
    · calc 1 / R ≤ 1 / (c₂ / ((k : ℝ) * g)) := one_div_le_one_div_of_le (by positivity) hR_ge
        _ = (1 / c₂) * ((k : ℝ) * g) := by field_simp [hc₂_pos.ne', hkR.ne', hg_pos.ne']
        _ ≤ b₃ * ((k : ℝ) * g) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · -- Regime 4: F ≤ 100 s and g ≤ c_coll √s
    intro hF_hi hg_sm
    have hR_ge : 1 / (10 * (k : ℝ)) ≤ R := (hcoll hk_K₁ hF_lo hF_hi).2 hg_sm
    constructor
    · linarith [hk_le_invR]
    · calc 1 / R ≤ 1 / (1 / (10 * (k : ℝ))) := one_div_le_one_div_of_le (by positivity) hR_ge
        _ = 10 * (k : ℝ) := by field_simp [hkR.ne']
  · -- Regime 5: Transition window
    intro hF_hi _ _
    have hR_ge : c₂ / ((k : ℝ) * g) ≤ R := (hcoll hk_K₁ hF_lo hF_hi).1
    constructor
    · linarith [hk_le_invR]
    · calc 1 / R ≤ 1 / (c₂ / ((k : ℝ) * g)) := one_div_le_one_div_of_le (by positivity) hR_ge
        _ = (1 / c₂) * ((k : ℝ) * g) := by field_simp [hc₂_pos.ne', hkR.ne', hg_pos.ne']
        _ ≤ b₅ * ((k : ℝ) * g) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end InfoTheory.PaperProofs.LdpIndependenceInteractivity
