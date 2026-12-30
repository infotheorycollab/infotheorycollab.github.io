import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.RateShortGoodEvent
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.HeteroFinnerInjective
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The growing-length cutoff follows from the uniform short-length bound
and peeling. -/

noncomputable section

open scoped BigOperators Classical
open Filter InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-! ### Part 3: Unrestricted Codes Up to Growing Blocklengths (Eq. (14)–(15) of `main.tex`) -/

set_option maxHeartbeats 2000000 in
/-- **Theorem 2, Part 3 (Growing-Length Peeling Cutoff):**
    For every `ξ > 0` and `ε > 0`, eventually for all large `n`, with probability at least `1 - ε`,
    every `1 ≤ k ≤ √(2 ln ln n / ln 2) - (1 + ξ) ln(ln ln n) / ln 2` satisfies
    `W_k(T_n)^{1 / k} ≤ ε * ln n`. -/
theorem thm2_part3_growing_length_cutoff_direct {ξ ε : ℝ} (hξ : 0 < ξ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let L2 := Real.log (Real.log (n : ℝ))
      randomTournamentProb n (fun ori =>
        ∀ k : ℕ, 1 ≤ k →
          (k : ℝ) ≤ Real.sqrt (2 * L2 / Real.log 2) - (1 + ξ) * Real.log L2 / Real.log 2 →
          (spernerMaxCode (tournamentOfBits n ori) k : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤
            ε * Real.log (n : ℝ)) ≥ 1 - ε := by
  let K : ℕ → ℕ := fun n => max 2 ⌊Real.sqrt (2 * Real.log (Real.log (n : ℝ)) / Real.log 2)⌋₊
  have hLog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hLog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLogLog : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hLog
  have hsmall : Tendsto (fun x : ℝ => 64 * (Real.log x ^ 2 / x)) Filter.atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) zero_lt_one).tendsto_div_nhds_zero
    simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_one,
      mul_zero] using h.const_mul (64 : ℝ)
  have hshort : ∀ᶠ n : ℕ in Filter.atTop,
      randomTournamentProb n (fun ω => ∀ j : ℕ, 2 ≤ j → j ≤ K n →
        (injectiveSpernerMax (tournamentOfBits n ω) j : ℝ) ≤
          (2 : ℝ) ^ (j + 1) * (j : ℝ) * Real.log (n : ℝ)) ≥ 1 - ε := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ),
      hLogLog.eventually_ge_atTop (max 2 (2 / Real.log 2)),
      (hsmall.comp hLog).eventually_le_const (by norm_num : (0 : ℝ) < 1),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 / ε)] with n hn hL₂ hscale hnε
    let L := Real.log (n : ℝ)
    let L₂ := Real.log L
    let u := 2 * L₂
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hL0 : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hL₂2 : 2 ≤ L₂ := (le_max_left _ _).trans hL₂
    have hL₂c : 2 / Real.log 2 ≤ L₂ := (le_max_right _ _).trans hL₂
    have hsq : Real.sqrt (2 * L₂ / Real.log 2) ≤ L₂ := by
      rw [Real.sqrt_le_left (by linarith)]
      rw [div_le_iff₀ hLog2]
      have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hLog2).mp hL₂c) (show 0 ≤ L₂ by linarith)
      nlinarith only [h]
    have hKu : (K n : ℝ) ≤ u := by
      dsimp only [K]
      rw [Nat.cast_max, Nat.cast_ofNat]
      exact max_le (by dsimp [u]; linarith) ((Nat.floor_le (Real.sqrt_nonneg _)).trans
        (hsq.trans (by dsimp [u]; linarith)))
    have hSmall : 16 * u ^ 2 ≤ L := by
      change 64 * (L₂ ^ 2 / L) ≤ 1 at hscale
      rw [← mul_div_assoc, div_le_one hL0] at hscale
      dsimp [u]
      nlinarith only [hscale]
    have huL : u ≤ L := by
      dsimp [u] at hSmall ⊢
      nlinarith only [hSmall, hL₂2,
        mul_nonneg (show 0 ≤ L₂ by linarith) (show 0 ≤ L₂ - 2 by linarith)]
    let Good (ω : TournamentBits n) := ∀ j : ℕ, 2 ≤ j → j ≤ K n →
      (injectiveSpernerMax (tournamentOfBits n ω) j : ℝ) ≤ (2 : ℝ) ^ (j + 1) * (j : ℝ) * L
    have huLog : Real.log L ≤ u := by dsimp [u]; linarith
    have hb := short_injective_bad_union hn hKu huL huLog hSmall
    have hbad := (probability_le_sum_of_cover ({()} : Finset Unit) (fun ω => ¬ Good ω)
      (fun _ ω => ∃ j ∈ Finset.Icc 2 (K n), (2 : ℝ) ^ (j + 1) * (j : ℝ) * L <
        (injectiveSpernerMax (tournamentOfBits n ω) j : ℝ)) (by
        intro ω h
        change ¬ (∀ j : ℕ, 2 ≤ j → j ≤ K n →
          (injectiveSpernerMax (tournamentOfBits n ω) j : ℝ) ≤
            (2 : ℝ) ^ (j + 1) * (j : ℝ) * L) at h
        push Not at h
        obtain ⟨j, hj, hjK, hjBad⟩ := h
        exact ⟨(), Finset.mem_singleton_self _, j, Finset.mem_Icc.mpr ⟨hj, hjK⟩, hjBad⟩))
    rw [Finset.sum_singleton] at hbad
    have hkN : (K n : ℝ) ≤ n :=
      (hKu.trans huL).trans ((Real.log_le_sub_one_of_pos hn0).trans (by linarith))
    have hratio : (K n : ℝ) / (n : ℝ) ^ 2 ≤ ε := by
      calc
        _ ≤ (n : ℝ) / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right hkN (by positivity)
        _ = 1 / n := by field_simp [hn0.ne']
        _ ≤ ε := (div_le_iff₀ hn0).mpr (by
          have h := (div_le_iff₀ hε).mp hnε
          simpa only [mul_comm] using h)
    have hbadε := hbad.trans (hb.trans hratio)
    have hcomp : randomTournamentProb n Good + randomTournamentProb n (fun ω => ¬ Good ω) = 1 := by
      have hc := @Finset.card_filter_add_card_filter_not (TournamentBits n) Finset.univ Good
        (fun ω => Classical.propDecidable (Good ω)) (fun ω => Classical.propDecidable (¬ Good ω))
      unfold randomTournamentProb
      rw [← add_div, ← Nat.cast_add, hc, Finset.card_univ, div_self (by positivity)]
    change 1 - ε ≤ randomTournamentProb n Good
    linarith only [hcomp, hbadε]
  have hev_L2_big : ∀ᶠ n : ℕ in Filter.atTop,
      100 ≤ n ∧
      (1 : ℝ) / ε ≤ Real.log (n : ℝ) ∧
      2 ≤ Real.log (Real.log (n : ℝ)) ∧
      (8 / Real.log 2) * (Real.log (Real.log (n : ℝ))) ^ (-ξ) ≤ ε := by
    have hL2_tend : Filter.Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hpow_zero : Filter.Tendsto (fun x : ℝ => (8 / Real.log 2) * x ^ (-ξ)) Filter.atTop (nhds 0) := by
      simpa using (tendsto_rpow_neg_atTop hξ).const_mul (8 / Real.log 2)
    have h1 := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 / ε)
    have h2 := hL2_tend.eventually_ge_atTop 2
    have h3 := (hpow_zero.comp hL2_tend).eventually_le_const hε
    filter_upwards [Filter.eventually_ge_atTop 100, h1, h2, h3] with n hn100 hL1 hL2 hpow
    exact ⟨hn100, hL1, hL2, hpow⟩
  filter_upwards [hshort, hev_L2_big] with n hprob ⟨hn100, hL_eps, hL2_ge2, htail_eps⟩
  intro L2
  have hL_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hL2_pos : 0 < L2 := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let Good (ω : TournamentBits n) := ∀ j : ℕ, 2 ≤ j → j ≤ K n →
    (injectiveSpernerMax (tournamentOfBits n ω) j : ℝ) ≤ (2 : ℝ) ^ (j + 1) * (j : ℝ) * Real.log (n : ℝ)
  let Target (ω : TournamentBits n) := ∀ k : ℕ, 1 ≤ k →
    (k : ℝ) ≤ Real.sqrt (2 * L2 / Real.log 2) - (1 + ξ) * Real.log L2 / Real.log 2 →
    (spernerMaxCode (tournamentOfBits n ω) k : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤ ε * Real.log (n : ℝ)
  have hContain (ori : TournamentBits n) (hgood : Good ori) : Target ori := by
    intro k hk1 hk_le
    by_cases hk_eq1 : k = 1
    · subst hk_eq1
      haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      rw [spernerMaxCode_one_tournament (isTournament_tournamentOfBits n ori)]
      simp only [Nat.cast_one, Real.one_rpow]
      have := mul_le_mul_of_nonneg_left hL_eps hε.le
      rwa [mul_one_div_cancel hε.ne'] at this
    · have hk2 : 2 ≤ k := by omega
      have hk_le_K : k ≤ K n := by
        dsimp [K]
        apply le_trans _ (le_max_right 2 _)
        apply Nat.le_floor
        have hDelta_nn : 0 ≤ (1 + ξ) * Real.log L2 / Real.log 2 :=
          div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))) hlog2_pos.le
        linarith
      -- For every `2 ≤ j ≤ k`, `j * A_j(T_n) ≤ 2^{j + 1} * j^2 * ln n`:
      have hj_bound : ∀ j : ℕ, 2 ≤ j → j ≤ k →
          ((j * injectiveSpernerMax (tournamentOfBits n ori) j : ℕ) : ℝ) ≤
            (2 : ℝ) ^ (j + 1) * (j : ℝ) ^ 2 * Real.log (n : ℝ) := by
        intro j hj2 hjk
        have hAj := hgood j hj2 (hjk.trans hk_le_K)
        rw [Nat.cast_mul]
        exact (mul_le_mul_of_nonneg_left hAj (Nat.cast_nonneg j)).trans_eq (by ring)
      -- Multiply `peeling_inequality` from `j = 2` to `k`:
      have hWk_prod : (spernerMaxCode (tournamentOfBits n ori) k : ℝ) ≤
          ∏ j ∈ Finset.Icc 2 k, ((2 : ℝ) ^ (j + 1) * (j : ℝ) ^ 2 * Real.log (n : ℝ)) := by
        have hind : ∀ m : ℕ, 1 ≤ m → m ≤ k →
            (spernerMaxCode (tournamentOfBits n ori) m : ℝ) ≤
              ∏ j ∈ Finset.Icc 2 m, ((2 : ℝ) ^ (j + 1) * (j : ℝ) ^ 2 * Real.log (n : ℝ)) := by
          intro m hm1 hmk
          induction m with
          | zero => omega
          | succ m ih =>
            by_cases hm0 : m = 0
            · subst hm0
              haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
              rw [spernerMaxCode_one_tournament (isTournament_tournamentOfBits n ori)]
              simp
            · have hm1' : 1 ≤ m := Nat.pos_of_ne_zero hm0
              have hpeel := peeling_inequality (tournamentOfBits n ori) (show 2 ≤ m + 1 by omega)
              simp only [Nat.add_sub_cancel] at hpeel
              have hpeelR : (spernerMaxCode (tournamentOfBits n ori) (m + 1) : ℝ) ≤
                  (((m + 1) * injectiveSpernerMax (tournamentOfBits n ori) (m + 1) : ℕ) : ℝ) *
                  (spernerMaxCode (tournamentOfBits n ori) m : ℝ) := by exact_mod_cast hpeel
              have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hIcc, Finset.prod_insert (by simp)]
              exact hpeelR.trans (mul_le_mul (hj_bound (m + 1) (by omega) hmk) (ih hm1' (by omega))
                (Nat.cast_nonneg _) (by positivity))
        exact hind k hk1 le_rfl
      -- Bound the product: `≤ (2 * k^2)^k * (ln n)^{k - 1} * 2^{k(k+1)/2 + k}` -> Eq. (15)!
      -- Actually `∑_{j=2}^k (j + 1) ≤ k (k + 3) / 2`, so `(2^{∑ (j+1)})^{1/k} ≤ 2^{(k+3)/2} = 2^{3/2} * exp((k ln 2)/2) ≤ 4 * exp((k ln 2)/2)`.
      have hWk_le : (spernerMaxCode (tournamentOfBits n ori) k : ℝ) ≤
          ((4 : ℝ) * (k : ℝ) ^ 2 * Real.exp ((k : ℝ) * Real.log 2 / 2 - L2 / (k : ℝ)) * Real.log (n : ℝ)) ^ k := by
        have hprod_bound : ∏ j ∈ Finset.Icc 2 k, ((2 : ℝ) ^ (j + 1) * (j : ℝ) ^ 2 * Real.log (n : ℝ)) ≤
            ((4 : ℝ) * (k : ℝ) ^ 2 * Real.exp ((k : ℝ) * Real.log 2 / 2 - L2 / (k : ℝ)) * Real.log (n : ℝ)) ^ k := by
          have h1 : ∏ j ∈ Finset.Icc 2 k, ((2 : ℝ) ^ (j + 1) * (j : ℝ) ^ 2 * Real.log (n : ℝ)) =
              (∏ j ∈ Finset.Icc 2 k, (2 : ℝ) ^ (j + 1)) *
              (∏ j ∈ Finset.Icc 2 k, (j : ℝ) ^ 2) *
              (∏ _j ∈ Finset.Icc 2 k, Real.log (n : ℝ)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
          rw [h1]
          have hcard_Icc : (Finset.Icc 2 k).card = k - 1 := by rw [Nat.card_Icc]; omega
          -- Factor 1: `∏_{j=2}^k 2^{j+1} = 2^{∑ (j+1)} ≤ 2^{k(k+3)/2} ≤ 4^k * exp(k^2 ln 2 / 2)`:
          have hf1 : ∏ j ∈ Finset.Icc 2 k, (2 : ℝ) ^ (j + 1) ≤
              (4 : ℝ) ^ k * Real.exp ((k : ℝ) * ((k : ℝ) * Real.log 2 / 2)) := by
            rw [Finset.prod_pow_eq_pow_sum]
            have hsum_le : 2 * ∑ j ∈ Finset.Icc 2 k, (j + 1) ≤ k * k + 4 * k := by
              have hsum_eq : ∑ j ∈ Finset.Icc 2 k, (j + 1) ≤ (k - 1) * (k + 1) := by
                calc ∑ j ∈ Finset.Icc 2 k, (j + 1) ≤ ∑ _j ∈ Finset.Icc 2 k, (k + 1) :=
                      Finset.sum_le_sum fun j hj => by have := (Finset.mem_Icc.mp hj).2; omega
                  _ = (k - 1) * (k + 1) := by rw [Finset.sum_const, hcard_Icc, smul_eq_mul]
              -- Actually exact sum `∑_{j=2}^k (j+1) = (k+4)(k-1)/2 ≤ (k^2 + 3k)/2`!
              have hgauss : ∀ m : ℕ, 2 * ∑ j ∈ Finset.Icc 2 m, (j + 1) ≤ m * m + 4 * m := by
                intro m; induction m with
                | zero => simp
                | succ m ih =>
                  by_cases hm : m = 0
                  · subst hm; simp
                  · have hI : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
                      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                    rw [hI, Finset.sum_insert (by simp)]
                    nlinarith
              exact hgauss k
            rw [← Real.rpow_natCast (2 : ℝ), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_natCast (4 : ℝ), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), ← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have hlog4 : Real.log 4 = 2 * Real.log 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
            rw [hlog4]
            have hR : 2 * ((∑ j ∈ Finset.Icc 2 k, (j + 1) : ℕ) : ℝ) ≤ (k : ℝ) * (k : ℝ) + 4 * (k : ℝ) := by
              exact_mod_cast hsum_le
            nlinarith [hlog2_pos]
          -- Factor 2: `∏_{j=2}^k j^2 ≤ (k^2)^k`:
          have hf2 : ∏ j ∈ Finset.Icc 2 k, (j : ℝ) ^ 2 ≤ ((k : ℝ) ^ 2) ^ k := by
            calc ∏ j ∈ Finset.Icc 2 k, (j : ℝ) ^ 2
                ≤ ∏ _j ∈ Finset.Icc 2 k, (k : ℝ) ^ 2 :=
                  Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _)
                    (fun j hj => pow_le_pow_left₀ (Nat.cast_nonneg j) (by exact_mod_cast (Finset.mem_Icc.mp hj).2) 2)
              _ = ((k : ℝ) ^ 2) ^ (k - 1) := by rw [Finset.prod_const, hcard_Icc]
              _ ≤ ((k : ℝ) ^ 2) ^ k := pow_le_pow_right₀
                (one_le_pow₀ (by exact_mod_cast hk1)) (Nat.sub_le k 1)
          -- Factor 3: `(ln n)^{k - 1} = (ln n)^k * exp(-L2)`:
          have hf3 : ∏ _j ∈ Finset.Icc 2 k, Real.log (n : ℝ) =
              (Real.log (n : ℝ)) ^ k * Real.exp (-L2) := by
            rw [Finset.prod_const, hcard_Icc, Real.exp_neg, Real.exp_log hL_pos]
            have hks : k = (k - 1) + 1 := by omega
            conv_rhs => rw [hks, pow_succ]
            field_simp [hL_pos.ne']
          rw [hf3]
          have hmul := mul_le_mul (mul_le_mul hf1 hf2 (Finset.prod_nonneg fun _ _ => sq_nonneg _) (by positivity))
            (le_refl ((Real.log (n : ℝ)) ^ k * Real.exp (-L2))) (by positivity) (by positivity)
          refine hmul.trans_eq ?_
          have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
          rw [mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul]
          have hexp_eq : Real.exp ((k : ℝ) * ((k : ℝ) * Real.log 2 / 2 - L2 / (k : ℝ))) =
              Real.exp ((k : ℝ) * ((k : ℝ) * Real.log 2 / 2)) * Real.exp (-L2) := by
            rw [← Real.exp_add]
            congr 1
            field_simp [hkpos.ne'] <;> ring
          rw [hexp_eq]; ring
        exact hWk_prod.trans hprod_bound
      -- Take `1 / k`-th power and apply `peeling_cutoff_exponent`!
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hWk_le (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
      rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hkpos.ne', Real.rpow_one] at hrpow
      refine hrpow.trans ?_
      have hDelta_nn : 0 ≤ (1 + ξ) * Real.log L2 / Real.log 2 :=
        div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))) hlog2_pos.le
      have hcut := peeling_cutoff_exponent hL2_pos hkpos hDelta_nn hk_le
      have hexp_cut : Real.exp ((k : ℝ) * Real.log 2 / 2 - L2 / (k : ℝ)) ≤ L2 ^ (-(1 + ξ)) := by
        rw [Real.rpow_def_of_pos hL2_pos]
        apply Real.exp_le_exp.mpr
        have h1 : -(Real.log 2 * ((1 + ξ) * Real.log L2 / Real.log 2)) = Real.log L2 * -(1 + ξ) := by
          field_simp [hlog2_pos.ne']
        linarith
      have hk_sq_le : (k : ℝ) ^ 2 ≤ 2 * L2 / Real.log 2 := by
        have hk_le_sqrt : (k : ℝ) ≤ Real.sqrt (2 * L2 / Real.log 2) := by linarith
        have := pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le_sqrt 2
        rwa [Real.sq_sqrt (by positivity)] at this
      have hcoeff : 4 * (k : ℝ) ^ 2 * Real.exp ((k : ℝ) * Real.log 2 / 2 - L2 / (k : ℝ)) ≤ ε := by
        calc 4 * (k : ℝ) ^ 2 * Real.exp ((k : ℝ) * Real.log 2 / 2 - L2 / (k : ℝ))
            ≤ 4 * (2 * L2 / Real.log 2) * L2 ^ (-(1 + ξ)) :=
              mul_le_mul (by linarith) hexp_cut (Real.exp_pos _).le (by positivity)
          _ = (8 / Real.log 2) * (L2 * L2 ^ (-(1 + ξ))) := by ring
          _ = (8 / Real.log 2) * L2 ^ (-ξ) := by
              congr 1
              rw [← Real.rpow_one_add' hL2_pos.le (by linarith : (1 : ℝ) + -(1 + ξ) ≠ 0)]
              congr 1; ring
          _ ≤ ε := htail_eps
      exact mul_le_mul_of_nonneg_right hcoeff hL_pos.le

  refine hprob.trans ?_
  exact (by
    simpa only [Finset.sum_singleton] using probability_le_sum_of_cover ({()} : Finset Unit)
      Good (fun _ => Target) (fun ori h => ⟨(), Finset.mem_singleton_self _, hContain ori h⟩))

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

