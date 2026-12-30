import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.SkellamLimit

/-!
# Theorem 3 (`thm:low-noise`): Exact Uniform Low-Noise Expansion, Boundary-Removal Excess, and Local Convexity

This module proves all three parts of Theorem 3 (`thm:low-noise`):
1. `thm3_low_noise_lower` & `thm3_low_noise_upper` & `thm3_polar_expansion`:
   Uniform first-order capacity expansion as `a = p_d + p_i ↓ 0`, achieved by fair i.i.d. inputs `U_N`,
   together with its polar form `C_IDS((1 - θ)a, θa) = 1 - a log₂(1/a) - (1 + log₂ e - c + h_2(θ)) a + O(a^{3/2} log₂(1/a))`.
2. `thm3_boundary_removal_excess` & `thm3_capacity_jensen_gap_tendsto`:
   Locally uniform convergence `J_n(α/n, β/n) - n C_IDS(α/n, β/n) → H(N_I - N_D)` and
   `n [λ C_IDS(rd/n, ri/n) + (1-λ) C_IDS(0,0) - C_IDS(λrd/n, λri/n)] → λ r (d + i) log₂(1/λ) > 0`.
3. `thm3_jsUnnorm_pos` & `thm3_local_joint_convexity`:
   Multi-directional strict joint convexity near `(0, 0)` with exact leading term
   `ε · JS_λ^unnorm(v, w) + O(ε^{3/2} log₂(1/ε))`.
-/

namespace InfoTheory.PaperProofs.InsertionDeletionJensenViolations

open scoped BigOperators Classical
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.InsertionDeletionChannel

/-! ### Part 0: Capacity at `(0, 0)` and quantitative tail bound for `c_const - c_n M` -/

lemma idsCapacity_zero_zero : idsCapacity 0 0 = 1 := by
  have hle : idsCapacity 0 0 ≤ 1 := by
    have := idsCapacity_le_keepProb le_rfl le_rfl (by norm_num : (0 : ℝ) + 0 ≤ 1)
    linarith
  have hge : 1 ≤ idsCapacity 0 0 := by
    have h1 := idsCapacity_ge_div_sub_lengthEntropy le_rfl le_rfl (by norm_num : (0 : ℝ) + 0 ≤ 1)
      (n := 1) (by norm_num) ProbDist.uniform
    have hU := idsMI_uniform_eq_universal le_rfl le_rfl (by norm_num : (0 : ℝ) + 0 ≤ 1) 1
    have hC := condEditEntropy_nonneg 0 0 le_rfl le_rfl (by norm_num) 1 ProbDist.uniform
    have hH3 : ternaryEntropy 0 0 = 0 := by simp [ternaryEntropy, negPLogP, log2]
    rw [hU, hH3] at h1
    simp only [Nat.cast_one, div_one] at h1
    linarith
  linarith

/-- Quantitative tail bound for `∑' k, 2 * (k + W + 1)^2 * (1/2)^(k + W) + ∑' k, cTerm (k + W + 1)`. -/
lemma E_trunc_tail_quantitative (W : ℕ) :
    (∑' k : ℕ, 2 * (((k + W + 1 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (k + W)) +
    (∑' k : ℕ, cTerm (k + (W + 1))) ≤
    12 * ((W + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ W *
      (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k) := by
  have hbase_sum : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k) := by
    have h := dom_tail_summable.mul_left (1 / 2 : ℝ)
    refine h.congr fun k => by ring
  have hsum1 : Summable (fun k : ℕ => 2 * (((k + W + 1 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (k + W)) :=
    dom_tail_summable.comp_injective (add_left_injective W)
  have hsum2 : Summable (fun k : ℕ => cTerm (k + (W + 1))) :=
    cTerm_summable.comp_injective (add_left_injective (W + 1))
  have hpt : ∀ k : ℕ,
      2 * (((k + W + 1 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (k + W) + cTerm (k + (W + 1)) ≤
      12 * ((W + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ W * ((((k + 1 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k) := by
    intro k
    have hc_le : cTerm (k + (W + 1)) ≤ (((k + W + 1 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (k + W) := by
      unfold cTerm
      have h1 : (1 : ℝ) ≤ ((k + (W + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + (W + 1))
      have hlog := logb_two_le_two_mul h1
      have hpow : (1 / 2 : ℝ) ^ (k + (W + 1) + 1) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + W) := by
        rw [show k + (W + 1) + 1 = (k + W) + 2 by omega, pow_add]; norm_num; ring
      have heq : ((k + (W + 1) : ℕ) : ℝ) = ((k + W + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hpow, heq]
      have hnn : 0 ≤ ((k + W + 1 : ℕ) : ℝ) * ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + W)) := by positivity
      calc ((k + W + 1 : ℕ) : ℝ) * ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + W)) * Real.logb 2 ((k + W + 1 : ℕ) : ℝ)
          ≤ ((k + W + 1 : ℕ) : ℝ) * ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + W)) * (2 * ((k + W + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (by rw [← heq]; exact hlog) hnn
        _ = (1 / 2 : ℝ) * (((k + W + 1 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (k + W) := by ring
        _ ≤ (((k + W + 1 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (k + W) := by
            have : 0 ≤ (((k + W + 1 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (k + W) := by positivity
            linarith
    have hsq : (((k + W + 1 : ℕ) : ℝ) ^ 2) ≤ 4 * ((W + 1 : ℕ) : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
      have h1 : ((k + W + 1 : ℕ) : ℝ) ≤ ((W + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      have h2 : ((W + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) ≤ 2 * ((W + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
        have hW1 : (1 : ℝ) ≤ ((W + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos W
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        nlinarith
      have h3 : ((k + W + 1 : ℕ) : ℝ) ≤ 2 * ((W + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := le_trans h1 h2
      have h4 := pow_le_pow_left₀ (by positivity) h3 2
      linarith [show (2 * ((W + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) ^ 2 =
        4 * ((W + 1 : ℕ) : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 by ring]
    rw [pow_add] at hc_le ⊢
    have hmul := mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ W)
    linarith [show 4 * ((W + 1 : ℕ) : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ W) =
      4 * ((W + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ W * ((((k + 1 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k) by ring]
  rw [← hsum1.tsum_add hsum2]
  calc ∑' k : ℕ, (2 * (((k + W + 1 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (k + W) + cTerm (k + (W + 1)))
      ≤ ∑' k : ℕ, (12 * ((W + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ W * ((((k + 1 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k)) :=
        (hsum1.add hsum2).tsum_le_tsum hpt (hbase_sum.mul_left _)
    _ = 12 * ((W + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ W *
          (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k) := tsum_mul_left

/-- Quantitative rate for `c_const - c_n M`: for any `M > 0` and `W₀ : ℕ`,
`c_const - c_n M ≤ (2 * W₀ / M) * C_c + C_tail * (W₀ + 1)^2 * (1/2)^W₀`. -/
lemma c_const_sub_c_n_le :
    ∃ C_c > 0, ∀ (M W0 : ℕ), 0 < M →
      c_const - c_n M ≤ C_c * ((W0 : ℝ) / (M : ℝ) + ((W0 + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ W0) := by
  let S0 : ℝ := ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k
  have hS0_nn : 0 ≤ S0 := tsum_nonneg fun k => by positivity
  have hc_nn : 0 ≤ c_const := tsum_nonneg cTerm_nonneg
  let C_c : ℝ := max (2 * (2 * S0 + c_const) + 1) (12 * S0 + 1)
  have hCc_pos : 0 < C_c := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_c, hCc_pos, fun M W0 hM => ?_⟩
  rw [c_n_eq_avg_E_trunc M hM]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hdiff : c_const - (1 / (M : ℝ)) * ∑ j : Fin M, E_trunc j.val (M - 1 - j.val) =
      (1 / (M : ℝ)) * ∑ j : Fin M, (c_const - E_trunc j.val (M - 1 - j.val)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [hdiff]
  have hterm : ∀ j : Fin M,
      c_const - E_trunc j.val (M - 1 - j.val) ≤
        if W0 ≤ j.val ∧ W0 ≤ M - 1 - j.val
        then 12 * ((W0 + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ W0 * S0
        else c_const := by
    intro j
    split_ifs with hj
    · have h1 := E_trunc_sub_c_const_abs_le j.val (M - 1 - j.val) W0 hj.1 hj.2
      have h2 := E_trunc_tail_quantitative W0
      linarith [(abs_le.mp h1).1]
    · linarith [E_trunc_nonneg j.val (M - 1 - j.val)]
  have hsum_le : ∑ j : Fin M, (c_const - E_trunc j.val (M - 1 - j.val)) ≤
      (M : ℝ) * (12 * ((W0 + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ W0 * S0) +
      (2 * (W0 : ℝ)) * c_const := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hterm j)
    have hsplit : ∀ j : Fin M,
        (if W0 ≤ j.val ∧ W0 ≤ M - 1 - j.val
          then 12 * ((W0 + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ W0 * S0
          else c_const) ≤
        12 * ((W0 + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ W0 * S0 +
        (if j.val < W0 ∨ M - 1 - j.val < W0 then c_const else 0) := by
      intro j
      split_ifs with h1' h2'
      · linarith
      · linarith
      · have : 0 ≤ 12 * ((W0 + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ W0 * S0 := by positivity
        linarith
      · exfalso; omega
    have h2 := le_trans h1 (Finset.sum_le_sum fun j _ => hsplit j)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have hbad_card : ((Finset.univ.filter (fun j : Fin M => j.val < W0 ∨ M - 1 - j.val < W0)).card : ℝ) ≤
        2 * (W0 : ℝ) := by
      have hsub : Finset.univ.filter (fun j : Fin M => j.val < W0 ∨ M - 1 - j.val < W0) ⊆
          Finset.univ.filter (fun j : Fin M => j.val < W0) ∪
          Finset.univ.filter (fun j : Fin M => M - 1 - j.val < W0) := by
        intro j hj; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hj ⊢; exact hj
      have hc1 : (Finset.univ.filter (fun j : Fin M => j.val < W0)).card ≤ W0 := by
        calc (Finset.univ.filter (fun j : Fin M => j.val < W0)).card
            ≤ ((Finset.univ.filter (fun j : Fin M => j.val < W0)).image Fin.val).card :=
              le_of_eq (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ ≤ (Finset.range W0).card := Finset.card_le_card fun k hk => by
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hk
              rcases hk with ⟨j, hj, rfl⟩; exact Finset.mem_range.mpr hj
          _ = W0 := Finset.card_range W0
      have hc2 : (Finset.univ.filter (fun j : Fin M => M - 1 - j.val < W0)).card ≤ W0 := by
        let g : Fin M → ℕ := fun j => M - 1 - j.val
        have hg : Function.Injective g := fun j1 j2 h => Fin.ext (by
          have := j1.isLt; have := j2.isLt; dsimp only [g] at h; omega)
        calc (Finset.univ.filter (fun j : Fin M => M - 1 - j.val < W0)).card
            ≤ ((Finset.univ.filter (fun j : Fin M => M - 1 - j.val < W0)).image g).card :=
              le_of_eq (Finset.card_image_of_injective _ hg).symm
          _ ≤ (Finset.range W0).card := Finset.card_le_card fun k hk => by
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hk
              rcases hk with ⟨j, hj, rfl⟩; exact Finset.mem_range.mpr hj
          _ = W0 := Finset.card_range W0
      have htot : (Finset.univ.filter (fun j : Fin M => j.val < W0 ∨ M - 1 - j.val < W0)).card ≤ W0 + W0 :=
        le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (Nat.add_le_add hc1 hc2))
      have : ((Finset.univ.filter (fun j : Fin M => j.val < W0 ∨ M - 1 - j.val < W0)).card : ℝ) ≤
          ((W0 + W0 : ℕ) : ℝ) := by exact_mod_cast htot
      push_cast at this; linarith
    have hbad_sum : (∑ j : Fin M, if j.val < W0 ∨ M - 1 - j.val < W0 then c_const else 0) ≤
        2 * (W0 : ℝ) * c_const := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hbad_card hc_nn
    linarith
  calc (1 / (M : ℝ)) * ∑ j : Fin M, (c_const - E_trunc j.val (M - 1 - j.val))
      ≤ (1 / (M : ℝ)) * ((M : ℝ) * (12 * ((W0 + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ W0 * S0) +
          (2 * (W0 : ℝ)) * c_const) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 12 * S0 * (((W0 + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ W0) + 2 * c_const * ((W0 : ℝ) / (M : ℝ)) := by
        field_simp
    _ ≤ C_c * (((W0 + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ W0) + C_c * ((W0 : ℝ) / (M : ℝ)) := by
        have h1 : 12 * S0 ≤ C_c := le_trans (by linarith) (le_max_right _ _)
        have h2 : 2 * c_const ≤ C_c := le_trans (by linarith) (le_max_left _ _)
        have hm1 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ((W0 + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ W0)
        have hm2 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (W0 : ℝ) / (M : ℝ))
        linarith
    _ = C_c * ((W0 : ℝ) / (M : ℝ) + ((W0 + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ W0) := by ring

/-! ### Part 1a: Uniform Low-Noise Lower Bound (Achievability via `U_M`) -/

/-- **Theorem 3 (`thm:low-noise`), Part 1 Lower Bound (Fair i.i.d. Achievability):**
Uniformly over all `(p_d, p_i) ∈ Δ` with `0 < a = p_d + p_i ≤ a₀`,
`C_IDS(p_d, p_i) ≥ 1 - H_3(p_d, 1 - a, p_i) + (c - 1) a - C a^{3/2} √(log₂(1/a))`. -/
theorem thm3_low_noise_lower :
    ∃ C > 0, ∃ a0 > 0, ∀ (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1),
      let a := pd + pi
      0 < a → a ≤ a0 →
      1 - ternaryEntropy pd pi + (c_const - 1) * a -
        C * a ^ (3 / 2 : ℝ) * Real.sqrt (log2 (1 / a)) ≤ idsCapacity pd pi := by
  obtain ⟨C_c, hCc_pos, hc_rate⟩ := c_const_sub_c_n_le
  have hc_nn : 0 ≤ c_const := tsum_nonneg cTerm_nonneg
  let C : ℝ := 4 * c_const + 20 * C_c + 1
  refine ⟨C, by positivity, 1 / 16, by norm_num, fun pd pi hpd hpi hp => ?_⟩
  intro a ha_pos ha_le
  -- `log2 (1 / a) ≥ 4` since `a ≤ 1 / 16`
  have hlog_ge_4 : 4 ≤ log2 (1 / a) := by
    have h16 : (16 : ℝ) ≤ 1 / a := by rw [le_div_iff₀ ha_pos]; linarith
    have hlog16 : log2 16 = 4 := by
      unfold log2; rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
      have h2ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
      push_cast; field_simp
    rw [← hlog16]; unfold log2
    exact div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) h16) (le_of_lt (Real.log_pos one_lt_two))
  have hlog_pos : 0 < log2 (1 / a) := by linarith
  -- Choose `W0 = ⌈2 * log2 (1 / a)⌉` and `M = ⌈√(W0 / a)⌉`
  let W0 : ℕ := Nat.ceil (2 * log2 (1 / a))
  have hW0_ge_8 : 8 ≤ W0 := by
    have : (8 : ℝ) ≤ 2 * log2 (1 / a) := by linarith
    exact_mod_cast le_trans this (Nat.le_ceil _)
  have hW0_le : (W0 : ℝ) ≤ 3 * log2 (1 / a) := by
    have h1 : (W0 : ℝ) < 2 * log2 (1 / a) + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hW0_ge : 2 * log2 (1 / a) ≤ (W0 : ℝ) := Nat.le_ceil _
  let M : ℕ := Nat.ceil (Real.sqrt ((W0 : ℝ) / a))
  have hW0a_ge : 128 ≤ (W0 : ℝ) / a := by
    rw [le_div_iff₀ ha_pos]
    have : (8 : ℝ) ≤ (W0 : ℝ) := by exact_mod_cast hW0_ge_8
    linarith
  have hrt_ge_11 : 11 ≤ Real.sqrt ((W0 : ℝ) / a) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  have hM_ge_11 : 11 ≤ M := by exact_mod_cast le_trans hrt_ge_11 (Nat.le_ceil _)
  have hM_pos : 0 < M := by omega
  have hM_pos' : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hM_ge_rt : Real.sqrt ((W0 : ℝ) / a) ≤ (M : ℝ) := Nat.le_ceil _
  have hM_le_2rt : (M : ℝ) ≤ 2 * Real.sqrt ((W0 : ℝ) / a) := by
    have h1 : (M : ℝ) < Real.sqrt ((W0 : ℝ) / a) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
    linarith
  -- Apply single-block capacity lower bound at `U_M`!
  -- `idsCapacity pd pi ≥ (idsMI pd pi M U_M - lengthEntropy pd pi M) / M`
  -- `= 1 - ternaryEntropy pd pi - a + condEditEntropy pd pi M U_M / M`
  -- `≥ 1 - ternaryEntropy pd pi - a + a * (1 - a)^(M - 1) * c_n M`
  have hcap_ge := idsCapacity_ge_div_sub_lengthEntropy hpd hpi hp (n := M) hM_pos ProbDist.uniform
  have hU_eq := idsMI_uniform_eq_universal hpd hpi hp M
  have hblk := condEditEntropy_uniform_single_block_ge pd pi hpd hpi hp M hM_pos
  have hstep : 1 - ternaryEntropy pd pi - a + a * (1 - a) ^ (M - 1) * c_n M ≤ idsCapacity pd pi := by
    refine le_trans ?_ hcap_ge
    rw [hU_eq]
    have hdiv : ((lengthEntropy pd pi hpd hpi hp M +
        (M : ℝ) * (1 - ternaryEntropy pd pi - (pd + pi)) +
        condEditEntropy pd pi hpd hpi hp M ProbDist.uniform) -
        lengthEntropy pd pi hpd hpi hp M) / (M : ℝ) =
        1 - ternaryEntropy pd pi - a + condEditEntropy pd pi hpd hpi hp M ProbDist.uniform / (M : ℝ) := by
      dsimp only [a]; field_simp; ring
    rw [hdiv]
    have hdiv_blk : a * (1 - a) ^ (M - 1) * c_n M ≤
        condEditEntropy pd pi hpd hpi hp M ProbDist.uniform / (M : ℝ) := by
      rw [le_div_iff₀ hM_pos']
      dsimp only [a]; linarith
    linarith
  refine le_trans ?_ hstep
  -- Now bound `a * c_const - a * (1 - a)^(M - 1) * c_n M ≤ C * a^(3/2) * √(log2(1/a))`!
  have hbern : 1 - (M : ℝ) * a ≤ (1 - a) ^ (M - 1) := by
    have h1 : 1 + ((M - 1 : ℕ) : ℝ) * (-a) ≤ (1 + (-a)) ^ (M - 1) :=
      one_add_mul_le_pow (by linarith) (M - 1)
    have h2 : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
    have h3 : 1 + (-a) = 1 - a := by ring
    rw [h3] at h1
    nlinarith
  have hcm_nn : 0 ≤ c_n M := c_n_nonneg M
  have hcm_le_c : c_n M ≤ c_const := by
    -- Wait: we only need `c_n M ≤ c_const` OR we can avoid it by noting `M * a * c_n M ≤ M * a * c_const`?
    -- Actually `c_n M = (1/M) ∑ E_trunc ≤ c_const` OR `M * a ≤ 1` so `(1 - M * a) * c_n M` works directly with `c_n M ≥ c_const - err`!
    -- Wait: check if `M * a ≤ 1`: `M * a ≤ 2 * √(W0 * a) ≤ 2 * √(3 * log2(1/a) * a)`.
    -- For `a ≤ 1/16`, `log2(1/a) ≤ 4 * (1/a)^(1/4)`, so `3 * log2(1/a) * a ≤ 12 * a^(3/4) ≤ 12 / 8 = 3/2`...
    -- Even better: `M * a * c_n M` doesn't need `M * a ≤ 1` if we just use `c_n M ≤ c_const`?
    -- Let's check: `(1 - M * a) * c_n M = c_n M - M * a * c_n M`. If we have `c_n M ≤ c_const`, then
    -- `c_const - (1 - M * a) * c_n M = (c_const - c_n M) + M * a * c_n M ≤ (c_const - c_n M) + M * a * c_const`!
    -- And `c_n M ≤ c_const` is 3 lines from `expectation_log2_M_D_le_c_const`!
    unfold c_n
    rw [if_neg (Nat.ne_of_gt hM_pos)]
    have h1 : ∑ j : Fin M, ∑ x : Fin M → Bool, (1 / 2 : ℝ) ^ M * Real.logb 2 (M_D M x j : ℝ) ≤
        ∑ _j : Fin M, c_const :=
      Finset.sum_le_sum fun j _ => expectation_log2_M_D_le_c_const M j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / (M : ℝ))
    have h3 : (1 / (M : ℝ)) * ((M : ℝ) * c_const) = c_const := by field_simp
    linarith
  have h1_bound : c_const - (1 - a) ^ (M - 1) * c_n M ≤ (c_const - c_n M) + (M : ℝ) * a * c_const := by
    have h1 : (1 - (M : ℝ) * a) * c_n M ≤ (1 - a) ^ (M - 1) * c_n M :=
      mul_le_mul_of_nonneg_right hbern hcm_nn
    have h2 : (M : ℝ) * a * c_n M ≤ (M : ℝ) * a * c_const :=
      mul_le_mul_of_nonneg_left hcm_le_c (by positivity)
    linarith
  -- Bound `M * a ≤ 2 * √(3) * √a * √(log2(1/a)) ≤ 4 * √a * √(log2(1/a))`
  have hMa_le : (M : ℝ) * a ≤ 4 * Real.sqrt a * Real.sqrt (log2 (1 / a)) := by
    have h1 : Real.sqrt ((W0 : ℝ) / a) * a = Real.sqrt ((W0 : ℝ) * a) := by
      rw [Real.sqrt_div (Nat.cast_nonneg W0), Real.sqrt_mul (Nat.cast_nonneg W0)]
      have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt (le_of_lt ha_pos)
      have hrt_ne : Real.sqrt a ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ha_pos)
      calc Real.sqrt (W0 : ℝ) / Real.sqrt a * a
          = Real.sqrt (W0 : ℝ) / Real.sqrt a * (Real.sqrt a * Real.sqrt a) := by rw [hsq]
        _ = Real.sqrt (W0 : ℝ) * Real.sqrt a := by field_simp
    have h2 : Real.sqrt ((W0 : ℝ) * a) ≤ Real.sqrt (3 * log2 (1 / a) * a) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hW0_le (le_of_lt ha_pos))
    have h3 : Real.sqrt (3 * log2 (1 / a) * a) ≤ 2 * Real.sqrt a * Real.sqrt (log2 (1 / a)) := by
      rw [show 3 * log2 (1 / a) * a = 3 * (a * log2 (1 / a)) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_mul (le_of_lt ha_pos)]
      have hrt3 : Real.sqrt 3 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hnn : 0 ≤ Real.sqrt a * Real.sqrt (log2 (1 / a)) := by positivity
      nlinarith
    have h4 := mul_le_mul_of_nonneg_right hM_le_2rt (le_of_lt ha_pos)
    linarith [show 2 * Real.sqrt ((W0 : ℝ) / a) * a = 2 * (Real.sqrt ((W0 : ℝ) / a) * a) by ring]
  -- Bound `W0 / M ≤ √(W0 * a) ≤ 2 * √a * √(log2(1/a))`
  have hW0M_le : (W0 : ℝ) / (M : ℝ) ≤ 2 * Real.sqrt a * Real.sqrt (log2 (1 / a)) := by
    have hrt_pos : 0 < Real.sqrt ((W0 : ℝ) / a) := Real.sqrt_pos.mpr (by positivity)
    have h1 : (W0 : ℝ) / (M : ℝ) ≤ (W0 : ℝ) / Real.sqrt ((W0 : ℝ) / a) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg W0) hrt_pos hM_ge_rt
    have h2 : (W0 : ℝ) / Real.sqrt ((W0 : ℝ) / a) = Real.sqrt ((W0 : ℝ) * a) := by
      rw [Real.sqrt_div (Nat.cast_nonneg W0), Real.sqrt_mul (Nat.cast_nonneg W0)]
      have hW0_pos : (0 : ℝ) < (W0 : ℝ) := by exact_mod_cast (show 0 < W0 by omega)
      have hsq : Real.sqrt (W0 : ℝ) * Real.sqrt (W0 : ℝ) = (W0 : ℝ) := Real.mul_self_sqrt (le_of_lt hW0_pos)
      have hrt_ne : Real.sqrt (W0 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hW0_pos)
      rw [div_div_eq_mul_div]
      calc (W0 : ℝ) * Real.sqrt a / Real.sqrt (W0 : ℝ)
          = (Real.sqrt (W0 : ℝ) * Real.sqrt (W0 : ℝ)) * Real.sqrt a / Real.sqrt (W0 : ℝ) := by rw [hsq]
        _ = Real.sqrt (W0 : ℝ) * Real.sqrt a := by field_simp
    have h3 : Real.sqrt ((W0 : ℝ) * a) ≤ 2 * Real.sqrt a * Real.sqrt (log2 (1 / a)) := by
      calc Real.sqrt ((W0 : ℝ) * a) ≤ Real.sqrt (3 * log2 (1 / a) * a) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hW0_le (le_of_lt ha_pos))
        _ = Real.sqrt 3 * (Real.sqrt a * Real.sqrt (log2 (1 / a))) := by
            rw [show 3 * log2 (1 / a) * a = 3 * (a * log2 (1 / a)) by ring,
              Real.sqrt_mul (by norm_num), Real.sqrt_mul (le_of_lt ha_pos)]
        _ ≤ 2 * (Real.sqrt a * Real.sqrt (log2 (1 / a))) := by
            have hrt3 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
            exact mul_le_mul_of_nonneg_right hrt3 (by positivity)
        _ = 2 * Real.sqrt a * Real.sqrt (log2 (1 / a)) := by ring
    linarith
  -- Bound `(W0 + 1)^2 * (1/2)^W0 ≤ 16 * a * (log2(1/a))^2 ≤ 16 * √a * √(log2(1/a))`
  have htail_le : ((W0 + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ W0 ≤
      16 * Real.sqrt a * Real.sqrt (log2 (1 / a)) := by
    have h2W0 : (1 / a) ^ 2 ≤ (2 : ℝ) ^ W0 := by
      have h1 : (1 / a) ^ 2 = (2 : ℝ) ^ (2 * log2 (1 / a)) := by
        rw [show 2 * log2 (1 / a) = log2 ((1 / a) ^ 2) by unfold log2; rw [Real.log_pow]; push_cast; ring]
        unfold log2; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h2ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
        rw [mul_div_cancel₀ _ h2ne, Real.exp_log (by positivity)]
      rw [h1, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hW0_ge
    have hpow_le : (1 / 2 : ℝ) ^ W0 ≤ a ^ 2 := by
      rw [one_div_pow]
      have hinv := one_div_le_one_div_of_le (by positivity : 0 < (1 / a) ^ 2) h2W0
      have heq : 1 / (1 / a) ^ 2 = a ^ 2 := by field_simp
      linarith
    have hW1_le : ((W0 + 1 : ℕ) : ℝ) ≤ 4 * log2 (1 / a) := by
      push_cast; linarith
    have hsq_le : ((W0 + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ W0 ≤ 16 * (log2 (1 / a)) ^ 2 * a ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hW1_le 2
      have h2 := mul_le_mul h1 hpow_le (by positivity) (by positivity)
      linarith [show (4 * log2 (1 / a)) ^ 2 * a ^ 2 = 16 * (log2 (1 / a)) ^ 2 * a ^ 2 by ring]
    -- Now `log2 (1 / a) ≤ 4 * (1 / a)^(1/4)`, so `(log2(1/a))^2 * a^2 ≤ (log2(1/a))^(1/2) * (4 * a^(-1/4))^(3/2) * a^2`
    -- Even simpler: `(log2(1/a))^(3/2) * a^(3/2) ≤ (4 * a^(-1/4))^(3/2) * a^(3/2) = 8 * a^(9/8) ≤ 1` since `a ≤ 1/16`!
    have hlog_rt : log2 (1 / a) * a ≤ 1 := by
      have h1 := log2_le_four_rpow_quarter (x := 1 / a) (by rw [one_div]; exact one_le_inv₀ ha_pos |>.mpr (by linarith))
      have h2 : 4 * (1 / a) ^ (1 / 4 : ℝ) * a = 4 * a ^ (3 / 4 : ℝ) := by
        rw [one_div, Real.inv_rpow (le_of_lt ha_pos), ← Real.rpow_neg (le_of_lt ha_pos)]
        conv_lhs => rw [mul_assoc]; arg 2; arg 2; rw [← Real.rpow_one a]
        rw [← Real.rpow_add ha_pos]; norm_num
      have h3 : a ^ (3 / 4 : ℝ) ≤ (1 / 16 : ℝ) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow (le_of_lt ha_pos) ha_le (by norm_num)
      have h4 : (1 / 16 : ℝ) ^ (3 / 4 : ℝ) = 1 / 8 := by
        rw [show (1 / 16 : ℝ) = ((1 / 2 : ℝ) ^ (4 : ℕ)) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]; norm_num
      have h5 := mul_le_mul_of_nonneg_right h1 (le_of_lt ha_pos)
      linarith
    have hprod_le : (log2 (1 / a)) ^ 2 * a ^ 2 ≤ Real.sqrt a * Real.sqrt (log2 (1 / a)) := by
      have h1 : (log2 (1 / a)) ^ 2 * a ^ 2 = (log2 (1 / a) * a) * (log2 (1 / a) * a) := by ring
      have h2 : log2 (1 / a) * a ≤ Real.sqrt (log2 (1 / a) * a) := by
        have hnn : 0 ≤ log2 (1 / a) * a := by positivity
        calc log2 (1 / a) * a = Real.sqrt (log2 (1 / a) * a) * Real.sqrt (log2 (1 / a) * a) :=
              (Real.mul_self_sqrt hnn).symm
          _ ≤ Real.sqrt (log2 (1 / a) * a) * 1 :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr hlog_rt) (Real.sqrt_nonneg _)
          _ = Real.sqrt (log2 (1 / a) * a) := mul_one _
      have h3 : (log2 (1 / a) * a) * (log2 (1 / a) * a) ≤ 1 * (log2 (1 / a) * a) :=
        mul_le_mul_of_nonneg_right hlog_rt (by positivity)
      rw [Real.sqrt_mul (le_of_lt hlog_pos)] at h2
      linarith [h1, h2, h3, show Real.sqrt (log2 (1 / a)) * Real.sqrt a = Real.sqrt a * Real.sqrt (log2 (1 / a)) by ring]
    linarith
  -- Combine all bounds!
  have hrate := hc_rate M W0 hM_pos
  have hdiff_le : c_const - (1 - a) ^ (M - 1) * c_n M ≤
      C * Real.sqrt a * Real.sqrt (log2 (1 / a)) := by
    have h1 : c_const - c_n M ≤ 18 * C_c * Real.sqrt a * Real.sqrt (log2 (1 / a)) := by
      calc c_const - c_n M
          ≤ C_c * ((W0 : ℝ) / (M : ℝ) + ((W0 + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ W0) := hrate
        _ ≤ C_c * (2 * Real.sqrt a * Real.sqrt (log2 (1 / a)) + 16 * Real.sqrt a * Real.sqrt (log2 (1 / a))) :=
            mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hCc_pos)
        _ = 18 * C_c * Real.sqrt a * Real.sqrt (log2 (1 / a)) := by ring
    have h2 : (M : ℝ) * a * c_const ≤ 4 * c_const * Real.sqrt a * Real.sqrt (log2 (1 / a)) := by
      have := mul_le_mul_of_nonneg_right hMa_le hc_nn
      linarith [show 4 * Real.sqrt a * Real.sqrt (log2 (1 / a)) * c_const =
        4 * c_const * Real.sqrt a * Real.sqrt (log2 (1 / a)) by ring]
    have h3 : (4 * c_const + 18 * C_c) * (Real.sqrt a * Real.sqrt (log2 (1 / a))) ≤
        C * (Real.sqrt a * Real.sqrt (log2 (1 / a))) :=
      mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (by positivity)
    linarith
  have ha32 : a * Real.sqrt a = a ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    conv_lhs => arg 1; rw [← Real.rpow_one a]
    rw [← Real.rpow_add ha_pos]; norm_num
  have hmul := mul_le_mul_of_nonneg_left hdiff_le (le_of_lt ha_pos)
  have hEq : a * (C * Real.sqrt a * Real.sqrt (log2 (1 / a))) =
      C * a ^ (3 / 2 : ℝ) * Real.sqrt (log2 (1 / a)) := by
    rw [← ha32]; ring
  linarith

/-! ### Part 1b: Uniform Low-Noise Upper Bound (Converse via `condEditEntropy_le_general`) -/

/-- Upper bound on ternary entropy: `H_3(pd, 1 - a, pi) ≤ a * log2 (1 / a) + 3 * a` for `0 < a ≤ 1/2`. -/
lemma ternaryEntropy_le_linear {pd pi : ℝ} (hpd : 0 ≤ pd) (hpi : 0 ≤ pi)
    (ha_pos : 0 < pd + pi) (ha_half : pd + pi ≤ 1 / 2) :
    ternaryEntropy pd pi ≤ (pd + pi) * log2 (1 / (pd + pi)) + 3 * (pd + pi) := by
  set a := pd + pi
  have h1a_pos : 0 < 1 - a := by linarith
  -- `negPLogP pd + negPLogP pi ≤ a * log2 (1/a) + a` (since `pd/a, pi/a` sum to 1 and `h_2 ≤ 1`)
  have hsum_dp : negPLogP pd + negPLogP pi ≤ a * log2 (1 / a) + a := by
    have hscale : ∀ x : ℝ, 0 ≤ x → x ≤ a → negPLogP x = a * negPLogP (x / a) + x * log2 (1 / a) := by
      intro x hx0 hxa
      rcases eq_or_lt_of_le hx0 with rfl | hx_pos
      · simp [negPLogP]
      · have hdiv_pos : 0 < x / a := div_pos hx_pos ha_pos
        unfold negPLogP log2
        rw [if_neg (not_le.mpr hx_pos), if_neg (not_le.mpr hdiv_pos),
          Real.log_div (ne_of_gt hx_pos) (ne_of_gt ha_pos),
          Real.log_div one_ne_zero (ne_of_gt ha_pos), Real.log_one]
        have hane : a ≠ 0 := ne_of_gt ha_pos
        field_simp; ring
    rw [hscale pd hpd (by linarith), hscale pi hpi (by linarith)]
    have hbin : negPLogP (pd / a) + negPLogP (pi / a) ≤ 1 := by
      have hsum1 : pd / a + pi / a = 1 := by
        rw [← add_div]; exact div_self (ne_of_gt ha_pos)
      have h1 : pd / a ≤ 1 := by rw [div_le_one ha_pos]; linarith
      have h2 : pi / a ≤ 1 := by rw [div_le_one ha_pos]; linarith
      -- Use Gibbs / Jensen: `p log2(1/p) + q log2(1/q) ≤ log2 2 = 1`
      -- Quick proof via `Real.log (1 / (2 p)) ≤ 1/(2p) - 1` -> `p * log (1/p) ≤ p log 2 + 1/2 - p`!
      have hpt : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → negPLogP t ≤ t + (1 / 2 - t) / Real.log 2 := by
        intro t ht0 ht1
        rcases eq_or_lt_of_le ht0 with rfl | ht_pos
        · simp only [negPLogP, le_refl, ↓reduceIte, zero_add, sub_zero]
          exact div_nonneg (by norm_num) (le_of_lt (Real.log_pos one_lt_two))
        · have hlog := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 2) ht_pos)
          rw [Real.log_div (by norm_num) (ne_of_gt ht_pos), Real.log_div one_ne_zero (by norm_num),
            Real.log_one] at hlog
          have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt ht_pos)
          have htne : t ≠ 0 := ne_of_gt ht_pos
          have hmul' : -(t * Real.log t) ≤ t * Real.log 2 + (1 / 2 - t) := by
            have hsimp : t * (1 / 2 / t - 1) = 1 / 2 - t := by field_simp
            linarith [show t * (0 - Real.log 2 - Real.log t) = -(t * Real.log t) - t * Real.log 2 by ring]
          unfold negPLogP log2
          rw [if_neg (not_le.mpr ht_pos)]
          have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
          have hrew : -t * (Real.log t / Real.log 2) = -(t * Real.log t) / Real.log 2 := by ring
          rw [hrew, div_le_iff₀ hlog2_pos]
          have hrew2 : (t + (1 / 2 - t) / Real.log 2) * Real.log 2 = t * Real.log 2 + (1 / 2 - t) := by
            have h2ne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
            field_simp
          linarith
      have hp1 := hpt (pd / a) (by positivity) h1
      have hp2 := hpt (pi / a) (by positivity) h2
      have hzero : (1 / 2 - pd / a) / Real.log 2 + (1 / 2 - pi / a) / Real.log 2 = 0 := by
        rw [← add_div, show 1 / 2 - pd / a + (1 / 2 - pi / a) = 1 - (pd / a + pi / a) by ring, hsum1]
        simp
      linarith
    have hmul := mul_le_mul_of_nonneg_left hbin (le_of_lt ha_pos)
    linarith [show pd * log2 (1 / a) + pi * log2 (1 / a) = a * log2 (1 / a) by dsimp only [a]; ring]
  -- `negPLogP (1 - a) ≤ 2 * a` (since `-(1-a) log (1-a) ≤ a`, and `1 / log 2 ≤ 2`)
  have h1a_le : negPLogP (1 - a) ≤ 2 * a := by
    unfold negPLogP log2
    rw [if_neg (not_le.mpr h1a_pos)]
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1a_pos)
    rw [Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt h1a_pos)
    have hne : 1 - a ≠ 0 := ne_of_gt h1a_pos
    have hsimp : (1 - a) * ((1 - a)⁻¹ - 1) = a := by field_simp; ring
    have hneg : -((1 - a) * Real.log (1 - a)) ≤ a := by linarith
    have hlog2 := half_le_log_two
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hrew : -(1 - a) * (Real.log (1 - a) / Real.log 2) = -((1 - a) * Real.log (1 - a)) / Real.log 2 := by ring
    rw [hrew, div_le_iff₀ hlog2_pos]
    nlinarith
  unfold ternaryEntropy
  have h1a : 1 - pd - pi = 1 - a := by dsimp only [a]; ring
  rw [h1a]
  linarith

set_option maxHeartbeats 800000 in
/-- **Theorem 3 (`thm:low-noise`), Part 1 Upper Bound (Converse):**
Uniformly over all `(p_d, p_i) ∈ Δ` with `0 < a = p_d + p_i ≤ a₀`,
`C_IDS(p_d, p_i) ≤ 1 - H_3(p_d, 1 - a, p_i) + (c - 1) a + C a^{3/2} log₂(1/a)`. -/
theorem thm3_low_noise_upper :
    ∃ C > 0, ∃ a0 > 0, ∀ (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1),
      let a := pd + pi
      0 < a → a ≤ a0 →
      idsCapacity pd pi ≤
        1 - ternaryEntropy pd pi + (c_const - 1) * a + C * a ^ (3 / 2 : ℝ) * log2 (1 / a) := by
  have hK0_pos : 0 < K0_const := K0_const_pos
  have hc_nn : 0 ≤ c_const := tsum_nonneg cTerm_nonneg
  -- Choose `a0 > 0` small enough that all 4 hypotheses of `condEditEntropy_le_general` hold
  -- for `W = ⌈6 * log2 (1 / a)⌉` and `δ ≤ 2 * a * log2 (1 / a)`.
  let a0 : ℝ := min (1 / 2 ^ 16) (min ((K0_const / 4096) ^ 2) (1 / 2 ^ 16))
  have ha0_pos : 0 < a0 := by positivity
  let C : ℝ := 12 * Real.sqrt (K0_const + 1) + 500
  refine ⟨C, by positivity, a0, ha0_pos, fun pd pi hpd hpi hp => ?_⟩
  intro a ha_pos ha_le
  have ha_le16 : a ≤ 1 / 2 ^ 16 := le_trans ha_le (min_le_left _ _)
  have ha_leK : a ≤ (K0_const / 4096) ^ 2 := le_trans ha_le (le_trans (min_le_right _ _) (min_le_left _ _))
  have ha_half : a ≤ 1 / 2 := by linarith [show (1 / 2 ^ 16 : ℝ) ≤ 1 / 2 by norm_num]
  have ha_quarter : a ≤ 1 / 4 := by linarith [show (1 / 2 ^ 16 : ℝ) ≤ 1 / 4 by norm_num]
  -- `log2 (1 / a) ≥ 16`
  have hlog_ge_16 : 16 ≤ log2 (1 / a) := by
    have h1 : (2 : ℝ) ^ (16 : ℕ) ≤ 1 / a := by
      rw [le_div_iff₀ ha_pos]; linarith [show (2 : ℝ) ^ (16 : ℕ) * (1 / 2 ^ 16 : ℝ) = 1 by norm_num,
        mul_le_mul_of_nonneg_left ha_le16 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (16 : ℕ))]
    have hlog16 : log2 ((2 : ℝ) ^ (16 : ℕ)) = 16 := by
      unfold log2; rw [Real.log_pow]
      have h2ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
      push_cast; field_simp
    rw [← hlog16]; unfold log2
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) h1) (le_of_lt (Real.log_pos one_lt_two))
  have hlog_pos : 0 < log2 (1 / a) := by linarith
  -- `log2 (1 / a) ≤ 4 * a^(-1/4)`
  have hlog_rpow : log2 (1 / a) ≤ 4 * a ^ (-(1 / 4 : ℝ)) := by
    have h1 := log2_le_four_rpow_quarter (x := 1 / a) (by rw [one_div]; exact one_le_inv₀ ha_pos |>.mpr (by linarith))
    rw [one_div a]
    rwa [one_div a, Real.inv_rpow (le_of_lt ha_pos), ← Real.rpow_neg (le_of_lt ha_pos)] at h1
  -- `W = ⌈6 * log2 (1 / a)⌉`
  let W : ℕ := Nat.ceil (6 * log2 (1 / a))
  have hW_ge_96 : 96 ≤ W := by
    have : (96 : ℝ) ≤ 6 * log2 (1 / a) := by linarith
    exact_mod_cast le_trans this (Nat.le_ceil _)
  have hW_ge_2 : 2 ≤ W := by omega
  have hW_le : (W : ℝ) ≤ 7 * log2 (1 / a) := by
    have h1 : (W : ℝ) < 6 * log2 (1 / a) + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have h2W1_le : (2 * W + 1 : ℝ) ≤ 15 * log2 (1 / a) := by linarith
  have hW2_ge : (48 : ℝ) ≤ ((W / 2 : ℕ) : ℝ) := by
    have : 48 ≤ W / 2 := by omega
    exact_mod_cast this
  have hW2_pos : 0 < ((W / 2 : ℕ) : ℝ) := by linarith
  have hratio_le : (2 * W + 1 : ℝ) / ((W / 2 : ℕ) : ℝ) ≤ 5 := by
    rw [div_le_iff₀ hW2_pos]
    have : 2 * W + 1 ≤ 5 * (W / 2) := by omega
    exact_mod_cast this
  -- Bound `(1 / 2)^(W - W/2) ≤ a^2`
  have hpow_half : (1 / 2 : ℝ) ^ (W - W / 2) ≤ a ^ 2 := by
    have hW2 : 2 * log2 (1 / a) ≤ ((W - W / 2 : ℕ) : ℝ) := by
      have h1 : 6 * log2 (1 / a) ≤ (W : ℝ) := Nat.le_ceil _
      have h2 : (W : ℝ) ≤ 2 * ((W - W / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : W ≤ 2 * (W - W / 2))
      linarith
    have h2pow : (1 / a) ^ 2 ≤ (2 : ℝ) ^ (W - W / 2) := by
      have h1 : (1 / a) ^ 2 = (2 : ℝ) ^ (2 * log2 (1 / a)) := by
        rw [show 2 * log2 (1 / a) = log2 ((1 / a) ^ 2) by unfold log2; rw [Real.log_pow]; push_cast; ring]
        unfold log2; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h2ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
        rw [mul_div_cancel₀ _ h2ne, Real.exp_log (by positivity)]
      rw [h1, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hW2
    rw [one_div_pow]
    have hinv := one_div_le_one_div_of_le (by positivity : 0 < (1 / a) ^ 2) h2pow
    have heq : 1 / (1 / a) ^ 2 = a ^ 2 := by field_simp
    linarith
  -- Useful `a * (log2 (1/a))^2 ≤ 16 * a^(1/2)`
  have ha_log2_sq : a * (log2 (1 / a)) ^ 2 ≤ 16 * Real.sqrt a := by
    have h1 : (log2 (1 / a)) ^ 2 ≤ (4 * a ^ (-(1 / 4 : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hlog_pos) hlog_rpow 2
    have h2 : a * (4 * a ^ (-(1 / 4 : ℝ))) ^ 2 = 16 * Real.sqrt a := by
      rw [mul_pow, ← Real.rpow_natCast (a ^ (-(1 / 4 : ℝ))) 2, ← Real.rpow_mul (le_of_lt ha_pos),
        Real.sqrt_eq_rpow]
      conv_lhs => rw [show a * (4 ^ 2 * a ^ (-(1 / 4 : ℝ) * (2 : ℕ))) =
        16 * (a * a ^ (-(1 / 2 : ℝ))) by ring]
      congr 1
      conv_lhs => arg 1; rw [← Real.rpow_one a]
      rw [← Real.rpow_add ha_pos]; norm_num
    have h3 := mul_le_mul_of_nonneg_left h1 (le_of_lt ha_pos)
    linarith
  have ha_rt_le : Real.sqrt a ≤ 1 / 256 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith [show (1 / 2 ^ 16 : ℝ) = (1 / 256 : ℝ) ^ 2 by norm_num]
  have ha_rt_leK : Real.sqrt a ≤ K0_const / 4096 := by
    rw [Real.sqrt_le_left (by positivity)]
    exact ha_leK
  -- Helper: `negPLogP x + 3 * x ≤ 200 * a^(3/2) * log2(1/a)` whenever `0 ≤ x ≤ 56 * a^2 * log2(1/a)`
  have hsmall_ent : ∀ x : ℝ, 0 ≤ x → x ≤ 56 * a ^ 2 * log2 (1 / a) →
      negPLogP x + 3 * x ≤ 200 * a ^ (3 / 2 : ℝ) * log2 (1 / a) := by
    intro x hx0 hx_le
    have h56_le : 56 * a ^ 2 * log2 (1 / a) ≤ 1 / 4 := by
      have h1 : 56 * a ^ 2 * log2 (1 / a) ≤ 56 * a * (a * (log2 (1 / a)) ^ 2) := by
        have : 1 ≤ log2 (1 / a) := by linarith
        nlinarith [sq_nonneg a]
      have h2 : 56 * a * (16 * Real.sqrt a) ≤ 1 / 4 := by
        have h3 : a ≤ 1 / 65536 := by linarith [show (1 / 2 ^ 16 : ℝ) = 1 / 65536 by norm_num]
        nlinarith [ha_rt_le]
      nlinarith [ha_log2_sq]
    have hmono := negPLogP_mono_on_quarter hx0 hx_le h56_le
    -- `negPLogP (56 * a^2 * log2 (1/a)) ≤ 56 * a^2 * log2(1/a) * log2 (1 / a^2) = 112 * a^2 * (log2(1/a))^2`
    have hpos56 : 0 < 56 * a ^ 2 * log2 (1 / a) := by positivity
    have hneg56 : negPLogP (56 * a ^ 2 * log2 (1 / a)) ≤ 112 * a ^ 2 * (log2 (1 / a)) ^ 2 := by
      unfold negPLogP
      rw [if_neg (not_le.mpr hpos56)]
      have hlog_ge : -log2 (56 * a ^ 2 * log2 (1 / a)) ≤ 2 * log2 (1 / a) := by
        have hprod : a ^ 2 ≤ 56 * a ^ 2 * log2 (1 / a) := by
          have : 1 ≤ 56 * log2 (1 / a) := by linarith
          nlinarith [sq_nonneg a]
        have hlog_le : log2 (a ^ 2) ≤ log2 (56 * a ^ 2 * log2 (1 / a)) := by
          unfold log2
          exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hprod) (le_of_lt (Real.log_pos one_lt_two))
        have hlog_a2 : log2 (a ^ 2) = -(2 * log2 (1 / a)) := by
          unfold log2
          rw [Real.log_pow, Real.log_div one_ne_zero (ne_of_gt ha_pos), Real.log_one]
          push_cast; ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hlog_ge (le_of_lt hpos56)
      linarith [show -(56 * a ^ 2 * log2 (1 / a)) * log2 (56 * a ^ 2 * log2 (1 / a)) =
        56 * a ^ 2 * log2 (1 / a) * (-log2 (56 * a ^ 2 * log2 (1 / a))) by ring,
        show 56 * a ^ 2 * log2 (1 / a) * (2 * log2 (1 / a)) = 112 * a ^ 2 * (log2 (1 / a)) ^ 2 by ring]
    have ha32 : a ^ (3 / 2 : ℝ) = a * Real.sqrt a := by
      rw [Real.sqrt_eq_rpow]
      conv_rhs => arg 1; rw [← Real.rpow_one a]
      rw [← Real.rpow_add ha_pos]; norm_num
    have ha2_log2 : a ^ 2 * (log2 (1 / a)) ^ 2 ≤ a ^ (3 / 2 : ℝ) * log2 (1 / a) := by
      rw [ha32]
      have h1 : a * log2 (1 / a) ≤ Real.sqrt a := by
        have h2 := mul_le_mul_of_nonneg_left hlog_rpow (le_of_lt ha_pos)
        have h3 : a * (4 * a ^ (-(1 / 4 : ℝ))) = 4 * a ^ (3 / 4 : ℝ) := by
          conv_lhs => rw [show a * (4 * a ^ (-(1 / 4 : ℝ))) = 4 * (a * a ^ (-(1 / 4 : ℝ))) by ring]
          congr 1; conv_lhs => arg 1; rw [← Real.rpow_one a]
          rw [← Real.rpow_add ha_pos]; norm_num
        have h4 : 4 * a ^ (3 / 4 : ℝ) ≤ Real.sqrt a := by
          rw [Real.sqrt_eq_rpow]
          have h5 : 4 * a ^ (3 / 4 : ℝ) = (4 * a ^ (1 / 4 : ℝ)) * a ^ (1 / 2 : ℝ) := by
            rw [mul_assoc, ← Real.rpow_add ha_pos]; norm_num
          have h6 : 4 * a ^ (1 / 4 : ℝ) ≤ 1 := by
            have h7 : a ^ (1 / 4 : ℝ) ≤ (1 / 2 ^ 16 : ℝ) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (le_of_lt ha_pos) ha_le16 (by norm_num)
            have h8 : (1 / 2 ^ 16 : ℝ) ^ (1 / 4 : ℝ) = 1 / 16 := by
              rw [show (1 / 2 ^ 16 : ℝ) = (1 / 16 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num)]; norm_num
            linarith
          rw [h5]
          calc (4 * a ^ (1 / 4 : ℝ)) * a ^ (1 / 2 : ℝ) ≤ 1 * a ^ (1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_right h6 (by positivity)
            _ = a ^ (1 / 2 : ℝ) := one_mul _
        linarith
      have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ a * log2 (1 / a))
      linarith [show a * log2 (1 / a) * (a * log2 (1 / a)) = a ^ 2 * (log2 (1 / a)) ^ 2 by ring,
        show Real.sqrt a * (a * log2 (1 / a)) = a * Real.sqrt a * log2 (1 / a) by ring]
    have h3x_le : 3 * x ≤ 88 * a ^ (3 / 2 : ℝ) * log2 (1 / a) := by
      have h1 : a ≤ Real.sqrt a := by
        rw [Real.sqrt_eq_rpow]
        conv_lhs => rw [← Real.rpow_one a]
        exact Real.rpow_le_rpow_of_exponent_ge ha_pos (by linarith) (by norm_num)
      have h2 : a ^ 2 ≤ a ^ (3 / 2 : ℝ) := by
        rw [ha32]; nlinarith
      have h3 : 3 * x ≤ 168 * a ^ 2 * log2 (1 / a) := by linarith
      -- Actually `3 * 56 = 168`, wait `112 + 168 = 280 > 200`! Let's check:
      -- `a^2 = a^(1/2) * a^(3/2) ≤ (1/256) * a^(3/2)`! So `168 * a^2 ≤ a^(3/2)`!
      have h4 : a ^ 2 ≤ (1 / 256 : ℝ) * a ^ (3 / 2 : ℝ) := by
        have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt (le_of_lt ha_pos)
        rw [ha32]
        have hmul := mul_le_mul_of_nonneg_left ha_rt_le (by positivity : 0 ≤ a * Real.sqrt a)
        linarith [show a * Real.sqrt a * Real.sqrt a = a ^ 2 by rw [mul_assoc, hsq]; ring,
          show a * Real.sqrt a * (1 / 256 : ℝ) = (1 / 256 : ℝ) * (a * Real.sqrt a) by ring]
      have h5 := mul_le_mul_of_nonneg_right h4 (le_of_lt hlog_pos)
      linarith
    linarith
  -- Now prove for every `N > 10 * W` and every `P`,
  -- `idsMI pd pi N P / N ≤ 1 - ternaryEntropy pd pi + (c_const - 1) * a + C * a^(3/2) * log2(1/a) + (log2(2N+1) + 8 W (negPLogP a + 3 a)) / N`
  have hfinite : ∀ (N : ℕ), 10 * W < N →
      idsMaxMI pd pi N / (N : ℝ) ≤
        1 - ternaryEntropy pd pi + (c_const - 1) * a + C * a ^ (3 / 2 : ℝ) * log2 (1 / a) +
        (log2 (2 * (N : ℝ) + 1) + 8 * (W : ℝ) * (negPLogP a + 3 * a)) / (N : ℝ) := by
    intro N hNW
    have hN_pos : 0 < N := by omega
    have hN_pos' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    rw [div_le_iff₀ hN_pos']
    unfold idsMaxMI
    refine csSup_le ⟨idsMI pd pi N ProbDist.uniform, ProbDist.uniform, rfl⟩ ?_
    rintro _ ⟨P, rfl⟩
    set δ : ℝ := ((N : ℝ) - shannonEntropy P) / (N : ℝ)
    by_cases hδ_big : 2 * a * log2 (1 / a) < δ
    · -- Case A: `H(P) / N < 1 - 2 a log2 (1/a)`
      have hMI_le := idsMI_le_shannonEntropy hpd hpi hp N P
      have hH3_le := ternaryEntropy_le_linear hpd hpi ha_pos ha_half
      have hP_le : shannonEntropy P ≤ (N : ℝ) * (1 - 2 * a * log2 (1 / a)) := by
        dsimp only [δ] at hδ_big
        rw [lt_div_iff₀ hN_pos'] at hδ_big
        linarith
      have h1 : 1 - 2 * a * log2 (1 / a) ≤ 1 - ternaryEntropy pd pi + (c_const - 1) * a := by
        -- Need `ternaryEntropy pd pi + (1 - c_const) * a ≤ 2 * a * log2 (1/a)`
        -- By `hH3_le`, `ternaryEntropy pd pi + (1 - c_const) * a ≤ a * log2(1/a) + 4 * a ≤ 2 * a * log2(1/a)` since `log2(1/a) ≥ 16 ≥ 4`!
        nlinarith [hH3_le, hlog_ge_16, hc_nn, ha_pos]
      have herr_nn : 0 ≤ C * a ^ (3 / 2 : ℝ) * log2 (1 / a) +
          (log2 (2 * (N : ℝ) + 1) + 8 * (W : ℝ) * (negPLogP a + 3 * a)) / (N : ℝ) := by
        have h1' : 0 ≤ log2 (2 * (N : ℝ) + 1) := by
          unfold log2; exact div_nonneg (Real.log_nonneg (by linarith)) (le_of_lt (Real.log_pos one_lt_two))
        have h2' : 0 ≤ negPLogP a := negPLogP_nonneg_of_mem_Icc (le_of_lt ha_pos) (by linarith)
        positivity
      have h2 := mul_le_mul_of_nonneg_left (by linarith : 1 - 2 * a * log2 (1 / a) ≤
        1 - ternaryEntropy pd pi + (c_const - 1) * a + C * a ^ (3 / 2 : ℝ) * log2 (1 / a) +
        (log2 (2 * (N : ℝ) + 1) + 8 * (W : ℝ) * (negPLogP a + 3 * a)) / (N : ℝ)) (le_of_lt hN_pos')
      linarith [hMI_le, hP_le, h2, show (1 - ternaryEntropy pd pi + (c_const - 1) * a +
        C * a ^ (3 / 2 : ℝ) * log2 (1 / a) +
        (log2 (2 * (N : ℝ) + 1) + 8 * (W : ℝ) * (negPLogP a + 3 * a)) / (N : ℝ)) * (N : ℝ) =
        (N : ℝ) * (1 - ternaryEntropy pd pi + (c_const - 1) * a + C * a ^ (3 / 2 : ℝ) * log2 (1 / a) +
        (log2 (2 * (N : ℝ) + 1) + 8 * (W : ℝ) * (negPLogP a + 3 * a)) / (N : ℝ)) by ring]
    · -- Case B: `δ ≤ 2 * a * log2 (1 / a)` -> apply `condEditEntropy_le_general`!
      push_neg at hδ_big
      have hδ_nn : 0 ≤ δ := by
        dsimp only [δ]; refine div_nonneg ?_ (le_of_lt hN_pos')
        have hH := shannonEntropy_le_log2_card P
        have hcard : log2 (Fintype.card (Fin N → Bool) : ℝ) = (N : ℝ) := by
          rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          unfold log2; push_cast; rw [Real.log_pow]
          have h2ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
          field_simp
        linarith
      -- Check the 3 remaining hypotheses of `condEditEntropy_le_general`
      have h8Wa2_le : 8 * (W : ℝ) * a ^ 2 ≤ 56 * a ^ 2 * log2 (1 / a) := by
        have := mul_le_mul_of_nonneg_right hW_le (sq_nonneg a)
        linarith
      have ha_small : 8 * (W : ℝ) * a ^ 2 ≤ 1 / 4 := by
        have h1 : 56 * a ^ 2 * log2 (1 / a) ≤ 56 * a * (16 * Real.sqrt a) := by
          have h1' : a * log2 (1 / a) ≤ a * (log2 (1 / a)) ^ 2 := by nlinarith [ha_pos, hlog_ge_16]
          nlinarith [h1', ha_log2_sq, ha_pos]
        have h2 : a ≤ 1 / 65536 := by linarith [show (1 / 2 ^ 16 : ℝ) = 1 / 65536 by norm_num]
        nlinarith [ha_rt_le]
      set p2 : ℝ := a * (((2 * W + 1 : ℝ) / ((W / 2 : ℕ) : ℝ)) * δ +
          6 * (1 / 2 : ℝ) ^ (W - W / 2) / ((W / 2 : ℕ) : ℝ))
      have hp2_le : p2 ≤ 56 * a ^ 2 * log2 (1 / a) := by
        dsimp only [p2]
        have h1 : ((2 * W + 1 : ℝ) / ((W / 2 : ℕ) : ℝ)) * δ ≤ 10 * a * log2 (1 / a) := by
          calc ((2 * W + 1 : ℝ) / ((W / 2 : ℕ) : ℝ)) * δ
              ≤ 5 * (2 * a * log2 (1 / a)) := mul_le_mul hratio_le hδ_big hδ_nn (by norm_num)
            _ = 10 * a * log2 (1 / a) := by ring
        have h2 : 6 * (1 / 2 : ℝ) ^ (W - W / 2) / ((W / 2 : ℕ) : ℝ) ≤ a * log2 (1 / a) := by
          calc 6 * (1 / 2 : ℝ) ^ (W - W / 2) / ((W / 2 : ℕ) : ℝ)
              ≤ 6 * a ^ 2 / 48 := div_le_div₀ (by positivity) (by linarith) (by norm_num) hW2_ge
            _ = a ^ 2 / 8 := by ring
            _ ≤ a * log2 (1 / a) := by nlinarith [hlog_ge_16, ha_quarter]
        have h3 := mul_le_mul_of_nonneg_left (by linarith : ((2 * W + 1 : ℝ) / ((W / 2 : ℕ) : ℝ)) * δ +
          6 * (1 / 2 : ℝ) ^ (W - W / 2) / ((W / 2 : ℕ) : ℝ) ≤ 11 * a * log2 (1 / a)) (le_of_lt ha_pos)
        nlinarith [sq_nonneg a, hlog_pos]
      have hp2_quarter : p2 ≤ 1 / 4 := by
        have h1 : 56 * a ^ 2 * log2 (1 / a) ≤ 56 * a * (16 * Real.sqrt a) := by
          have h1' : a * log2 (1 / a) ≤ a * (log2 (1 / a)) ^ 2 := by nlinarith [ha_pos, hlog_ge_16]
          nlinarith [h1', ha_log2_sq, ha_pos]
        have h2 : a ≤ 1 / 65536 := by linarith [show (1 / 2 ^ 16 : ℝ) = 1 / 65536 by norm_num]
        nlinarith [ha_rt_le]
      have hδ_small : (2 * W + 1 : ℝ) * δ / K0_const ≤ 1 / 4 := by
        rw [div_le_iff₀ hK0_pos]
        have h1 : (2 * W + 1 : ℝ) * δ ≤ 30 * (a * (log2 (1 / a)) ^ 2) := by
          calc (2 * W + 1 : ℝ) * δ
              ≤ (15 * log2 (1 / a)) * (2 * a * log2 (1 / a)) :=
                mul_le_mul h2W1_le hδ_big hδ_nn (by positivity)
            _ = 30 * (a * (log2 (1 / a)) ^ 2) := by ring
        have h2 : 30 * (a * (log2 (1 / a)) ^ 2) ≤ 480 * Real.sqrt a := by linarith [ha_log2_sq]
        have h3 : 480 * Real.sqrt a ≤ (1 / 4 : ℝ) * K0_const := by linarith [ha_rt_leK]
        linarith
      -- Apply `condEditEntropy_le_general`!
      have hconv := condEditEntropy_le_general hpd hpi hp hW_ge_2 hNW P
        ha_quarter ha_small hp2_quarter hδ_small
      -- Bound the Gibbs-transfer term: `2 * a * √(K0 * (2W+1) * δ) ≤ 12 * √(K0 + 1) * a^(3/2) * log2(1/a)`
      have hgibbs : 2 * a * Real.sqrt (K0_const * (2 * W + 1 : ℝ) * δ) ≤
          12 * Real.sqrt (K0_const + 1) * a ^ (3 / 2 : ℝ) * log2 (1 / a) := by
        have h1 : K0_const * (2 * W + 1 : ℝ) * δ ≤
            (K0_const + 1) * (36 * a * (log2 (1 / a)) ^ 2) := by
          have h2 : (2 * W + 1 : ℝ) * δ ≤ 30 * a * (log2 (1 / a)) ^ 2 := by
            calc (2 * W + 1 : ℝ) * δ
                ≤ (15 * log2 (1 / a)) * (2 * a * log2 (1 / a)) :=
                  mul_le_mul h2W1_le hδ_big hδ_nn (by positivity)
              _ = 30 * a * (log2 (1 / a)) ^ 2 := by ring
          have h3 : K0_const * ((2 * W + 1 : ℝ) * δ) ≤ (K0_const + 1) * (36 * a * (log2 (1 / a)) ^ 2) :=
            mul_le_mul (by linarith only) (by nlinarith only [h2, ha_pos, sq_nonneg (log2 (1 / a))])
              (by positivity) (by positivity)
          linarith only [h3, show K0_const * (2 * W + 1 : ℝ) * δ = K0_const * ((2 * W + 1 : ℝ) * δ) by ring]
        have hrt : Real.sqrt (K0_const * (2 * W + 1 : ℝ) * δ) ≤
            6 * Real.sqrt (K0_const + 1) * Real.sqrt a * log2 (1 / a) := by
          calc Real.sqrt (K0_const * (2 * W + 1 : ℝ) * δ)
              ≤ Real.sqrt ((K0_const + 1) * (36 * a * (log2 (1 / a)) ^ 2)) := Real.sqrt_le_sqrt h1
            _ = Real.sqrt (K0_const + 1) * (Real.sqrt 36 * Real.sqrt a * Real.sqrt ((log2 (1 / a)) ^ 2)) := by
                rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
            _ = 6 * Real.sqrt (K0_const + 1) * Real.sqrt a * log2 (1 / a) := by
                rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
                  Real.sqrt_sq (le_of_lt hlog_pos)]; ring
        have ha32 : a * Real.sqrt a = a ^ (3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          conv_lhs => arg 1; rw [← Real.rpow_one a]
          rw [← Real.rpow_add ha_pos]; norm_num
        have hmul := mul_le_mul_of_nonneg_left hrt (by positivity : 0 ≤ 2 * a)
        linarith only [hmul, show 2 * a * (6 * Real.sqrt (K0_const + 1) * Real.sqrt a * log2 (1 / a)) =
          12 * Real.sqrt (K0_const + 1) * (a * Real.sqrt a) * log2 (1 / a) by ring,
          show 12 * Real.sqrt (K0_const + 1) * (a * Real.sqrt a) * log2 (1 / a) =
          12 * Real.sqrt (K0_const + 1) * a ^ (3 / 2 : ℝ) * log2 (1 / a) by rw [ha32]]
      have herr_Z1 := hsmall_ent (8 * (W : ℝ) * a ^ 2) (by positivity) h8Wa2_le
      have herr_Z2 := hsmall_ent p2 (by positivity) hp2_le
      have huniv := idsMI_le_universal hpd hpi hp N P
      have hL_le := lengthEntropy_le_log2 hpd hpi hp N
      have hconv' : condEditEntropy pd pi hpd hpi hp N P ≤
          (N : ℝ) * a * c_const + (N : ℝ) * (C * a ^ (3 / 2 : ℝ) * log2 (1 / a)) +
          8 * (W : ℝ) * (negPLogP a + 3 * a) := by
        have h1 := mul_le_mul_of_nonneg_left hgibbs (le_of_lt hN_pos')
        have h2 := mul_le_mul_of_nonneg_left herr_Z1 (le_of_lt hN_pos')
        have h3 := mul_le_mul_of_nonneg_left herr_Z2 (le_of_lt hN_pos')
        have hC_ge : 12 * Real.sqrt (K0_const + 1) + 400 ≤ C := by dsimp only [C]; linarith
        have h4 := mul_le_mul_of_nonneg_right hC_ge
          (by positivity : 0 ≤ (N : ℝ) * (a ^ (3 / 2 : ℝ) * log2 (1 / a)))
        have hEq1 : (N : ℝ) * (2 * a * Real.sqrt (K0_const * (2 * W + 1 : ℝ) * δ)) =
            2 * (N : ℝ) * a * Real.sqrt (K0_const * (2 * W + 1 : ℝ) * (((N : ℝ) - shannonEntropy P) / (N : ℝ))) := by
          dsimp only [δ]; ring
        have hEq2 : (N : ℝ) * (12 * Real.sqrt (K0_const + 1) * a ^ (3 / 2 : ℝ) * log2 (1 / a)) +
            (N : ℝ) * (200 * a ^ (3 / 2 : ℝ) * log2 (1 / a)) +
            (N : ℝ) * (200 * a ^ (3 / 2 : ℝ) * log2 (1 / a)) =
            (12 * Real.sqrt (K0_const + 1) + 400) * ((N : ℝ) * (a ^ (3 / 2 : ℝ) * log2 (1 / a))) := by ring
        have hEq3 : C * ((N : ℝ) * (a ^ (3 / 2 : ℝ) * log2 (1 / a))) =
            (N : ℝ) * (C * a ^ (3 / 2 : ℝ) * log2 (1 / a)) := by ring
        linarith only [hconv, h1, h2, h3, h4, hEq1, hEq2, hEq3]
      have hfinal_eq : (1 - ternaryEntropy pd pi + (c_const - 1) * a + C * a ^ (3 / 2 : ℝ) * log2 (1 / a) +
          (log2 (2 * (N : ℝ) + 1) + 8 * (W : ℝ) * (negPLogP a + 3 * a)) / (N : ℝ)) * (N : ℝ) =
          log2 (2 * (N : ℝ) + 1) + (N : ℝ) * (1 - ternaryEntropy pd pi - a) +
          (N : ℝ) * a * c_const + (N : ℝ) * (C * a ^ (3 / 2 : ℝ) * log2 (1 / a)) +
          8 * (W : ℝ) * (negPLogP a + 3 * a) := by
        have hNne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos'
        field_simp; ring
      have hlog_eq : Real.logb 2 (2 * (N : ℝ) + 1) = log2 (2 * (N : ℝ) + 1) := rfl
      linarith only [huniv, hL_le, hconv', hfinal_eq, hlog_eq]
  -- Let `N → ∞` via `idsCapacity_eq_tendsto`!
  have htend_cap := idsCapacity_eq_tendsto hpd hpi hp
  -- Show `(log2 (2 N + 1) + 8 W (negPLogP a + 3 a)) / N → 0`
  have htend_err : Filter.Tendsto
      (fun N : ℕ => (log2 (2 * (N : ℝ) + 1) + 8 * (W : ℝ) * (negPLogP a + 3 * a)) / (N : ℝ))
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let B0 : ℝ := 8 * (W : ℝ) * (negPLogP a + 3 * a)
    have hB0_nn : 0 ≤ B0 := by
      have : 0 ≤ negPLogP a := negPLogP_nonneg_of_mem_Icc (le_of_lt ha_pos) (by linarith)
      positivity
    let N1 : ℕ := max 4 (Nat.ceil (max (2 * B0 / ε + 1) ((16 / ε + 1) ^ 2)))
    refine ⟨N1, fun N hN => ?_⟩
    have hN4 : 4 ≤ N := le_trans (le_max_left _ _) hN
    have hN_pos' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hN_B0 : 2 * B0 / ε + 1 ≤ (N : ℝ) :=
      le_trans (le_max_left _ _) (le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hN))
    have hN_sq : (16 / ε + 1) ^ 2 ≤ (N : ℝ) :=
      le_trans (le_max_right _ _) (le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hN))
    have hlog_le : log2 (2 * (N : ℝ) + 1) ≤ 8 * Real.sqrt (N : ℝ) := by
      have h1 := log2_le_four_rpow_quarter (by linarith : (1 : ℝ) ≤ 2 * (N : ℝ) + 1)
      have h2 : (2 * (N : ℝ) + 1) ^ (1 / 4 : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
        have h3 : (2 * (N : ℝ) + 1) ≤ 4 * (N : ℝ) := by linarith [show (4 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN4]
        calc (2 * (N : ℝ) + 1) ^ (1 / 4 : ℝ) ≤ (4 * (N : ℝ)) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (by positivity) h3 (by norm_num)
          _ ≤ (4 * (N : ℝ)) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = 2 * Real.sqrt (N : ℝ) := by
              rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num),
                show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hterm1 : log2 (2 * (N : ℝ) + 1) / (N : ℝ) < ε / 2 := by
      have hrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos'
      have hrt_ge : 16 / ε + 1 ≤ Real.sqrt (N : ℝ) := by
        rw [Real.le_sqrt (by positivity) (le_of_lt hN_pos')]; exact hN_sq
      have hdiv : 8 * Real.sqrt (N : ℝ) / (N : ℝ) = 8 / Real.sqrt (N : ℝ) := by
        have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt (le_of_lt hN_pos')
        have hrt_ne : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt hrt_pos
        calc 8 * Real.sqrt (N : ℝ) / (N : ℝ)
            = 8 * Real.sqrt (N : ℝ) / (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by rw [hsq]
          _ = 8 / Real.sqrt (N : ℝ) := by field_simp
      have hlt : 8 / Real.sqrt (N : ℝ) < ε / 2 := by
        rw [div_lt_div_iff₀ hrt_pos (by norm_num)]
        have : 16 / ε < Real.sqrt (N : ℝ) := by linarith
        rw [div_lt_iff₀ hε] at this
        linarith
      have hle : log2 (2 * (N : ℝ) + 1) / (N : ℝ) ≤ 8 * Real.sqrt (N : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right hlog_le (le_of_lt hN_pos')
      linarith
    have hterm2 : B0 / (N : ℝ) ≤ ε / 2 := by
      rw [div_le_div_iff₀ hN_pos' (by norm_num)]
      have : 2 * B0 / ε ≤ (N : ℝ) := by linarith
      rw [div_le_iff₀ hε] at this
      linarith
    have hnn : 0 ≤ (log2 (2 * (N : ℝ) + 1) + B0) / (N : ℝ) := by
      have : 0 ≤ log2 (2 * (N : ℝ) + 1) := by
        unfold log2; exact div_nonneg (Real.log_nonneg (by linarith)) (le_of_lt (Real.log_pos one_lt_two))
      positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn, add_div]
    linarith
  have htend_rhs := (tendsto_const_nhds (x := 1 - ternaryEntropy pd pi + (c_const - 1) * a +
    C * a ^ (3 / 2 : ℝ) * log2 (1 / a))).add htend_err
  rw [add_zero] at htend_rhs
  exact le_of_tendsto_of_tendsto htend_cap htend_rhs
    (Filter.eventually_atTop.mpr ⟨10 * W + 1, fun N hN => hfinite N (by omega)⟩)

/-! ### Part 1c: Polar Form of the Uniform Low-Noise Expansion (eq. (19)) -/

/-- Binary entropy `h_2(θ) = -θ log₂ θ - (1 - θ) log₂(1 - θ)`. -/
noncomputable def binEntropy (θ : ℝ) : ℝ :=
  negPLogP θ + negPLogP (1 - θ)

/-- Exact algebraic decomposition of `ternaryEntropy ((1 - θ) * a) (θ * a)`. -/
lemma ternaryEntropy_polar_approx {a θ : ℝ} (ha_pos : 0 < a) (ha_half : a ≤ 1 / 2)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    |ternaryEntropy ((1 - θ) * a) (θ * a) -
      (a * log2 (1 / a) + (Real.logb 2 (Real.exp 1) + binEntropy θ) * a)| ≤
    4 * a ^ 2 := by
  have hscale : ∀ t : ℝ, 0 ≤ t → negPLogP (t * a) = a * negPLogP t + t * a * log2 (1 / a) := by
    intro t ht0
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simp [negPLogP]
    · have hta_pos : 0 < t * a := mul_pos ht_pos ha_pos
      unfold negPLogP log2
      rw [if_neg (not_le.mpr hta_pos), if_neg (not_le.mpr ht_pos),
        Real.log_mul (ne_of_gt ht_pos) (ne_of_gt ha_pos),
        Real.log_div one_ne_zero (ne_of_gt ha_pos), Real.log_one]
      ring
  unfold ternaryEntropy binEntropy
  have h1a : 1 - (1 - θ) * a - θ * a = 1 - a := by ring
  rw [h1a, hscale (1 - θ) (by linarith), hscale θ hθ0]
  have h1a_pos : 0 < 1 - a := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hloge : Real.logb 2 (Real.exp 1) = 1 / Real.log 2 := by rw [Real.logb, Real.log_exp]
  have hneg1a : negPLogP (1 - a) = -((1 - a) * Real.log (1 - a)) / Real.log 2 := by
    unfold negPLogP log2; rw [if_neg (not_le.mpr h1a_pos)]; ring
  have hdiff : a * negPLogP (1 - θ) + (1 - θ) * a * log2 (1 / a) + negPLogP (1 - a) +
      (a * negPLogP θ + θ * a * log2 (1 / a)) -
      (a * log2 (1 / a) + (Real.logb 2 (Real.exp 1) + (negPLogP θ + negPLogP (1 - θ))) * a) =
      -((1 - a) * Real.log (1 - a) + a) / Real.log 2 := by
    rw [hneg1a, hloge]; ring
  rw [hdiff, abs_div, abs_neg, abs_of_pos hlog2_pos]
  -- Reuse `|(1 - a) log (1 - a) + a| ≤ 2 * a^2`
  have hlog_hi : Real.log (1 - a) ≤ -a := by linarith [Real.log_le_sub_one_of_pos h1a_pos]
  have hlog_lo : -(a / (1 - a)) ≤ Real.log (1 - a) := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1a_pos)
    rw [Real.log_inv] at h1
    have hne : 1 - a ≠ 0 := ne_of_gt h1a_pos
    have h2 : (1 - a)⁻¹ - 1 = a / (1 - a) := by field_simp; ring
    linarith
  have hhi : (1 - a) * Real.log (1 - a) + a ≤ 2 * a ^ 2 := by
    have := mul_le_mul_of_nonneg_left hlog_hi (le_of_lt h1a_pos)
    nlinarith [sq_nonneg a]
  have hlo : -(2 * a ^ 2) ≤ (1 - a) * Real.log (1 - a) + a := by
    have h1 := mul_le_mul_of_nonneg_left hlog_lo (le_of_lt h1a_pos)
    have hne : 1 - a ≠ 0 := ne_of_gt h1a_pos
    have h2 : (1 - a) * -(a / (1 - a)) = -a := by field_simp
    rw [h2] at h1; nlinarith [sq_nonneg a]
  have habs : |(1 - a) * Real.log (1 - a) + a| ≤ 2 * a ^ 2 := abs_le.mpr ⟨hlo, hhi⟩
  have hlog2_half := half_le_log_two
  rw [div_le_iff₀ hlog2_pos]
  nlinarith [sq_nonneg a]

/-- **Theorem 3 (`thm:low-noise`), Part 1 Polar Form (eq. (19)):**
Uniformly in `θ ∈ [0, 1]` as `a ↓ 0`,
`C_IDS((1 - θ) a, θ a) = 1 - a log₂(1/a) - (1 + log₂ e - c + h_2(θ)) a + O(a^{3/2} log₂(1/a))`. -/
theorem thm3_polar_expansion :
    ∃ C > 0, ∃ a0 > 0, ∀ (a θ : ℝ), 0 < a → a ≤ a0 → 0 ≤ θ → θ ≤ 1 →
      |idsCapacity ((1 - θ) * a) (θ * a) -
        (1 - a * log2 (1 / a) - (1 + Real.logb 2 (Real.exp 1) - c_const + binEntropy θ) * a)| ≤
      C * a ^ (3 / 2 : ℝ) * log2 (1 / a) := by
  obtain ⟨C1, hC1, a1, ha1, hlo⟩ := thm3_low_noise_lower
  obtain ⟨C2, hC2, a2, ha2, hhi⟩ := thm3_low_noise_upper
  let a0 : ℝ := min (1 / 4) (min a1 a2)
  refine ⟨max C1 C2 + 4, by positivity, a0, by positivity, fun a θ ha_pos ha_le hθ0 hθ1 => ?_⟩
  have ha1' : a ≤ a1 := le_trans ha_le (le_trans (min_le_right _ _) (min_le_left _ _))
  have ha2' : a ≤ a2 := le_trans ha_le (le_trans (min_le_right _ _) (min_le_right _ _))
  have ha_q : a ≤ 1 / 4 := le_trans ha_le (min_le_left _ _)
  have hp : (1 - θ) * a + θ * a ≤ 1 := by linarith
  have hlo' := hlo ((1 - θ) * a) (θ * a) (by nlinarith) (by nlinarith) hp
    (by linarith) (by linarith)
  have hhi' := hhi ((1 - θ) * a) (θ * a) (by nlinarith) (by nlinarith) hp
    (by linarith) (by linarith)
  have hsum : (1 - θ) * a + θ * a = a := by ring
  rw [hsum] at hlo' hhi'
  have hpol := ternaryEntropy_polar_approx ha_pos (by linarith) hθ0 hθ1
  have hlog_ge_2 : 2 ≤ log2 (1 / a) := by
    have h4 : (4 : ℝ) ≤ 1 / a := by rw [le_div_iff₀ ha_pos]; linarith
    have hlog4 : log2 4 = 2 := by
      unfold log2; rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      have h2ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
      push_cast; field_simp
    rw [← hlog4]; unfold log2
    exact div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) h4) (le_of_lt (Real.log_pos one_lt_two))
  have hrt_le : Real.sqrt (log2 (1 / a)) ≤ log2 (1 / a) := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have ha2_le : 4 * a ^ 2 ≤ 4 * a ^ (3 / 2 : ℝ) * log2 (1 / a) := by
    have ha32 : a ^ (3 / 2 : ℝ) = a * Real.sqrt a := by
      rw [Real.sqrt_eq_rpow]
      conv_rhs => arg 1; rw [← Real.rpow_one a]
      rw [← Real.rpow_add ha_pos]; norm_num
    have hrt : a ≤ Real.sqrt a := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => rw [← Real.rpow_one a]
      exact Real.rpow_le_rpow_of_exponent_ge ha_pos (by linarith) (by norm_num)
    rw [ha32]
    have h1 : a ^ 2 ≤ a * Real.sqrt a := by nlinarith [ha_pos, hrt]
    nlinarith [h1, hlog_ge_2, ha_pos]
  have hC1_le : C1 * a ^ (3 / 2 : ℝ) * Real.sqrt (log2 (1 / a)) ≤
      max C1 C2 * a ^ (3 / 2 : ℝ) * log2 (1 / a) := by
    have h1 : C1 ≤ max C1 C2 := le_max_left _ _
    have h2 : C1 * a ^ (3 / 2 : ℝ) ≤ max C1 C2 * a ^ (3 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    exact mul_le_mul h2 hrt_le (Real.sqrt_nonneg _) (by positivity)
  have hC2_le : C2 * a ^ (3 / 2 : ℝ) * log2 (1 / a) ≤
      max C1 C2 * a ^ (3 / 2 : ℝ) * log2 (1 / a) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by linarith)
  have habs_pol := abs_le.mp hpol
  rw [abs_le]
  constructor <;> linarith

/-! ### Part 2: Exact Boundary-Removal Excess and Positive Capacity Jensen Gap -/

/-- **Theorem 3 (`thm:low-noise`), Part 2a (Exact Boundary-Removal Excess, eq. (20)):**
Locally uniformly for `(α, β) ∈ [0, R]^2`, as `n → ∞`,
`J_n(α/n, β/n) - n · C_IDS(α/n, β/n) → H(N_I - N_D)`. -/
theorem thm3_boundary_removal_excess (R : ℝ) (hR : 0 ≤ R) :
    ∀ ε > 0, ∃ N0 : ℕ, ∀ (n : ℕ) (hn : N0 ≤ n) (α β : ℝ)
      (hα0 : 0 ≤ α) (hαR : α ≤ R) (hβ0 : 0 ≤ β) (hβR : β ≤ R)
      (hp : α / (n : ℝ) + β / (n : ℝ) ≤ 1),
      |idsMaxMI (α / (n : ℝ)) (β / (n : ℝ)) n - (n : ℝ) * idsCapacity (α / (n : ℝ)) (β / (n : ℝ)) -
        skellamEntropy α β| ≤ ε := by
  intro ε hε
  obtain ⟨N_sk, hN_sk⟩ := thm2_skellam_limit R hR (ε / 2) (by linarith)
  obtain ⟨C1, hC1, a1, ha1, hlo⟩ := thm3_low_noise_lower
  obtain ⟨C2, hC2, a2, ha2, hhi⟩ := thm3_low_noise_upper
  let C_cap : ℝ := max C1 C2 + 1
  let a0 : ℝ := min (1 / 4) (min a1 a2)
  have ha0_pos : 0 < a0 := by positivity
  -- Choose `N1` so that for all `n ≥ N1`, `(2 * R) / n ≤ a0` and
  -- `4 * (2*R)^2 / n + C_cap * (2*R+1)^(3/2) * (4 * n^(1/4)) / √n ≤ ε / 2`.
  let N1 : ℕ := max N_sk (max 16 (Nat.ceil (max (2 * R / a0 + 1)
    (max (64 * R ^ 2 / ε + 1)
      ((16 * C_cap * (2 * R + 1) ^ 2 / ε + 1) ^ 4)))))
  refine ⟨N1, fun n hn α β hα0 hαR hβ0 hβR hp => ?_⟩
  have hn_sk : N_sk ≤ n := le_trans (le_max_left _ _) hn
  have hn_16 : 16 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_ceil : Nat.ceil (max (2 * R / a0 + 1)
      (max (64 * R ^ 2 / ε + 1) ((16 * C_cap * (2 * R + 1) ^ 2 / ε + 1) ^ 4))) ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : 0 < n := by omega
  have hn_pos' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hJ := (hN_sk n hn_sk α β hα0 hαR hβ0 hβR hp).2
  -- Show `|n * C_IDS(α/n, β/n) - (n - (α+β) log2 n + F_skellam α β - skellamEntropy α β)| ≤ ε / 2`
  have hcap_err : |(n : ℝ) * idsCapacity (α / (n : ℝ)) (β / (n : ℝ)) -
      ((n : ℝ) - (α + β) * log2 (n : ℝ) + F_skellam α β - skellamEntropy α β)| ≤ ε / 2 := by
    by_cases hab : α + β = 0
    · have hα : α = 0 := by linarith
      have hβ : β = 0 := by linarith
      subst hα; subst hβ
      simp only [zero_div, zero_add, zero_mul, sub_zero, idsCapacity_zero_zero, mul_one]
      have hF : F_skellam 0 0 - skellamEntropy 0 0 = 0 := by
        unfold F_skellam; simp [negPLogP]
      have hrew : (n : ℝ) - ((n : ℝ) + F_skellam 0 0 - skellamEntropy 0 0) =
          -(F_skellam 0 0 - skellamEntropy 0 0) := by ring
      rw [hrew, hF]; simp [le_of_lt (by linarith : (0 : ℝ) < ε / 2)]
    · have hab_pos : 0 < α + β := lt_of_le_of_ne (by linarith) (Ne.symm hab)
      set a : ℝ := α / (n : ℝ) + β / (n : ℝ)
      have ha_eq : a = (α + β) / (n : ℝ) := by dsimp only [a]; ring
      have ha_pos : 0 < a := by rw [ha_eq]; positivity
      have ha_le : a ≤ a0 := by
        rw [ha_eq, div_le_iff₀ hn_pos']
        have h1 : 2 * R / a0 + 1 ≤ (n : ℝ) :=
          le_trans (le_max_left _ _) (le_trans (Nat.le_ceil _) (by exact_mod_cast hn_ceil))
        have h2 : 2 * R / a0 ≤ (n : ℝ) := by linarith
        rw [div_le_iff₀ ha0_pos] at h2
        linarith
      have ha1' : a ≤ a1 := le_trans ha_le (le_trans (min_le_right _ _) (min_le_left _ _))
      have ha2' : a ≤ a2 := le_trans ha_le (le_trans (min_le_right _ _) (min_le_right _ _))
      have ha_q : a ≤ 1 / 4 := le_trans ha_le (min_le_left _ _)
      have hlo' := hlo (α / (n : ℝ)) (β / (n : ℝ)) (by positivity) (by positivity) hp ha_pos ha1'
      have hhi' := hhi (α / (n : ℝ)) (β / (n : ℝ)) (by positivity) (by positivity) hp ha_pos ha2'
      have hlog_ge_2 : 2 ≤ log2 (1 / a) := by
        have h4 : (4 : ℝ) ≤ 1 / a := by rw [le_div_iff₀ ha_pos]; linarith
        have hlog4 : log2 4 = 2 := by
          unfold log2; rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
          have h2ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
          push_cast; field_simp
        rw [← hlog4]; unfold log2
        exact div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) h4) (le_of_lt (Real.log_pos one_lt_two))
      have hrt_le : Real.sqrt (log2 (1 / a)) ≤ log2 (1 / a) := by
        rw [Real.sqrt_le_left (by linarith)]; nlinarith
      have hH3_err := ternaryEntropy_scaled_approx hα0 hβ0 hn_pos (by rw [← ha_eq]; linarith)
      have hH3_small : 4 * (α + β) ^ 2 / (n : ℝ) ≤ ε / 4 := by
        have h1 : 64 * R ^ 2 / ε + 1 ≤ (n : ℝ) :=
          le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
            (le_trans (Nat.le_ceil _) (by exact_mod_cast hn_ceil))
        have h2 : 64 * R ^ 2 / ε ≤ (n : ℝ) := by linarith
        rw [div_le_iff₀ hε] at h2
        rw [div_le_iff₀ hn_pos']
        have h3 : (α + β) ^ 2 ≤ 4 * R ^ 2 := by nlinarith
        linarith
      -- Bound `n * C_cap * a^(3/2) * log2(1/a) ≤ ε / 4`
      have hrem_small : (n : ℝ) * (C_cap * a ^ (3 / 2 : ℝ) * log2 (1 / a)) ≤ ε / 4 := by
        -- `a^(3/2) * log2(1/a) ≤ a^(3/2) * (4 * a^(-1/4)) = 4 * a^(5/4) = 4 * (α+β)^(5/4) / n^(5/4)`
        have hlog_rpow : log2 (1 / a) ≤ 4 * a ^ (-(1 / 4 : ℝ)) := by
          have h1 := log2_le_four_rpow_quarter (x := 1 / a) (by rw [one_div]; exact one_le_inv₀ ha_pos |>.mpr (by linarith))
          rw [one_div a]
          rwa [one_div a, Real.inv_rpow (le_of_lt ha_pos), ← Real.rpow_neg (le_of_lt ha_pos)] at h1
        have hprod : a ^ (3 / 2 : ℝ) * log2 (1 / a) ≤ 4 * a ^ (5 / 4 : ℝ) := by
          calc a ^ (3 / 2 : ℝ) * log2 (1 / a)
              ≤ a ^ (3 / 2 : ℝ) * (4 * a ^ (-(1 / 4 : ℝ))) :=
                mul_le_mul_of_nonneg_left hlog_rpow (by positivity)
            _ = 4 * (a ^ (3 / 2 : ℝ) * a ^ (-(1 / 4 : ℝ))) := by ring
            _ = 4 * a ^ (5 / 4 : ℝ) := by rw [← Real.rpow_add ha_pos]; norm_num
        have ha54 : a ^ (5 / 4 : ℝ) ≤ (2 * R + 1) ^ 2 / (n : ℝ) ^ (5 / 4 : ℝ) := by
          rw [ha_eq, Real.div_rpow (le_of_lt hab_pos) (le_of_lt hn_pos')]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have h1 : α + β ≤ 2 * R + 1 := by linarith
          calc (α + β) ^ (5 / 4 : ℝ) ≤ (2 * R + 1) ^ (5 / 4 : ℝ) :=
                Real.rpow_le_rpow (le_of_lt hab_pos) h1 (by norm_num)
            _ ≤ (2 * R + 1) ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            _ = (2 * R + 1) ^ 2 := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hn_r4 : 16 * C_cap * (2 * R + 1) ^ 2 / ε + 1 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
          have h1 : (16 * C_cap * (2 * R + 1) ^ 2 / ε + 1) ^ 4 ≤ (n : ℝ) :=
            le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
              (le_trans (Nat.le_ceil _) (by exact_mod_cast hn_ceil))
          have hbase : 0 ≤ 16 * C_cap * (2 * R + 1) ^ 2 / ε + 1 := by positivity
          have h2 : ((16 * C_cap * (2 * R + 1) ^ 2 / ε + 1) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) =
              16 * C_cap * (2 * R + 1) ^ 2 / ε + 1 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hbase]; norm_num
          rw [← h2]
          exact Real.rpow_le_rpow (pow_nonneg hbase 4) h1 (by norm_num)
        have hndiv : (n : ℝ) / (n : ℝ) ^ (5 / 4 : ℝ) = 1 / (n : ℝ) ^ (1 / 4 : ℝ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_sub hn_pos', one_div, ← Real.rpow_neg (le_of_lt hn_pos')]
          norm_num
        calc (n : ℝ) * (C_cap * a ^ (3 / 2 : ℝ) * log2 (1 / a))
            = (n : ℝ) * (C_cap * (a ^ (3 / 2 : ℝ) * log2 (1 / a))) := by ring
          _ ≤ (n : ℝ) * (C_cap * (4 * a ^ (5 / 4 : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod (by positivity)) (le_of_lt hn_pos')
          _ ≤ (n : ℝ) * (C_cap * (4 * ((2 * R + 1) ^ 2 / (n : ℝ) ^ (5 / 4 : ℝ)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (le_of_lt hn_pos')
          _ = 4 * C_cap * (2 * R + 1) ^ 2 * ((n : ℝ) / (n : ℝ) ^ (5 / 4 : ℝ)) := by ring
          _ = 4 * C_cap * (2 * R + 1) ^ 2 / (n : ℝ) ^ (1 / 4 : ℝ) := by rw [hndiv]; ring
          _ ≤ ε / 4 := by
              rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hn_pos' _) (by norm_num)]
              have h3 : 16 * C_cap * (2 * R + 1) ^ 2 / ε ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by linarith
              rw [div_le_iff₀ hε] at h3
              linarith
      have hcap_lo : (n : ℝ) * (1 - ternaryEntropy (α / (n : ℝ)) (β / (n : ℝ)) + (c_const - 1) * a) - ε / 4 ≤
          (n : ℝ) * idsCapacity (α / (n : ℝ)) (β / (n : ℝ)) := by
        have h1 : C1 * a ^ (3 / 2 : ℝ) * Real.sqrt (log2 (1 / a)) ≤ C_cap * a ^ (3 / 2 : ℝ) * log2 (1 / a) := by
          have hC : C1 ≤ C_cap := le_trans (le_max_left C1 C2) (by dsimp only [C_cap]; linarith)
          exact mul_le_mul (mul_le_mul_of_nonneg_right hC (by positivity)) hrt_le (Real.sqrt_nonneg _) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left (by linarith : 1 - ternaryEntropy (α / (n : ℝ)) (β / (n : ℝ)) +
          (c_const - 1) * a - C_cap * a ^ (3 / 2 : ℝ) * log2 (1 / a) ≤ idsCapacity (α / (n : ℝ)) (β / (n : ℝ)))
          (le_of_lt hn_pos')
        linarith
      have hcap_hi : (n : ℝ) * idsCapacity (α / (n : ℝ)) (β / (n : ℝ)) ≤
          (n : ℝ) * (1 - ternaryEntropy (α / (n : ℝ)) (β / (n : ℝ)) + (c_const - 1) * a) + ε / 4 := by
        have h1 : C2 * a ^ (3 / 2 : ℝ) * log2 (1 / a) ≤ C_cap * a ^ (3 / 2 : ℝ) * log2 (1 / a) := by
          have hC : C2 ≤ C_cap := le_trans (le_max_right C1 C2) (by dsimp only [C_cap]; linarith)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) (by linarith)
        have h2 := mul_le_mul_of_nonneg_left (by linarith : idsCapacity (α / (n : ℝ)) (β / (n : ℝ)) ≤
          1 - ternaryEntropy (α / (n : ℝ)) (β / (n : ℝ)) + (c_const - 1) * a +
          C_cap * a ^ (3 / 2 : ℝ) * log2 (1 / a)) (le_of_lt hn_pos')
        linarith
      have hrew : (n : ℝ) * (1 - ternaryEntropy (α / (n : ℝ)) (β / (n : ℝ)) + (c_const - 1) * a) =
          (n : ℝ) * (1 - ternaryEntropy (α / (n : ℝ)) (β / (n : ℝ)) - (α + β) / (n : ℝ)) + (α + β) * c_const := by
        rw [ha_eq]; field_simp; ring
      rw [hrew] at hcap_lo hcap_hi
      have hH3_abs := abs_le.mp hH3_err
      rw [abs_le]
      constructor <;> linarith
  have hJ_abs := abs_le.mp hJ
  have hC_abs := abs_le.mp hcap_err
  rw [abs_le]
  constructor <;> linarith

/-- **Theorem 3 (`thm:low-noise`), Part 2b (Positive Limiting Capacity Jensen Gap):**
For every fixed `d, i > 0`, `λ ∈ (0, 1)`, and `r > 0`,
`n * (λ C_IDS(rd/n, ri/n) + (1 - λ) C_IDS(0, 0) - C_IDS(λrd/n, λri/n)) → λ r (d + i) log₂(1/λ) > 0`. -/
theorem thm3_capacity_jensen_gap_tendsto (d i lam r : ℝ) (hd : 0 < d) (hi : 0 < i)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hr : 0 < r) :
    Filter.Tendsto
      (fun n : ℕ => (n : ℝ) * (lam * idsCapacity (r * d / (n : ℝ)) (r * i / (n : ℝ)) +
        (1 - lam) * idsCapacity 0 0 -
        idsCapacity (lam * r * d / (n : ℝ)) (lam * r * i / (n : ℝ))))
      Filter.atTop (nhds (lam * r * (d + i) * log2 (1 / lam))) := by
  -- Use `thm2_jensen_gap_tendsto` and `thm3_boundary_removal_excess`!
  -- Notice `G_skellam d i lam r - (lam * skellamEntropy (r*d) (r*i) - skellamEntropy (lam*r*d) (lam*r*i))`
  -- `= lam * (-negPLogP(r*d) - negPLogP(r*i)) - (-negPLogP(lam*r*d) - negPLogP(lam*r*i))`
  -- `= lam * r * (d + i) * log2 (1 / lam)`!
  have halg : G_skellam d i lam r -
      (lam * skellamEntropy (r * d) (r * i) - skellamEntropy (lam * r * d) (lam * r * i)) =
      lam * r * (d + i) * log2 (1 / lam) := by
    unfold G_skellam F_skellam
    have hscale : ∀ x : ℝ, 0 < x → negPLogP (lam * x) - lam * negPLogP x = lam * x * log2 (1 / lam) := by
      intro x hx
      have hlamx : 0 < lam * x := mul_pos hlam0 hx
      unfold negPLogP log2
      rw [if_neg (not_le.mpr hlamx), if_neg (not_le.mpr hx),
        Real.log_mul (ne_of_gt hlam0) (ne_of_gt hx),
        Real.log_div one_ne_zero (ne_of_gt hlam0), Real.log_one]
      ring
    have h1 := hscale (r * d) (mul_pos hr hd)
    have h2 := hscale (r * i) (mul_pos hr hi)
    rw [show lam * (r * d) = lam * r * d by ring] at h1
    rw [show lam * (r * i) = lam * r * i by ring] at h2
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htendJ := thm2_jensen_gap_tendsto d i lam r hd hi hlam0 hlam1 hr
  rw [Metric.tendsto_atTop] at htendJ
  obtain ⟨N1, hN1⟩ := htendJ (ε / 3) (by linarith)
  let R : ℝ := max (r * d) (r * i)
  obtain ⟨N2, hN2⟩ := thm3_boundary_removal_excess R (by positivity) (ε / 3) (by linarith)
  refine ⟨max (max N1 N2) (Nat.ceil (2 * R + 1)), fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnR : 2 * R + 1 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith [show 0 ≤ R by positivity]
  have hp1 : r * d / (n : ℝ) + r * i / (n : ℝ) ≤ 1 := by
    rw [← add_div, div_le_one hn_pos]; linarith [le_max_left (r * d) (r * i), le_max_right (r * d) (r * i)]
  have hp2 : lam * r * d / (n : ℝ) + lam * r * i / (n : ℝ) ≤ 1 := by
    rw [← add_div, div_le_one hn_pos]
    have h1 : lam * r * d ≤ r * d := by nlinarith [mul_pos hr hd]
    have h2 : lam * r * i ≤ r * i := by nlinarith [mul_pos hr hi]
    linarith [le_max_left (r * d) (r * i), le_max_right (r * d) (r * i)]
  have hJ := hN1 n hn1
  have hE1 := hN2 n hn2 (r * d) (r * i) (by positivity) (le_max_left _ _)
    (by positivity) (le_max_right _ _) hp1
  have hE2 := hN2 n hn2 (lam * r * d) (lam * r * i) (by positivity)
    (le_trans (by nlinarith [mul_pos hr hd]) (le_max_left _ _)) (by positivity)
    (le_trans (by nlinarith [mul_pos hr hi]) (le_max_right _ _)) hp2
  rw [Real.dist_eq, idsMaxMI_zero_zero] at hJ
  rw [Real.dist_eq, idsCapacity_zero_zero]
  have hdiff :
      (n : ℝ) * (lam * idsCapacity (r * d / (n : ℝ)) (r * i / (n : ℝ)) + (1 - lam) * 1 -
        idsCapacity (lam * r * d / (n : ℝ)) (lam * r * i / (n : ℝ))) -
        lam * r * (d + i) * log2 (1 / lam) =
      (lam * idsMaxMI (r * d / (n : ℝ)) (r * i / (n : ℝ)) n + (1 - lam) * (n : ℝ) -
        idsMaxMI (lam * r * d / (n : ℝ)) (lam * r * i / (n : ℝ)) n - G_skellam d i lam r) -
      lam * (idsMaxMI (r * d / (n : ℝ)) (r * i / (n : ℝ)) n -
        (n : ℝ) * idsCapacity (r * d / (n : ℝ)) (r * i / (n : ℝ)) - skellamEntropy (r * d) (r * i)) +
      (idsMaxMI (lam * r * d / (n : ℝ)) (lam * r * i / (n : ℝ)) n -
        (n : ℝ) * idsCapacity (lam * r * d / (n : ℝ)) (lam * r * i / (n : ℝ)) -
        skellamEntropy (lam * r * d) (lam * r * i)) := by
    linarith [halg]
  rw [hdiff]
  have haJ := abs_lt.mp hJ
  have haE1 := abs_le.mp hE1
  have haE2 := abs_le.mp hE2
  rw [abs_lt]
  constructor <;> nlinarith

/-! ### Part 3: Multi-Directional Strict Joint Convexity Near `(0, 0)` -/

/-- Convention `0 * log2 (0 / y) = 0`, otherwise `x * log2 (x / y)`. -/
noncomputable def xlog2Div (x y : ℝ) : ℝ :=
  if x ≤ 0 then 0 else x * log2 (x / y)

/-- Unnormalized Jensen--Shannon divergence `JS_λ^unnorm(v, w)` in Theorem 3(3). -/
noncomputable def jsUnnorm (lam vd vi wd wi : ℝ) : ℝ :=
  let vbd := lam * vd + (1 - lam) * wd
  let vbi := lam * vi + (1 - lam) * wi
  lam * (xlog2Div vd vbd + xlog2Div vi vbi) +
  (1 - lam) * (xlog2Div wd vbd + xlog2Div wi vbi)

/-- Strict 1D Jensen--Shannon positivity: for `x, y ≥ 0` and `λ ∈ (0, 1)`,
`λ xlog2Div x z + (1 - λ) xlog2Div y z ≥ 0`, with strict inequality when `x ≠ y`. -/
lemma js1d_nonneg_and_pos {lam x y : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ lam * xlog2Div x (lam * x + (1 - lam) * y) +
      (1 - lam) * xlog2Div y (lam * x + (1 - lam) * y) ∧
    (x ≠ y → 0 < lam * xlog2Div x (lam * x + (1 - lam) * y) +
      (1 - lam) * xlog2Div y (lam * x + (1 - lam) * y)) := by
  set z := lam * x + (1 - lam) * y
  have hterm : ∀ t : ℝ, 0 ≤ t → 0 < z →
      (t - z) / Real.log 2 ≤ xlog2Div t z ∧
      (t ≠ z → (t - z) / Real.log 2 < xlog2Div t z) := by
    intro t ht hz
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · unfold xlog2Div; simp only [le_refl, ↓reduceIte]
      constructor
      · rw [div_le_iff₀ hlog2_pos]; linarith
      · intro _; rw [div_lt_iff₀ hlog2_pos]; linarith
    · unfold xlog2Div log2; rw [if_neg (not_le.mpr ht_pos)]
      -- `t * log (t / z) = -t * log (z / t) ≥ -t * (z / t - 1) = t - z` (strict if `z / t ≠ 1`)
      have hzt_pos : 0 < z / t := div_pos hz ht_pos
      have hlog_le := Real.log_le_sub_one_of_pos hzt_pos
      have hrew : t * (Real.log (t / z) / Real.log 2) = -(t * Real.log (z / t)) / Real.log 2 := by
        rw [Real.log_div (ne_of_gt ht_pos) (ne_of_gt hz),
          Real.log_div (ne_of_gt hz) (ne_of_gt ht_pos)]; ring
      rw [hrew]
      have hmul := mul_le_mul_of_nonneg_left hlog_le (le_of_lt ht_pos)
      have htne : t ≠ 0 := ne_of_gt ht_pos
      have hsimp : t * (z / t - 1) = z - t := by field_simp
      constructor
      · exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hlog2_pos)
      · intro htz
        have hne1 : z / t ≠ 1 := by
          intro h1; rw [div_eq_one_iff_eq htne] at h1; exact htz h1.symm
        have hlt := Real.log_lt_sub_one_of_pos hzt_pos hne1
        have hmul_lt := mul_lt_mul_of_pos_left hlt ht_pos
        exact div_lt_div_of_pos_right (by linarith) hlog2_pos
  by_cases hz0 : z = 0
  · have hx0 : x = 0 := by nlinarith
    have hy0 : y = 0 := by nlinarith
    subst hx0; subst hy0
    simp [xlog2Div]
  · have hz_pos : 0 < z := lt_of_le_of_ne (by positivity) (Ne.symm hz0)
    have h1 := hterm x hx hz_pos
    have h2 := hterm y hy hz_pos
    have hlin : lam * ((x - z) / Real.log 2) + (1 - lam) * ((y - z) / Real.log 2) = 0 := by
      dsimp only [z]; ring
    constructor
    · nlinarith [h1.1, h2.1, hlin]
    · intro hxy
      have hxz : x ≠ z := by intro h; dsimp only [z] at h; apply hxy; nlinarith
      nlinarith [h1.2 hxz, h2.1, hlin]

/-- **Theorem 3 (`thm:low-noise`), Part 3a:**
`JS_λ^unnorm(v, w) > 0` for any distinct `v, w ∈ ℝ_{≥ 0}^2` and `λ ∈ (0, 1)`. -/
theorem thm3_jsUnnorm_pos {lam vd vi wd wi : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hvd : 0 ≤ vd) (hvi : 0 ≤ vi) (hwd : 0 ≤ wd) (hwi : 0 ≤ wi)
    (hne : (vd, vi) ≠ (wd, wi)) :
    0 < jsUnnorm lam vd vi wd wi := by
  unfold jsUnnorm
  have hd := js1d_nonneg_and_pos hlam0 hlam1 hvd hwd
  have hi := js1d_nonneg_and_pos hlam0 hlam1 hvi hwi
  have hsplit : lam * (xlog2Div vd (lam * vd + (1 - lam) * wd) + xlog2Div vi (lam * vi + (1 - lam) * wi)) +
      (1 - lam) * (xlog2Div wd (lam * vd + (1 - lam) * wd) + xlog2Div wi (lam * vi + (1 - lam) * wi)) =
      (lam * xlog2Div vd (lam * vd + (1 - lam) * wd) + (1 - lam) * xlog2Div wd (lam * vd + (1 - lam) * wd)) +
      (lam * xlog2Div vi (lam * vi + (1 - lam) * wi) + (1 - lam) * xlog2Div wi (lam * vi + (1 - lam) * wi)) := by
    ring
  rw [hsplit]
  by_cases h1 : vd = wd
  · have h2 : vi ≠ wi := fun h => hne (by rw [h1, h])
    linarith [hd.1, hi.2 h2]
  · linarith [hd.2 h1, hi.1]

set_option maxHeartbeats 800000 in
/-- Exact cancellation identity: for `ε > 0`,
`H_3(ε v̄_d, 1 - ε v̄_s, ε v̄_i) - λ H_3(ε v_d, 1 - ε v_s, ε v_i) - (1 - λ) H_3(ε w_d, 1 - ε w_s, ε w_i)`
`= ε · JS_λ^unnorm(v, w) + O(ε^2)`. -/
lemma ternaryEntropy_jensen_expansion {lam vd vi wd wi ε : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hvd : 0 ≤ vd) (hvi : 0 ≤ vi) (hwd : 0 ≤ wd) (hwi : 0 ≤ wi)
    (hε_pos : 0 < ε) (hv_half : ε * (vd + vi) ≤ 1 / 2) (hw_half : ε * (wd + wi) ≤ 1 / 2) :
    let vbd := lam * vd + (1 - lam) * wd
    let vbi := lam * vi + (1 - lam) * wi
    |(ternaryEntropy (ε * vbd) (ε * vbi) -
      lam * ternaryEntropy (ε * vd) (ε * vi) -
      (1 - lam) * ternaryEntropy (ε * wd) (ε * wi)) -
      ε * jsUnnorm lam vd vi wd wi| ≤
    8 * ((vd + vi) ^ 2 + (wd + wi) ^ 2) * ε ^ 2 := by
  intro vbd vbi
  -- First, exact identity for the `negPLogP` parts of `d` and `i` coordinates:
  have hcoord : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      negPLogP (ε * (lam * x + (1 - lam) * y)) - lam * negPLogP (ε * x) - (1 - lam) * negPLogP (ε * y) =
      ε * (lam * xlog2Div x (lam * x + (1 - lam) * y) + (1 - lam) * xlog2Div y (lam * x + (1 - lam) * y)) := by
    intro x y hx hy
    set z := lam * x + (1 - lam) * y
    by_cases hz0 : z = 0
    · dsimp only [z] at hz0
      have hx0 : x = 0 := by nlinarith
      have hy0 : y = 0 := by nlinarith
      subst hx0; subst hy0
      have hz0' : z = 0 := by dsimp only [z]; ring
      rw [hz0']; simp [negPLogP, xlog2Div]
    · have hz_pos : 0 < z := lt_of_le_of_ne (by positivity) (Ne.symm hz0)
      have hterm : ∀ t : ℝ, 0 ≤ t →
          negPLogP (ε * z) * (t / z) - negPLogP (ε * t) = ε * xlog2Div t z := by
        intro t ht
        rcases eq_or_lt_of_le ht with rfl | ht_pos
        · simp [negPLogP, xlog2Div]
        · have hεz : 0 < ε * z := mul_pos hε_pos hz_pos
          have hεt : 0 < ε * t := mul_pos hε_pos ht_pos
          unfold negPLogP xlog2Div log2
          rw [if_neg (not_le.mpr hεz), if_neg (not_le.mpr hεt), if_neg (not_le.mpr ht_pos),
            Real.log_mul (ne_of_gt hε_pos) (ne_of_gt hz_pos),
            Real.log_mul (ne_of_gt hε_pos) (ne_of_gt ht_pos),
            Real.log_div (ne_of_gt ht_pos) (ne_of_gt hz_pos)]
          have hzne : z ≠ 0 := ne_of_gt hz_pos
          field_simp; ring
      have h1 := hterm x hx
      have h2 := hterm y hy
      have hsum : lam * (x / z) + (1 - lam) * (y / z) = 1 := by
        have hzne : z ≠ 0 := ne_of_gt hz_pos
        dsimp only [z] at hzne ⊢; field_simp
      calc negPLogP (ε * z) - lam * negPLogP (ε * x) - (1 - lam) * negPLogP (ε * y)
          = lam * (negPLogP (ε * z) * (x / z) - negPLogP (ε * x)) +
            (1 - lam) * (negPLogP (ε * z) * (y / z) - negPLogP (ε * y)) := by
              linear_combination negPLogP (ε * z) * hsum.symm
        _ = lam * (ε * xlog2Div x z) + (1 - lam) * (ε * xlog2Div y z) := by rw [h1, h2]
        _ = ε * (lam * xlog2Div x z + (1 - lam) * xlog2Div y z) := by ring
  -- Second, for `0 ≤ u ≤ 1/2`, `|negPLogP (1 - u) - u / Real.log 2| ≤ 4 * u^2`
  have h1u : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 → |negPLogP (1 - u) - u / Real.log 2| ≤ 4 * u ^ 2 := by
    intro u hu0 hu1
    have h1u_pos : 0 < 1 - u := by linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hrew : negPLogP (1 - u) - u / Real.log 2 = -((1 - u) * Real.log (1 - u) + u) / Real.log 2 := by
      unfold negPLogP log2; rw [if_neg (not_le.mpr h1u_pos)]; ring
    rw [hrew, abs_div, abs_neg, abs_of_pos hlog2_pos]
    have hlog_hi : Real.log (1 - u) ≤ -u := by linarith [Real.log_le_sub_one_of_pos h1u_pos]
    have hlog_lo : -(u / (1 - u)) ≤ Real.log (1 - u) := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u_pos)
      rw [Real.log_inv] at h1
      have hne : 1 - u ≠ 0 := ne_of_gt h1u_pos
      have h2 : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp; ring
      linarith
    have hhi : (1 - u) * Real.log (1 - u) + u ≤ 2 * u ^ 2 := by
      have := mul_le_mul_of_nonneg_left hlog_hi (le_of_lt h1u_pos)
      nlinarith [sq_nonneg u]
    have hlo : -(2 * u ^ 2) ≤ (1 - u) * Real.log (1 - u) + u := by
      have h1 := mul_le_mul_of_nonneg_left hlog_lo (le_of_lt h1u_pos)
      have hne : 1 - u ≠ 0 := ne_of_gt h1u_pos
      have h2 : (1 - u) * -(u / (1 - u)) = -u := by field_simp
      rw [h2] at h1; nlinarith [sq_nonneg u]
    have habs : |(1 - u) * Real.log (1 - u) + u| ≤ 2 * u ^ 2 := abs_le.mpr ⟨hlo, hhi⟩
    have hlog2_half := half_le_log_two
    rw [div_le_iff₀ hlog2_pos]
    nlinarith [sq_nonneg u]
  have hvb_half : ε * (vbd + vbi) ≤ 1 / 2 := by
    have : ε * (vbd + vbi) = lam * (ε * (vd + vi)) + (1 - lam) * (ε * (wd + wi)) := by
      dsimp only [vbd, vbi]; ring
    nlinarith
  have he1 := h1u (ε * (vbd + vbi)) (by positivity) hvb_half
  have he2 := h1u (ε * (vd + vi)) (by positivity) hv_half
  have he3 := h1u (ε * (wd + wi)) (by positivity) hw_half
  have hd_eq := hcoord vd wd hvd hwd
  have hi_eq := hcoord vi wi hvi hwi
  have hfull : (ternaryEntropy (ε * vbd) (ε * vbi) -
      lam * ternaryEntropy (ε * vd) (ε * vi) -
      (1 - lam) * ternaryEntropy (ε * wd) (ε * wi)) -
      ε * jsUnnorm lam vd vi wd wi =
      (negPLogP (1 - ε * (vbd + vbi)) - ε * (vbd + vbi) / Real.log 2) -
      lam * (negPLogP (1 - ε * (vd + vi)) - ε * (vd + vi) / Real.log 2) -
      (1 - lam) * (negPLogP (1 - ε * (wd + wi)) - ε * (wd + wi) / Real.log 2) := by
    unfold ternaryEntropy jsUnnorm
    have h1 : 1 - ε * vbd - ε * vbi = 1 - ε * (vbd + vbi) := by ring
    have h2 : 1 - ε * vd - ε * vi = 1 - ε * (vd + vi) := by ring
    have h3 : 1 - ε * wd - ε * wi = 1 - ε * (wd + wi) := by ring
    rw [h1, h2, h3]
    have haff : ε * (vbd + vbi) / Real.log 2 - lam * (ε * (vd + vi) / Real.log 2) -
        (1 - lam) * (ε * (wd + wi) / Real.log 2) = 0 := by dsimp only [vbd, vbi]; ring
    linarith [hd_eq, hi_eq, haff]
  rw [hfull]
  have hsq_vb : (vbd + vbi) ^ 2 ≤ (vd + vi) ^ 2 + (wd + wi) ^ 2 := by
    have hconv : vbd + vbi = lam * (vd + vi) + (1 - lam) * (wd + wi) := by dsimp only [vbd, vbi]; ring
    rw [hconv]
    have h1 : (lam * (vd + vi) + (1 - lam) * (wd + wi)) ^ 2 ≤
        lam * (vd + vi) ^ 2 + (1 - lam) * (wd + wi) ^ 2 := by
      have : 0 ≤ lam * (1 - lam) * ((vd + vi) - (wd + wi)) ^ 2 := by positivity
      nlinarith
    nlinarith [sq_nonneg (vd + vi), sq_nonneg (wd + wi)]
  have ha1 := abs_le.mp he1
  have ha2 := abs_le.mp he2
  have ha3 := abs_le.mp he3
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ε, sq_nonneg (vd + vi), sq_nonneg (wd + wi)]

set_option maxHeartbeats 800000 in
/-- **Theorem 3 (`thm:low-noise`), Part 3b (Multi-Directional Strict Joint Convexity Near `(0, 0)`):**
For any distinct `v = (vd, vi)` and `w = (wd, wi)` in `ℝ_{≥ 0}^2` and `λ ∈ (0, 1)`,
as `ε ↓ 0`,
`λ C_IDS(ε v) + (1 - λ) C_IDS(ε w) - C_IDS(ε v̄) = ε · JS_λ^unnorm(v, w) + O(ε^{3/2} log₂(1/ε))`.
In particular, strict joint convexity holds for all sufficiently small `ε > 0`. -/
theorem thm3_local_joint_convexity {lam vd vi wd wi : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hvd : 0 ≤ vd) (hvi : 0 ≤ vi) (hwd : 0 ≤ wd) (hwi : 0 ≤ wi)
    (hne : (vd, vi) ≠ (wd, wi)) :
    let vbd := lam * vd + (1 - lam) * wd
    let vbi := lam * vi + (1 - lam) * wi
    (∃ C > 0, ∃ ε0 > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε0 →
      |(lam * idsCapacity (ε * vd) (ε * vi) + (1 - lam) * idsCapacity (ε * wd) (ε * wi) -
        idsCapacity (ε * vbd) (ε * vbi)) - ε * jsUnnorm lam vd vi wd wi| ≤
      C * ε ^ (3 / 2 : ℝ) * log2 (1 / ε)) ∧
    (∃ ε1 > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε1 →
      0 < lam * idsCapacity (ε * vd) (ε * vi) + (1 - lam) * idsCapacity (ε * wd) (ε * wi) -
        idsCapacity (ε * vbd) (ε * vbi)) := by
  intro vbd vbi
  obtain ⟨C1, hC1, a1, ha1, hlo⟩ := thm3_low_noise_lower
  obtain ⟨C2, hC2, a2, ha2, hhi⟩ := thm3_low_noise_upper
  let C_cap : ℝ := max C1 C2 + 1
  let a0 : ℝ := min (1 / 4) (min a1 a2)
  have ha0_pos : 0 < a0 := by positivity
  let S : ℝ := max (vd + vi) (wd + wi)
  have hS_pos : 0 < S := by
    by_contra h
    push_neg at h
    have hv0 : vd + vi = 0 := le_antisymm (le_trans (le_max_left _ _) h) (by linarith)
    have hw0 : wd + wi = 0 := le_antisymm (le_trans (le_max_right _ _) h) (by linarith)
    exact hne (by ext <;> dsimp <;> linarith)
  -- Helper: for any `u_d, u_i ≥ 0` with `u_d + u_i ≤ S` and `0 < ε ≤ ε0`,
  -- `|idsCapacity (ε u_d) (ε u_i) - (1 - ternaryEntropy (ε u_d) (ε u_i) + (c_const - 1) * ε * (u_d + u_i))| ≤ C_pt * ε^(3/2) * log2(1/ε)`
  let ε0 : ℝ := min (1 / 16) (min (a0 / (S + 1)) (1 / (4 * (S + 1))))
  have hε0_pos : 0 < ε0 := by positivity
  have hpt : ∀ ud ui : ℝ, 0 ≤ ud → 0 ≤ ui → ud + ui ≤ S → ∀ ε : ℝ, 0 < ε → ε ≤ ε0 →
      |idsCapacity (ε * ud) (ε * ui) -
        (1 - ternaryEntropy (ε * ud) (ε * ui) + (c_const - 1) * (ε * (ud + ui)))| ≤
      2 * C_cap * (S + 1) ^ 2 * ε ^ (3 / 2 : ℝ) * log2 (1 / ε) := by
    intro ud ui hud hui huS ε hε_pos hε_le
    have hε_16 : ε ≤ 1 / 16 := le_trans hε_le (min_le_left _ _)
    have hlogε_ge : 4 ≤ log2 (1 / ε) := by
      have h16 : (16 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε_pos]; linarith
      have hlog16 : log2 16 = 4 := by
        unfold log2; rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
        have h2ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
        push_cast; field_simp
      rw [← hlog16]; unfold log2
      exact div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) h16) (le_of_lt (Real.log_pos one_lt_two))
    by_cases hu0 : ud + ui = 0
    · have h1 : ud = 0 := by linarith
      have h2 : ui = 0 := by linarith
      subst h1; subst h2
      have hH0 : ternaryEntropy 0 0 = 0 := by simp [ternaryEntropy, negPLogP, log2]
      simp only [mul_zero, add_zero, idsCapacity_zero_zero, hH0, sub_zero, sub_self, abs_zero]
      positivity
    · have hu_pos : 0 < ud + ui := lt_of_le_of_ne (by linarith) (Ne.symm hu0)
      set a : ℝ := ε * ud + ε * ui
      have ha_eq : a = ε * (ud + ui) := by dsimp only [a]; ring
      have ha_pos : 0 < a := by rw [ha_eq]; positivity
      have ha_le : a ≤ a0 := by
        rw [ha_eq]
        have h1 : ε ≤ a0 / (S + 1) := le_trans hε_le (le_trans (min_le_right _ _) (min_le_left _ _))
        calc ε * (ud + ui) ≤ (a0 / (S + 1)) * (S + 1) :=
              mul_le_mul h1 (by linarith) (le_of_lt hu_pos) (by positivity)
          _ = a0 := by field_simp
      have ha1' : a ≤ a1 := le_trans ha_le (le_trans (min_le_right _ _) (min_le_left _ _))
      have ha2' : a ≤ a2 := le_trans ha_le (le_trans (min_le_right _ _) (min_le_right _ _))
      have ha_q : a ≤ 1 / 4 := le_trans ha_le (min_le_left _ _)
      have hp : ε * ud + ε * ui ≤ 1 := by linarith
      have hlo' := hlo (ε * ud) (ε * ui) (by positivity) (by positivity) hp ha_pos ha1'
      have hhi' := hhi (ε * ud) (ε * ui) (by positivity) (by positivity) hp ha_pos ha2'
      have hlog_ge_2 : 2 ≤ log2 (1 / a) := by
        have h4 : (4 : ℝ) ≤ 1 / a := by rw [le_div_iff₀ ha_pos]; linarith
        have hlog4 : log2 4 = 2 := by
          unfold log2; rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
          have h2ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
          push_cast; field_simp
        rw [← hlog4]; unfold log2
        exact div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) h4) (le_of_lt (Real.log_pos one_lt_two))
      have hrt_le : Real.sqrt (log2 (1 / a)) ≤ log2 (1 / a) := by
        rw [Real.sqrt_le_left (by linarith)]; nlinarith
      -- Bound `a^(3/2) * log2(1/a) ≤ 2 * (S + 1)^2 * ε^(3/2) * log2(1/ε)`
      have hrem : a ^ (3 / 2 : ℝ) * log2 (1 / a) ≤ 2 * (S + 1) ^ 2 * ε ^ (3 / 2 : ℝ) * log2 (1 / ε) := by
        -- `a^(3/2) * log2(1/a) = ε^(3/2) * (ud+ui)^(3/2) * (log2(1/ε) + log2(1/(ud+ui)))`
        -- Note `(ud+ui)^(3/2) * log2(1/(ud+ui))`: if `ud+ui ≥ 1`, `log2(1/(ud+ui)) ≤ 0`;
        -- if `ud+ui < 1`, `(ud+ui) * log2(1/(ud+ui)) = negPLogP(ud+ui) ≤ 1`, so `≤ (ud+ui)^(1/2) ≤ 1 ≤ (S+1)^2`!
        rw [ha_eq, Real.mul_rpow (le_of_lt hε_pos) (le_of_lt hu_pos)]
        have hlog_split : log2 (1 / (ε * (ud + ui))) = log2 (1 / ε) + log2 (1 / (ud + ui)) := by
          unfold log2
          rw [show 1 / (ε * (ud + ui)) = (1 / ε) * (1 / (ud + ui)) by field_simp,
            Real.log_mul (by positivity) (by positivity), add_div]
        rw [hlog_split]
        have hu32_le : (ud + ui) ^ (3 / 2 : ℝ) ≤ (S + 1) ^ 2 := by
          calc (ud + ui) ^ (3 / 2 : ℝ) ≤ (S + 1) ^ (3 / 2 : ℝ) :=
                Real.rpow_le_rpow (le_of_lt hu_pos) (by linarith) (by norm_num)
            _ ≤ (S + 1) ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            _ = (S + 1) ^ 2 := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hu_log_le : (ud + ui) ^ (3 / 2 : ℝ) * log2 (1 / (ud + ui)) ≤ (S + 1) ^ 2 * log2 (1 / ε) := by
          by_cases hu1 : 1 ≤ ud + ui
          · have hneg : log2 (1 / (ud + ui)) ≤ 0 := by
              unfold log2
              exact div_nonpos_of_nonpos_of_nonneg
                (Real.log_nonpos (by positivity) (div_le_one hu_pos |>.mpr hu1))
                (le_of_lt (Real.log_pos one_lt_two))
            have h1 : (ud + ui) ^ (3 / 2 : ℝ) * log2 (1 / (ud + ui)) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
            have h2 : 0 ≤ (S + 1) ^ 2 * log2 (1 / ε) := by positivity
            linarith
          · push_neg at hu1
            have hneg : (ud + ui) * log2 (1 / (ud + ui)) = negPLogP (ud + ui) := by
              unfold negPLogP log2
              rw [if_neg (not_le.mpr hu_pos), Real.log_div one_ne_zero (ne_of_gt hu_pos), Real.log_one]
              ring
            have hle1 : negPLogP (ud + ui) ≤ 1 := negPLogP_le_one_of_nonneg (le_of_lt hu_pos)
            have hrt1 : (ud + ui) ^ (1 / 2 : ℝ) ≤ 1 :=
              Real.rpow_le_one (le_of_lt hu_pos) (le_of_lt hu1) (by norm_num)
            have hsplit32 : (ud + ui) ^ (3 / 2 : ℝ) = (ud + ui) ^ (1 / 2 : ℝ) * (ud + ui) := by
              conv_rhs => arg 2; rw [← Real.rpow_one (ud + ui)]
              rw [← Real.rpow_add hu_pos]; norm_num
            have h1 : (ud + ui) ^ (3 / 2 : ℝ) * log2 (1 / (ud + ui)) ≤ 1 := by
              rw [hsplit32, mul_assoc, hneg]
              have hnn : 0 ≤ negPLogP (ud + ui) := negPLogP_nonneg_of_mem_Icc (le_of_lt hu_pos) (le_of_lt hu1)
              nlinarith
            have h2 : 1 ≤ (S + 1) ^ 2 * log2 (1 / ε) := by nlinarith [hS_pos, hlogε_ge]
            linarith
        have h1 : (ud + ui) ^ (3 / 2 : ℝ) * log2 (1 / ε) ≤ (S + 1) ^ 2 * log2 (1 / ε) :=
          mul_le_mul_of_nonneg_right hu32_le (by linarith)
        have h2 : (ud + ui) ^ (3 / 2 : ℝ) * (log2 (1 / ε) + log2 (1 / (ud + ui))) ≤
            2 * (S + 1) ^ 2 * log2 (1 / ε) := by linarith [mul_add ((ud + ui) ^ (3 / 2 : ℝ)) (log2 (1 / ε)) (log2 (1 / (ud + ui)))]
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ε ^ (3 / 2 : ℝ))
        linarith [show ε ^ (3 / 2 : ℝ) * ((ud + ui) ^ (3 / 2 : ℝ) * (log2 (1 / ε) + log2 (1 / (ud + ui)))) =
          ε ^ (3 / 2 : ℝ) * (ud + ui) ^ (3 / 2 : ℝ) * (log2 (1 / ε) + log2 (1 / (ud + ui))) by ring,
          show ε ^ (3 / 2 : ℝ) * (2 * (S + 1) ^ 2 * log2 (1 / ε)) =
          2 * (S + 1) ^ 2 * ε ^ (3 / 2 : ℝ) * log2 (1 / ε) by ring]
      have hC1' : C1 * a ^ (3 / 2 : ℝ) * Real.sqrt (log2 (1 / a)) ≤
          2 * C_cap * (S + 1) ^ 2 * ε ^ (3 / 2 : ℝ) * log2 (1 / ε) := by
        have hC : C1 ≤ C_cap := le_trans (le_max_left C1 C2) (by dsimp only [C_cap]; linarith)
        calc C1 * a ^ (3 / 2 : ℝ) * Real.sqrt (log2 (1 / a))
            ≤ C_cap * (a ^ (3 / 2 : ℝ) * log2 (1 / a)) := by
              have h1 := mul_le_mul (mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ a ^ (3 / 2 : ℝ))) hrt_le
                (Real.sqrt_nonneg _) (by positivity)
              linarith
          _ ≤ C_cap * (2 * (S + 1) ^ 2 * ε ^ (3 / 2 : ℝ) * log2 (1 / ε)) :=
              mul_le_mul_of_nonneg_left hrem (by positivity)
          _ = 2 * C_cap * (S + 1) ^ 2 * ε ^ (3 / 2 : ℝ) * log2 (1 / ε) := by ring
      have hC2' : C2 * a ^ (3 / 2 : ℝ) * log2 (1 / a) ≤
          2 * C_cap * (S + 1) ^ 2 * ε ^ (3 / 2 : ℝ) * log2 (1 / ε) := by
        have hC : C2 ≤ C_cap := le_trans (le_max_right C1 C2) (by dsimp only [C_cap]; linarith)
        calc C2 * a ^ (3 / 2 : ℝ) * log2 (1 / a)
            ≤ C_cap * (a ^ (3 / 2 : ℝ) * log2 (1 / a)) := by
              have := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ a ^ (3 / 2 : ℝ) * log2 (1 / a))
              linarith
          _ ≤ C_cap * (2 * (S + 1) ^ 2 * ε ^ (3 / 2 : ℝ) * log2 (1 / ε)) :=
              mul_le_mul_of_nonneg_left hrem (by positivity)
          _ = 2 * C_cap * (S + 1) ^ 2 * ε ^ (3 / 2 : ℝ) * log2 (1 / ε) := by ring
      rw [← ha_eq, abs_le]
      constructor <;> linarith
  -- Part 3a: asymptotic formula
  let C_tot : ℝ := 4 * C_cap * (S + 1) ^ 2 + 8 * ((vd + vi) ^ 2 + (wd + wi) ^ 2)
  have hC_tot_pos : 0 < C_tot := by positivity
  have hasymp : ∀ ε : ℝ, 0 < ε → ε ≤ ε0 →
      |(lam * idsCapacity (ε * vd) (ε * vi) + (1 - lam) * idsCapacity (ε * wd) (ε * wi) -
        idsCapacity (ε * vbd) (ε * vbi)) - ε * jsUnnorm lam vd vi wd wi| ≤
      C_tot * ε ^ (3 / 2 : ℝ) * log2 (1 / ε) := by
    intro ε hε_pos hε_le
    have hε_16 : ε ≤ 1 / 16 := le_trans hε_le (min_le_left _ _)
    have hε_S : ε ≤ 1 / (4 * (S + 1)) := le_trans hε_le (le_trans (min_le_right _ _) (min_le_right _ _))
    have hv_half : ε * (vd + vi) ≤ 1 / 2 := by
      have : ε * (vd + vi) ≤ (1 / (4 * (S + 1))) * (S + 1) :=
        mul_le_mul hε_S (by linarith [le_max_left (vd + vi) (wd + wi)]) (by linarith) (by positivity)
      have h1 : (1 / (4 * (S + 1))) * (S + 1) = 1 / 4 := by field_simp
      linarith
    have hw_half : ε * (wd + wi) ≤ 1 / 2 := by
      have : ε * (wd + wi) ≤ (1 / (4 * (S + 1))) * (S + 1) :=
        mul_le_mul hε_S (by linarith [le_max_right (vd + vi) (wd + wi)]) (by linarith) (by positivity)
      have h1 : (1 / (4 * (S + 1))) * (S + 1) = 1 / 4 := by field_simp
      linarith
    have hvb_S : vbd + vbi ≤ S := by
      dsimp only [vbd, vbi]
      have h1 : vd + vi ≤ S := le_max_left _ _
      have h2 : wd + wi ≤ S := le_max_right _ _
      nlinarith
    have hp1 := hpt vd vi hvd hvi (le_max_left _ _) ε hε_pos hε_le
    have hp2 := hpt wd wi hwd hwi (le_max_right _ _) ε hε_pos hε_le
    have hp3 := hpt vbd vbi (by positivity) (by positivity) hvb_S ε hε_pos hε_le
    have hH3 := ternaryEntropy_jensen_expansion hlam0 hlam1 hvd hvi hwd hwi hε_pos hv_half hw_half
    have hε2_le : ε ^ 2 ≤ ε ^ (3 / 2 : ℝ) * log2 (1 / ε) := by
      have hlog_ge : 1 ≤ log2 (1 / ε) := by
        have h2 : (2 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε_pos]; linarith
        have hlog2 : log2 2 = 1 := by unfold log2; exact div_self (ne_of_gt (Real.log_pos one_lt_two))
        have hle : log2 2 ≤ log2 (1 / ε) := by
          unfold log2
          exact div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) h2) (le_of_lt (Real.log_pos one_lt_two))
        linarith only [hlog2, hle]
      have h32 : ε ^ 2 ≤ ε ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast ε 2]
        exact Real.rpow_le_rpow_of_exponent_ge hε_pos (by linarith) (by norm_num)
      nlinarith [Real.rpow_pos_of_pos hε_pos (3 / 2 : ℝ)]
    have hcancel :
        (lam * idsCapacity (ε * vd) (ε * vi) + (1 - lam) * idsCapacity (ε * wd) (ε * wi) -
          idsCapacity (ε * vbd) (ε * vbi)) - ε * jsUnnorm lam vd vi wd wi =
        lam * (idsCapacity (ε * vd) (ε * vi) - (1 - ternaryEntropy (ε * vd) (ε * vi) + (c_const - 1) * (ε * (vd + vi)))) +
        (1 - lam) * (idsCapacity (ε * wd) (ε * wi) - (1 - ternaryEntropy (ε * wd) (ε * wi) + (c_const - 1) * (ε * (wd + wi)))) -
        (idsCapacity (ε * vbd) (ε * vbi) - (1 - ternaryEntropy (ε * vbd) (ε * vbi) + (c_const - 1) * (ε * (vbd + vbi)))) +
        ((ternaryEntropy (ε * vbd) (ε * vbi) - lam * ternaryEntropy (ε * vd) (ε * vi) -
          (1 - lam) * ternaryEntropy (ε * wd) (ε * wi)) - ε * jsUnnorm lam vd vi wd wi) := by
      dsimp only [vbd, vbi]; ring
    rw [hcancel]
    have ha1' := abs_le.mp hp1
    have ha2' := abs_le.mp hp2
    have ha3' := abs_le.mp hp3
    have haH' := abs_le.mp hH3
    have hcoeff : 8 * ((vd + vi) ^ 2 + (wd + wi) ^ 2) * ε ^ 2 ≤
        8 * ((vd + vi) ^ 2 + (wd + wi) ^ 2) * (ε ^ (3 / 2 : ℝ) * log2 (1 / ε)) :=
      mul_le_mul_of_nonneg_left hε2_le (by positivity)
    rw [abs_le]
    constructor <;> dsimp only [C_tot] <;> nlinarith
  refine ⟨⟨C_tot, hC_tot_pos, ε0, hε0_pos, hasymp⟩, ?_⟩
  -- Part 3b: strict joint convexity for all sufficiently small `ε > 0`
  have hjs_pos : 0 < jsUnnorm lam vd vi wd wi := thm3_jsUnnorm_pos hlam0 hlam1 hvd hvi hwd hwi hne
  -- Since `C_tot * ε^(3/2) * log2(1/ε) ≤ 4 * C_tot * ε^(5/4)`, choosing `ε1 ≤ min ε0 ((js / (8 * C_tot))^4)` works!
  let ε1 : ℝ := min ε0 ((jsUnnorm lam vd vi wd wi / (8 * C_tot)) ^ 4)
  have hε1_pos : 0 < ε1 := by positivity
  refine ⟨ε1, hε1_pos, fun ε hε_pos hε_le => ?_⟩
  have hε_le0 : ε ≤ ε0 := le_trans hε_le (min_le_left _ _)
  have hε_le1 : ε ≤ 1 := le_trans hε_le0 (le_trans (min_le_left _ _) (by norm_num))
  have herr := hasymp ε hε_pos hε_le0
  have hlog_rpow : log2 (1 / ε) ≤ 4 * ε ^ (-(1 / 4 : ℝ)) := by
    have h1 := log2_le_four_rpow_quarter (x := 1 / ε) (by rw [one_div]; exact one_le_inv₀ hε_pos |>.mpr hε_le1)
    rw [one_div ε]
    rwa [one_div ε, Real.inv_rpow (le_of_lt hε_pos), ← Real.rpow_neg (le_of_lt hε_pos)] at h1
  have hε14 : ε ^ (1 / 4 : ℝ) ≤ jsUnnorm lam vd vi wd wi / (8 * C_tot) := by
    have h1 : ε ≤ (jsUnnorm lam vd vi wd wi / (8 * C_tot)) ^ (4 : ℕ) :=
      le_trans hε_le (min_le_right _ _)
    have h2 : ((jsUnnorm lam vd vi wd wi / (8 * C_tot)) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) =
        jsUnnorm lam vd vi wd wi / (8 * C_tot) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [← h2]
    exact Real.rpow_le_rpow (le_of_lt hε_pos) h1 (by norm_num)
  have hsmall : C_tot * ε ^ (3 / 2 : ℝ) * log2 (1 / ε) ≤ ε * (jsUnnorm lam vd vi wd wi / 2) := by
    have h1 : ε ^ (3 / 2 : ℝ) * log2 (1 / ε) ≤ 4 * ε * ε ^ (1 / 4 : ℝ) := by
      calc ε ^ (3 / 2 : ℝ) * log2 (1 / ε)
          ≤ ε ^ (3 / 2 : ℝ) * (4 * ε ^ (-(1 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left hlog_rpow (by positivity)
        _ = 4 * (ε ^ (3 / 2 : ℝ) * ε ^ (-(1 / 4 : ℝ))) := by ring
        _ = 4 * ε ^ (5 / 4 : ℝ) := by rw [← Real.rpow_add hε_pos]; norm_num
        _ = 4 * (ε * ε ^ (1 / 4 : ℝ)) := by
            congr 1; conv_rhs => arg 1; rw [← Real.rpow_one ε]
            rw [← Real.rpow_add hε_pos]; norm_num
        _ = 4 * ε * ε ^ (1 / 4 : ℝ) := by ring
    calc C_tot * ε ^ (3 / 2 : ℝ) * log2 (1 / ε)
        = C_tot * (ε ^ (3 / 2 : ℝ) * log2 (1 / ε)) := by ring
      _ ≤ C_tot * (4 * ε * ε ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left h1 (le_of_lt hC_tot_pos)
      _ ≤ C_tot * (4 * ε * (jsUnnorm lam vd vi wd wi / (8 * C_tot))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hε14 (by positivity)) (le_of_lt hC_tot_pos)
      _ = ε * (jsUnnorm lam vd vi wd wi / 2) := by field_simp; ring
  have hlo := (abs_le.mp herr).1
  nlinarith

end InfoTheory.PaperProofs.InsertionDeletionJensenViolations
