import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # Scalar inequalities for the `L¹` and Hellinger results -/

open Set Real Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.BrascampLiebStabilityExponents

lemma one_add_mul_log_le_add_sq {u : ℝ} (hu : -1 < u) :
    (1 + u) * Real.log (1 + u) ≤ u + u ^ 2 := by
  have hpos : 0 < 1 + u := by linarith
  have hlog : Real.log (1 + u) ≤ u := by
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  nlinarith

/-! ### Constants of the cosine residual -/

noncomputable def c1CosResidual : ℝ := Real.exp (-(1 / 2 : ℝ)) * (1 + Real.exp (-1)) ^ 2
noncomputable def c0CosResidual : ℝ := -(Real.exp (-1) + Real.exp (-2) + Real.exp (-3))
noncomputable def sigmaBSq : ℝ :=
  ((1 - Real.exp (-2)) ^ 2 / 2) *
    ((1 + Real.exp (-2)) ^ 2 - Real.exp (-1) * (1 + Real.exp (-1)) ^ 2)

/-- Certified numerical lower bound `σ_b² > 0.2245` from `2.7182818283 < e < 2.7182818286`. -/
theorem sigmaBSq_gt : (2245 / 10000 : ℝ) < sigmaBSq := by
  unfold sigmaBSq
  set u := Real.exp (-1)
  have he_lo : (27182818283 / 10000000000 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have he_hi : Real.exp 1 < (27182818286 / 10000000000 : ℝ) := by
    have := Real.exp_one_lt_d9; linarith
  have hu_eq : u = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have hu2 : Real.exp (-2) = u ^ 2 := by
    rw [show (-2 : ℝ) = (-1 : ℝ) + (-1 : ℝ) by norm_num, Real.exp_add, sq]
  rw [hu2]
  have hu_lo : (3678794 / 10000000 : ℝ) < u := by
    rw [hu_eq, ← one_div, lt_div_iff₀ (Real.exp_pos 1)]
    linarith
  have hu_hi : u < (3678795 / 10000000 : ℝ) := by
    rw [hu_eq, ← one_div, div_lt_iff₀ (Real.exp_pos 1)]
    linarith
  -- Now u ∈ (0.3678794, 0.3678795), so u^2 ∈ (0.13533525, 0.13533533)
  have hu2_lo : (1353352 / 10000000 : ℝ) < u ^ 2 := by nlinarith
  have hu2_hi : u ^ 2 < (1353354 / 10000000 : ℝ) := by nlinarith
  have h1 : (8646646 / 10000000 : ℝ) < 1 - u ^ 2 := by linarith
  have h2 : (747644 / 1000000 : ℝ) < (1 - u ^ 2) ^ 2 := by nlinarith
  have h3 : (11353352 / 10000000 : ℝ) < 1 + u ^ 2 := by linarith
  have h4 : (1288986 / 1000000 : ℝ) < (1 + u ^ 2) ^ 2 := by nlinarith
  have h5 : 1 + u < (13678795 / 10000000 : ℝ) := by linarith
  have h6 : (1 + u) ^ 2 < (1871095 / 1000000 : ℝ) := by nlinarith
  have h7 : u * (1 + u) ^ 2 < (688338 / 1000000 : ℝ) := by nlinarith
  have h8 : (600648 / 1000000 : ℝ) < (1 + u ^ 2) ^ 2 - u * (1 + u) ^ 2 := by linarith
  nlinarith

/-- Certified numerical lower bound `(1/5) √(σ_b²) > 0.0947` in Theorem 4(a). -/
theorem noncomm_l1_constant_gt : (947 / 10000 : ℝ) < (1 / 5 : ℝ) * Real.sqrt sigmaBSq := by
  have hsq : (4735 / 10000 : ℝ) ^ 2 < sigmaBSq := by
    have := sigmaBSq_gt
    nlinarith
  have hsqrt := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ (4735 / 10000) ^ 2) hsq
  rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4735 / 10000)] at hsqrt
  linarith

/-! ### 1. Elementary Scalar Inequalities for Hellinger Transfer -/

lemma one_sub_prod_le_sum_one_sub {ι : Type*} (s : Finset ι) (t : ι → ℝ)
    (ht0 : ∀ j ∈ s, 0 ≤ t j) (ht1 : ∀ j ∈ s, t j ≤ 1) :
    1 - ∏ j ∈ s, t j ≤ ∑ j ∈ s, (1 - t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ t a := ht0 a (Finset.mem_insert_self a s)
    have ha1 : t a ≤ 1 := ht1 a (Finset.mem_insert_self a s)
    have hprod0 : 0 ≤ ∏ j ∈ s, t j :=
      Finset.prod_nonneg fun j hj => ht0 j (Finset.mem_insert_of_mem hj)
    have hprod1 : ∏ j ∈ s, t j ≤ 1 := by
      have : ∀ u : Finset ι, (∀ j ∈ u, 0 ≤ t j) → (∀ j ∈ u, t j ≤ 1) → ∏ j ∈ u, t j ≤ 1 := by
        intro u
        induction u using Finset.induction_on with
        | empty => intros; simp
        | @insert b u hb ihu =>
          intro h0 h1
          rw [Finset.prod_insert hb]
          exact mul_le_one₀ (h1 b (Finset.mem_insert_self b u))
            (Finset.prod_nonneg fun j hj => h0 j (Finset.mem_insert_of_mem hj))
            (ihu (fun j hj => h0 j (Finset.mem_insert_of_mem hj))
              (fun j hj => h1 j (Finset.mem_insert_of_mem hj)))
      exact this s (fun j hj => ht0 j (Finset.mem_insert_of_mem hj))
        (fun j hj => ht1 j (Finset.mem_insert_of_mem hj))
    have hih := ih (fun j hj => ht0 j (Finset.mem_insert_of_mem hj))
      (fun j hj => ht1 j (Finset.mem_insert_of_mem hj))
    nlinarith

private lemma finset_prod_le_prod {ι : Type*} (S : Finset ι) (f g : ι → ℝ)
    (hf : ∀ j ∈ S, 0 ≤ f j) (hfg : ∀ j ∈ S, f j ≤ g j) :
    ∏ j ∈ S, f j ≤ ∏ j ∈ S, g j := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
          (fun j hj => hfg j (Finset.mem_insert_of_mem hj)))
      (Finset.prod_nonneg fun j hj => hf j (Finset.mem_insert_of_mem hj))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma finset_prod_le_one {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ j ∈ S, 0 ≤ f j) (hf1 : ∀ j ∈ S, f j ≤ 1) :
    ∏ j ∈ S, f j ≤ 1 := by
  simpa using finset_prod_le_prod S f (fun _ => 1) hf0 hf1

/-- Eq. (17) in `main.tex`: for `c_j ∈ (0, 1]` and `s_j ≥ 0`,
    `1 - ∏ min(1, s_j)^{c_j} ≤ ∑ max(0, 1 - s_j)`. -/
theorem one_sub_prod_min_rpow_le_sum {ι : Type*} (S : Finset ι) (c s : ι → ℝ)
    (hc0 : ∀ j ∈ S, 0 < c j) (hc1 : ∀ j ∈ S, c j ≤ 1) (hs : ∀ j ∈ S, 0 ≤ s j) :
    1 - ∏ j ∈ S, (min 1 (s j)) ^ (c j) ≤ ∑ j ∈ S, max 0 (1 - s j) := by
  have hle_prod : ∏ j ∈ S, min 1 (s j) ≤ ∏ j ∈ S, (min 1 (s j)) ^ (c j) := by
    apply finset_prod_le_prod
    · intro j hj
      exact le_min zero_le_one (hs j hj)
    · intro j hj
      have hm0 : 0 ≤ min 1 (s j) := le_min zero_le_one (hs j hj)
      have hm1 : min 1 (s j) ≤ 1 := min_le_left 1 (s j)
      rcases eq_or_lt_of_le hm0 with h0 | hpos
      · rw [← h0, Real.zero_rpow (hc0 j hj).ne']
      · calc min 1 (s j) = (min 1 (s j)) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (min 1 (s j)) ^ (c j) := Real.rpow_le_rpow_of_exponent_ge hpos hm1 (hc1 j hj)
  have hsub := one_sub_prod_le_sum_one_sub S (fun j => min 1 (s j))
    (fun j hj => le_min zero_le_one (hs j hj)) (fun j _ => min_le_left 1 (s j))
  have hsum_eq : ∑ j ∈ S, (1 - min 1 (s j)) = ∑ j ∈ S, max 0 (1 - s j) := by
    apply Finset.sum_congr rfl
    intro j _
    rcases le_total 1 (s j) with h | h
    · rw [min_eq_left h, sub_self, max_eq_left (by linarith)]
    · rw [min_eq_right h, max_eq_right (by linarith)]
  linarith

/-- Weighted Cauchy–Schwarz: `(∑ a_j)² ≤ (∑ c_j⁻¹) (∑ c_j a_j²)` for `c_j > 0`. -/
theorem weighted_cauchy_schwarz {ι : Type*} (S : Finset ι) (c a : ι → ℝ)
    (hc : ∀ j ∈ S, 0 < c j) :
    (∑ j ∈ S, a j) ^ 2 ≤ (∑ j ∈ S, (c j)⁻¹) * (∑ j ∈ S, c j * (a j) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun j => (Real.sqrt (c j))⁻¹)
    (fun j => Real.sqrt (c j) * a j)
  have h1 : ∑ j ∈ S, (Real.sqrt (c j))⁻¹ * (Real.sqrt (c j) * a j) = ∑ j ∈ S, a j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hpos : Real.sqrt (c j) ≠ 0 := (Real.sqrt_pos.mpr (hc j hj)).ne'
    field_simp [hpos]
  have h2 : ∑ j ∈ S, ((Real.sqrt (c j))⁻¹) ^ 2 = ∑ j ∈ S, (c j)⁻¹ := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [inv_pow, Real.sq_sqrt (hc j hj).le]
  have h3 : ∑ j ∈ S, (Real.sqrt (c j) * a j) ^ 2 = ∑ j ∈ S, c j * (a j) ^ 2 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [mul_pow, Real.sq_sqrt (hc j hj).le]
  rw [h1, h2, h3] at hcs
  exact hcs

/-! ### 2. Pointwise Hellinger-Transfer Inequality -/

/-- Pointwise bound on `|√p - √q|` in terms of `|√p - √F|` and the marginal ratio residual `R`,
    combining the cases `{p > q}`, `{q > p}`, and `{p = q}`. -/
theorem pointwise_sqrt_sub_bound {J : Type*} [Fintype J]
    (c : J → ℝ) (hc0 : ∀ j, 0 < c j) (hc1 : ∀ j, c j ≤ 1)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (f g : J → ℝ) (hf : ∀ j, 0 ≤ f j) (hg : ∀ j, 0 ≤ g j) :
    ∀ (F : ℝ), F = ∏ j, (f j) ^ (c j) →
      q = ∏ j, (g j) ^ (c j) →
      (p > 0 → ∀ j, 0 < f j) →
      |Real.sqrt p - Real.sqrt q| ≤
        |Real.sqrt p - Real.sqrt F| +
        (if q < p then Real.sqrt p * ∑ j, max 0 (1 - Real.sqrt (g j / f j)) else 0) +
        (if p < q then Real.sqrt q * ∑ j, max 0 (1 - Real.sqrt (f j / g j)) else 0) := by
  intro F hF hq_prod hf_pos
  have hF_nn : 0 ≤ F := by
    rw [hF]
    exact Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hf j) _
  by_cases hgt : q < p
  · -- Case p > q
    rw [if_pos hgt, if_neg (not_lt.mpr hgt.le), add_zero]
    have hp_pos : 0 < p := lt_of_le_of_lt hq hgt
    have hf_p : ∀ j, 0 < f j := hf_pos hp_pos
    let s : J → ℝ := fun j => Real.sqrt (g j / f j)
    let u : ℝ := ∏ j, (min 1 (s j)) ^ (c j)
    have hu0 : 0 ≤ u := Finset.prod_nonneg fun j _ =>
      Real.rpow_nonneg (le_min zero_le_one (Real.sqrt_nonneg _)) _
    have hu1 : u ≤ 1 := finset_prod_le_one Finset.univ _
      (fun j _ => Real.rpow_nonneg (le_min zero_le_one (Real.sqrt_nonneg _)) _)
      (fun j _ => Real.rpow_le_one (le_min zero_le_one (Real.sqrt_nonneg _))
        (min_le_left _ _) (hc0 j).le)
    -- Show √q ≥ u * √F
    have hq_ge : u * Real.sqrt F ≤ Real.sqrt q := by
      have hsq_le : u ^ 2 * F ≤ q := by
        dsimp only [u]
        rw [hF, hq_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
        apply finset_prod_le_prod
        · intro j _
          exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hf j) _)
        · intro j _
          have hm0 : 0 ≤ min 1 (s j) := le_min zero_le_one (Real.sqrt_nonneg _)
          have hm_le : (min 1 (s j)) ^ 2 ≤ g j / f j := by
            calc (min 1 (s j)) ^ 2 ≤ (s j) ^ 2 :=
                  pow_le_pow_left₀ hm0 (min_le_right _ _) 2
              _ = g j / f j := Real.sq_sqrt (div_nonneg (hg j) (hf_p j).le)
          have hpow : ((min 1 (s j)) ^ (c j)) ^ 2 = ((min 1 (s j)) ^ 2) ^ (c j) := by
            rw [← Real.rpow_natCast ((min 1 (s j)) ^ (c j)) 2, ← Real.rpow_mul hm0,
              ← Real.rpow_natCast (min 1 (s j)) 2, ← Real.rpow_mul hm0, mul_comm]
          rw [hpow, ← Real.mul_rpow (sq_nonneg _) (hf_p j).le]
          apply Real.rpow_le_rpow (mul_nonneg (sq_nonneg _) (hf_p j).le) _ (hc0 j).le
          calc (min 1 (s j)) ^ 2 * f j ≤ (g j / f j) * f j :=
                mul_le_mul_of_nonneg_right hm_le (hf_p j).le
            _ = g j := div_mul_cancel₀ _ (hf_p j).ne'
      have hsqrt := Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu0] at hsqrt
    have h1u : 1 - u ≤ ∑ j, max 0 (1 - s j) :=
      one_sub_prod_min_rpow_le_sum Finset.univ c s (fun j _ => hc0 j) (fun j _ => hc1 j)
        (fun j _ => Real.sqrt_nonneg _)
    have hsub_nn : 0 ≤ Real.sqrt p - Real.sqrt q :=
      sub_nonneg.mpr (Real.sqrt_le_sqrt hgt.le)
    rw [abs_of_nonneg hsub_nn]
    have hstep1 : Real.sqrt p - Real.sqrt q ≤
        u * (Real.sqrt p - Real.sqrt F) + (1 - u) * Real.sqrt p := by linarith
    have hstep2 : u * (Real.sqrt p - Real.sqrt F) ≤ |Real.sqrt p - Real.sqrt F| := by
      have hle : Real.sqrt p - Real.sqrt F ≤ |Real.sqrt p - Real.sqrt F| := le_abs_self _
      calc u * (Real.sqrt p - Real.sqrt F)
          ≤ u * |Real.sqrt p - Real.sqrt F| := mul_le_mul_of_nonneg_left hle hu0
        _ ≤ 1 * |Real.sqrt p - Real.sqrt F| := mul_le_mul_of_nonneg_right hu1 (abs_nonneg _)
        _ = |Real.sqrt p - Real.sqrt F| := one_mul _
    have hstep3 : (1 - u) * Real.sqrt p ≤ Real.sqrt p * ∑ j, max 0 (1 - s j) := by
      rw [mul_comm (1 - u)]
      exact mul_le_mul_of_nonneg_left h1u (Real.sqrt_nonneg p)
    linarith
  · by_cases hlt : p < q
    · -- Case q > p
      rw [if_neg hgt, add_zero, if_pos hlt]
      have hq_pos : 0 < q := lt_of_le_of_lt hp hlt
      have hg_p : ∀ j, 0 < g j := by
        intro j
        by_contra hle
        have hg0 : g j = 0 := le_antisymm (not_lt.mp hle) (hg j)
        have hq0 : q = 0 := by
          rw [hq_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hg0, Real.zero_rpow (hc0 j).ne'])
        linarith
      let r : J → ℝ := fun j => Real.sqrt (f j / g j)
      let v : ℝ := ∏ j, (min 1 (r j)) ^ (c j)
      have hv0 : 0 ≤ v := Finset.prod_nonneg fun j _ =>
        Real.rpow_nonneg (le_min zero_le_one (Real.sqrt_nonneg _)) _
      -- Show √F ≥ v * √q
      have hF_ge : v * Real.sqrt q ≤ Real.sqrt F := by
        have hsq_le : v ^ 2 * q ≤ F := by
          dsimp only [v]
          rw [hF, hq_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
          apply finset_prod_le_prod
          · intro j _
            exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hg j) _)
          · intro j _
            have hm0 : 0 ≤ min 1 (r j) := le_min zero_le_one (Real.sqrt_nonneg _)
            have hm_le : (min 1 (r j)) ^ 2 ≤ f j / g j := by
              calc (min 1 (r j)) ^ 2 ≤ (r j) ^ 2 :=
                    pow_le_pow_left₀ hm0 (min_le_right _ _) 2
                _ = f j / g j := Real.sq_sqrt (div_nonneg (hf j) (hg_p j).le)
            have hpow : ((min 1 (r j)) ^ (c j)) ^ 2 = ((min 1 (r j)) ^ 2) ^ (c j) := by
              rw [← Real.rpow_natCast ((min 1 (r j)) ^ (c j)) 2, ← Real.rpow_mul hm0,
                ← Real.rpow_natCast (min 1 (r j)) 2, ← Real.rpow_mul hm0, mul_comm]
            rw [hpow, ← Real.mul_rpow (sq_nonneg _) (hg_p j).le]
            apply Real.rpow_le_rpow (mul_nonneg (sq_nonneg _) (hg_p j).le) _ (hc0 j).le
            calc (min 1 (r j)) ^ 2 * g j ≤ (f j / g j) * g j :=
                  mul_le_mul_of_nonneg_right hm_le (hg_p j).le
              _ = f j := div_mul_cancel₀ _ (hg_p j).ne'
        have hsqrt := Real.sqrt_le_sqrt hsq_le
        rwa [Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq hv0] at hsqrt
      have h1v : 1 - v ≤ ∑ j, max 0 (1 - r j) :=
        one_sub_prod_min_rpow_le_sum Finset.univ c r (fun j _ => hc0 j) (fun j _ => hc1 j)
          (fun j _ => Real.sqrt_nonneg _)
      have hsub_np : Real.sqrt p - Real.sqrt q ≤ 0 :=
        sub_nonpos.mpr (Real.sqrt_le_sqrt hlt.le)
      rw [abs_of_nonpos hsub_np]
      have htri : -(Real.sqrt p - Real.sqrt q) ≤
          |Real.sqrt p - Real.sqrt F| + max 0 (Real.sqrt q - Real.sqrt F) := by
        have h1 : Real.sqrt F - Real.sqrt p ≤ |Real.sqrt p - Real.sqrt F| := by
          rw [abs_sub_comm]; exact le_abs_self _
        have h2 : Real.sqrt q - Real.sqrt F ≤ max 0 (Real.sqrt q - Real.sqrt F) := le_max_right _ _
        linarith
      have hmax : max 0 (Real.sqrt q - Real.sqrt F) ≤ (1 - v) * Real.sqrt q := by
        apply max_le
        · have hv1 : v ≤ 1 := finset_prod_le_one Finset.univ _
            (fun j _ => Real.rpow_nonneg (le_min zero_le_one (Real.sqrt_nonneg _)) _)
            (fun j _ => Real.rpow_le_one (le_min zero_le_one (Real.sqrt_nonneg _))
              (min_le_left _ _) (hc0 j).le)
          exact mul_nonneg (sub_nonneg.mpr hv1) (Real.sqrt_nonneg q)
        · linarith
      have hstep3 : (1 - v) * Real.sqrt q ≤ Real.sqrt q * ∑ j, max 0 (1 - r j) := by
        rw [mul_comm (1 - v)]
        exact mul_le_mul_of_nonneg_left h1v (Real.sqrt_nonneg q)
      linarith
    · -- Case p = q
      have heq : p = q := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      rw [if_neg hgt, if_neg hlt, heq, sub_self, abs_zero, add_zero, add_zero]
      exact abs_nonneg _

end InfoTheory.PaperProofs.BrascampLiebStabilityExponents
