/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessPerturb
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessKKT

/-!
# Theorem 2 (Complete): Exponential Interior Flatness of the Optimal DTPC Output

Closes Handover Item 6 (`thm:exp-flatness`, eqs. (14)–(16) of
`paper/poisson-channel-support-bounds/main.tex`) by combining:
1. `WMinus_norm_sq_le` and `WPlus_norm_sq_le` (`ExpFlatnessNorms.lean`, eq. (19)),
2. `kkt_energy_and_remainder_bounds` (`ExpFlatnessKKT.lean`, eqs. (17)–(18)),
3. `evenHermiteConvDiff_l2_bound`, `abs_phiCoeff_mul_factorial_le`, `phi_tail_sum_le`
   (`ExpFlatnessPerturb.lean`), and `cauchy_hermite_margin_certified` (`MellinSaddleBounds.lean`)
   to prove the Cauchy–Hermite inner-product lower bound `WMinus_WPlus_inner_lower` (eq. (20)),
4. `theorem2_quadratic_energy_closing`, `canonGammaInput_near_peak_lb`, and
   `theorem2_count_flatness_from_weighted_l2` to export **`theorem2_exp_flatness_full`**
   (eqs. (14), (15), and (16)).
-/

open scoped BigOperators Topology Real Classical
open Filter Real Set Finset MeasureTheory
open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-! ## 1. Elementary `L²` Helpers & Auxiliary Gamma-Weight Bounds -/

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_sum_finset {ι : Type*} (s : Finset ι) {S : Set ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) : ContinuousOn (fun x => ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integrableOn_sum_finset {ι : Type*} (s : Finset ι) {S : Set ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) S volume) : IntegrableOn (fun x => ∑ i ∈ s, f i x) S volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrableOn_zero]
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- `L²` triangle inequality for a finite sum of `L²` functions on a set `S`:
    `√(∫_{x ∈ S} (∑ i ∈ s, f i x)^2) ≤ ∑ i ∈ s, √(∫_{x ∈ S} (f i x)^2)`. -/
lemma sqrt_integral_sum_sq_le {ι : Type*} (s : Finset ι) {S : Set ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (fun x => f i x ^ 2) S volume)
    (hcross : ∀ i ∈ s, ∀ j ∈ s, IntegrableOn (fun x => f i x * f j x) S volume) :
    Real.sqrt (∫ x in S, (∑ i ∈ s, f i x) ^ 2) ≤
      ∑ i ∈ s, Real.sqrt (∫ x in S, f i x ^ 2) := by
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _, ?_⟩
  have hexp : ∀ x : ℝ, (∑ i ∈ s, f i x) ^ 2 = ∑ i ∈ s, ∑ j ∈ s, f i x * f j x := fun x => by
    rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  have hsum_int : ∫ x in S, (∑ i ∈ s, f i x) ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, ∫ x in S, f i x * f j x := by
    simp_rw [hexp]
    have hint_fin : ∀ (t : Finset ι) (g : ι → ℝ → ℝ),
        (∀ a ∈ t, IntegrableOn (g a) S volume) →
        IntegrableOn (fun x => ∑ a ∈ t, g a x) S volume ∧
        ∫ x in S, (∑ a ∈ t, g a x) = ∑ a ∈ t, ∫ x in S, g a x := by
      intro t g hg
      induction t using Finset.induction_on with
      | empty => simp [integrableOn_zero]
      | @insert a t ha ih =>
        simp_rw [Finset.sum_insert ha]
        have hg_a : IntegrableOn (g a) S volume := hg a (Finset.mem_insert_self a t)
        have hih := ih (fun b hb => hg b (Finset.mem_insert_of_mem hb))
        exact ⟨hg_a.add hih.1, by rw [integral_add hg_a hih.1, hih.2]⟩
    rw [(hint_fin s (fun i x => ∑ j ∈ s, f i x * f j x)
      (fun i hi => (hint_fin s (fun j x => f i x * f j x) (fun j hj => hcross i hi j hj)).1)).2]
    refine Finset.sum_congr rfl fun i hi => (hint_fin s (fun j x => f i x * f j x) (fun j hj => hcross i hi j hj)).2
  rw [hsum_int, sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  -- Cauchy–Schwarz on `S`: `∫ f_i f_j ≤ √(∫ f_i^2) * √(∫ f_j^2)`
  set a := Real.sqrt (∫ x in S, f i x ^ 2)
  set b := Real.sqrt (∫ x in S, f j x ^ 2)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ha_sq : a ^ 2 = ∫ x in S, f i x ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have hb_sq : b ^ 2 = ∫ x in S, f j x ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  by_cases ha0 : a = 0
  · have hfi0 : ∫ x in S, f i x ^ 2 = 0 := by rw [← ha_sq, ha0, zero_pow two_ne_zero]
    have hae : ∀ᵐ x ∂(volume.restrict S), f i x ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (hf i hi)).mp hfi0
    have hae0 : ∀ᵐ x ∂(volume.restrict S), f i x * f j x = 0 :=
      hae.mono fun x hx => by rw [sq_eq_zero_iff.mp hx, zero_mul]
    rw [integral_eq_zero_of_ae hae0, ha0, zero_mul]
  · by_cases hb0 : b = 0
    · have hfj0 : ∫ x in S, f j x ^ 2 = 0 := by rw [← hb_sq, hb0, zero_pow two_ne_zero]
      have hae : ∀ᵐ x ∂(volume.restrict S), f j x ^ 2 = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (hf j hj)).mp hfj0
      have hae0 : ∀ᵐ x ∂(volume.restrict S), f i x * f j x = 0 :=
        hae.mono fun x hx => by rw [sq_eq_zero_iff.mp hx, mul_zero]
      rw [integral_eq_zero_of_ae hae0, hb0, mul_zero]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hnn : 0 ≤ ∫ x in S, (b * f i x - a * f j x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
      have hexp2 : ∀ x : ℝ, (b * f i x - a * f j x) ^ 2 =
          b ^ 2 * f i x ^ 2 - 2 * a * b * (f i x * f j x) + a ^ 2 * f j x ^ 2 := fun x => by ring
      simp_rw [hexp2] at hnn
      have hsub : IntegrableOn (fun x => b ^ 2 * f i x ^ 2 - 2 * a * b * (f i x * f j x)) S volume :=
        ((hf i hi).const_mul (b ^ 2)).sub ((hcross i hi j hj).const_mul (2 * a * b))
      rw [integral_add hsub ((hf j hj).const_mul (a ^ 2)),
          integral_sub ((hf i hi).const_mul (b ^ 2)) ((hcross i hi j hj).const_mul (2 * a * b)),
          integral_const_mul, integral_const_mul, integral_const_mul, ← ha_sq, ← hb_sq] at hnn
      nlinarith [mul_pos ha_pos hb_pos]

/-- Lower bound `gammaWeightH θ t ≥ -11` for `θ ∈ [1/4, 3/4]` and `t ∈ [1/100, 3/2]`. -/
lemma gammaWeightH_ge_neg_eleven {θ t : ℝ} (hθ1 : (1 / 4 : ℝ) ≤ θ) (hθ2 : θ ≤ 3 / 4)
    (ht1 : (1 / 100 : ℝ) ≤ t) (ht2 : t ≤ 3 / 2) :
    -(11 : ℝ) ≤ gammaWeightH θ t := by
  unfold gammaWeightH
  have hlog : -(5 : ℝ) ≤ Real.log (t / (7 / 8 : ℝ)) := by
    have h1 : Real.exp (-(5 : ℝ)) ≤ t / (7 / 8 : ℝ) := by
      rw [Real.exp_neg]
      have he' : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he5' : (140 : ℝ) ≤ Real.exp 5 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 27 / 10) he' 5
        rw [← Real.exp_nat_mul] at h; norm_num at h; linarith
      have hinv' : (Real.exp 5)⁻¹ ≤ 1 / 140 := by
        rw [one_div]; exact (inv_le_inv₀ (Real.exp_pos 5) (by norm_num)).mpr he5'
      linarith
    exact (Real.le_log_iff_exp_le (by positivity)).mpr h1
  have hlin : -(6 : ℝ) ≤ (7 / 8 - t) / θ := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  linarith

/-- For `B ≥ 10^24`, `20 * log B ≤ (5 / 100000) * B^(1/3)`. -/
lemma twenty_log_le_small_rpow {B : ℝ} (hB : (10 : ℝ) ^ 24 ≤ B) :
    20 * Real.log B ≤ (5 / 100000 : ℝ) * B ^ (1 / 3 : ℝ) := by
  have hB_pos : 0 < B := by positivity
  set x : ℝ := B ^ (1 / 3 : ℝ)
  have hx_ge : (10 : ℝ) ^ 8 ≤ x := by
    have h1 := Real.rpow_le_rpow (by positivity) hB (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    rw [← Real.rpow_natCast (10 : ℝ) 24, ← Real.rpow_mul (by norm_num)] at h1
    norm_num at h1 ⊢; exact h1
  have hx_pos : 0 < x := by positivity
  have hlogB : Real.log B = 3 * Real.log x := by
    dsimp only [x]; rw [Real.log_rpow hB_pos]; ring
  -- `log x = 8 * log (x^(1/8)) ≤ 8 * x^(1/8)`
  have hlogx : Real.log x ≤ 8 * x ^ (1 / 8 : ℝ) := by
    have h1 : Real.log x = 8 * Real.log (x ^ (1 / 8 : ℝ)) := by
      rw [Real.log_rpow hx_pos]; ring
    have h2 : Real.log (x ^ (1 / 8 : ℝ)) ≤ x ^ (1 / 8 : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (1 / 8 : ℝ))]
    linarith
  have hx78 : (10 : ℝ) ^ 7 ≤ x ^ (7 / 8 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hx_ge (show (0 : ℝ) ≤ 7 / 8 by norm_num)
    rw [← Real.rpow_natCast (10 : ℝ) 8, ← Real.rpow_mul (by norm_num)] at h1
    norm_num at h1 ⊢; exact h1
  have hx_split : x = x ^ (1 / 8 : ℝ) * x ^ (7 / 8 : ℝ) := by
    rw [← Real.rpow_add hx_pos]; norm_num
  have hprod : 480 * x ^ (1 / 8 : ℝ) ≤ (5 / 100000 : ℝ) * x := by
    have h1 : (480 : ℝ) ≤ (5 / 100000 : ℝ) * (10 : ℝ) ^ 7 := by norm_num
    have h2 : (480 : ℝ) ≤ (5 / 100000 : ℝ) * x ^ (7 / 8 : ℝ) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx_pos.le (1 / 8 : ℝ))
    calc 480 * x ^ (1 / 8 : ℝ)
        ≤ (5 / 100000 : ℝ) * x ^ (7 / 8 : ℝ) * x ^ (1 / 8 : ℝ) := h3
      _ = (5 / 100000 : ℝ) * (x ^ (1 / 8 : ℝ) * x ^ (7 / 8 : ℝ)) := by ring
      _ = (5 / 100000 : ℝ) * x := by rw [← hx_split]
  linarith

/-- For `B ≥ 10^24`, `q_rat = 19 * k * Ω / (0.2 √B) ≤ 5 / 1000`. -/
lemma q_rat_le_five_thousandths {B : ℝ} (hB : (10 : ℝ) ^ 24 ≤ B) :
    let k := gammaWeightK B
    let Ω := Real.sqrt ((13 / 5 : ℝ) * (k : ℝ) + 20 * Real.log B)
    19 * (k : ℝ) * Ω / ((1 / 5 : ℝ) * Real.sqrt B) ≤ 5 / 1000 := by
  intro k Ω
  have hB_pos : 0 < B := by positivity
  have hk_le : (k : ℝ) ≤ (1 / 1000 : ℝ) * B ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hlog_nn : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
  have hΩ_sq : Ω ^ 2 ≤ (265 / 100000 : ℝ) * B ^ (1 / 3 : ℝ) := by
    rw [Real.sq_sqrt (by positivity)]
    linarith [twenty_log_le_small_rpow hB]
  rw [div_le_iff₀ (by positivity)]
  have hsq : (19 * (k : ℝ) * Ω) ^ 2 ≤ ((5 / 1000 : ℝ) * ((1 / 5 : ℝ) * Real.sqrt B)) ^ 2 := by
    have hB1 : (B ^ (1 / 3 : ℝ)) ^ 2 * B ^ (1 / 3 : ℝ) = B := by
      rw [sq, ← Real.rpow_add hB_pos, ← Real.rpow_add hB_pos]; norm_num
    have hrt : (Real.sqrt B) ^ 2 = B := Real.sq_sqrt hB_pos.le
    have hk_sq : (k : ℝ) ^ 2 ≤ ((1 / 1000 : ℝ) * B ^ (1 / 3 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le 2
    calc (19 * (k : ℝ) * Ω) ^ 2 = 361 * (k : ℝ) ^ 2 * Ω ^ 2 := by ring
      _ ≤ 361 * ((1 / 1000 : ℝ) * B ^ (1 / 3 : ℝ)) ^ 2 * ((265 / 100000 : ℝ) * B ^ (1 / 3 : ℝ)) := by
          gcongr
      _ = (361 * (1 / 1000 : ℝ) ^ 2 * (265 / 100000 : ℝ)) * ((B ^ (1 / 3 : ℝ)) ^ 2 * B ^ (1 / 3 : ℝ)) := by ring
      _ = (361 * (1 / 1000 : ℝ) ^ 2 * (265 / 100000 : ℝ)) * B := by rw [hB1]
      _ ≤ ((5 / 1000 : ℝ) * (1 / 5 : ℝ)) ^ 2 * B := by nlinarith
      _ = ((5 / 1000 : ℝ) * ((1 / 5 : ℝ) * Real.sqrt B)) ^ 2 := by
          rw [show ((5 / 1000 : ℝ) * ((1 / 5 : ℝ) * Real.sqrt B)) ^ 2 =
            ((5 / 1000 : ℝ) * (1 / 5 : ℝ)) ^ 2 * (Real.sqrt B) ^ 2 by ring, hrt]
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h1

/-- Elementary finite-sum identity: `∑_{m=1}^M m * q^m ≤ q / (1 - q)^2` for `0 ≤ q < 1`. -/
lemma sum_mul_pow_le_div_sq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * q ^ m ≤ q / (1 - q) ^ 2 := by
  have h1 : (1 - q) ^ 2 * ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * q ^ m ≤ q := by
    induction M with
    | zero => simp; exact hq0
    | succ N ih =>
      -- Direct telescoping identity for `S_N = ∑_{m=1}^N m q^m`:
      -- `(1 - q) S_N = ∑_{m=1}^N q^m - N q^{N+1} ≤ q / (1 - q)`!
      have htele : (1 - q) * ∑ m ∈ Finset.Icc 1 (N + 1), (m : ℝ) * q ^ m =
          (∑ m ∈ Finset.Icc 1 (N + 1), q ^ m) - ((N + 1 : ℕ) : ℝ) * q ^ (N + 2) := by
        clear ih
        induction N with
        | zero => simp [Finset.Icc_self]; ring
        | succ K ihK =>
          have hIcc : Finset.Icc 1 (K + 2) = insert (K + 2) (Finset.Icc 1 (K + 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : (K + 2) ∉ Finset.Icc 1 (K + 1) := by simp
          rw [hIcc, Finset.sum_insert hnot, Finset.sum_insert hnot, mul_add, ihK]
          push_cast; rw [pow_succ _ (K + 2)]; ring
      have hgeom : ∑ m ∈ Finset.Icc 1 (N + 1), q ^ m ≤ q / (1 - q) := by
        have hsum : (1 - q) * ∑ m ∈ Finset.Icc 1 (N + 1), q ^ m = q - q ^ (N + 2) := by
          clear ih htele
          induction N with
          | zero => simp [Finset.Icc_self]; ring
          | succ K ihK =>
            have hIcc : Finset.Icc 1 (K + 2) = insert (K + 2) (Finset.Icc 1 (K + 1)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnot : (K + 2) ∉ Finset.Icc 1 (K + 1) := by simp
            rw [hIcc, Finset.sum_insert hnot, mul_add, ihK, pow_succ _ (K + 2)]; ring
        rw [le_div_iff₀ (by linarith), mul_comm]
        linarith [pow_nonneg hq0 (N + 2)]
      have hlast_nn : 0 ≤ ((N + 1 : ℕ) : ℝ) * q ^ (N + 2) := by positivity
      have hstep : (1 - q) * ∑ m ∈ Finset.Icc 1 (N + 1), (m : ℝ) * q ^ m ≤ q / (1 - q) := by
        linarith
      calc (1 - q) ^ 2 * ∑ m ∈ Finset.Icc 1 (N + 1), (m : ℝ) * q ^ m
          = (1 - q) * ((1 - q) * ∑ m ∈ Finset.Icc 1 (N + 1), (m : ℝ) * q ^ m) := by ring
        _ ≤ (1 - q) * (q / (1 - q)) := mul_le_mul_of_nonneg_left hstep (by linarith)
        _ = q := by field_simp [show 1 - q ≠ 0 by linarith]
  rwa [le_div_iff₀ (pow_pos (by linarith) 2), mul_comm]

/-! ## 2. Cauchy–Hermite Perturbation & Inner-Product Lower Bound (eq. (20)) -/

/-- Exact ratio identity for `canonGammaInput`:
    for `x > 0`, `r > 0`, `t = (r - x) / x`, `a = γ_θ x^2 / 4`, `b = γ_θ x^2 / 8`:
    - `√(ψ_θ(x) / ψ_θ(r)) = exp(a t + b t^2) * ((1 + t)^(2k))⁻¹`,
    - `√(ψ_θ(r) / ψ_θ(x)) = exp(-a t - b t^2) * (1 + t)^(2k)`. -/
lemma sqrt_canonGammaInput_ratio {θ B x r : ℝ} (hθ : 0 < θ) (hB : 0 < B)
    (hx : 0 < x) (hr : 0 < r) :
    let k := gammaWeightK B
    let γ := gammaParam θ B
    let t := (r - x) / x
    let a := γ * x ^ 2 / 4
    let b := γ * x ^ 2 / 8
    Real.sqrt (canonGammaInput θ B (x ^ 2 / 4)) / Real.sqrt (canonGammaInput θ B (r ^ 2 / 4)) =
      Real.exp (a * t + b * t ^ 2) * ((1 + t) ^ (2 * k))⁻¹ ∧
    Real.sqrt (canonGammaInput θ B (r ^ 2 / 4)) / Real.sqrt (canonGammaInput θ B (x ^ 2 / 4)) =
      Real.exp ((-a) * t + (-b) * t ^ 2) * (1 + t) ^ (2 * k) := by
  intro k γ t a b
  have h1t : 1 + t = r / x := by dsimp only [t]; field_simp [hx.ne']; ring
  have h2t : 2 * t + t ^ 2 = (r ^ 2 - x ^ 2) / x ^ 2 := by dsimp only [t]; field_simp [hx.ne']; ring
  have hat : a * t + b * t ^ 2 = γ * (r ^ 2 - x ^ 2) / 8 := by
    calc a * t + b * t ^ 2 = (γ * x ^ 2 / 8) * (2 * t + t ^ 2) := by dsimp only [a, b]; ring
      _ = (γ * x ^ 2 / 8) * ((r ^ 2 - x ^ 2) / x ^ 2) := by rw [h2t]
      _ = γ * (r ^ 2 - x ^ 2) / 8 := by field_simp [hx.ne']
  have hsqrt_eval : ∀ s : ℝ, 0 < s →
      Real.sqrt (canonGammaInput θ B (s ^ 2 / 4)) =
        Real.sqrt (gammaNormC θ B) * Real.exp (-(γ * s ^ 2 / 8)) * (s / 2) ^ (2 * k) := fun s hs => by
    unfold canonGammaInput gammaInputWeight
    have hC_pos : 0 < gammaNormC θ B := by unfold gammaNormC; positivity
    have hpow : (s ^ 2 / 4) ^ (2 * k) = ((s / 2) ^ (2 * k)) ^ 2 := by
      rw [show s ^ 2 / 4 = (s / 2) ^ 2 by ring, ← pow_mul, ← pow_mul, mul_comm 2 (2 * k)]
    have hexp : Real.exp (-(γ * (s ^ 2 / 4))) = (Real.exp (-(γ * s ^ 2 / 8))) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hEq : gammaNormC θ B * Real.exp (-gammaParam θ B * (s ^ 2 / 4)) * (s ^ 2 / 4) ^ (2 * gammaWeightK B) =
        gammaNormC θ B * (Real.exp (-(γ * s ^ 2 / 8)) * (s / 2) ^ (2 * k)) ^ 2 := by
      dsimp only [γ, k]
      rw [neg_mul, hpow, hexp, mul_pow]; ring
    rw [hEq, Real.sqrt_mul hC_pos.le, Real.sqrt_sq (by positivity)]; ring
  rw [hsqrt_eval x hx, hsqrt_eval r hr]
  have hC_ne : Real.sqrt (gammaNormC θ B) ≠ 0 := by
    have : 0 < gammaNormC θ B := by unfold gammaNormC; positivity
    exact (Real.sqrt_pos.mpr this).ne'
  have h2_ne : (x / 2) ^ (2 * k) ≠ 0 := by positivity
  have hr2_ne : (r / 2) ^ (2 * k) ≠ 0 := by positivity
  have hrat : (r / 2) ^ (2 * k) / (x / 2) ^ (2 * k) = (1 + t) ^ (2 * k) := by
    rw [h1t, ← div_pow]; congr 1; field_simp
  constructor
  · calc Real.sqrt (gammaNormC θ B) * Real.exp (-(γ * x ^ 2 / 8)) * (x / 2) ^ (2 * k) /
          (Real.sqrt (gammaNormC θ B) * Real.exp (-(γ * r ^ 2 / 8)) * (r / 2) ^ (2 * k))
        = (Real.exp (-(γ * x ^ 2 / 8)) / Real.exp (-(γ * r ^ 2 / 8))) *
          ((r / 2) ^ (2 * k) / (x / 2) ^ (2 * k))⁻¹ := by
            rw [inv_div]; field_simp [hC_ne, h2_ne, hr2_ne]
      _ = Real.exp (γ * (r ^ 2 - x ^ 2) / 8) * ((1 + t) ^ (2 * k))⁻¹ := by
            rw [← Real.exp_sub, hrat]; congr 2; ring
      _ = Real.exp (a * t + b * t ^ 2) * ((1 + t) ^ (2 * k))⁻¹ := by rw [hat]
  · calc Real.sqrt (gammaNormC θ B) * Real.exp (-(γ * r ^ 2 / 8)) * (r / 2) ^ (2 * k) /
          (Real.sqrt (gammaNormC θ B) * Real.exp (-(γ * x ^ 2 / 8)) * (x / 2) ^ (2 * k))
        = (Real.exp (-(γ * r ^ 2 / 8)) / Real.exp (-(γ * x ^ 2 / 8))) *
          ((r / 2) ^ (2 * k) / (x / 2) ^ (2 * k)) := by
            field_simp [hC_ne, h2_ne, hr2_ne]
      _ = Real.exp (-(γ * (r ^ 2 - x ^ 2) / 8)) * (1 + t) ^ (2 * k) := by
            rw [← Real.exp_sub, hrat]; congr 2; ring
      _ = Real.exp ((-a) * t + (-b) * t ^ 2) * (1 + t) ^ (2 * k) := by
            congr 2; linarith

set_option maxHeartbeats 2400000 in
/-- **Theorem 2 (Cauchy–Hermite `L²(I)` Perturbation Bound, Appendix B.3):**
    For `B = A + lam₀ ≥ 10^24`, `θ ∈ [1/4, 3/4]`, and `I = {x : ℝ | 0.2 √B ≤ |x| ≤ 2.4 √B}`,
    both `F_-(x) = ψ_θ(x)^{1/2} (φ * σ̃)(x)` and `F_+(x) = ψ_θ(x)^{-1/2} (φ * (ψ_θ σ̃))(x)`
    satisfy `‖F_± - F_0‖_{L²(I)} ≤ (5 / 100) ‖F_0‖_{L²(ℝ)} + 10 * B^{1/4}`. -/
theorem FMinus_FPlus_diff_l2_le (hρ : DigammaInfDivInput) {lam₀ A θ : ℝ}
    (hlam : 0 ≤ lam₀) (hA : 0 < A) (hθ1 : (1 / 4 : ℝ) ≤ θ) (hθ2 : θ ≤ 3 / 4)
    (hB : (10 : ℝ) ^ 24 ≤ A + lam₀) (opt : ShamaiOptimizer lam₀ A) :
    let B := A + lam₀
    let I : Set ℝ := {x : ℝ | (1 / 5 : ℝ) * Real.sqrt B ≤ |x| ∧ |x| ≤ (12 / 5 : ℝ) * Real.sqrt B}
    let F0 := fun x : ℝ =>
      evenGaussConvMeasure 1 (rhoBulkHalf hρ lam₀ B θ) x -
      evenGaussConvMeasure 1 (rescaledInputHalf opt θ) x
    let Fm := fun x : ℝ =>
      Real.sqrt (canonGammaInput θ B (x ^ 2 / 4)) *
        (evenGaussConvMeasure 1 (rhoBulk hρ lam₀ B) x -
         evenGaussConvMeasure 1 opt.rescaledInput x)
    let Fp := fun x : ℝ =>
      (Real.sqrt (canonGammaInput θ B (x ^ 2 / 4)))⁻¹ *
        (evenGaussConvMeasure 1 (rhoBulkFull hρ lam₀ B θ) x -
         evenGaussConvMeasure 1 (rescaledInputFull opt θ) x)
    let F0_norm := Real.sqrt (∫ x : ℝ, F0 x ^ 2)
    IntegrableOn (fun x => (Fm x - F0 x) ^ 2) I volume ∧
    IntegrableOn (fun x => (Fp x - F0 x) ^ 2) I volume ∧
    Real.sqrt (∫ x in I, (Fm x - F0 x) ^ 2) ≤ (5 / 100 : ℝ) * F0_norm + 10 * B ^ (1 / 4 : ℝ) ∧
    Real.sqrt (∫ x in I, (Fp x - F0 x) ^ 2) ≤ (5 / 100 : ℝ) * F0_norm + 10 * B ^ (1 / 4 : ℝ) := by
  intro B I F0 Fm Fp F0_norm
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hB1 : 1 ≤ B := by linarith
  have hB9 : (10 : ℝ) ^ 9 ≤ B := by linarith
  have hθ_pos : 0 < θ := by linarith
  set k := gammaWeightK B
  set γ := gammaParam θ B
  set M1 := (19 * k) / 2
  set Ω := Real.sqrt ((13 / 5 : ℝ) * (k : ℝ) + 20 * Real.log B)
  -- Basic measure finiteness and support facts:
  haveI : IsFiniteMeasure (rhoBulk hρ lam₀ B) := rhoBulk_isFiniteMeasure hρ hlam (by dsimp [B]; linarith)
  haveI : IsFiniteMeasure opt.rescaledInput := rescaledInput_isFiniteMeasure opt
  have hμ1 : rhoBulk hρ lam₀ B (Iio 0) = 0 := rhoBulk_Iio_zero hρ hlam
  have hμ2 : opt.rescaledInput (Iio 0) = 0 := rescaledInput_Iio_zero hlam opt
  have hnn1 : ∀ᵐ u ∂(rhoBulk hρ lam₀ B), 0 ≤ u := by
    rw [ae_iff]; exact measure_mono_null (fun u hu => by simpa using hu) hμ1
  have hnn2 : ∀ᵐ u ∂opt.rescaledInput, 0 ≤ u := by
    rw [ae_iff]; exact measure_mono_null (fun u hu => by simpa using hu) hμ2
  have hae_leB1 : ∀ᵐ u ∂(rhoBulk hρ lam₀ B), 0 ≤ u ∧ u ≤ B := by
    have hIcc : ∀ᵐ u ∂(rhoBulk hρ lam₀ B), u ∈ Icc lam₀ B := by
      rw [rhoBulk, ae_restrict_iff' measurableSet_Icc]; exact Filter.Eventually.of_forall fun _ hu => hu
    exact hIcc.mono fun u hu => ⟨le_trans hlam hu.1, hu.2⟩
  have hae_leB2 : ∀ᵐ u ∂opt.rescaledInput, 0 ≤ u ∧ u ≤ B := by
    rw [ae_iff]
    have hmeas_set : MeasurableSet {u : ℝ | ¬ (0 ≤ u ∧ u ≤ B)} := (measurableSet_Icc (a := (0 : ℝ)) (b := B)).compl
    unfold ShamaiOptimizer.rescaledInput
    have haux : ∀ s : Finset (Fin opt.k),
        (∑ i ∈ s, ENNReal.ofReal (Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i) • Measure.dirac (opt.pts i + lam₀))
          {u : ℝ | ¬ (0 ≤ u ∧ u ≤ B)} = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Measure.coe_add, Pi.add_apply, ih, add_zero, Measure.coe_smul, Pi.smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ hmeas_set]
        have hmem : ¬ (opt.pts a + lam₀ ∈ {u : ℝ | ¬ (0 ≤ u ∧ u ≤ B)}) := by
          simp only [Set.mem_setOf_eq, not_not]
          exact ⟨add_nonneg (opt.pts_mem a).1 hlam, by dsimp [B]; linarith [(opt.pts_mem a).2]⟩
        rw [Set.indicator_of_notMem hmem, mul_zero]
    exact haux Finset.univ
  have hH_diag : gammaWeightH θ θ < 5 / 4 := gammaWeightH_diag_lt_125 hθ1 hθ2
  have hχ_ub : ∀ {u : ℝ}, 0 ≤ u → canonGammaInput θ B u ≤ Real.exp ((5 / 2 : ℝ) * (k : ℝ)) := fun hu =>
    (canonGammaInput_le_exp_diag hθ_pos hB_pos hu).trans
      (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k]))
  have hsqrt_χ_ub : ∀ {u : ℝ}, 0 ≤ u → Real.sqrt (canonGammaInput θ B u) ≤ Real.exp ((5 / 4 : ℝ) * (k : ℝ)) := fun hu => by
    rw [Real.sqrt_le_iff]
    refine ⟨(Real.exp_pos _).le, ?_⟩
    rw [← Real.exp_nat_mul]; convert hχ_ub hu using 2; ring
  haveI : IsFiniteMeasure (rhoBulkHalf hρ lam₀ B θ) :=
    withDensity_isFiniteMeasure_of_le (Real.exp_pos _).le (hnn1.mono fun _ hu => hsqrt_χ_ub hu)
  haveI : IsFiniteMeasure (rescaledInputHalf opt θ) :=
    withDensity_isFiniteMeasure_of_le (Real.exp_pos _).le (hnn2.mono fun _ hu => hsqrt_χ_ub hu)
  haveI : IsFiniteMeasure (rhoBulkFull hρ lam₀ B θ) :=
    withDensity_isFiniteMeasure_of_le (Real.exp_pos _).le (hnn1.mono fun _ hu => hχ_ub hu)
  haveI : IsFiniteMeasure (rescaledInputFull opt θ) :=
    withDensity_isFiniteMeasure_of_le (Real.exp_pos _).le (hnn2.mono fun _ hu => hχ_ub hu)
  -- Total mass bounds for `rhoBulk`, `rescaledInput`, `rhoBulkHalf`, `rescaledInputHalf`:
  have hM_base : (rhoBulk hρ lam₀ B univ).toReal + (opt.rescaledInput univ).toReal ≤ 260 * B := by
    have h1 := rhoBulk_univ_le hρ hlam hB1
    have h2 := rescaledInput_univ_le hlam hA hB1 opt
    have hrt : Real.sqrt B ≤ B := Real.sqrt_le_iff.mpr ⟨hB_pos.le, by nlinarith⟩
    nlinarith
  have hM_half : (rhoBulkHalf hρ lam₀ B θ univ).toReal + (rescaledInputHalf opt θ univ).toReal ≤
      260 * B * Real.exp ((5 / 4 : ℝ) * (k : ℝ)) := by
    have hle_wd : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], (∀ᵐ u ∂μ, 0 ≤ u) →
        (μ.withDensity (fun u => ENNReal.ofReal (Real.sqrt (canonGammaInput θ B u))) univ).toReal ≤
          (μ univ).toReal * Real.exp ((5 / 4 : ℝ) * (k : ℝ)) := by
      intro μ _ hnn
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have h1 : ∫⁻ u, ENNReal.ofReal (Real.sqrt (canonGammaInput θ B u)) ∂μ ≤
          ENNReal.ofReal (Real.exp ((5 / 4 : ℝ) * (k : ℝ))) * μ univ := by
        calc ∫⁻ u, ENNReal.ofReal (Real.sqrt (canonGammaInput θ B u)) ∂μ
            ≤ ∫⁻ _u, ENNReal.ofReal (Real.exp ((5 / 4 : ℝ) * (k : ℝ))) ∂μ :=
              lintegral_mono_ae (hnn.mono fun u hu => ENNReal.ofReal_le_ofReal (hsqrt_χ_ub hu))
          _ = ENNReal.ofReal (Real.exp ((5 / 4 : ℝ) * (k : ℝ))) * μ univ := lintegral_const _
      have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ univ)) h1
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm] at h2
    have h1 := hle_wd (rhoBulk hρ lam₀ B) hnn1
    have h2 := hle_wd opt.rescaledInput hnn2
    have h3 := mul_le_mul_of_nonneg_right hM_base (Real.exp_pos ((5 / 4 : ℝ) * (k : ℝ))).le
    unfold rhoBulkHalf rescaledInputHalf; linarith
  -- Prove both `Fm` and `Fp` uniformly via a single parameterized proof on `pos : Bool`!
  -- `pos = false` corresponds to `Fm` (`(ψ_θ(x)/ψ_θ(r))^{1/2}`), `pos = true` to `Fp` (`(ψ_θ(r)/ψ_θ(x))^{1/2}`).
  have hmain : ∀ (pos : Bool),
      let F := if pos then Fp else Fm
      IntegrableOn (fun x => (F x - F0 x) ^ 2) I volume ∧
      Real.sqrt (∫ x in I, (F x - F0 x) ^ 2) ≤ (5 / 100 : ℝ) * F0_norm + 10 * B ^ (1 / 4 : ℝ) := by
    intro pos F
    -- Define the truncated Hermite expansion `P_pos(x) = ∑_{m=1}^{M1} (c_m(x) / |x|^m) * G_m(|x|)`
    -- and remainder `E_pos(x) = F(x) - F0(x) - P_pos(x)`.
    let G : ℕ → ℝ → ℝ := fun m x =>
      evenHermiteConvMeasure m (rhoBulkHalf hρ lam₀ B θ) x -
      evenHermiteConvMeasure m (rescaledInputHalf opt θ) x
    let cTerm : ℕ → ℝ → ℝ := fun m x =>
      let sx := |x|
      let a := if pos then -(γ * sx ^ 2 / 4) else γ * sx ^ 2 / 4
      let b := if pos then -(γ * sx ^ 2 / 8) else γ * sx ^ 2 / 8
      (phiCoeff pos a b k m / sx ^ m) * G m sx
    let P : ℝ → ℝ := fun x => ∑ m ∈ Finset.Icc 1 M1, cTerm m x
    let E : ℝ → ℝ := fun x => F x - F0 x - P x
    -- Step A: On `x ∈ I`, `|a(x)| ≤ 12 k` and `|b(x)| ≤ 6 k` and `|x| ≥ 0.2 √B`:
    have hab_I : ∀ x ∈ I,
        let sx := |x|
        let a := if pos then -(γ * sx ^ 2 / 4) else γ * sx ^ 2 / 4
        let b := if pos then -(γ * sx ^ 2 / 8) else γ * sx ^ 2 / 8
        |a| ≤ 12 * (k : ℝ) ∧ |b| ≤ 6 * (k : ℝ) := by
      intro x hx sx a b
      have hsx_sq : sx ^ 2 ≤ 6 * B := by
        have h1 : sx ^ 2 ≤ ((12 / 5 : ℝ) * Real.sqrt B) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg x) hx.2 2
        rw [mul_pow, Real.sq_sqrt hB_pos.le] at h1; nlinarith
      have hγ_le : γ ≤ 8 * (k : ℝ) / B := by
        unfold γ gammaParam; rw [div_le_div_iff₀ (by positivity) hB_pos]
        have hθB : B ≤ 4 * (θ * B) := by nlinarith
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hγ_nn : 0 ≤ γ := by unfold γ gammaParam; positivity
      have ha_pos : γ * sx ^ 2 / 4 ≤ 12 * (k : ℝ) := by
        have h1 : γ * sx ^ 2 ≤ (8 * (k : ℝ) / B) * (6 * B) :=
          mul_le_mul hγ_le hsx_sq (sq_nonneg _) (by positivity)
        have h2 : (8 * (k : ℝ) / B) * (6 * B) = 48 * (k : ℝ) := by field_simp [hB_pos.ne']; ring
        linarith
      constructor
      · dsimp only [a]; split_ifs <;> [rw [abs_neg, abs_of_nonneg (by positivity)]; rw [abs_of_nonneg (by positivity)]] <;> exact ha_pos
      · dsimp only [b]; split_ifs <;> [rw [abs_neg, abs_of_nonneg (by positivity)]; rw [abs_of_nonneg (by positivity)]] <;> linarith
    -- Step B: Pointwise remainder bound `|E x| ≤ 3` for all `x ∈ I`!
    have hE_bd : ∀ x ∈ I, |E x| ≤ 3 := by
      intro x hx
      -- By evenness of `F`, `F0`, `P`, it suffices to evaluate at `sx = |x| ∈ [0.2 √B, 2.4 √B]`:
      set sx := |x|
      have hsx1 : (1 / 5 : ℝ) * Real.sqrt B ≤ sx := hx.1
      have hsx2 : sx ≤ (12 / 5 : ℝ) * Real.sqrt B := hx.2
      have hsx_pos : 0 < sx := lt_of_lt_of_le (by positivity) hsx1
      have hev_conv : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], evenGaussConvMeasure 1 μ sx = evenGaussConvMeasure 1 μ x := fun μ _ => by
        dsimp only [sx]
        rcases le_or_gt 0 x with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h]
          rw [← evenHermiteConvMeasure_zero μ (-x), ← evenHermiteConvMeasure_zero μ x]
          unfold evenHermiteConvMeasure; congr 1
          refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
          simp only [pow_zero, one_mul]
          have h1 : gaussPdf (-x - rootCoord u) = gaussPdf (x + rootCoord u) := by
            unfold gaussPdf; congr 2; ring
          have h2 : gaussPdf (-x + rootCoord u) = gaussPdf (x - rootCoord u) := by
            unfold gaussPdf; congr 2; ring
          rw [h1, h2, add_comm]
      have hF0_even : F0 x = F0 sx := by
        dsimp only [F0]; rw [hev_conv, hev_conv]
      have hF_even : F x = F sx := by
        have hsq_eq : sx ^ 2 = x ^ 2 := sq_abs x
        dsimp only [F, Fm, Fp]
        split_ifs <;> (dsimp only; rw [hsq_eq, hev_conv, hev_conv])
      have hE_eq : E x = F sx - F0 sx - P sx := by
        dsimp only [E, P, cTerm]; rw [hF_even, hF0_even, abs_of_pos hsx_pos]
      rw [hE_eq]
      -- Lower bound `canonGammaInput θ B (sx^2 / 4) ≥ exp(-22 k)`:
      have hχ_sx_lb : Real.exp (-(22 : ℝ) * (k : ℝ)) ≤ canonGammaInput θ B (sx ^ 2 / 4) := by
        have ht1 : (1 / 100 : ℝ) ≤ sx ^ 2 / 4 / B := by
          rw [le_div_iff₀ hB_pos]
          have h1 : ((1 / 5 : ℝ) * Real.sqrt B) ^ 2 ≤ sx ^ 2 := pow_le_pow_left₀ (by positivity) hsx1 2
          rw [mul_pow, Real.sq_sqrt hB_pos.le] at h1; linarith
        have ht2 : sx ^ 2 / 4 / B ≤ 3 / 2 := by
          rw [div_le_iff₀ hB_pos]
          have h1 : sx ^ 2 ≤ ((12 / 5 : ℝ) * Real.sqrt B) ^ 2 := pow_le_pow_left₀ (by positivity) hsx2 2
          rw [mul_pow, Real.sq_sqrt hB_pos.le] at h1; linarith
        rw [canonGammaInput_eq_exp_H hθ_pos hB_pos (by positivity)]
        apply Real.exp_le_exp.mpr
        have hH := gammaWeightH_ge_neg_eleven hθ1 hθ2 ht1 ht2
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hχ_sx_pos : 0 < canonGammaInput θ B (sx ^ 2 / 4) :=
        lt_of_lt_of_le (Real.exp_pos _) hχ_sx_lb
      have hsqrt_sx_inv : (Real.sqrt (canonGammaInput θ B (sx ^ 2 / 4)))⁻¹ ≤ Real.exp (11 * (k : ℝ)) := by
        rw [inv_le_comm₀ (Real.sqrt_pos.mpr hχ_sx_pos) (Real.exp_pos _), ← Real.exp_neg, Real.le_sqrt (Real.exp_pos _).le hχ_sx_pos.le]
        rw [← Real.exp_nat_mul]; convert hχ_sx_lb using 2; ring
      -- Express `F sx - F0 sx - P sx` as `(1/2) ∫ Δ(u) d(rhoBulk - rescaledInput)` where `|Δ(u)| ≤ 6 / (260 B)` on `[0, B]`!
      let a := if pos then -(γ * sx ^ 2 / 4) else γ * sx ^ 2 / 4
      let b := if pos then -(γ * sx ^ 2 / 8) else γ * sx ^ 2 / 8
      have hab : |a| ≤ 12 * (k : ℝ) ∧ |b| ≤ 6 * (k : ℝ) := by
        simpa [a, b, sx] using hab_I x hx
      let poly : ℝ → ℝ := fun r' =>
        1 + ∑ m ∈ Finset.Icc 1 M1, phiCoeff pos a b k m * ((r' - sx) / sx) ^ m
      let w_target : ℝ → ℝ := fun u =>
        if pos then (Real.sqrt (canonGammaInput θ B (sx ^ 2 / 4)))⁻¹ * canonGammaInput θ B u
        else Real.sqrt (canonGammaInput θ B (sx ^ 2 / 4))
      let Δ : ℝ → ℝ := fun u =>
        let r := rootCoord u
        let sχ := Real.sqrt (canonGammaInput θ B u)
        (w_target u - sχ * poly r) * gaussPdf (sx - r) +
        (w_target u - sχ * poly (-r)) * gaussPdf (sx + r)
      have hΔ_bd : ∀ u : ℝ, 0 ≤ u → u ≤ B → |Δ u| ≤ 6 / (260 * B) := by
        intro u hu0 huB
        set r := rootCoord u
        set sχ := Real.sqrt (canonGammaInput θ B u)
        have hr0 : 0 ≤ r := by dsimp only [r, rootCoord]; positivity
        have hr_le : r ≤ 2 * Real.sqrt B := by
          dsimp only [r, rootCoord]; exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt huB) (by norm_num)
        have hsχ_le : sχ ≤ Real.exp ((5 / 4 : ℝ) * (k : ℝ)) := hsqrt_χ_ub hu0
        have hw_le : w_target u ≤ Real.exp (14 * (k : ℝ)) := by
          dsimp only [w_target]
          split_ifs
          · calc (Real.sqrt (canonGammaInput θ B (sx ^ 2 / 4)))⁻¹ * canonGammaInput θ B u
                ≤ Real.exp (11 * (k : ℝ)) * Real.exp ((5 / 2 : ℝ) * (k : ℝ)) :=
                  mul_le_mul hsqrt_sx_inv (hχ_ub hu0)
                    (by unfold canonGammaInput gammaInputWeight; exact mul_nonneg (mul_nonneg (by unfold gammaNormC; positivity) (Real.exp_pos _).le) (pow_nonneg hu0 _))
                    (Real.exp_pos _).le
              _ = Real.exp ((27 / 2 : ℝ) * (k : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
              _ ≤ Real.exp (14 * (k : ℝ)) := Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
          · exact (hsqrt_χ_ub (by positivity)).trans (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k]))
        have hpoly_le : ∀ r' : ℝ, |r'| ≤ 2 * Real.sqrt B → |poly r'| ≤ 45 * Real.exp (50 * (k : ℝ)) := fun r' hr' => by
          have ht22 : |(r' - sx) / sx| ≤ 22 := by
            rw [abs_div, abs_of_pos hsx_pos, div_le_iff₀ hsx_pos]
            calc |r' - sx| ≤ |r'| + |sx| := abs_sub _ _
              _ ≤ 2 * Real.sqrt B + (12 / 5 : ℝ) * Real.sqrt B := by rw [abs_of_pos hsx_pos]; linarith
              _ = 22 * ((1 / 5 : ℝ) * Real.sqrt B) := by ring
              _ ≤ 22 * sx := by linarith
          dsimp only [poly]
          have hsum_le : |∑ m ∈ Finset.Icc 1 M1, phiCoeff pos a b k m * ((r' - sx) / sx) ^ m| ≤
              44 * Real.exp (50 * (k : ℝ)) := by
            calc |∑ m ∈ Finset.Icc 1 M1, phiCoeff pos a b k m * ((r' - sx) / sx) ^ m|
                ≤ ∑ m ∈ Finset.Icc 1 M1, |phiCoeff pos a b k m * ((r' - sx) / sx) ^ m| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ m ∈ Finset.Icc 1 M1, Real.exp ((19 / 2 : ℝ) * (k : ℝ)) * 44 ^ m := by
                  refine Finset.sum_le_sum fun m _ => ?_
                  rw [abs_mul, abs_pow]
                  have hc := abs_phiCoeff_mul_pow_le pos hab.1 hab.2 (show (0 : ℝ) < 1 / 2 by norm_num) le_rfl m
                  have hc' : |phiCoeff pos a b k m| ≤ Real.exp ((19 / 2 : ℝ) * (k : ℝ)) * 2 ^ m := by
                    have h1 : |phiCoeff pos a b k m| / 2 ^ m ≤ Real.exp ((19 / 2 : ℝ) * (k : ℝ)) := by
                      calc |phiCoeff pos a b k m| / 2 ^ m = |phiCoeff pos a b k m| * (1 / 2 : ℝ) ^ m := by
                            rw [one_div, inv_pow, div_eq_mul_inv]
                        _ ≤ Real.exp (19 * (k : ℝ) * (1 / 2 : ℝ)) := hc
                        _ = _ := by congr 1; ring
                    exact (div_le_iff₀ (by positivity)).mp h1
                  calc |phiCoeff pos a b k m| * |(r' - sx) / sx| ^ m
                      ≤ (Real.exp ((19 / 2 : ℝ) * (k : ℝ)) * 2 ^ m) * 22 ^ m :=
                        mul_le_mul hc' (pow_le_pow_left₀ (abs_nonneg _) ht22 m) (by positivity) (by positivity)
                    _ = Real.exp ((19 / 2 : ℝ) * (k : ℝ)) * 44 ^ m := by
                        rw [mul_assoc, ← mul_pow]; norm_num
              _ = Real.exp ((19 / 2 : ℝ) * (k : ℝ)) * ∑ m ∈ Finset.Icc 1 M1, (44 : ℝ) ^ m :=
                  (Finset.mul_sum _ _ _).symm
              _ ≤ Real.exp ((19 / 2 : ℝ) * (k : ℝ)) * 44 ^ (M1 + 1) := by
                  gcongr
                  have hgeo : ∑ m ∈ Finset.Icc 1 M1, (44 : ℝ) ^ m ≤ (44 : ℝ) ^ (M1 + 1) := by
                    have hsub : ∀ N : ℕ, (43 : ℝ) * ∑ m ∈ Finset.Icc 1 N, (44 : ℝ) ^ m ≤ (44 : ℝ) ^ (N + 1) := fun N => by
                      induction N with
                      | zero => simp
                      | succ K ih =>
                        have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
                          ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                        rw [hIcc, Finset.sum_insert (by simp), mul_add, pow_succ (44 : ℝ) (K + 1)]; linarith
                    linarith [hsub M1, Finset.sum_nonneg (s := Finset.Icc 1 M1) (f := fun m => (44 : ℝ) ^ m) (fun _ _ => by positivity)]
                  exact hgeo
              _ ≤ 44 * Real.exp (50 * (k : ℝ)) := by
                  have h44 : (44 : ℝ) ≤ Real.exp 4 := by
                    have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
                    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 27 / 10) he 4
                    rw [← Real.exp_nat_mul] at h; norm_num at h; linarith
                  have hM1 : (M1 : ℝ) ≤ 10 * (k : ℝ) := by
                    have : M1 ≤ 10 * k := by dsimp only [M1]; omega
                    exact_mod_cast this
                  calc Real.exp ((19 / 2 : ℝ) * (k : ℝ)) * 44 ^ (M1 + 1)
                      = 44 * (Real.exp ((19 / 2 : ℝ) * (k : ℝ)) * 44 ^ M1) := by rw [pow_succ]; ring
                    _ ≤ 44 * (Real.exp ((19 / 2 : ℝ) * (k : ℝ)) * (Real.exp 4) ^ M1) := by gcongr
                    _ = 44 * Real.exp ((19 / 2 : ℝ) * (k : ℝ) + 4 * (M1 : ℝ)) := by
                        rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
                    _ ≤ 44 * Real.exp (50 * (k : ℝ)) := by gcongr; linarith
          calc |1 + ∑ m ∈ Finset.Icc 1 M1, phiCoeff pos a b k m * ((r' - sx) / sx) ^ m|
              ≤ 1 + |∑ m ∈ Finset.Icc 1 M1, phiCoeff pos a b k m * ((r' - sx) / sx) ^ m| := by
                simpa using abs_add_le (1 : ℝ) _
            _ ≤ 1 + 44 * Real.exp (50 * (k : ℝ)) := by linarith
            _ ≤ 45 * Real.exp (50 * (k : ℝ)) := by
                have : (1 : ℝ) ≤ Real.exp (50 * (k : ℝ)) := Real.one_le_exp (by positivity)
                linarith
        -- Helper for far terms `|r' - sx| > B^(1/3)`:
        have hfar : ∀ r' : ℝ, |r'| ≤ 2 * Real.sqrt B → B ^ (1 / 3 : ℝ) < |sx - r'| →
            |(w_target u - sχ * poly r') * gaussPdf (sx - r')| ≤ 3 / (260 * B) := fun r' hr' hdist => by
          have hg_le : gaussPdf (sx - r') ≤ Real.exp (-(B ^ (2 / 3 : ℝ)) / 2) := by
            unfold gaussPdf
            have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
              rw [inv_le_one_iff₀]; right; exact Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
            have hsq : B ^ (2 / 3 : ℝ) ≤ (sx - r') ^ 2 := by
              have h1 := pow_le_pow_left₀ (by positivity) hdist.le 2
              rw [sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le] at h1
              norm_num at h1; exact h1
            have hexp : Real.exp (-((sx - r') ^ 2) / 2) ≤ Real.exp (-(B ^ (2 / 3 : ℝ)) / 2) :=
              Real.exp_le_exp.mpr (by linarith)
            nlinarith [Real.exp_pos (-((sx - r') ^ 2) / 2)]
          have hcoef : |w_target u - sχ * poly r'| ≤ 46 * Real.exp (52 * (k : ℝ)) := by
            have hw_nn : 0 ≤ w_target u := by
              dsimp only [w_target]; split_ifs
              · exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
                  (by unfold canonGammaInput gammaInputWeight; exact mul_nonneg (mul_nonneg (by unfold gammaNormC; positivity) (Real.exp_pos _).le) (pow_nonneg hu0 _))
              · exact Real.sqrt_nonneg _
            have h1 : |sχ * poly r'| ≤ 45 * Real.exp (52 * (k : ℝ)) := by
              rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
              calc sχ * |poly r'| ≤ Real.exp ((5 / 4 : ℝ) * (k : ℝ)) * (45 * Real.exp (50 * (k : ℝ))) :=
                    mul_le_mul hsχ_le (hpoly_le r' hr') (abs_nonneg _) (Real.exp_pos _).le
                _ = 45 * Real.exp ((205 / 4 : ℝ) * (k : ℝ)) := by rw [← mul_assoc, mul_comm _ 45, mul_assoc, ← Real.exp_add]; congr 2; ring
                _ ≤ 45 * Real.exp (52 * (k : ℝ)) := by gcongr; linarith [Nat.cast_nonneg (α := ℝ) k]
            have h2 : |w_target u| ≤ Real.exp (52 * (k : ℝ)) := by
              rw [abs_of_nonneg hw_nn]; exact hw_le.trans (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k]))
            linarith [abs_sub (w_target u) (sχ * poly r')]
          -- `52 k ≤ 0.052 B^(1/3) ≪ B^(2/3) / 2` for `B ≥ 10^24`:
          have hcrush : 46 * Real.exp (52 * (k : ℝ)) * Real.exp (-(B ^ (2 / 3 : ℝ)) / 2) ≤ 3 / (260 * B) := by
            rw [mul_assoc, ← Real.exp_add]
            have hk_le : (k : ℝ) ≤ (1 / 1000 : ℝ) * B ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
            have hB13 : (10 : ℝ) ^ 8 ≤ B ^ (1 / 3 : ℝ) := by
              have h1 := Real.rpow_le_rpow (by positivity) hB (show (0 : ℝ) ≤ 1 / 3 by norm_num)
              rw [← Real.rpow_natCast (10 : ℝ) 24, ← Real.rpow_mul (by norm_num)] at h1
              norm_num at h1 ⊢; exact h1
            have hB23 : B ^ (2 / 3 : ℝ) = B ^ (1 / 3 : ℝ) * B ^ (1 / 3 : ℝ) := by
              rw [← Real.rpow_add hB_pos]; norm_num
            have hlog_le : Real.log (46 * 260 * B) ≤ (1 / 4 : ℝ) * B ^ (2 / 3 : ℝ) := by
              have h1 : Real.log (46 * 260 * B) ≤ 46 * 260 * B ^ (1 / 3 : ℝ) := by
                have ha : Real.log (46 * 260 * B) = Real.log (46 * 260) + Real.log B := Real.log_mul (by norm_num) hB_pos.ne'
                have hb : Real.log (46 * 260) ≤ 11960 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 46 * 260 by norm_num)]
                have hc : 20 * Real.log B ≤ (5 / 100000 : ℝ) * B ^ (1 / 3 : ℝ) := twenty_log_le_small_rpow hB
                have hmul1 : (11960 : ℝ) ≤ 11950 * B ^ (1 / 3 : ℝ) := by
                  have h46 : (11960 : ℝ) ≤ 11950 * (10 : ℝ) ^ 8 := by norm_num
                  have hmul := mul_le_mul_of_nonneg_left hB13 (show (0 : ℝ) ≤ 11950 by norm_num)
                  linarith only [h46, hmul]
                have hB13_nn : (0 : ℝ) ≤ B ^ (1 / 3 : ℝ) := Real.rpow_nonneg hB_pos.le (1 / 3 : ℝ)
                have hlogB_le : Real.log B ≤ 10 * B ^ (1 / 3 : ℝ) := by linarith only [hc, hB13_nn]
                calc Real.log (46 * 260 * B) = Real.log (46 * 260) + Real.log B := ha
                  _ ≤ 11960 + 10 * B ^ (1 / 3 : ℝ) := add_le_add hb hlogB_le
                  _ ≤ 11950 * B ^ (1 / 3 : ℝ) + 10 * B ^ (1 / 3 : ℝ) := add_le_add hmul1 le_rfl
                  _ = 46 * 260 * B ^ (1 / 3 : ℝ) := by ring
              have h2 : (46 * 260 : ℝ) ≤ (1 / 4 : ℝ) * B ^ (1 / 3 : ℝ) := by
                have hnum : (46 * 260 : ℝ) ≤ (1 / 4 : ℝ) * (10 : ℝ) ^ 8 := by norm_num
                linarith only [hnum, hB13]
              have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hB_pos.le (1 / 3 : ℝ))
              rw [hB23]; linarith only [h1, h3]
            have hexp_le : 52 * (k : ℝ) + -(B ^ (2 / 3 : ℝ)) / 2 ≤ -Real.log (46 * 260 * B) := by
              have h1 : (52 : ℝ) * (1 / 1000 : ℝ) ≤ (1 / 4 : ℝ) * B ^ (1 / 3 : ℝ) := by
                have hnum : (52 : ℝ) * (1 / 1000 : ℝ) ≤ (1 / 4 : ℝ) * (10 : ℝ) ^ 8 := by norm_num
                linarith only [hnum, hB13]
              have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hB_pos.le (1 / 3 : ℝ))
              have h3 : 52 * (k : ℝ) ≤ (52 * (1 / 1000 : ℝ)) * B ^ (1 / 3 : ℝ) := by linarith only [hk_le]
              rw [hB23] at hlog_le ⊢; linarith only [hlog_le, h2, h3]
            have hstep := Real.exp_le_exp.mpr hexp_le
            rw [Real.exp_neg, Real.exp_log (by positivity)] at hstep
            calc 46 * Real.exp (52 * (k : ℝ) + -(B ^ (2 / 3 : ℝ)) / 2)
                ≤ 46 * (46 * 260 * B)⁻¹ := mul_le_mul_of_nonneg_left hstep (by norm_num)
              _ = 1 / (260 * B) := by field_simp [hB_pos.ne']
              _ ≤ 3 / (260 * B) := by gcongr; norm_num
          rw [abs_mul, abs_of_nonneg (show 0 ≤ gaussPdf (sx - r') by unfold gaussPdf; positivity)]
          exact (mul_le_mul hcoef hg_le (by unfold gaussPdf; positivity) (by positivity)).trans hcrush
        -- The `-r` term is ALWAYS far since `sx + r ≥ 0.2 √B > B^(1/3)`:
        have hneg_far : B ^ (1 / 3 : ℝ) < |sx - (-r)| := by
          rw [sub_neg_eq_add, abs_of_pos (by linarith)]
          have hB16 : (10 : ℝ) ^ 4 ≤ B ^ (1 / 6 : ℝ) := by
            have h1 := Real.rpow_le_rpow (by positivity) hB (show (0 : ℝ) ≤ 1 / 6 by norm_num)
            rw [← Real.rpow_natCast (10 : ℝ) 24, ← Real.rpow_mul (by norm_num)] at h1
            norm_num at h1 ⊢; exact h1
          have hrt : Real.sqrt B = B ^ (1 / 3 : ℝ) * B ^ (1 / 6 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hB_pos]; norm_num
          nlinarith [Real.rpow_pos_of_pos hB_pos (1 / 3 : ℝ)]
        have hterm2 := hfar (-r) (by rw [abs_neg, abs_of_nonneg hr0]; exact hr_le) hneg_far
        -- For the `+r` term, split at `|sx - r| ≤ B^(1/3)`:
        have hterm1 : |(w_target u - sχ * poly r) * gaussPdf (sx - r)| ≤ 3 / (260 * B) := by
          by_cases hnear : |sx - r| ≤ B ^ (1 / 3 : ℝ)
          · -- Near case: `r > 0`, `|t| ≤ 5 B^{-1/6} ≤ 1/4`, apply `phi_tail_sum_le`!
            have hB16 : (10 : ℝ) ^ 4 ≤ B ^ (1 / 6 : ℝ) := by
              have h1 := Real.rpow_le_rpow (by positivity) hB (show (0 : ℝ) ≤ 1 / 6 by norm_num)
              rw [← Real.rpow_natCast (10 : ℝ) 24, ← Real.rpow_mul (by norm_num)] at h1
              norm_num at h1 ⊢; exact h1
            have hrt : Real.sqrt B = B ^ (1 / 3 : ℝ) * B ^ (1 / 6 : ℝ) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_add hB_pos]; norm_num
            have hr_pos : 0 < r := by
              have h1 := (abs_le.mp hnear).2
              nlinarith [Real.rpow_pos_of_pos hB_pos (1 / 3 : ℝ)]
            have hu_eq : u = r ^ 2 / 4 := by
              dsimp only [r, rootCoord]; rw [mul_pow, Real.sq_sqrt hu0]; ring
            set t := (r - sx) / sx
            have ht_le : |t| ≤ 5 / 10000 := by
              dsimp only [t]; rw [abs_div, abs_of_pos hsx_pos, abs_sub_comm, div_le_iff₀ hsx_pos]
              nlinarith [Real.rpow_pos_of_pos hB_pos (1 / 3 : ℝ)]
            have htail := phi_tail_sum_le pos hab.1 hab.2 (ht_le.trans (by norm_num))
            -- Identify `w_target u = sχ * Φ_±(t)`:
            have hrat := sqrt_canonGammaInput_ratio hθ_pos hB_pos hsx_pos hr_pos
            have hwt_eq : w_target u = sχ * (Real.exp (a * t + b * t ^ 2) *
                if pos then (1 + t) ^ (2 * k) else ((1 + t) ^ (2 * k))⁻¹) := by
              dsimp only [w_target, sχ, a, b]
              rw [hu_eq]
              have hsχ_pos : 0 < Real.sqrt (canonGammaInput θ B (r ^ 2 / 4)) :=
                Real.sqrt_pos.mpr (by rw [canonGammaInput_eq_exp_H hθ_pos hB_pos (by positivity)]; exact Real.exp_pos _)
              cases pos with
              | true =>
                simp only [↓reduceIte]
                have hr2 : Real.exp (-(γ * sx ^ 2 / 4) * t + -(γ * sx ^ 2 / 8) * t ^ 2) * (1 + t) ^ (2 * k) =
                    Real.sqrt (canonGammaInput θ B (r ^ 2 / 4)) / Real.sqrt (canonGammaInput θ B (sx ^ 2 / 4)) := by
                  simpa [γ, k, t] using hrat.2.symm
                have hsq_r : Real.sqrt (canonGammaInput θ B (r ^ 2 / 4)) * Real.sqrt (canonGammaInput θ B (r ^ 2 / 4)) =
                    canonGammaInput θ B (r ^ 2 / 4) :=
                  Real.mul_self_sqrt (by unfold canonGammaInput gammaInputWeight gammaNormC; positivity)
                rw [hr2, mul_div_assoc', hsq_r]; ring
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hr1 : Real.exp (γ * sx ^ 2 / 4 * t + γ * sx ^ 2 / 8 * t ^ 2) * ((1 + t) ^ (2 * k))⁻¹ =
                    Real.sqrt (canonGammaInput θ B (sx ^ 2 / 4)) / Real.sqrt (canonGammaInput θ B (r ^ 2 / 4)) := by
                  simpa [γ, k, t] using hrat.1.symm
                rw [hr1, mul_div_cancel₀ _ hsχ_pos.ne']
            -- Also `phiCoeff pos a b k 0 = 1`:
            have hc0 : phiCoeff pos a b k 0 = 1 := by
              have hnb0 : ∀ n : ℕ, negBinomCoeff n 0 = 1 := fun n => by
                induction n with
                | zero => rfl
                | succ n ih => simp [negBinomCoeff, ih]
              unfold phiCoeff expQuadCoeff powBinomCoeff
              cases pos <;> simp [hnb0]
            have hpoly_eq : poly r = ∑ m ∈ Finset.range (M1 + 1), phiCoeff pos a b k m * t ^ m := by
              dsimp only [poly, t]
              have hsplit : Finset.range (M1 + 1) = insert 0 (Finset.Icc 1 M1) := by
                ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
              rw [hsplit, Finset.sum_insert (by simp), pow_zero, mul_one, hc0]
            have hdiff_eq : w_target u - sχ * poly r = sχ *
                ((Real.exp (a * t + b * t ^ 2) * if pos then (1 + t) ^ (2 * k) else ((1 + t) ^ (2 * k))⁻¹) -
                  ∑ m ∈ Finset.range (M1 + 1), phiCoeff pos a b k m * t ^ m) := by
              rw [hwt_eq, hpoly_eq]; ring
            have hg1 : gaussPdf (sx - r) ≤ 1 := by
              unfold gaussPdf
              have h1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
                rw [inv_le_one_iff₀]; right; exact Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
              have h2 : Real.exp (-((sx - r) ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (sx - r)])
              nlinarith [Real.exp_pos (-((sx - r) ^ 2) / 2)]
            -- Bound `sχ * 2 * exp(19k/2) * (10^{-3})^{M1 + 1} ≤ 3 / (260 B)`:
            have hcrush_tail : sχ * (2 * Real.exp ((19 / 2 : ℝ) * (k : ℝ)) * (2 * |t|) ^ (M1 + 1)) ≤ 3 / (260 * B) := by
              have h2t : 2 * |t| ≤ Real.exp (-(6 : ℝ)) := by
                have he6 : Real.exp 6 ≤ 1000 := by
                  have he : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
                  have h := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num : 6 ≠ 0)
                  rw [← Real.exp_nat_mul] at h; norm_num at h; linarith
                rw [Real.exp_neg]
                have hinv : (1 / 1000 : ℝ) ≤ (Real.exp 6)⁻¹ := by
                  rw [one_div]; exact (inv_le_inv₀ (by norm_num) (Real.exp_pos 6)).mpr he6
                linarith
              have hM1_ge : (19 / 2 : ℝ) * (k : ℝ) ≤ ((M1 + 1 : ℕ) : ℝ) := by
                have : 19 * k ≤ 2 * (M1 + 1) := by dsimp only [M1]; omega
                have hcast : (19 * k : ℝ) ≤ (2 * (M1 + 1) : ℝ) := by exact_mod_cast this
                push_cast at hcast ⊢; linarith
              have hk_ge : (1 / 2000 : ℝ) * B ^ (1 / 3 : ℝ) ≤ (k : ℝ) := by
                have h1 := Nat.sub_one_lt_floor ((1 / 1000 : ℝ) * B ^ (1 / 3 : ℝ))
                have hB13 : (10 : ℝ) ^ 8 ≤ B ^ (1 / 3 : ℝ) := by
                  have ha := Real.rpow_le_rpow (by positivity) hB (show (0 : ℝ) ≤ 1 / 3 by norm_num)
                  rw [← Real.rpow_natCast (10 : ℝ) 24, ← Real.rpow_mul (by norm_num)] at ha
                  norm_num at ha ⊢; exact ha
                dsimp only [k, gammaWeightK]; linarith
              have hlogB_le : Real.log (2 * 260 * B) ≤ 40 * (k : ℝ) := by
                have ha : Real.log (2 * 260 * B) = Real.log (2 * 260) + Real.log B := Real.log_mul (by norm_num) hB_pos.ne'
                have hb : Real.log (2 * 260) ≤ 520 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * 260 by norm_num)]
                have hc : 20 * Real.log B ≤ (5 / 100000 : ℝ) * B ^ (1 / 3 : ℝ) := twenty_log_le_small_rpow hB
                have hB13 : (100000000 : ℝ) ≤ B ^ (1 / 3 : ℝ) := by
                  have ha' := Real.rpow_le_rpow (by positivity) hB (show (0 : ℝ) ≤ 1 / 3 by norm_num)
                  rw [← Real.rpow_natCast (10 : ℝ) 24, ← Real.rpow_mul (by norm_num)] at ha'
                  norm_num at ha' ⊢; exact ha'
                linarith only [ha, hb, hc, hk_ge, hB13]
              calc sχ * (2 * Real.exp ((19 / 2 : ℝ) * (k : ℝ)) * (2 * |t|) ^ (M1 + 1))
                  ≤ Real.exp ((5 / 4 : ℝ) * (k : ℝ)) * (2 * Real.exp ((19 / 2 : ℝ) * (k : ℝ)) * (Real.exp (-(6 : ℝ))) ^ (M1 + 1)) := by
                    gcongr
                _ = 2 * Real.exp ((43 / 4 : ℝ) * (k : ℝ) - 6 * ((M1 + 1 : ℕ) : ℝ)) := by
                    rw [← Real.exp_nat_mul]; push_cast
                    rw [show Real.exp ((5 / 4 : ℝ) * (k : ℝ)) * (2 * Real.exp ((19 / 2 : ℝ) * (k : ℝ)) * Real.exp (((M1 : ℝ) + 1) * -(6 : ℝ))) =
                        2 * (Real.exp ((5 / 4 : ℝ) * (k : ℝ)) * (Real.exp ((19 / 2 : ℝ) * (k : ℝ)) * Real.exp (((M1 : ℝ) + 1) * -(6 : ℝ)))) by ring,
                      ← Real.exp_add, ← Real.exp_add]
                    congr 2; ring
                _ ≤ 2 * Real.exp (-Real.log (2 * 260 * B)) := by
                    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
                    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
                    calc (43 / 4 : ℝ) * (k : ℝ) - 6 * ((M1 + 1 : ℕ) : ℝ)
                        ≤ (43 / 4 : ℝ) * (k : ℝ) - 6 * ((19 / 2 : ℝ) * (k : ℝ)) := by linarith only [hM1_ge]
                      _ ≤ -(40 : ℝ) * (k : ℝ) := by linarith only [hk_nn]
                      _ ≤ -Real.log (2 * 260 * B) := by linarith only [hlogB_le]
                _ = 1 / (260 * B) := by
                    rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp [hB_pos.ne']
                _ ≤ 3 / (260 * B) := by gcongr; norm_num
            rw [hdiff_eq, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
              abs_of_nonneg (show 0 ≤ gaussPdf (sx - r) by unfold gaussPdf; positivity)]
            have hprod1 : sχ * |(Real.exp (a * t + b * t ^ 2) * if pos then (1 + t) ^ (2 * k) else ((1 + t) ^ (2 * k))⁻¹) -
                ∑ m ∈ Finset.range (M1 + 1), phiCoeff pos a b k m * t ^ m| * gaussPdf (sx - r) ≤
                sχ * (2 * Real.exp ((19 / 2 : ℝ) * (k : ℝ)) * (2 * |t|) ^ (M1 + 1)) := by
              calc sχ * |(Real.exp (a * t + b * t ^ 2) * if pos then (1 + t) ^ (2 * k) else ((1 + t) ^ (2 * k))⁻¹) -
                    ∑ m ∈ Finset.range (M1 + 1), phiCoeff pos a b k m * t ^ m| * gaussPdf (sx - r)
                  ≤ sχ * |(Real.exp (a * t + b * t ^ 2) * if pos then (1 + t) ^ (2 * k) else ((1 + t) ^ (2 * k))⁻¹) -
                      ∑ m ∈ Finset.range (M1 + 1), phiCoeff pos a b k m * t ^ m| * 1 :=
                    mul_le_mul_of_nonneg_left hg1 (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
                _ = sχ * |(Real.exp (a * t + b * t ^ 2) * if pos then (1 + t) ^ (2 * k) else ((1 + t) ^ (2 * k))⁻¹) -
                      ∑ m ∈ Finset.range (M1 + 1), phiCoeff pos a b k m * t ^ m| := mul_one _
                _ ≤ sχ * (2 * Real.exp ((19 / 2 : ℝ) * (k : ℝ)) * (2 * |t|) ^ (M1 + 1)) :=
                    mul_le_mul_of_nonneg_left htail (Real.sqrt_nonneg _)
            exact hprod1.trans hcrush_tail
          · push_neg at hnear
            exact hfar r (by rw [abs_of_nonneg hr0]; exact hr_le) hnear
        dsimp only [Δ]
        rw [show sx + r = sx - (-r) by ring]
        calc |(w_target u - sχ * poly r) * gaussPdf (sx - r) + (w_target u - sχ * poly (-r)) * gaussPdf (sx - (-r))|
            ≤ |(w_target u - sχ * poly r) * gaussPdf (sx - r)| + |(w_target u - sχ * poly (-r)) * gaussPdf (sx - (-r))| :=
              abs_add_le _ _
          _ ≤ 3 / (260 * B) + 3 / (260 * B) := add_le_add hterm1 hterm2
          _ = 6 / (260 * B) := by ring
      -- Rewrite `F sx - F0 sx - P sx = (1/2) * (∫ Δ dρ_B - ∫ Δ dv_A)` and apply `hΔ_bd`!
      have hrew : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], (∀ᵐ u ∂μ, 0 ≤ u ∧ u ≤ B) →
          ((if pos then (Real.sqrt (canonGammaInput θ B (sx ^ 2 / 4)))⁻¹ *
                evenGaussConvMeasure 1 (μ.withDensity (fun u => ENNReal.ofReal (canonGammaInput θ B u))) sx
            else Real.sqrt (canonGammaInput θ B (sx ^ 2 / 4)) * evenGaussConvMeasure 1 μ sx) -
            evenGaussConvMeasure 1 (μ.withDensity (fun u => ENNReal.ofReal (Real.sqrt (canonGammaInput θ B u)))) sx -
            ∑ m ∈ Finset.Icc 1 M1, (phiCoeff pos a b k m / sx ^ m) *
              evenHermiteConvMeasure m (μ.withDensity (fun u => ENNReal.ofReal (Real.sqrt (canonGammaInput θ B u)))) sx) =
          (1 / 2 : ℝ) * ∫ u : ℝ, Δ u ∂μ := by
        intro μ _ hae_B
        have hnn : ∀ᵐ u ∂μ, 0 ≤ u := hae_B.mono fun _ h => h.1
        have hmeas_g : Measurable (fun u : ℝ => gaussPdf (sx - rootCoord u) + gaussPdf (sx + rootCoord u)) := by
          unfold gaussPdf rootCoord; fun_prop
        have hmeas_χ : Measurable (canonGammaInput θ B) := measurable_canonGammaInput θ B
        have hint_half : ∀ m : ℕ, Integrable (fun u : ℝ => Real.sqrt (canonGammaInput θ B u) *
            ((rootCoord u - sx) ^ m * gaussPdf (sx - rootCoord u) +
             (-rootCoord u - sx) ^ m * gaussPdf (sx + rootCoord u))) μ := fun m => by
          obtain ⟨C, hC_nn, hC_bd⟩ := abs_pow_mul_gaussPdf_le m
          have hmeas_m : Measurable (fun u : ℝ => Real.sqrt (canonGammaInput θ B u) *
              ((rootCoord u - sx) ^ m * gaussPdf (sx - rootCoord u) +
               (-rootCoord u - sx) ^ m * gaussPdf (sx + rootCoord u))) := by
            unfold gaussPdf rootCoord; exact (hmeas_χ.sqrt).mul (by fun_prop)
          refine Integrable.of_bound hmeas_m.aestronglyMeasurable
            (Real.exp ((5 / 4 : ℝ) * (k : ℝ)) * (2 * C)) (hnn.mono fun u hu => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          have h1 : |(rootCoord u - sx) ^ m * gaussPdf (sx - rootCoord u)| ≤ C := by
            rw [abs_mul, abs_pow, abs_sub_comm, abs_of_nonneg (show 0 ≤ gaussPdf (sx - rootCoord u) by unfold gaussPdf; positivity)]
            exact (hC_bd _).trans (mul_le_of_le_one_right hC_nn (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (sx - rootCoord u)])))
          have h2 : |(-rootCoord u - sx) ^ m * gaussPdf (sx + rootCoord u)| ≤ C := by
            rw [abs_mul, abs_pow, show |-rootCoord u - sx| = |sx + rootCoord u| by
              rw [show -rootCoord u - sx = -(sx + rootCoord u) by ring, abs_neg],
              abs_of_nonneg (show 0 ≤ gaussPdf (sx + rootCoord u) by unfold gaussPdf; positivity)]
            exact (hC_bd _).trans (mul_le_of_le_one_right hC_nn (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (sx + rootCoord u)])))
          exact mul_le_mul (hsqrt_χ_ub hu) ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _) (Real.exp_pos _).le
        have hwd_m : ∀ m : ℕ, evenHermiteConvMeasure m (μ.withDensity (fun u => ENNReal.ofReal (Real.sqrt (canonGammaInput θ B u)))) sx =
            (1 / 2 : ℝ) * ∫ u : ℝ, Real.sqrt (canonGammaInput θ B u) *
              ((rootCoord u - sx) ^ m * gaussPdf (sx - rootCoord u) +
               (-rootCoord u - sx) ^ m * gaussPdf (sx + rootCoord u)) ∂μ := fun m => by
          unfold evenHermiteConvMeasure
          congr 1
          exact integral_withDensity_ofReal_mul (hmeas_χ.sqrt)
            (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _)
            (by unfold gaussPdf rootCoord; fun_prop)
        have hwd_0 : evenGaussConvMeasure 1 (μ.withDensity (fun u => ENNReal.ofReal (Real.sqrt (canonGammaInput θ B u)))) sx =
            (1 / 2 : ℝ) * ∫ u : ℝ, Real.sqrt (canonGammaInput θ B u) *
              (gaussPdf (sx - rootCoord u) + gaussPdf (sx + rootCoord u)) ∂μ := by
          rw [← evenHermiteConvMeasure_zero, hwd_m 0]; simp only [pow_zero, one_mul]
        have hwd_target : (if pos then (Real.sqrt (canonGammaInput θ B (sx ^ 2 / 4)))⁻¹ *
                evenGaussConvMeasure 1 (μ.withDensity (fun u => ENNReal.ofReal (canonGammaInput θ B u))) sx
            else Real.sqrt (canonGammaInput θ B (sx ^ 2 / 4)) * evenGaussConvMeasure 1 μ sx) =
            (1 / 2 : ℝ) * ∫ u : ℝ, w_target u * (gaussPdf (sx - rootCoord u) + gaussPdf (sx + rootCoord u)) ∂μ := by
          cases pos with
          | true =>
            simp only [↓reduceIte, w_target, evenGaussConvMeasure, one_mul]
            have hχ_nn_u : ∀ u : ℝ, 0 ≤ u → 0 ≤ canonGammaInput θ B u := fun u hu => by
              unfold canonGammaInput gammaInputWeight gammaNormC
              exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (pow_nonneg hu _)
            rw [integral_withDensity_ofReal_mul hmeas_χ (hnn.mono hχ_nn_u) hmeas_g,
              ← mul_assoc, mul_comm _ (1 / 2 : ℝ), mul_assoc, ← integral_const_mul]
            congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun u => by ring)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, w_target, evenGaussConvMeasure, one_mul]
            rw [← mul_assoc, mul_comm _ (1 / 2 : ℝ), mul_assoc, ← integral_const_mul]
        have hint_target : Integrable (fun u : ℝ => w_target u * (gaussPdf (sx - rootCoord u) + gaussPdf (sx + rootCoord u))) μ := by
          have hmeas_wt : Measurable w_target := by
            dsimp only [w_target]; split_ifs
            · exact measurable_const.mul hmeas_χ
            · exact measurable_const
          refine Integrable.of_bound (hmeas_wt.mul hmeas_g).aestronglyMeasurable
            (Real.exp (14 * (k : ℝ)) * 2) (hae_B.mono fun u hu => ?_)
          rw [Real.norm_eq_abs, abs_mul]
          have hw_nn : 0 ≤ w_target u := by
            dsimp only [w_target]; split_ifs
            · exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
                (by unfold canonGammaInput gammaInputWeight gammaNormC; exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (pow_nonneg hu.1 _))
            · exact Real.sqrt_nonneg _
          have hw_le : w_target u ≤ Real.exp (14 * (k : ℝ)) := by
            dsimp only [w_target]; split_ifs
            · calc (Real.sqrt (canonGammaInput θ B (sx ^ 2 / 4)))⁻¹ * canonGammaInput θ B u
                  ≤ Real.exp (11 * (k : ℝ)) * Real.exp ((5 / 2 : ℝ) * (k : ℝ)) :=
                    mul_le_mul hsqrt_sx_inv (hχ_ub hu.1)
                      (by unfold canonGammaInput gammaInputWeight gammaNormC; exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (pow_nonneg hu.1 _))
                      (Real.exp_pos _).le
                _ = Real.exp ((27 / 2 : ℝ) * (k : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
                _ ≤ Real.exp (14 * (k : ℝ)) := Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
            · exact (hsqrt_χ_ub (by positivity)).trans (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k]))
          have hg_le : ∀ t : ℝ, gaussPdf t ≤ 1 := fun t => by
            unfold gaussPdf
            have h1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
              rw [inv_le_one_iff₀]; right; exact Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
            have h2 : Real.exp (-(t ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
            nlinarith [Real.exp_pos (-(t ^ 2) / 2)]
          rw [abs_of_nonneg hw_nn, abs_of_nonneg (add_nonneg (by unfold gaussPdf; positivity) (by unfold gaussPdf; positivity))]
          exact mul_le_mul hw_le (by linarith [hg_le (sx - rootCoord u), hg_le (sx + rootCoord u)])
            (by unfold gaussPdf; positivity) (Real.exp_pos _).le
        rw [hwd_target, hwd_0]
        simp_rw [hwd_m]
        have hsum_int : ∀ S : Finset ℕ, Integrable (fun u : ℝ => ∑ m ∈ S, (phiCoeff pos a b k m / sx ^ m) *
              (Real.sqrt (canonGammaInput θ B u) *
                ((rootCoord u - sx) ^ m * gaussPdf (sx - rootCoord u) +
                 (-rootCoord u - sx) ^ m * gaussPdf (sx + rootCoord u)))) μ ∧
            ∫ u : ℝ, (∑ m ∈ S, (phiCoeff pos a b k m / sx ^ m) *
              (Real.sqrt (canonGammaInput θ B u) *
                ((rootCoord u - sx) ^ m * gaussPdf (sx - rootCoord u) +
                 (-rootCoord u - sx) ^ m * gaussPdf (sx + rootCoord u)))) ∂μ =
            ∑ m ∈ S, ∫ u : ℝ, (phiCoeff pos a b k m / sx ^ m) *
              (Real.sqrt (canonGammaInput θ B u) *
                ((rootCoord u - sx) ^ m * gaussPdf (sx - rootCoord u) +
                 (-rootCoord u - sx) ^ m * gaussPdf (sx + rootCoord u))) ∂μ := fun S => by
          classical
          induction S using Finset.induction_on with
          | empty => simp [integrable_zero]
          | @insert m s hms ih =>
            simp_rw [Finset.sum_insert hms]
            have hm_int := (hint_half m).const_mul (phiCoeff pos a b k m / sx ^ m)
            exact ⟨hm_int.add ih.1, by rw [integral_add hm_int ih.1, ih.2]⟩
        have hsum_pull : ∑ m ∈ Finset.Icc 1 M1, (phiCoeff pos a b k m / sx ^ m) *
              ((1 / 2 : ℝ) * ∫ u : ℝ, Real.sqrt (canonGammaInput θ B u) *
                ((rootCoord u - sx) ^ m * gaussPdf (sx - rootCoord u) +
                 (-rootCoord u - sx) ^ m * gaussPdf (sx + rootCoord u)) ∂μ) =
            (1 / 2 : ℝ) * ∫ u : ℝ, ∑ m ∈ Finset.Icc 1 M1, (phiCoeff pos a b k m / sx ^ m) *
              (Real.sqrt (canonGammaInput θ B u) *
                ((rootCoord u - sx) ^ m * gaussPdf (sx - rootCoord u) +
                 (-rootCoord u - sx) ^ m * gaussPdf (sx + rootCoord u))) ∂μ := by
          rw [(hsum_int (Finset.Icc 1 M1)).2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by rw [integral_const_mul]; ring
        have hsub12 : Integrable (fun u : ℝ => w_target u * (gaussPdf (sx - rootCoord u) + gaussPdf (sx + rootCoord u)) -
            Real.sqrt (canonGammaInput θ B u) * (gaussPdf (sx - rootCoord u) + gaussPdf (sx + rootCoord u))) μ :=
          hint_target.sub (by simpa only [pow_zero, one_mul] using hint_half 0)
        rw [hsum_pull, ← mul_sub, ← mul_sub,
          ← integral_sub hint_target (by simpa only [pow_zero, one_mul] using hint_half 0),
          ← integral_sub hsub12 (hsum_int (Finset.Icc 1 M1)).1]
        congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        dsimp only [Δ, poly]
        have hsum_u : ∑ m ∈ Finset.Icc 1 M1, (phiCoeff pos a b k m / sx ^ m) *
              (Real.sqrt (canonGammaInput θ B u) *
                ((rootCoord u - sx) ^ m * gaussPdf (sx - rootCoord u) +
                 (-rootCoord u - sx) ^ m * gaussPdf (sx + rootCoord u))) =
            Real.sqrt (canonGammaInput θ B u) *
              ((∑ m ∈ Finset.Icc 1 M1, phiCoeff pos a b k m * ((rootCoord u - sx) / sx) ^ m) * gaussPdf (sx - rootCoord u) +
               (∑ m ∈ Finset.Icc 1 M1, phiCoeff pos a b k m * ((-rootCoord u - sx) / sx) ^ m) * gaussPdf (sx + rootCoord u)) := by
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [div_pow, div_pow]; ring
        rw [hsum_u]; ring
      have hrew1 := hrew (rhoBulk hρ lam₀ B) hae_leB1
      have hrew2 := hrew opt.rescaledInput hae_leB2
      have hE_diff : F sx - F0 sx - P sx = (1 / 2 : ℝ) * (∫ u : ℝ, Δ u ∂(rhoBulk hρ lam₀ B) - ∫ u : ℝ, Δ u ∂opt.rescaledInput) := by
        have hsub : (F sx - F0 sx - P sx) =
            ((if pos then (Real.sqrt (canonGammaInput θ B (sx ^ 2 / 4)))⁻¹ * evenGaussConvMeasure 1 (rhoBulkFull hρ lam₀ B θ) sx
              else Real.sqrt (canonGammaInput θ B (sx ^ 2 / 4)) * evenGaussConvMeasure 1 (rhoBulk hρ lam₀ B) sx) -
              evenGaussConvMeasure 1 (rhoBulkHalf hρ lam₀ B θ) sx -
              ∑ m ∈ Finset.Icc 1 M1, (phiCoeff pos a b k m / sx ^ m) * evenHermiteConvMeasure m (rhoBulkHalf hρ lam₀ B θ) sx) -
            ((if pos then (Real.sqrt (canonGammaInput θ B (sx ^ 2 / 4)))⁻¹ * evenGaussConvMeasure 1 (rescaledInputFull opt θ) sx
              else Real.sqrt (canonGammaInput θ B (sx ^ 2 / 4)) * evenGaussConvMeasure 1 opt.rescaledInput sx) -
              evenGaussConvMeasure 1 (rescaledInputHalf opt θ) sx -
              ∑ m ∈ Finset.Icc 1 M1, (phiCoeff pos a b k m / sx ^ m) * evenHermiteConvMeasure m (rescaledInputHalf opt θ) sx) := by
          dsimp only [F, Fm, Fp, F0, P, cTerm, G, a, b]
          rw [abs_of_pos hsx_pos]
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          split_ifs <;> ring
        rw [hsub]
        unfold rhoBulkFull rescaledInputFull rhoBulkHalf rescaledInputHalf
        rw [hrew1, hrew2]; ring
      rw [hE_diff]
      have hmeas_Δ : Measurable Δ := by
        dsimp only [Δ, w_target, poly]; unfold gaussPdf rootCoord
        have hχm := measurable_canonGammaInput θ B
        have hpm : Measurable (fun u : ℝ => 1 + ∑ m ∈ Finset.Icc 1 M1, phiCoeff pos a b k m * ((2 * Real.sqrt u - sx) / sx) ^ m) :=
          (continuous_const.add (continuous_sum_finset (Finset.Icc 1 M1) fun m _ => by fun_prop)).measurable
        have hpm' : Measurable (fun u : ℝ => 1 + ∑ m ∈ Finset.Icc 1 M1, phiCoeff pos a b k m * ((-(2 * Real.sqrt u) - sx) / sx) ^ m) :=
          (continuous_const.add (continuous_sum_finset (Finset.Icc 1 M1) fun m _ => by fun_prop)).measurable
        have hwtm : Measurable (fun u : ℝ => if pos then (Real.sqrt (canonGammaInput θ B (sx ^ 2 / 4)))⁻¹ * canonGammaInput θ B u
            else Real.sqrt (canonGammaInput θ B (sx ^ 2 / 4))) := by
          cases pos with
          | true => simp only [↓reduceIte]; exact measurable_const.mul hχm
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact measurable_const
        exact ((hwtm.sub (hχm.sqrt.mul hpm)).mul (by fun_prop)).add ((hwtm.sub (hχm.sqrt.mul hpm')).mul (by fun_prop))
      have hint_Δ : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], (∀ᵐ u ∂μ, 0 ≤ u ∧ u ≤ B) →
          |∫ u : ℝ, Δ u ∂μ| ≤ (6 / (260 * B)) * (μ univ).toReal := fun μ _ hae_B => by
        have hint : Integrable (fun u => |Δ u|) μ :=
          Integrable.of_bound hmeas_Δ.norm.aestronglyMeasurable (6 / (260 * B))
            (hae_B.mono fun u hu => by rw [Real.norm_eq_abs, abs_abs]; exact hΔ_bd u hu.1 hu.2)
        calc |∫ u : ℝ, Δ u ∂μ| ≤ ∫ u : ℝ, |Δ u| ∂μ := abs_integral_le_integral_abs
          _ ≤ ∫ _u : ℝ, (6 / (260 * B)) ∂μ := integral_mono_ae hint (integrable_const _) (hae_B.mono fun u hu => hΔ_bd u hu.1 hu.2)
          _ = (6 / (260 * B)) * (μ univ).toReal := by rw [integral_const, Measure.real_def, smul_eq_mul, mul_comm]
      have h1 := hint_Δ (rhoBulk hρ lam₀ B) hae_leB1
      have h2 := hint_Δ opt.rescaledInput hae_leB2
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      calc (1 / 2 : ℝ) * |∫ u, Δ u ∂(rhoBulk hρ lam₀ B) - ∫ u, Δ u ∂opt.rescaledInput|
          ≤ (1 / 2 : ℝ) * (|∫ u, Δ u ∂(rhoBulk hρ lam₀ B)| + |∫ u, Δ u ∂opt.rescaledInput|) := by
            gcongr; exact abs_sub _ _
        _ ≤ (1 / 2 : ℝ) * ((6 / (260 * B)) * ((rhoBulk hρ lam₀ B univ).toReal + (opt.rescaledInput univ).toReal)) := by linarith
        _ ≤ (1 / 2 : ℝ) * ((6 / (260 * B)) * (260 * B)) := by gcongr
        _ = 3 := by field_simp [hB_pos.ne']; ring
    -- Step C: Combine `L²(I)` bounds for `cTerm m` (`1 ≤ m ≤ M1`) and `E` via `sqrt_integral_sum_sq_le`!
    -- Measure of `I`: `volume I ≤ 5 √B`
    have hI_meas : MeasurableSet I :=
      (measurableSet_le measurable_const continuous_abs.measurable).inter (measurableSet_le continuous_abs.measurable measurable_const)
    have hI_sub : I ⊆ Icc (-(12 / 5 : ℝ) * Real.sqrt B) ((12 / 5 : ℝ) * Real.sqrt B) := fun x hx => by
      have := abs_le.mp hx.2; exact ⟨by linarith, by linarith⟩
    have hI_vol : (volume I).toReal ≤ 5 * Real.sqrt B := by
      have h1 : volume I ≤ volume (Icc (-(12 / 5 : ℝ) * Real.sqrt B) ((12 / 5 : ℝ) * Real.sqrt B)) :=
        measure_mono hI_sub
      rw [Real.volume_Icc] at h1
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne h1
      rw [ENNReal.toReal_ofReal (by linarith [Real.sqrt_nonneg B])] at h2
      linarith [Real.sqrt_nonneg B]
    have hI_fin : volume I ≠ ⊤ :=
      ((measure_mono hI_sub).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
    haveI : IsFiniteMeasure (volume.restrict I) := by
      constructor; rw [Measure.restrict_apply_univ]
      exact (measure_mono hI_sub).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    -- Bound `‖cTerm m‖_{L²(I)}` for each `m ∈ Icc 1 M1`:
    have hcTerm_int : ∀ m ∈ Finset.Icc 1 M1, IntegrableOn (fun x => cTerm m x ^ 2) I volume := fun m hm => by
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm2 : 2 * m ≤ 19 * k := by have := (Finset.mem_Icc.mp hm).2; dsimp only [M1] at this; omega
      have hpl := evenHermiteConvDiff_l2_eq_plancherel m (rhoBulkHalf hρ lam₀ B θ) (rescaledInputHalf opt θ)
      -- `cTerm m x ^ 2 ≤ C_m^2 * G m |x| ^ 2` on `I`!
      set C_m : ℝ := Real.exp 1 * (m : ℝ) * (19 * (k : ℝ)) ^ m / ((m.factorial : ℝ) * ((1 / 5 : ℝ) * Real.sqrt B) ^ m)
      have hG_even : ∀ x : ℝ, G m |x| ^ 2 = G m x ^ 2 := fun x => by
        rcases le_or_gt 0 x with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h]
          have hev : ∀ μ : Measure ℝ, evenHermiteConvMeasure m μ (-x) = (-1 : ℝ) ^ m * evenHermiteConvMeasure m μ x := fun μ => by
            unfold evenHermiteConvMeasure; rw [← mul_assoc, mul_comm ((-1 : ℝ) ^ m), mul_assoc]
            congr 1; rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
            have h1 : gaussPdf (-x - rootCoord u) = gaussPdf (x + rootCoord u) := by unfold gaussPdf; congr 2; ring
            have h2 : gaussPdf (-x + rootCoord u) = gaussPdf (x - rootCoord u) := by unfold gaussPdf; congr 2; ring
            have hp1 : (rootCoord u - -x) ^ m = (-1 : ℝ) ^ m * (-rootCoord u - x) ^ m := by
              rw [← mul_pow]; congr 1; ring
            have hp2 : (-rootCoord u - -x) ^ m = (-1 : ℝ) ^ m * (rootCoord u - x) ^ m := by
              rw [← mul_pow]; congr 1; ring
            dsimp only; rw [h1, h2, hp1, hp2]; ring
          dsimp only [G]; rw [hev, hev, ← mul_sub, mul_pow, ← pow_mul, mul_comm m 2, pow_mul, neg_one_sq, one_pow, one_mul]
      have hG_cont : Continuous (fun x : ℝ => G m |x|) :=
        ((continuous_evenHermiteConvMeasure m (rhoBulkHalf hρ lam₀ B θ)).sub
          (continuous_evenHermiteConvMeasure m (rescaledInputHalf opt θ))).comp continuous_abs
      have hphi_cont : Continuous (fun x : ℝ => phiCoeff pos
          (if pos then -(γ * |x| ^ 2 / 4) else γ * |x| ^ 2 / 4)
          (if pos then -(γ * |x| ^ 2 / 8) else γ * |x| ^ 2 / 8) k m) := by
        unfold phiCoeff expQuadCoeff
        refine continuous_sum_finset _ fun r _ => (continuous_sum_finset _ fun l _ => ?_).mul continuous_const
        cases pos <;> simp <;> fun_prop
      have hcTerm_contOn : ContinuousOn (fun x => cTerm m x) I := by
        dsimp only [cTerm]
        refine (hphi_cont.continuousOn.div (continuous_abs.pow m).continuousOn fun x hx => ?_).mul hG_cont.continuousOn
        have hpos : 0 < |x| := lt_of_lt_of_le (by positivity) hx.1
        exact pow_ne_zero m hpos.ne'
      have hcTerm_sq_le : ∀ x ∈ I, cTerm m x ^ 2 ≤ C_m ^ 2 * G m x ^ 2 := fun x hx => by
        dsimp only [cTerm]
        have habx := hab_I x hx
        have hcf := abs_phiCoeff_mul_factorial_le pos habx.1 habx.2 hm1 hm2
        have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
        have hdiv_le : |phiCoeff pos (if pos then -(γ * |x| ^ 2 / 4) else γ * |x| ^ 2 / 4)
            (if pos then -(γ * |x| ^ 2 / 8) else γ * |x| ^ 2 / 8) k m / |x| ^ m| ≤ C_m := by
          rw [abs_div, abs_pow, abs_abs]
          have h1 : |phiCoeff pos _ _ k m| ≤ Real.exp 1 * (m : ℝ) * (19 * (k : ℝ)) ^ m / (m.factorial : ℝ) :=
            (le_div_iff₀ hfac_pos).mpr hcf
          have h2 : ((1 / 5 : ℝ) * Real.sqrt B) ^ m ≤ |x| ^ m :=
            pow_le_pow_left₀ (by positivity) hx.1 m
          calc |phiCoeff pos _ _ k m| / |x| ^ m
              ≤ (Real.exp 1 * (m : ℝ) * (19 * (k : ℝ)) ^ m / (m.factorial : ℝ)) / ((1 / 5 : ℝ) * Real.sqrt B) ^ m :=
                div_le_div₀ (by positivity) h1 (by positivity) h2
            _ = C_m := by dsimp only [C_m]; rw [div_div]
        rw [mul_pow, hG_even x]
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hdiv_le 2
        rw [sq_abs] at hsq
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      exact ((hpl.1.const_mul (C_m ^ 2)).integrableOn).mono'
        ((hcTerm_contOn.pow 2).aestronglyMeasurable hI_meas)
        ((ae_restrict_iff' hI_meas).mpr (Filter.Eventually.of_forall fun x hx => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hcTerm_sq_le x hx))
    -- Continuity and `L²(I)` integrability of `E`:
    have hE_contOn : ContinuousOn E I := by
      have hF_contOn : ContinuousOn F I := by
        dsimp only [F, Fm, Fp]
        have hχ_cont : Continuous (fun x : ℝ => Real.sqrt (canonGammaInput θ B (x ^ 2 / 4))) := by
          unfold canonGammaInput gammaInputWeight; fun_prop
        have hg_cont : Continuous (fun x : ℝ => evenGaussConvMeasure 1 (rhoBulk hρ lam₀ B) x -
            evenGaussConvMeasure 1 opt.rescaledInput x) :=
          (continuous_evenGaussConvMeasure_one _).sub (continuous_evenGaussConvMeasure_one _)
        have hgf_cont : Continuous (fun x : ℝ => evenGaussConvMeasure 1 (rhoBulkFull hρ lam₀ B θ) x -
            evenGaussConvMeasure 1 (rescaledInputFull opt θ) x) :=
          (continuous_evenGaussConvMeasure_one _).sub (continuous_evenGaussConvMeasure_one _)
        split_ifs
        · refine (hχ_cont.continuousOn.inv₀ fun x hx => ?_).mul hgf_cont.continuousOn
          have hx_pos : 0 < x ^ 2 / 4 := by
            have : (0 : ℝ) < |x| := lt_of_lt_of_le (by positivity) hx.1
            have : 0 < x ^ 2 := by rw [← sq_abs]; positivity
            positivity
          exact (Real.sqrt_pos.mpr (by rw [canonGammaInput_eq_exp_H hθ_pos hB_pos hx_pos]; exact Real.exp_pos _)).ne'
        · exact (hχ_cont.mul hg_cont).continuousOn
      have hF0_cont : Continuous F0 :=
        (continuous_evenGaussConvMeasure_one _).sub (continuous_evenGaussConvMeasure_one _)
      have hP_contOn : ContinuousOn P I := by
        refine continuousOn_sum_finset _ fun m _ => ?_
        dsimp only [cTerm]
        have hG_cont : Continuous (fun x : ℝ => G m |x|) :=
          ((continuous_evenHermiteConvMeasure m (rhoBulkHalf hρ lam₀ B θ)).sub
            (continuous_evenHermiteConvMeasure m (rescaledInputHalf opt θ))).comp continuous_abs
        have hphi_cont : Continuous (fun x : ℝ => phiCoeff pos
            (if pos then -(γ * |x| ^ 2 / 4) else γ * |x| ^ 2 / 4)
            (if pos then -(γ * |x| ^ 2 / 8) else γ * |x| ^ 2 / 8) k m) := by
          unfold phiCoeff expQuadCoeff
          refine continuous_sum_finset _ fun r _ => (continuous_sum_finset _ fun l _ => ?_).mul continuous_const
          cases pos <;> simp <;> fun_prop
        refine (hphi_cont.continuousOn.div (continuous_abs.pow m).continuousOn fun x hx => ?_).mul hG_cont.continuousOn
        exact pow_ne_zero m (lt_of_lt_of_le (by positivity) hx.1).ne'
      exact (hF_contOn.sub hF0_cont.continuousOn).sub hP_contOn
    have hE_int : IntegrableOn (fun x => E x ^ 2) I volume := by
      refine (integrableOn_const (C := (9 : ℝ)) (hs := hI_fin)).mono'
        ((hE_contOn.pow 2).aestronglyMeasurable hI_meas)
        ((ae_restrict_iff' hI_meas).mpr (Filter.Eventually.of_forall fun x hx => ?_))
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 := hE_bd x hx
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at h2; linarith
    -- Index all `M1 + 1` terms (`0` = `E`, `m ∈ Icc 1 M1` = `cTerm m`) on `Finset.range (M1 + 1)`:
    let term : ℕ → ℝ → ℝ := fun m x => if m = 0 then E x else cTerm m x
    have hsum_eq : ∀ x : ℝ, F x - F0 x = ∑ m ∈ Finset.range (M1 + 1), term m x := fun x => by
      have hsplit : Finset.range (M1 + 1) = insert 0 (Finset.Icc 1 M1) := by
        ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hrest : ∑ m ∈ Finset.Icc 1 M1, term m x = P x := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hne : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
        simp [term, hne]
      simp only [term, ↓reduceIte, hrest]; dsimp only [E]; ring
    have hterm_int : ∀ m ∈ Finset.range (M1 + 1), IntegrableOn (fun x => term m x ^ 2) I volume := by
      intro m hm
      by_cases hm0 : m = 0
      · subst hm0; simpa [term] using hE_int
      · have hmem : m ∈ Finset.Icc 1 M1 := Finset.mem_Icc.mpr ⟨by omega, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)⟩
        simpa [term, hm0] using hcTerm_int m hmem
    have hcross_int : ∀ i ∈ Finset.range (M1 + 1), ∀ j ∈ Finset.range (M1 + 1),
        IntegrableOn (fun x => term i x * term j x) I volume := fun i hi j hj => by
      have hmeas_ij : AEStronglyMeasurable (fun x => term i x * term j x) (volume.restrict I) := by
        have hm1 : AEStronglyMeasurable (term i) (volume.restrict I) := by
          by_cases h0 : i = 0
          · subst h0; exact hE_contOn.aestronglyMeasurable hI_meas
          · simp only [term, h0, ↓reduceIte]
            have hG_cont : Continuous (fun x : ℝ => G i |x|) :=
              ((continuous_evenHermiteConvMeasure i (rhoBulkHalf hρ lam₀ B θ)).sub
                (continuous_evenHermiteConvMeasure i (rescaledInputHalf opt θ))).comp continuous_abs
            have hphi_cont : Continuous (fun x : ℝ => phiCoeff pos
                (if pos then -(γ * |x| ^ 2 / 4) else γ * |x| ^ 2 / 4)
                (if pos then -(γ * |x| ^ 2 / 8) else γ * |x| ^ 2 / 8) k i) := by
              unfold phiCoeff expQuadCoeff
              refine continuous_sum_finset _ fun r _ => (continuous_sum_finset _ fun l _ => ?_).mul continuous_const
              cases pos <;> simp <;> fun_prop
            exact (((hphi_cont.continuousOn (s := I)).div (continuous_abs.pow i).continuousOn fun x hx =>
              pow_ne_zero i (lt_of_lt_of_le (by positivity) hx.1).ne').mul hG_cont.continuousOn).aestronglyMeasurable hI_meas
        have hm2 : AEStronglyMeasurable (term j) (volume.restrict I) := by
          by_cases h0 : j = 0
          · subst h0; exact hE_contOn.aestronglyMeasurable hI_meas
          · simp only [term, h0, ↓reduceIte]
            have hG_cont : Continuous (fun x : ℝ => G j |x|) :=
              ((continuous_evenHermiteConvMeasure j (rhoBulkHalf hρ lam₀ B θ)).sub
                (continuous_evenHermiteConvMeasure j (rescaledInputHalf opt θ))).comp continuous_abs
            have hphi_cont : Continuous (fun x : ℝ => phiCoeff pos
                (if pos then -(γ * |x| ^ 2 / 4) else γ * |x| ^ 2 / 4)
                (if pos then -(γ * |x| ^ 2 / 8) else γ * |x| ^ 2 / 8) k j) := by
              unfold phiCoeff expQuadCoeff
              refine continuous_sum_finset _ fun r _ => (continuous_sum_finset _ fun l _ => ?_).mul continuous_const
              cases pos <;> simp <;> fun_prop
            exact (((hphi_cont.continuousOn (s := I)).div (continuous_abs.pow j).continuousOn fun x hx =>
              pow_ne_zero j (lt_of_lt_of_le (by positivity) hx.1).ne').mul hG_cont.continuousOn).aestronglyMeasurable hI_meas
        exact hm1.mul hm2
      refine ((hterm_int i hi).add (hterm_int j hj)).mono' hmeas_ij (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs]
      have h1 : |term i x * term j x| ≤ term i x ^ 2 + term j x ^ 2 := by
        rw [abs_mul]; nlinarith [sq_nonneg (|term i x| - |term j x|), sq_abs (term i x), sq_abs (term j x)]
      exact h1
    have hdiff_int : IntegrableOn (fun x => (F x - F0 x) ^ 2) I volume := by
      simp_rw [hsum_eq]
      have hexp : ∀ x : ℝ, (∑ m ∈ Finset.range (M1 + 1), term m x) ^ 2 =
          ∑ i ∈ Finset.range (M1 + 1), ∑ j ∈ Finset.range (M1 + 1), term i x * term j x := fun x => by
        rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      simp_rw [hexp]
      exact integrableOn_sum_finset _ fun i hi => integrableOn_sum_finset _ fun j hj => hcross_int i hi j hj
    refine ⟨hdiff_int, ?_⟩
    simp_rw [hsum_eq]
    have htri := sqrt_integral_sum_sq_le (Finset.range (M1 + 1)) hterm_int hcross_int
    have hsplit : Finset.range (M1 + 1) = insert 0 (Finset.Icc 1 M1) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)] at htri
    -- Bound the `m = 0` term (`‖E‖_{L²(I)} ≤ 7 * B^(1/4)`):
    have hE_norm : Real.sqrt (∫ x in I, term 0 x ^ 2) ≤ 7 * B ^ (1 / 4 : ℝ) := by
      simp only [term, ↓reduceIte]
      have hint_le : ∫ x in I, E x ^ 2 ≤ 9 * (5 * Real.sqrt B) := by
        calc ∫ x in I, E x ^ 2 ≤ ∫ _x in I, (9 : ℝ) :=
              integral_mono_ae hE_int (integrableOn_const (hs := hI_fin))
                ((ae_restrict_iff' hI_meas).mpr (Filter.Eventually.of_forall fun x hx => by
                  dsimp only
                  have h1 := pow_le_pow_left₀ (abs_nonneg _) (hE_bd x hx) 2
                  rw [sq_abs] at h1; linarith))
          _ = 9 * (volume I).toReal := by rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
          _ ≤ 9 * (5 * Real.sqrt B) := mul_le_mul_of_nonneg_left hI_vol (by norm_num)
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hsq : (7 * B ^ (1 / 4 : ℝ)) ^ 2 = 49 * Real.sqrt B := by
        rw [mul_pow, ← Real.rpow_natCast (B ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hB_pos.le, Real.sqrt_eq_rpow]
        norm_num
      rw [hsq]; linarith [Real.sqrt_nonneg B]
    -- Bound the `1 ≤ m ≤ M1` sum via `evenHermiteConvDiff_l2_bound` + `cauchy_hermite_margin_certified`:
    set q_rat : ℝ := 19 * (k : ℝ) * Ω / ((1 / 5 : ℝ) * Real.sqrt B)
    have hq_nn : 0 ≤ q_rat := by dsimp only [q_rat]; positivity
    have hq_le : q_rat ≤ 5 / 1000 := q_rat_le_five_thousandths hB
    have hsum_terms : ∑ m ∈ Finset.Icc 1 M1, Real.sqrt (∫ x in I, term m x ^ 2) ≤
        (5 / 100 : ℝ) * F0_norm + 1 := by
      have hterm_le : ∀ m ∈ Finset.Icc 1 M1,
          Real.sqrt (∫ x in I, term m x ^ 2) ≤ Real.exp 1 * (m : ℝ) * q_rat ^ m * (3 * F0_norm + 1) := by
        intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hm2 : 2 * m ≤ 19 * k := by have := (Finset.mem_Icc.mp hm).2; dsimp only [M1] at this; omega
        have hm0 : m ≠ 0 := by omega
        simp only [term, hm0, ↓reduceIte]
        set C_m : ℝ := Real.exp 1 * (m : ℝ) * (19 * (k : ℝ)) ^ m / ((m.factorial : ℝ) * ((1 / 5 : ℝ) * Real.sqrt B) ^ m)
        have hCm_nn : 0 ≤ C_m := by dsimp only [C_m]; positivity
        have hpl := evenHermiteConvDiff_l2_eq_plancherel m (rhoBulkHalf hρ lam₀ B θ) (rescaledInputHalf opt θ)
        have hbd := evenHermiteConvDiff_l2_bound m hB9 (rhoBulkHalf hρ lam₀ B θ) (rescaledInputHalf opt θ) hM_half
        have hG_even : ∀ x : ℝ, G m |x| ^ 2 = G m x ^ 2 := fun x => by
          rcases le_or_gt 0 x with h | h
          · rw [abs_of_nonneg h]
          · rw [abs_of_neg h]
            have hev : ∀ μ : Measure ℝ, evenHermiteConvMeasure m μ (-x) = (-1 : ℝ) ^ m * evenHermiteConvMeasure m μ x := fun μ => by
              unfold evenHermiteConvMeasure; rw [← mul_assoc, mul_comm ((-1 : ℝ) ^ m), mul_assoc]
              congr 1; rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
              have h1 : gaussPdf (-x - rootCoord u) = gaussPdf (x + rootCoord u) := by unfold gaussPdf; congr 2; ring
              have h2 : gaussPdf (-x + rootCoord u) = gaussPdf (x - rootCoord u) := by unfold gaussPdf; congr 2; ring
              have hp1 : (rootCoord u - -x) ^ m = (-1 : ℝ) ^ m * (-rootCoord u - x) ^ m := by rw [← mul_pow]; congr 1; ring
              have hp2 : (-rootCoord u - -x) ^ m = (-1 : ℝ) ^ m * (rootCoord u - x) ^ m := by rw [← mul_pow]; congr 1; ring
              dsimp only; rw [h1, h2, hp1, hp2]; ring
            dsimp only [G]; rw [hev, hev, ← mul_sub, mul_pow, ← pow_mul, mul_comm m 2, pow_mul, neg_one_sq, one_pow, one_mul]
        have hint_le : ∫ x in I, cTerm m x ^ 2 ≤ C_m ^ 2 * ∫ x : ℝ, G m x ^ 2 := by
          calc ∫ x in I, cTerm m x ^ 2
              ≤ ∫ x in I, C_m ^ 2 * G m x ^ 2 := by
                refine integral_mono_ae (hcTerm_int m hm) ((hpl.1.const_mul (C_m ^ 2)).integrableOn)
                  ((ae_restrict_iff' hI_meas).mpr (Filter.Eventually.of_forall fun x hx => ?_))
                dsimp only [cTerm]
                have habx := hab_I x hx
                have hcf := abs_phiCoeff_mul_factorial_le pos habx.1 habx.2 hm1 hm2
                have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
                have hdiv_le : |phiCoeff pos (if pos then -(γ * |x| ^ 2 / 4) else γ * |x| ^ 2 / 4)
                    (if pos then -(γ * |x| ^ 2 / 8) else γ * |x| ^ 2 / 8) k m / |x| ^ m| ≤ C_m := by
                  rw [abs_div, abs_pow, abs_abs]
                  have h1 : |phiCoeff pos _ _ k m| ≤ Real.exp 1 * (m : ℝ) * (19 * (k : ℝ)) ^ m / (m.factorial : ℝ) :=
                    (le_div_iff₀ hfac_pos).mpr hcf
                  have h2 : ((1 / 5 : ℝ) * Real.sqrt B) ^ m ≤ |x| ^ m := pow_le_pow_left₀ (by positivity) hx.1 m
                  calc |phiCoeff pos _ _ k m| / |x| ^ m
                      ≤ (Real.exp 1 * (m : ℝ) * (19 * (k : ℝ)) ^ m / (m.factorial : ℝ)) / ((1 / 5 : ℝ) * Real.sqrt B) ^ m :=
                        div_le_div₀ (by positivity) h1 (by positivity) h2
                    _ = C_m := by dsimp only [C_m]; rw [div_div]
                rw [mul_pow, hG_even x]
                have hsq := pow_le_pow_left₀ (abs_nonneg _) hdiv_le 2
                rw [sq_abs] at hsq
                exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
            _ = C_m ^ 2 * ∫ x in I, G m x ^ 2 := integral_const_mul _ _
            _ ≤ C_m ^ 2 * ∫ x : ℝ, G m x ^ 2 :=
                mul_le_mul_of_nonneg_left (setIntegral_le_integral hpl.1 (Filter.Eventually.of_forall fun _ => sq_nonneg _)) (sq_nonneg _)
        have hF0_sq : F0_norm ^ 2 = ∫ x : ℝ, F0 x ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
        have h9_le : 9 * (∫ x : ℝ, F0 x ^ 2) + 1 ≤ (3 * F0_norm + 1) ^ 2 := by
          rw [← hF0_sq]; nlinarith [Real.sqrt_nonneg (∫ x : ℝ, F0 x ^ 2)]
        have hCm_mul : C_m * ((m.factorial : ℝ) * Ω ^ m) = Real.exp 1 * (m : ℝ) * q_rat ^ m := by
          dsimp only [C_m, q_rat]
          have hfac_ne : (m.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos m)).ne'
          have hrt_ne : ((1 / 5 : ℝ) * Real.sqrt B) ^ m ≠ 0 := by positivity
          rw [div_pow, mul_pow, mul_pow]
          field_simp; rw [mul_pow, mul_pow]
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        calc ∫ x in I, cTerm m x ^ 2 ≤ C_m ^ 2 * ∫ x : ℝ, G m x ^ 2 := hint_le
          _ ≤ C_m ^ 2 * (((m.factorial : ℝ) * Ω ^ m) ^ 2 * (9 * (∫ x : ℝ, F0 x ^ 2) + 1)) :=
              mul_le_mul_of_nonneg_left hbd (sq_nonneg _)
          _ ≤ C_m ^ 2 * (((m.factorial : ℝ) * Ω ^ m) ^ 2 * (3 * F0_norm + 1) ^ 2) := by gcongr
          _ = (C_m * ((m.factorial : ℝ) * Ω ^ m) * (3 * F0_norm + 1)) ^ 2 := by ring
          _ = (Real.exp 1 * (m : ℝ) * q_rat ^ m * (3 * F0_norm + 1)) ^ 2 := by rw [hCm_mul]
      have hgeom := sum_mul_pow_le_div_sq hq_nn (by linarith) M1
      have hmono_q : q_rat / (1 - q_rat) ^ 2 ≤ (5 / 1000 : ℝ) / (1 - 5 / 1000 : ℝ) ^ 2 :=
        div_le_div₀ (by norm_num) hq_le (by norm_num) (pow_le_pow_left₀ (by linarith) (by linarith) 2)
      have hcert := cauchy_hermite_margin_certified.1
      have h3e : 3 * Real.exp 1 * (q_rat / (1 - q_rat) ^ 2) ≤ 5 / 100 := by
        have h1 : 3 * Real.exp 1 * (q_rat / (1 - q_rat) ^ 2) ≤
            3 * Real.exp 1 * ((5 / 1000 : ℝ) / (1 - 5 / 1000 : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hmono_q (by positivity)
        have h2 : 3 * Real.exp 1 * ((5 / 1000 : ℝ) / (1 - 5 / 1000 : ℝ) ^ 2) =
            3 * Real.exp 1 * (5 / 1000 : ℝ) / (1 - 5 / 1000 : ℝ) ^ 2 := by ring
        linarith
      calc ∑ m ∈ Finset.Icc 1 M1, Real.sqrt (∫ x in I, term m x ^ 2)
          ≤ ∑ m ∈ Finset.Icc 1 M1, Real.exp 1 * (m : ℝ) * q_rat ^ m * (3 * F0_norm + 1) :=
            Finset.sum_le_sum hterm_le
        _ = Real.exp 1 * (3 * F0_norm + 1) * ∑ m ∈ Finset.Icc 1 M1, (m : ℝ) * q_rat ^ m := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ Real.exp 1 * (3 * F0_norm + 1) * (q_rat / (1 - q_rat) ^ 2) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = (3 * Real.exp 1 * (q_rat / (1 - q_rat) ^ 2)) * F0_norm + Real.exp 1 * (q_rat / (1 - q_rat) ^ 2) := by ring
        _ ≤ (5 / 100 : ℝ) * F0_norm + 1 := by
            have h1 : (3 * Real.exp 1 * (q_rat / (1 - q_rat) ^ 2)) * F0_norm ≤ (5 / 100 : ℝ) * F0_norm :=
              mul_le_mul_of_nonneg_right h3e (Real.sqrt_nonneg _)
            have h2 : Real.exp 1 * (q_rat / (1 - q_rat) ^ 2) ≤ 1 := by
              have hnn : 0 ≤ Real.exp 1 * (q_rat / (1 - q_rat) ^ 2) := by positivity
              linarith
            linarith
    have hB14_ge1 : 1 ≤ B ^ (1 / 4 : ℝ) := Real.one_le_rpow hB1 (by norm_num)
    simp_rw [hsplit]
    linarith only [htri, hE_norm, hsum_terms, hB14_ge1]
  obtain ⟨hIm, hbm⟩ := hmain false
  obtain ⟨hIp, hbp⟩ := hmain true
  exact ⟨hIm, hIp, hbm, hbp⟩

set_option maxHeartbeats 1200000 in
/-- **Theorem 2 (Cauchy–Hermite Inner-Product Lower Bound, eq. (20)):**
    For `B = A + lam₀ ≥ 10^24` and `θ ∈ [1/4, 3/4]`,
    `(89 / 100) * √(4π) * ‖F_0‖_{L²(ℝ)}^2 - 10^6 * B^5 ≤ ∑' y, W_-(y) W_+(y)`. -/
theorem WMinus_WPlus_inner_lower (hρ : DigammaInfDivInput) {lam₀ A θ : ℝ}
    (hlam : 0 ≤ lam₀) (hA : 0 < A) (hθ1 : (1 / 4 : ℝ) ≤ θ) (hθ2 : θ ≤ 3 / 4)
    (hB : (10 : ℝ) ^ 24 ≤ A + lam₀) (opt : ShamaiOptimizer lam₀ A) :
    let B := A + lam₀
    let F0_sq := ∫ x : ℝ,
      (evenGaussConvMeasure 1 (rhoBulkHalf hρ lam₀ B θ) x -
       evenGaussConvMeasure 1 (rescaledInputHalf opt θ) x) ^ 2
    (89 / 100 : ℝ) * Real.sqrt (4 * Real.pi) * F0_sq - 2 * 10 ^ 6 * B ^ (5 : ℕ) ≤
      ∑' y : ℕ, WMinus hρ opt θ y * WPlus hρ opt θ y := by
  intro B F0_sq
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hB1 : 1 ≤ B := by linarith
  have hB9 : (10 : ℝ) ^ 9 ≤ B := by linarith
  have hθ_pos : 0 < θ := by linarith
  set k := gammaWeightK B
  set I : Set ℝ := {x : ℝ | (1 / 5 : ℝ) * Real.sqrt B ≤ |x| ∧ |x| ≤ (12 / 5 : ℝ) * Real.sqrt B}
  have hI_meas : MeasurableSet I :=
    (measurableSet_le measurable_const continuous_abs.measurable).inter (measurableSet_le continuous_abs.measurable measurable_const)
  haveI : IsFiniteMeasure (rhoBulk hρ lam₀ B) := rhoBulk_isFiniteMeasure hρ hlam (by dsimp [B]; linarith)
  haveI : IsFiniteMeasure opt.rescaledInput := rescaledInput_isFiniteMeasure opt
  have hμ1 : rhoBulk hρ lam₀ B (Iio 0) = 0 := rhoBulk_Iio_zero hρ hlam
  have hμ2 : opt.rescaledInput (Iio 0) = 0 := rescaledInput_Iio_zero hlam opt
  have hnn1 : ∀ᵐ u ∂(rhoBulk hρ lam₀ B), 0 ≤ u := by
    rw [ae_iff]; exact measure_mono_null (fun u hu => by simpa using hu) hμ1
  have hnn2 : ∀ᵐ u ∂opt.rescaledInput, 0 ≤ u := by
    rw [ae_iff]; exact measure_mono_null (fun u hu => by simpa using hu) hμ2
  have hae_leB1 : ∀ᵐ u ∂(rhoBulk hρ lam₀ B), 0 ≤ u ∧ u ≤ B := by
    have hIcc : ∀ᵐ u ∂(rhoBulk hρ lam₀ B), u ∈ Icc lam₀ B := by
      rw [rhoBulk, ae_restrict_iff' measurableSet_Icc]; exact Filter.Eventually.of_forall fun _ hu => hu
    exact hIcc.mono fun u hu => ⟨le_trans hlam hu.1, hu.2⟩
  have hae_leB2 : ∀ᵐ u ∂opt.rescaledInput, 0 ≤ u ∧ u ≤ B := by
    rw [ae_iff]
    have hmeas_set : MeasurableSet {u : ℝ | ¬ (0 ≤ u ∧ u ≤ B)} := (measurableSet_Icc (a := (0 : ℝ)) (b := B)).compl
    unfold ShamaiOptimizer.rescaledInput
    have haux : ∀ s : Finset (Fin opt.k),
        (∑ i ∈ s, ENNReal.ofReal (Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i) • Measure.dirac (opt.pts i + lam₀))
          {u : ℝ | ¬ (0 ≤ u ∧ u ≤ B)} = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Measure.coe_add, Pi.add_apply, ih, add_zero, Measure.coe_smul, Pi.smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ hmeas_set]
        have hmem : ¬ (opt.pts a + lam₀ ∈ {u : ℝ | ¬ (0 ≤ u ∧ u ≤ B)}) := by
          simp only [Set.mem_setOf_eq, not_not]
          exact ⟨add_nonneg (opt.pts_mem a).1 hlam, by dsimp [B]; linarith [(opt.pts_mem a).2]⟩
        rw [Set.indicator_of_notMem hmem, mul_zero]
    exact haux Finset.univ
  have hH_diag : gammaWeightH θ θ < 5 / 4 := gammaWeightH_diag_lt_125 hθ1 hθ2
  have hχ_ub : ∀ {u : ℝ}, 0 ≤ u → canonGammaInput θ B u ≤ Real.exp ((5 / 2 : ℝ) * (k : ℝ)) := fun hu =>
    (canonGammaInput_le_exp_diag hθ_pos hB_pos hu).trans
      (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k]))
  have hsqrt_χ_ub : ∀ {u : ℝ}, 0 ≤ u → Real.sqrt (canonGammaInput θ B u) ≤ Real.exp ((5 / 4 : ℝ) * (k : ℝ)) := fun hu => by
    rw [Real.sqrt_le_iff]; refine ⟨(Real.exp_pos _).le, ?_⟩
    rw [← Real.exp_nat_mul]; convert hχ_ub hu using 2; ring
  haveI : IsFiniteMeasure (rhoBulkHalf hρ lam₀ B θ) :=
    withDensity_isFiniteMeasure_of_le (Real.exp_pos _).le (hnn1.mono fun _ hu => hsqrt_χ_ub hu)
  haveI : IsFiniteMeasure (rescaledInputHalf opt θ) :=
    withDensity_isFiniteMeasure_of_le (Real.exp_pos _).le (hnn2.mono fun _ hu => hsqrt_χ_ub hu)
  haveI : IsFiniteMeasure (rhoBulkFull hρ lam₀ B θ) :=
    withDensity_isFiniteMeasure_of_le (Real.exp_pos _).le (hnn1.mono fun _ hu => hχ_ub hu)
  haveI : IsFiniteMeasure (rescaledInputFull opt θ) :=
    withDensity_isFiniteMeasure_of_le (Real.exp_pos _).le (hnn2.mono fun _ hu => hχ_ub hu)
  have hν1 : rhoBulkFull hρ lam₀ B θ (Iio 0) = 0 := withDensity_Iio_zero hμ1 _
  have hν2 : rescaledInputFull opt θ (Iio 0) = 0 := withDensity_Iio_zero hμ2 _
  -- Step 1: Exact unitary cancellation `∑' y, W_-(y) W_+(y) = √(4π) ∫ (φ * σ̃)(φ * (ψ_θ σ̃)) dx`:
  have hunit := weightedPoissonMeasureDiff_inner_eq_gauss one_pos one_pos
    (rhoBulk hρ lam₀ B) opt.rescaledInput (rhoBulkFull hρ lam₀ B θ) (rescaledInputFull opt θ)
    hμ1 hμ2 hν1 hν2
  have hW_eq : ∀ y : ℕ, WMinus hρ opt θ y * WPlus hρ opt θ y =
      (weightedPoissonMeasureOp 1 (rhoBulk hρ lam₀ B) y - weightedPoissonMeasureOp 1 opt.rescaledInput y) *
      (weightedPoissonMeasureOp 1 (rhoBulkFull hρ lam₀ B θ) y - weightedPoissonMeasureOp 1 (rescaledInputFull opt θ) y) := fun y => by
    unfold WMinus WPlus weightedPoissonMeasureOp
    simp only [one_mul]
    have hχ_pos := matchedOutputWeight_pos hθ1 hθ2 hB9 y
    have hw_pos := centralBinomWeight_pos y
    have hprod_sqrt : Real.sqrt (matchedOutputWeight θ B y * centralBinomWeight y) *
        Real.sqrt (centralBinomWeight y / matchedOutputWeight θ B y) = centralBinomWeight y := by
      rw [← Real.sqrt_mul (by positivity)]
      have h1 : matchedOutputWeight θ B y * centralBinomWeight y * (centralBinomWeight y / matchedOutputWeight θ B y) =
          centralBinomWeight y ^ 2 := by field_simp [hχ_pos.ne']
      rw [h1, Real.sqrt_sq hw_pos.le]
    have hw_sq : Real.sqrt (centralBinomWeight y) * Real.sqrt (centralBinomWeight y) = centralBinomWeight y :=
      Real.mul_self_sqrt hw_pos.le
    calc Real.sqrt (matchedOutputWeight θ B y * centralBinomWeight y) * _ *
          (Real.sqrt (centralBinomWeight y / matchedOutputWeight θ B y) * _)
        = (Real.sqrt (matchedOutputWeight θ B y * centralBinomWeight y) *
            Real.sqrt (centralBinomWeight y / matchedOutputWeight θ B y)) *
          ((∫ u, poissonPmf u y ∂(rhoBulk hρ lam₀ B) - ∫ u, poissonPmf u y ∂opt.rescaledInput) *
           (∫ u, poissonPmf u y ∂(rhoBulkFull hρ lam₀ B θ) - ∫ u, poissonPmf u y ∂(rescaledInputFull opt θ))) := by ring
      _ = (Real.sqrt (centralBinomWeight y) * Real.sqrt (centralBinomWeight y)) * _ := by rw [hprod_sqrt, hw_sq]
      _ = _ := by ring
  simp_rw [hW_eq]
  rw [hunit.2.2]
  -- Define `g_σ`, `g_ψ`, `F0`, `Fm`, `Fp`:
  let gσ : ℝ → ℝ := fun x => evenGaussConvMeasure 1 (rhoBulk hρ lam₀ B) x - evenGaussConvMeasure 1 opt.rescaledInput x
  let gψ : ℝ → ℝ := fun x => evenGaussConvMeasure 1 (rhoBulkFull hρ lam₀ B θ) x - evenGaussConvMeasure 1 (rescaledInputFull opt θ) x
  let F0 : ℝ → ℝ := fun x => evenGaussConvMeasure 1 (rhoBulkHalf hρ lam₀ B θ) x - evenGaussConvMeasure 1 (rescaledInputHalf opt θ) x
  let Fm : ℝ → ℝ := fun x => Real.sqrt (canonGammaInput θ B (x ^ 2 / 4)) * gσ x
  let Fp : ℝ → ℝ := fun x => (Real.sqrt (canonGammaInput θ B (x ^ 2 / 4)))⁻¹ * gψ x
  have hF0_int : Integrable (fun x : ℝ => F0 x ^ 2) volume :=
    (evenHermiteConvDiff_l2_eq_plancherel 0 (rhoBulkHalf hρ lam₀ B θ) (rescaledInputHalf opt θ)).1.congr
      (Filter.Eventually.of_forall fun x => by simp [F0, evenHermiteConvMeasure_zero])
  -- Step 2: Outside `I`, both `|∫_{Iᶜ} gσ * gψ|` and `∫_{Iᶜ} F0^2` are at most `10^5 * B^5`:
  have hM_base : (rhoBulk hρ lam₀ B univ).toReal + (opt.rescaledInput univ).toReal ≤ 260 * B := by
    have h1 := rhoBulk_univ_le hρ hlam hB1
    have h2 := rescaledInput_univ_le hlam hA hB1 opt
    have hrt : Real.sqrt B ≤ B := Real.sqrt_le_iff.mpr ⟨hB_pos.le, by nlinarith⟩
    nlinarith
  -- Helper: pointwise bound on `evenGaussConvMeasure 1` on `|x| < 0.2 √B` and `|x| > 2.4 √B`:
  have htail_small : ∀ x : ℝ, |x| < (1 / 5 : ℝ) * Real.sqrt B →
      |gσ x| ≤ 260 * B ∧ |gψ x| ≤ 261 * B ∧ |F0 x| ≤ 261 * B := by
    intro x hx
    have hgauss_le1 : ∀ t : ℝ, gaussPdf t ≤ 1 := fun t => by
      unfold gaussPdf
      have h1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
        rw [inv_le_one_iff₀]; right; exact Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
      have h2 : Real.exp (-(t ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
      nlinarith [Real.exp_pos (-(t ^ 2) / 2)]
    have hgσ_bd : |gσ x| ≤ 260 * B := by
      have h1 : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], |evenGaussConvMeasure 1 μ x| ≤ (μ univ).toReal := fun μ _ => by
        unfold evenGaussConvMeasure
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        calc (1 / 2 : ℝ) * |∫ u, (gaussPdf (x - rootCoord (1 * u)) + gaussPdf (x + rootCoord (1 * u))) ∂μ|
            ≤ (1 / 2 : ℝ) * ∫ u, |gaussPdf (x - rootCoord (1 * u)) + gaussPdf (x + rootCoord (1 * u))| ∂μ :=
              mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by norm_num)
          _ ≤ (1 / 2 : ℝ) * ∫ _u, (2 : ℝ) ∂μ := by
              refine mul_le_mul_of_nonneg_left (integral_mono (integrable_gaussPdf_even_measure 1 μ x).abs (integrable_const 2) fun u => ?_) (by norm_num)
              rw [abs_of_nonneg (add_nonneg (by unfold gaussPdf; positivity) (by unfold gaussPdf; positivity))]
              linarith [hgauss_le1 (x - rootCoord (1 * u)), hgauss_le1 (x + rootCoord (1 * u))]
          _ = (μ univ).toReal := by rw [integral_const, Measure.real_def, smul_eq_mul]; ring
      linarith [abs_sub (evenGaussConvMeasure 1 (rhoBulk hρ lam₀ B) x) (evenGaussConvMeasure 1 opt.rescaledInput x),
        h1 (rhoBulk hρ lam₀ B), h1 opt.rescaledInput]
    -- For `w(u) ∈ {χ_θ(u), √χ_θ(u)}`: on `u ≤ 0.02 B`, `w(u) ≤ 1`; on `u > 0.02 B`, `|x ± 2√u| ≥ 0.08 √B`, so `w(u) φ(x ± 2√u) ≤ 1`:
    have hw_gauss_le : ∀ (p : ℝ → ℝ), (∀ u : ℝ, 0 ≤ u → p u ≤ Real.exp ((5 / 2 : ℝ) * (k : ℝ))) →
        (∀ u : ℝ, 0 ≤ u → u ≤ (2 / 100 : ℝ) * B → p u ≤ 1) →
        (∀ u : ℝ, 0 ≤ u → 0 ≤ p u) →
        ∀ u : ℝ, 0 ≤ u → p u * (gaussPdf (x - rootCoord u) + gaussPdf (x + rootCoord u)) ≤ 2 := by
      intro p hp_ub hp_lo hp_nn u hu
      by_cases hu02 : u ≤ (2 / 100 : ℝ) * B
      · have h1 := hp_lo u hu hu02
        have h2 : gaussPdf (x - rootCoord u) + gaussPdf (x + rootCoord u) ≤ 2 := by
          linarith [hgauss_le1 (x - rootCoord u), hgauss_le1 (x + rootCoord u)]
        have h3 : 0 ≤ gaussPdf (x - rootCoord u) + gaussPdf (x + rootCoord u) :=
          add_nonneg (by unfold gaussPdf; positivity) (by unfold gaussPdf; positivity)
        nlinarith
      · push_neg at hu02
        have hr_lb : (28 / 100 : ℝ) * Real.sqrt B ≤ rootCoord u := by
          unfold rootCoord
          have h1 : (2 / 100 : ℝ) * B ≤ u := hu02.le
          have h2 : Real.sqrt ((2 / 100 : ℝ) * B) ≤ Real.sqrt u := Real.sqrt_le_sqrt h1
          have h3 : (14 / 100 : ℝ) * Real.sqrt B ≤ Real.sqrt ((2 / 100 : ℝ) * B) := by
            rw [Real.sqrt_mul (by norm_num)]
            have : (14 / 100 : ℝ) ≤ Real.sqrt (2 / 100 : ℝ) := by
              rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
            nlinarith [Real.sqrt_nonneg B]
          linarith
        have hdist : ∀ s : ℝ, s = x - rootCoord u ∨ s = x + rootCoord u → (8 / 100 : ℝ) * Real.sqrt B ≤ |s| := fun s hs => by
          have hrtB_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
          rcases hs with rfl | rfl
          · have h1 := (abs_lt.mp hx).2; rw [abs_of_neg (by linarith)]; linarith
          · have h1 := (abs_lt.mp hx).1; rw [abs_of_pos (by linarith)]; linarith
        have hg_far : ∀ s : ℝ, (8 / 100 : ℝ) * Real.sqrt B ≤ |s| →
            gaussPdf s ≤ Real.exp (-(3 / 1000 : ℝ) * B) := fun s hs => by
          unfold gaussPdf
          have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
            rw [inv_le_one_iff₀]; right; exact Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
          have hsq : (64 / 10000 : ℝ) * B ≤ s ^ 2 := by
            have h1 := pow_le_pow_left₀ (by positivity) hs 2
            rw [sq_abs, mul_pow, Real.sq_sqrt hB_pos.le] at h1; linarith
          have hexp : Real.exp (-(s ^ 2) / 2) ≤ Real.exp (-(3 / 1000 : ℝ) * B) :=
            Real.exp_le_exp.mpr (by linarith)
          nlinarith [Real.exp_pos (-(s ^ 2) / 2)]
        have hk_le : (k : ℝ) ≤ (1 / 1000 : ℝ) * B ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
        have hB13_le : B ^ (1 / 3 : ℝ) ≤ B := by
          calc B ^ (1 / 3 : ℝ) ≤ B ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
            _ = B := Real.rpow_one B
        have hcrush : Real.exp ((5 / 2 : ℝ) * (k : ℝ)) * Real.exp (-(3 / 1000 : ℝ) * B) ≤ 1 := by
          rw [← Real.exp_add, Real.exp_le_one_iff]; nlinarith
        have hsum_g : gaussPdf (x - rootCoord u) + gaussPdf (x + rootCoord u) ≤ 2 * Real.exp (-(3 / 1000 : ℝ) * B) := by
          linarith [hg_far _ (hdist _ (Or.inl rfl)), hg_far _ (hdist _ (Or.inr rfl))]
        calc p u * (gaussPdf (x - rootCoord u) + gaussPdf (x + rootCoord u))
            ≤ Real.exp ((5 / 2 : ℝ) * (k : ℝ)) * (2 * Real.exp (-(3 / 1000 : ℝ) * B)) :=
              mul_le_mul (hp_ub u hu) hsum_g (add_nonneg (by unfold gaussPdf; positivity) (by unfold gaussPdf; positivity)) (Real.exp_pos _).le
          _ = 2 * (Real.exp ((5 / 2 : ℝ) * (k : ℝ)) * Real.exp (-(3 / 1000 : ℝ) * B)) := by ring
          _ ≤ 2 := by linarith
    have hχ_lo : ∀ u : ℝ, 0 ≤ u → u ≤ (2 / 100 : ℝ) * B → canonGammaInput θ B u ≤ 1 := fun u hu0 hu2 => by
      rcases eq_or_lt_of_le hu0 with rfl | hu_pos
      · unfold canonGammaInput gammaInputWeight
        have hk_pos : 0 < k := by
          dsimp only [k, gammaWeightK]; apply Nat.floor_pos.mpr
          have h1 : (10 : ℝ) ^ 8 ≤ B ^ (1 / 3 : ℝ) := by
            have := Real.rpow_le_rpow (by positivity) hB (show (0 : ℝ) ≤ 1 / 3 by norm_num)
            rw [← Real.rpow_natCast (10 : ℝ) 24, ← Real.rpow_mul (by norm_num)] at this; norm_num at this ⊢; exact this
          linarith
        rw [zero_pow (by omega), mul_zero]; exact zero_le_one
      · rw [canonGammaInput_eq_exp_H hθ_pos hB_pos hu_pos, Real.exp_le_one_iff]
        have hH : gammaWeightH θ (u / B) ≤ 0 := by
          unfold gammaWeightH
          have ht_le : u / B ≤ 2 / 100 := (div_le_iff₀ hB_pos).mpr hu2
          have ht_pos : 0 < u / B := div_pos hu_pos hB_pos
          have hlog : Real.log (u / B / (7 / 8 : ℝ)) ≤ -(36 / 10 : ℝ) := by
            have h1 : u / B / (7 / 8 : ℝ) ≤ Real.exp (-(36 / 10 : ℝ)) := by
              have he : Real.exp (36 / 10 : ℝ) ≤ 42 := by
                have he1 : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
                have h36 : Real.exp (36 / 10 : ℝ) = (Real.exp 1) ^ 3 * Real.exp (6 / 10 : ℝ) := by
                  rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
                have h3 : (Real.exp 1) ^ 3 ≤ (272 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 3
                have h06 : Real.exp (6 / 10 : ℝ) ≤ 100 / 49 := by
                  have h03 : Real.exp (3 / 10 : ℝ) ≤ 10 / 7 := by
                    have h' := Real.add_one_le_exp (-(3 / 10 : ℝ))
                    rw [Real.exp_neg] at h'
                    have hinv := (le_inv_comm₀ (by norm_num) (Real.exp_pos _)).mp (show (7 / 10 : ℝ) ≤ (Real.exp (3 / 10 : ℝ))⁻¹ by linarith)
                    linarith
                  have hsq : Real.exp (6 / 10 : ℝ) = Real.exp (3 / 10 : ℝ) ^ 2 := by
                    rw [← Real.exp_nat_mul]; norm_num
                  rw [hsq]
                  calc Real.exp (3 / 10 : ℝ) ^ 2 ≤ (10 / 7 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le h03 2
                    _ = 100 / 49 := by norm_num
                rw [h36]
                have hprod := mul_le_mul h3 h06 (Real.exp_pos _).le (by norm_num)
                have hnum : (272 / 100 : ℝ) ^ 3 * (100 / 49 : ℝ) ≤ 42 := by norm_num
                linarith
              have hinv1 : (42 : ℝ)⁻¹ ≤ Real.exp (-(36 / 10 : ℝ)) := by
                rw [Real.exp_neg]; exact (inv_le_inv₀ (by norm_num) (Real.exp_pos _)).mpr he
              have hinv2 : u / B / (7 / 8 : ℝ) ≤ (42 : ℝ)⁻¹ := by linarith
              linarith
            exact (Real.log_le_iff_le_exp (by positivity)).mpr h1
          have hlin : (7 / 8 - u / B) / θ ≤ 35 / 10 := by
            rw [div_le_iff₀ hθ_pos]; nlinarith
          linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hbd_wd : ∀ (p : ℝ → ℝ), Measurable p →
        (∀ u : ℝ, 0 ≤ u → p u ≤ Real.exp ((5 / 2 : ℝ) * (k : ℝ))) →
        (∀ u : ℝ, 0 ≤ u → u ≤ (2 / 100 : ℝ) * B → p u ≤ 1) →
        (∀ u : ℝ, 0 ≤ u → 0 ≤ p u) →
        ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], (∀ᵐ u ∂μ, 0 ≤ u) →
        |evenGaussConvMeasure 1 (μ.withDensity (fun u => ENNReal.ofReal (p u))) x| ≤ (μ univ).toReal := by
      intro p hp_m hp_ub hp_lo hp_nn μ _ hnn
      have hmeas_g : Measurable (fun u : ℝ => gaussPdf (x - rootCoord u) + gaussPdf (x + rootCoord u)) := by
        unfold gaussPdf rootCoord; fun_prop
      have hint_p : Integrable (fun u : ℝ => p u * (gaussPdf (x - rootCoord u) + gaussPdf (x + rootCoord u))) μ :=
        Integrable.of_bound (hp_m.mul hmeas_g).aestronglyMeasurable 2
          (hnn.mono fun u hu => by
            rw [Real.norm_of_nonneg (mul_nonneg (hp_nn u hu) (add_nonneg (by unfold gaussPdf; positivity) (by unfold gaussPdf; positivity)))]
            exact hw_gauss_le p hp_ub hp_lo hp_nn u hu)
      unfold evenGaussConvMeasure; simp only [one_mul]
      rw [integral_withDensity_ofReal_mul hp_m (hnn.mono hp_nn) hmeas_g,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      calc (1 / 2 : ℝ) * |∫ u, p u * (gaussPdf (x - rootCoord u) + gaussPdf (x + rootCoord u)) ∂μ|
          ≤ (1 / 2 : ℝ) * ∫ u, |p u * (gaussPdf (x - rootCoord u) + gaussPdf (x + rootCoord u))| ∂μ :=
            mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by norm_num)
        _ ≤ (1 / 2 : ℝ) * ∫ _u, (2 : ℝ) ∂μ := by
            refine mul_le_mul_of_nonneg_left (integral_mono_ae hint_p.abs (integrable_const 2) (hnn.mono fun u hu => ?_)) (by norm_num)
            dsimp only; rw [abs_of_nonneg (mul_nonneg (hp_nn u hu) (add_nonneg (by unfold gaussPdf; positivity) (by unfold gaussPdf; positivity)))]
            exact hw_gauss_le p hp_ub hp_lo hp_nn u hu
        _ = (μ univ).toReal := by rw [integral_const, Measure.real_def, smul_eq_mul]; ring
    have hgψ_bd : |gψ x| ≤ 261 * B := by
      have h1 := hbd_wd (canonGammaInput θ B) (measurable_canonGammaInput θ B)
        (fun _ hu => hχ_ub hu) hχ_lo
        (fun _ hu => by unfold canonGammaInput gammaInputWeight; exact mul_nonneg (mul_nonneg (by unfold gammaNormC; positivity) (Real.exp_pos _).le) (pow_nonneg hu _))
        (rhoBulk hρ lam₀ B) hnn1
      have h2 := hbd_wd (canonGammaInput θ B) (measurable_canonGammaInput θ B)
        (fun _ hu => hχ_ub hu) hχ_lo
        (fun _ hu => by unfold canonGammaInput gammaInputWeight; exact mul_nonneg (mul_nonneg (by unfold gammaNormC; positivity) (Real.exp_pos _).le) (pow_nonneg hu _))
        opt.rescaledInput hnn2
      have htri := abs_sub (evenGaussConvMeasure 1 (rhoBulkFull hρ lam₀ B θ) x) (evenGaussConvMeasure 1 (rescaledInputFull opt θ) x)
      dsimp only [gψ, rhoBulkFull, rescaledInputFull] at htri ⊢
      linarith [htri, h1, h2, hM_base]
    have hF0_bd : |F0 x| ≤ 261 * B := by
      have h1 := hbd_wd (fun u => Real.sqrt (canonGammaInput θ B u)) (measurable_canonGammaInput θ B).sqrt
        (fun _ hu => (hsqrt_χ_ub hu).trans (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])))
        (fun u hu0 hu2 => by rw [Real.sqrt_le_one]; exact hχ_lo u hu0 hu2)
        (fun _ _ => Real.sqrt_nonneg _) (rhoBulk hρ lam₀ B) hnn1
      have h2 := hbd_wd (fun u => Real.sqrt (canonGammaInput θ B u)) (measurable_canonGammaInput θ B).sqrt
        (fun _ hu => (hsqrt_χ_ub hu).trans (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])))
        (fun u hu0 hu2 => by rw [Real.sqrt_le_one]; exact hχ_lo u hu0 hu2)
        (fun _ _ => Real.sqrt_nonneg _) opt.rescaledInput hnn2
      have htri := abs_sub (evenGaussConvMeasure 1 (rhoBulkHalf hρ lam₀ B θ) x) (evenGaussConvMeasure 1 (rescaledInputHalf opt θ) x)
      dsimp only [F0, rhoBulkHalf, rescaledInputHalf] at htri ⊢
      linarith [htri, h1, h2, hM_base]
    exact ⟨hgσ_bd, hgψ_bd, hF0_bd⟩
  have htail_large : ∀ x : ℝ, (12 / 5 : ℝ) * Real.sqrt B < |x| →
      |gσ x| ≤ Real.exp (-(x ^ 2) / 100) ∧ |gψ x| ≤ Real.exp (-(x ^ 2) / 100) ∧ |F0 x| ≤ Real.exp (-(x ^ 2) / 100) := by
    intro x hx
    -- For `|x| > 2.4 √B` and `0 ≤ r ≤ 2 √B`, `|x ± r| ≥ |x| - 2 √B ≥ (1/6) |x|` and `(1/6)^2 / 2 = 1/72 > 1/100`!
    -- Even better: `(|x| - 2√B)^2 / 2 ≥ (1/100) x^2 + (1/300) B`, crushing `260 B * exp(2.5 k)`!
    have hg_far : ∀ u : ℝ, 0 ≤ u → u ≤ B →
        gaussPdf (x - rootCoord u) + gaussPdf (x + rootCoord u) ≤
          2 * Real.exp (-(x ^ 2) / 100) * Real.exp (-(1 / 300 : ℝ) * B) := fun u hu0 huB => by
      have hr : rootCoord u ≤ 2 * Real.sqrt B := by
        unfold rootCoord; exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt huB) (by norm_num)
      have hr0 : 0 ≤ rootCoord u := by unfold rootCoord; positivity
      have hdist : ∀ s : ℝ, s = x - rootCoord u ∨ s = x + rootCoord u → (1 / 6 : ℝ) * |x| ≤ |s| := fun s hs => by
        have h1 : |x| - rootCoord u ≤ |s| := by
          rcases hs with rfl | rfl
          · have := abs_sub_abs_le_abs_sub x (rootCoord u); rw [abs_of_nonneg hr0] at this; linarith
          · have := abs_sub_abs_le_abs_sub x (-rootCoord u); rw [sub_neg_eq_add, abs_neg, abs_of_nonneg hr0] at this; linarith
        linarith
      have hsq : ∀ s : ℝ, (1 / 6 : ℝ) * |x| ≤ |s| →
          gaussPdf s ≤ Real.exp (-(x ^ 2) / 100) * Real.exp (-(1 / 300 : ℝ) * B) := fun s hs => by
        unfold gaussPdf
        have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
          rw [inv_le_one_iff₀]; right; exact Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
        have h1 : (1 / 36 : ℝ) * x ^ 2 ≤ s ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hs 2
          rw [mul_pow, sq_abs, sq_abs] at this; linarith
        have h2 : (144 / 25 : ℝ) * B ≤ x ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hx.le 2
          rw [mul_pow, Real.sq_sqrt hB_pos.le, sq_abs] at this; linarith
        have hexp : Real.exp (-(s ^ 2) / 2) ≤ Real.exp (-(x ^ 2) / 100 + -(1 / 300 : ℝ) * B) :=
          Real.exp_le_exp.mpr (by linarith)
        rw [Real.exp_add] at hexp
        nlinarith [Real.exp_pos (-(s ^ 2) / 2)]
      linarith [hsq _ (hdist _ (Or.inl rfl)), hsq _ (hdist _ (Or.inr rfl))]
    have hcrush : 260 * B * Real.exp ((5 / 2 : ℝ) * (k : ℝ)) * Real.exp (-(1 / 300 : ℝ) * B) ≤ 1 := by
      have hk_le : (k : ℝ) ≤ (1 / 1000 : ℝ) * B ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
      have hB13_le : B ^ (1 / 3 : ℝ) ≤ B :=
        calc B ^ (1 / 3 : ℝ) ≤ B ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
          _ = B := Real.rpow_one B
      have hB13_small : B ^ (1 / 3 : ℝ) ≤ (1 / 100 : ℝ) * B := by
        have hB23 : (100 : ℝ) ≤ B ^ (2 / 3 : ℝ) := by
          have ha := Real.rpow_le_rpow (by positivity) hB (show (0 : ℝ) ≤ 2 / 3 by norm_num)
          rw [← Real.rpow_natCast (10 : ℝ) 24, ← Real.rpow_mul (by norm_num)] at ha
          norm_num at ha ⊢; linarith
        have hsplit : B = B ^ (1 / 3 : ℝ) * B ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_add hB_pos]; norm_num
        have hmul := mul_le_mul_of_nonneg_left hB23 (Real.rpow_nonneg hB_pos.le (1 / 3 : ℝ))
        linarith only [hsplit, hmul]
      have hB_big : (1000000 : ℝ) ≤ B := by
        have hnum : (1000000 : ℝ) ≤ (10 : ℝ) ^ 24 := by norm_num
        have hB' : (10 : ℝ) ^ 24 ≤ B := hB
        linarith only [hnum, hB']
      have hlog : Real.log (260 * B) ≤ (1 / 1000 : ℝ) * B := by
        have h1 : Real.log (260 * B) = Real.log 260 + Real.log B := Real.log_mul (by norm_num) hB_pos.ne'
        have h2 : Real.log 260 ≤ 260 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 260 by norm_num)]
        have h3 : 20 * Real.log B ≤ (5 / 100000 : ℝ) * B ^ (1 / 3 : ℝ) := twenty_log_le_small_rpow hB
        linarith only [h1, h2, h3, hB13_small, hB_big]
      rw [← Real.exp_log (show (0 : ℝ) < 260 * B by positivity), ← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
      linarith only [hlog, hk_le, hB13_small, hB_big]
    have hbd_any : ∀ (p : ℝ → ℝ), Measurable p →
        (∀ u : ℝ, 0 ≤ u → p u ≤ Real.exp ((5 / 2 : ℝ) * (k : ℝ))) →
        (∀ u : ℝ, 0 ≤ u → 0 ≤ p u) →
        |evenGaussConvMeasure 1 ((rhoBulk hρ lam₀ B).withDensity (fun u => ENNReal.ofReal (p u))) x -
         evenGaussConvMeasure 1 (opt.rescaledInput.withDensity (fun u => ENNReal.ofReal (p u))) x| ≤
          Real.exp (-(x ^ 2) / 100) := by
      intro p hp_m hp_ub hp_nn
      have h1 : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], (∀ᵐ u ∂μ, 0 ≤ u ∧ u ≤ B) →
          |evenGaussConvMeasure 1 (μ.withDensity (fun u => ENNReal.ofReal (p u))) x| ≤
            (μ univ).toReal * Real.exp ((5 / 2 : ℝ) * (k : ℝ)) * Real.exp (-(1 / 300 : ℝ) * B) * Real.exp (-(x ^ 2) / 100) := by
        intro μ _ hae
        have hmeas_g : Measurable (fun u : ℝ => gaussPdf (x - rootCoord u) + gaussPdf (x + rootCoord u)) := by
          unfold gaussPdf rootCoord; fun_prop
        have hint_p : Integrable (fun u : ℝ => p u * (gaussPdf (x - rootCoord u) + gaussPdf (x + rootCoord u))) μ :=
          Integrable.of_bound (hp_m.mul hmeas_g).aestronglyMeasurable
            (Real.exp ((5 / 2 : ℝ) * (k : ℝ)) * (2 * Real.exp (-(x ^ 2) / 100) * Real.exp (-(1 / 300 : ℝ) * B)))
            (hae.mono fun u hu => by
              rw [Real.norm_of_nonneg (mul_nonneg (hp_nn u hu.1) (add_nonneg (by unfold gaussPdf; positivity) (by unfold gaussPdf; positivity)))]
              exact mul_le_mul (hp_ub u hu.1) (hg_far u hu.1 hu.2)
                (add_nonneg (by unfold gaussPdf; positivity) (by unfold gaussPdf; positivity)) (Real.exp_pos _).le)
        unfold evenGaussConvMeasure; simp only [one_mul]
        rw [integral_withDensity_ofReal_mul hp_m (hae.mono fun _ h => hp_nn _ h.1) hmeas_g,
          abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        calc (1 / 2 : ℝ) * |∫ u, p u * (gaussPdf (x - rootCoord u) + gaussPdf (x + rootCoord u)) ∂μ|
            ≤ (1 / 2 : ℝ) * ∫ u, |p u * (gaussPdf (x - rootCoord u) + gaussPdf (x + rootCoord u))| ∂μ :=
              mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by norm_num)
          _ ≤ (1 / 2 : ℝ) * ∫ _u, (Real.exp ((5 / 2 : ℝ) * (k : ℝ)) * (2 * Real.exp (-(x ^ 2) / 100) * Real.exp (-(1 / 300 : ℝ) * B))) ∂μ := by
              refine mul_le_mul_of_nonneg_left (integral_mono_ae hint_p.abs (integrable_const _) (hae.mono fun u hu => ?_)) (by norm_num)
              dsimp only; rw [abs_of_nonneg (mul_nonneg (hp_nn u hu.1) (add_nonneg (by unfold gaussPdf; positivity) (by unfold gaussPdf; positivity)))]
              exact mul_le_mul (hp_ub u hu.1) (hg_far u hu.1 hu.2)
                (add_nonneg (by unfold gaussPdf; positivity) (by unfold gaussPdf; positivity)) (Real.exp_pos _).le
          _ = (μ univ).toReal * Real.exp ((5 / 2 : ℝ) * (k : ℝ)) * Real.exp (-(1 / 300 : ℝ) * B) * Real.exp (-(x ^ 2) / 100) := by
              rw [integral_const, Measure.real_def, smul_eq_mul]; ring
      have ha := h1 (rhoBulk hρ lam₀ B) hae_leB1
      have hb := h1 opt.rescaledInput hae_leB2
      calc |evenGaussConvMeasure 1 _ x - evenGaussConvMeasure 1 _ x|
          ≤ |evenGaussConvMeasure 1 _ x| + |evenGaussConvMeasure 1 _ x| := abs_sub _ _
        _ ≤ ((rhoBulk hρ lam₀ B univ).toReal + (opt.rescaledInput univ).toReal) *
              Real.exp ((5 / 2 : ℝ) * (k : ℝ)) * Real.exp (-(1 / 300 : ℝ) * B) * Real.exp (-(x ^ 2) / 100) := by linarith
        _ ≤ (260 * B * Real.exp ((5 / 2 : ℝ) * (k : ℝ)) * Real.exp (-(1 / 300 : ℝ) * B)) * Real.exp (-(x ^ 2) / 100) := by gcongr
        _ ≤ 1 * Real.exp (-(x ^ 2) / 100) := mul_le_mul_of_nonneg_right hcrush (Real.exp_pos _).le
        _ = Real.exp (-(x ^ 2) / 100) := one_mul _
    refine ⟨?_, ?_, ?_⟩
    · have h := hbd_any (fun _ => 1) measurable_const (fun _ _ => Real.one_le_exp (by positivity)) (fun _ _ => zero_le_one)
      dsimp only [gσ]
      rw [show (fun _ : ℝ => ENNReal.ofReal (1 : ℝ)) = 1 from by ext; simp, withDensity_one, withDensity_one] at h
      exact h
    · exact hbd_any (canonGammaInput θ B) (measurable_canonGammaInput θ B)
        (fun _ hu => hχ_ub hu)
        (fun _ hu => by unfold canonGammaInput gammaInputWeight; exact mul_nonneg (mul_nonneg (by unfold gammaNormC; positivity) (Real.exp_pos _).le) (pow_nonneg hu _))
    · exact hbd_any (fun u => Real.sqrt (canonGammaInput θ B u)) (measurable_canonGammaInput θ B).sqrt
        (fun _ hu => (hsqrt_χ_ub hu).trans (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])))
        (fun _ _ => Real.sqrt_nonneg _)
  -- Integrate the `Iᶜ` tails: `|∫_{Iᶜ} gσ gψ| ≤ 10^5 * B^5` and `∫_{Iᶜ} F0^2 ≤ 10^5 * B^5`:
  have hIc_dom : Integrable (fun x : ℝ => if |x| < (1 / 5 : ℝ) * Real.sqrt B then (261 * B) ^ 2 else Real.exp (-(x ^ 2) / 50)) volume := by
    set S_sm : Set ℝ := {x : ℝ | |x| < (1 / 5 : ℝ) * Real.sqrt B}
    have hS_meas : MeasurableSet S_sm := measurableSet_lt continuous_abs.measurable measurable_const
    have hS_sub : S_sm ⊆ Icc (-(1 / 5 : ℝ) * Real.sqrt B) ((1 / 5 : ℝ) * Real.sqrt B) := fun x hx => by
      have := abs_lt.mp (show |x| < (1 / 5 : ℝ) * Real.sqrt B from hx); exact ⟨by linarith, by linarith⟩
    have h1 : Integrable (S_sm.indicator (fun _ : ℝ => (261 * B) ^ 2)) volume :=
      (integrableOn_const (hs := ((measure_mono hS_sub).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne)).integrable_indicator hS_meas
    have h2 : Integrable (fun x : ℝ => Real.exp (-(x ^ 2) / 50)) volume := by
      have h := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 50 by norm_num)
      refine h.congr (Filter.Eventually.of_forall fun x => by dsimp only; congr 1; ring)
    refine (h1.add h2).mono' ((measurable_const.ite hS_meas (by fun_prop)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
    dsimp only [Pi.add_apply]
    by_cases hx : x ∈ S_sm
    · have hx' : |x| < (1 / 5 : ℝ) * Real.sqrt B := hx
      rw [if_pos hx', Set.indicator_of_mem hx]; linarith [Real.exp_pos (-(x ^ 2) / 50)]
    · have hx' : ¬ |x| < (1 / 5 : ℝ) * Real.sqrt B := hx
      rw [if_neg hx', Set.indicator_of_notMem hx, zero_add]
  have hIc_val : ∫ x : ℝ, (if |x| < (1 / 5 : ℝ) * Real.sqrt B then (261 * B) ^ 2 else Real.exp (-(x ^ 2) / 50)) ≤
      10 ^ 5 * B ^ (5 : ℕ) := by
    set S_sm : Set ℝ := {x : ℝ | |x| < (1 / 5 : ℝ) * Real.sqrt B}
    have hS_meas : MeasurableSet S_sm := measurableSet_lt continuous_abs.measurable measurable_const
    have hS_sub : S_sm ⊆ Icc (-(1 / 5 : ℝ) * Real.sqrt B) ((1 / 5 : ℝ) * Real.sqrt B) := fun x hx => by
      have := abs_lt.mp (show |x| < (1 / 5 : ℝ) * Real.sqrt B from hx); exact ⟨by linarith, by linarith⟩
    have hS_vol : (volume S_sm).toReal ≤ Real.sqrt B := by
      have h1 : volume S_sm ≤ volume (Icc (-(1 / 5 : ℝ) * Real.sqrt B) ((1 / 5 : ℝ) * Real.sqrt B)) :=
        measure_mono hS_sub
      rw [Real.volume_Icc] at h1
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne h1
      rw [ENNReal.toReal_ofReal (by linarith [Real.sqrt_nonneg B])] at h2; linarith [Real.sqrt_nonneg B]
    have h1 : Integrable (S_sm.indicator (fun _ : ℝ => (261 * B) ^ 2)) volume :=
      (integrableOn_const (hs := ((measure_mono hS_sub).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne)).integrable_indicator hS_meas
    have h2 : Integrable (fun x : ℝ => Real.exp (-(x ^ 2) / 50)) volume := by
      have h := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 50 by norm_num)
      refine h.congr (Filter.Eventually.of_forall fun x => by dsimp only; congr 1; ring)
    have hle := integral_mono hIc_dom (h1.add h2) fun x => by
      dsimp only [Pi.add_apply]
      by_cases hx : x ∈ S_sm
      · have hx' : |x| < (1 / 5 : ℝ) * Real.sqrt B := hx
        rw [if_pos hx', Set.indicator_of_mem hx]; linarith [Real.exp_pos (-(x ^ 2) / 50)]
      · have hx' : ¬ |x| < (1 / 5 : ℝ) * Real.sqrt B := hx
        rw [if_neg hx', Set.indicator_of_notMem hx, zero_add]
    have hle' : ∫ x : ℝ, (if |x| < (1 / 5 : ℝ) * Real.sqrt B then (261 * B) ^ 2 else Real.exp (-(x ^ 2) / 50)) ≤
        ∫ x : ℝ, (S_sm.indicator (fun _ : ℝ => (261 * B) ^ 2) x + Real.exp (-(x ^ 2) / 50)) := hle
    rw [integral_add h1 h2, integral_indicator hS_meas, setIntegral_const, Measure.real_def, smul_eq_mul] at hle'
    have hg_val : ∫ x : ℝ, Real.exp (-(x ^ 2) / 50) ≤ 20 := by
      have hEq : (fun x : ℝ => Real.exp (-(x ^ 2) / 50)) = (fun x : ℝ => Real.exp (-(1 / 50 : ℝ) * x ^ 2)) := by
        ext x; congr 1; ring
      rw [hEq, integral_gaussian (1 / 50 : ℝ)]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
    have hrt : Real.sqrt B ≤ B := Real.sqrt_le_iff.mpr ⟨hB_pos.le, by nlinarith⟩
    have hB35 : B ^ (3 : ℕ) ≤ B ^ (5 : ℕ) := pow_le_pow_right₀ hB1 (by norm_num)
    have hB15 : (1 : ℝ) ≤ B ^ (5 : ℕ) := one_le_pow₀ hB1
    calc ∫ x, (if |x| < (1 / 5 : ℝ) * Real.sqrt B then (261 * B) ^ 2 else Real.exp (-(x ^ 2) / 50))
        ≤ (volume S_sm).toReal * (261 * B) ^ 2 + 20 := by linarith only [hle', hg_val]
      _ ≤ B * (261 * B) ^ 2 + 20 := by
          have hvolB : (volume S_sm).toReal ≤ B := hS_vol.trans hrt
          nlinarith only [hvolB, sq_nonneg (261 * B)]
      _ = 68121 * B ^ (3 : ℕ) + 20 := by ring
      _ ≤ 10 ^ 5 * B ^ (5 : ℕ) := by linarith only [hB35, hB15]
  have hIc_g : |∫ x in Iᶜ, gσ x * gψ x| ≤ 10 ^ 5 * B ^ (5 : ℕ) := by
    calc |∫ x in Iᶜ, gσ x * gψ x|
        ≤ ∫ x in Iᶜ, |gσ x * gψ x| := abs_integral_le_integral_abs
      _ ≤ ∫ x in Iᶜ, (if |x| < (1 / 5 : ℝ) * Real.sqrt B then (261 * B) ^ 2 else Real.exp (-(x ^ 2) / 50)) := by
          refine integral_mono_ae (hunit.2.1.integrableOn.abs) hIc_dom.integrableOn
            ((ae_restrict_iff' hI_meas.compl).mpr (Filter.Eventually.of_forall fun x hx => ?_))
          simp only [I, Set.mem_compl_iff, Set.mem_setOf_eq, not_and_or, not_le] at hx
          rcases hx with hlt | hgt
          · dsimp only; rw [if_pos hlt, abs_mul]
            have hb := htail_small x hlt
            nlinarith [abs_nonneg (gσ x), abs_nonneg (gψ x)]
          · dsimp only; rw [if_neg (not_lt.mpr (by linarith [Real.sqrt_nonneg B])), abs_mul]
            have hb := htail_large x hgt
            calc |gσ x| * |gψ x| ≤ Real.exp (-(x ^ 2) / 100) * Real.exp (-(x ^ 2) / 100) :=
                  mul_le_mul hb.1 hb.2.1 (abs_nonneg _) (Real.exp_pos _).le
              _ = Real.exp (-(x ^ 2) / 50) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ ∫ x : ℝ, (if |x| < (1 / 5 : ℝ) * Real.sqrt B then (261 * B) ^ 2 else Real.exp (-(x ^ 2) / 50)) :=
          setIntegral_le_integral hIc_dom (Filter.Eventually.of_forall fun _ => by dsimp only; split_ifs <;> positivity)
      _ ≤ 10 ^ 5 * B ^ (5 : ℕ) := hIc_val
  have hIc_F0 : ∫ x in Iᶜ, F0 x ^ 2 ≤ 10 ^ 5 * B ^ (5 : ℕ) := by
    calc ∫ x in Iᶜ, F0 x ^ 2
        ≤ ∫ x in Iᶜ, (if |x| < (1 / 5 : ℝ) * Real.sqrt B then (261 * B) ^ 2 else Real.exp (-(x ^ 2) / 50)) := by
          refine integral_mono_ae hF0_int.integrableOn hIc_dom.integrableOn
            ((ae_restrict_iff' hI_meas.compl).mpr (Filter.Eventually.of_forall fun x hx => ?_))
          simp only [I, Set.mem_compl_iff, Set.mem_setOf_eq, not_and_or, not_le] at hx
          rcases hx with hlt | hgt
          · dsimp only; rw [if_pos hlt]
            have hb := (htail_small x hlt).2.2
            have hsq := pow_le_pow_left₀ (abs_nonneg _) hb 2; rwa [sq_abs] at hsq
          · dsimp only; rw [if_neg (not_lt.mpr (by linarith [Real.sqrt_nonneg B]))]
            have hb := (htail_large x hgt).2.2
            have hsq := pow_le_pow_left₀ (abs_nonneg _) hb 2
            rw [sq_abs, ← Real.exp_nat_mul] at hsq
            exact hsq.trans_eq (by congr 1; ring)
      _ ≤ ∫ x : ℝ, (if |x| < (1 / 5 : ℝ) * Real.sqrt B then (261 * B) ^ 2 else Real.exp (-(x ^ 2) / 50)) :=
          setIntegral_le_integral hIc_dom (Filter.Eventually.of_forall fun _ => by dsimp only; split_ifs <;> positivity)
      _ ≤ 10 ^ 5 * B ^ (5 : ℕ) := hIc_val
  -- Step 3: On `I`, `gσ x * gψ x = Fm x * Fp x`, expand around `F0`, and apply `FMinus_FPlus_diff_l2_le`:
  obtain ⟨hIm, hIp, hbm, hbp⟩ := FMinus_FPlus_diff_l2_le hρ hlam hA hθ1 hθ2 hB opt
  set F0_norm := Real.sqrt F0_sq
  have hF0_norm_sq : F0_norm ^ 2 = F0_sq := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have hI_split : ∫ x : ℝ, gσ x * gψ x = (∫ x in I, gσ x * gψ x) + ∫ x in Iᶜ, gσ x * gψ x :=
    (integral_add_compl hI_meas hunit.2.1).symm
  have hF0_split : F0_sq = (∫ x in I, F0 x ^ 2) + ∫ x in Iᶜ, F0 x ^ 2 :=
    (integral_add_compl hI_meas hF0_int).symm
  -- Pointwise identity `gσ x * gψ x = Fm x * Fp x` on `I`:
  have hprod_I : ∫ x in I, gσ x * gψ x = ∫ x in I, Fm x * Fp x := by
    refine setIntegral_congr_fun hI_meas fun x hx => ?_
    dsimp only [Fm, Fp]
    have hx_pos : 0 < x ^ 2 / 4 := by
      have : (0 : ℝ) < |x| := lt_of_lt_of_le (by positivity) hx.1
      have : 0 < x ^ 2 := by rw [← sq_abs]; positivity
      positivity
    have hs_pos : 0 < Real.sqrt (canonGammaInput θ B (x ^ 2 / 4)) :=
      Real.sqrt_pos.mpr (by rw [canonGammaInput_eq_exp_H hθ_pos hB_pos hx_pos]; exact Real.exp_pos _)
    field_simp [hs_pos.ne']
  -- Lower bound `∫_I Fm * Fp` via Cauchy–Schwarz on `Fm - F0` and `Fp - F0`:
  have hI_lower : (895 / 1000 : ℝ) * F0_sq - 2 * 10 ^ 5 * B ^ (5 : ℕ) ≤ ∫ x in I, Fm x * Fp x := by
    set dm := fun x => Fm x - F0 x
    set dp := fun x => Fp x - F0 x
    set N_m := Real.sqrt (∫ x in I, dm x ^ 2)
    set N_p := Real.sqrt (∫ x in I, dp x ^ 2)
    have hCS : ∀ (u v : ℝ → ℝ), IntegrableOn (fun x => u x ^ 2) I volume →
        IntegrableOn (fun x => v x ^ 2) I volume →
        IntegrableOn (fun x => u x * v x) I volume →
        -(Real.sqrt (∫ x in I, u x ^ 2) * Real.sqrt (∫ x in I, v x ^ 2)) ≤ ∫ x in I, u x * v x := by
      intro u v hu hv huv
      set a := Real.sqrt (∫ x in I, u x ^ 2)
      set b := Real.sqrt (∫ x in I, v x ^ 2)
      have ha_sq : a ^ 2 = ∫ x in I, u x ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
      have hb_sq : b ^ 2 = ∫ x in I, v x ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
      by_cases ha0 : a = 0
      · have hu0 : ∫ x in I, u x ^ 2 = 0 := by rw [← ha_sq, ha0, zero_pow two_ne_zero]
        have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hu).mp hu0
        have hae0 : ∀ᵐ x ∂(volume.restrict I), u x * v x = 0 := hae.mono fun x hx => by rw [sq_eq_zero_iff.mp hx, zero_mul]
        rw [integral_eq_zero_of_ae hae0, ha0, zero_mul, neg_zero]
      · by_cases hb0 : b = 0
        · have hv0 : ∫ x in I, v x ^ 2 = 0 := by rw [← hb_sq, hb0, zero_pow two_ne_zero]
          have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hv).mp hv0
          have hae0 : ∀ᵐ x ∂(volume.restrict I), u x * v x = 0 := hae.mono fun x hx => by rw [sq_eq_zero_iff.mp hx, mul_zero]
          rw [integral_eq_zero_of_ae hae0, hb0, mul_zero, neg_zero]
        · have ha_pos : 0 < a := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm ha0)
          have hb_pos : 0 < b := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hb0)
          have hnn : 0 ≤ ∫ x in I, (b * u x + a * v x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
          have hexp : ∀ x, (b * u x + a * v x) ^ 2 = b ^ 2 * u x ^ 2 + 2 * a * b * (u x * v x) + a ^ 2 * v x ^ 2 := fun _ => by ring
          simp_rw [hexp] at hnn
          have h12 : IntegrableOn (fun x => b ^ 2 * u x ^ 2 + 2 * a * b * (u x * v x)) I volume :=
            (hu.const_mul _).add (huv.const_mul _)
          rw [integral_add h12 (hv.const_mul _),
            integral_add (hu.const_mul _) (huv.const_mul _),
            integral_const_mul, integral_const_mul, integral_const_mul, ← ha_sq, ← hb_sq] at hnn
          nlinarith [mul_pos ha_pos hb_pos]
    have hcont_dm : ContinuousOn dm I := by
      have hχ_cont : Continuous (fun x : ℝ => Real.sqrt (canonGammaInput θ B (x ^ 2 / 4))) := by
        unfold canonGammaInput gammaInputWeight; fun_prop
      have hg_cont : Continuous gσ := (continuous_evenGaussConvMeasure_one _).sub (continuous_evenGaussConvMeasure_one _)
      have hF0_cont : Continuous F0 := (continuous_evenGaussConvMeasure_one _).sub (continuous_evenGaussConvMeasure_one _)
      exact ((hχ_cont.mul hg_cont).sub hF0_cont).continuousOn
    have hcont_dp : ContinuousOn dp I := by
      have hχ_cont : Continuous (fun x : ℝ => Real.sqrt (canonGammaInput θ B (x ^ 2 / 4))) := by
        unfold canonGammaInput gammaInputWeight; fun_prop
      have hg_cont : Continuous gψ := (continuous_evenGaussConvMeasure_one _).sub (continuous_evenGaussConvMeasure_one _)
      have hF0_cont : Continuous F0 := (continuous_evenGaussConvMeasure_one _).sub (continuous_evenGaussConvMeasure_one _)
      have hFp_cont : ContinuousOn Fp I :=
        (hχ_cont.continuousOn.inv₀ fun x hx => by
          have : (0 : ℝ) < |x| := lt_of_lt_of_le (by positivity) hx.1
          have hx_pos : 0 < x ^ 2 / 4 := by
            have hsq : 0 < x ^ 2 := by rw [← sq_abs]; positivity
            linarith
          exact (Real.sqrt_pos.mpr (by rw [canonGammaInput_eq_exp_H hθ_pos hB_pos hx_pos]; exact Real.exp_pos _)).ne').mul hg_cont.continuousOn
      exact hFp_cont.sub hF0_cont.continuousOn
    have hF0_cont : Continuous F0 := (continuous_evenGaussConvMeasure_one _).sub (continuous_evenGaussConvMeasure_one _)
    have hint_F0dm : IntegrableOn (fun x => F0 x * dm x) I volume :=
      (hF0_int.integrableOn.add hIm).mono'
        ((hF0_cont.continuousOn.mul hcont_dm).aestronglyMeasurable hI_meas)
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (|F0 x| - |dm x|), sq_abs (F0 x), sq_abs (dm x)])
    have hint_F0dp : IntegrableOn (fun x => F0 x * dp x) I volume :=
      (hF0_int.integrableOn.add hIp).mono'
        ((hF0_cont.continuousOn.mul hcont_dp).aestronglyMeasurable hI_meas)
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (|F0 x| - |dp x|), sq_abs (F0 x), sq_abs (dp x)])
    have hint_dmdp : IntegrableOn (fun x => dm x * dp x) I volume :=
      (hIm.add hIp).mono'
        ((hcont_dm.mul hcont_dp).aestronglyMeasurable hI_meas)
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (|dm x| - |dp x|), sq_abs (dm x), sq_abs (dp x)])
    have hexp : ∀ x : ℝ, Fm x * Fp x = F0 x ^ 2 + F0 x * dm x + F0 x * dp x + dm x * dp x := fun x => by
      dsimp only [dm, dp]; ring
    simp_rw [hexp]
    have h12 : IntegrableOn (fun x => F0 x ^ 2 + F0 x * dm x) I volume := hF0_int.integrableOn.add hint_F0dm
    have h123 : IntegrableOn (fun x => F0 x ^ 2 + F0 x * dm x + F0 x * dp x) I volume := h12.add hint_F0dp
    rw [integral_add h123 hint_dmdp, integral_add h12 hint_F0dp, integral_add hF0_int.integrableOn hint_F0dm]
    have hF0I_le : Real.sqrt (∫ x in I, F0 x ^ 2) ≤ F0_norm :=
      Real.sqrt_le_sqrt (setIntegral_le_integral hF0_int (Filter.Eventually.of_forall fun _ => sq_nonneg _))
    have hcs1 := hCS F0 dm hF0_int.integrableOn hIm hint_F0dm
    have hcs2 := hCS F0 dp hF0_int.integrableOn hIp hint_F0dp
    have hcs3 := hCS dm dp hIm hIp hint_dmdp
    have hprod1 : Real.sqrt (∫ x in I, F0 x ^ 2) * N_m ≤ F0_norm * ((5 / 100 : ℝ) * F0_norm + 10 * B ^ (1 / 4 : ℝ)) :=
      mul_le_mul hF0I_le hbm (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hprod2 : Real.sqrt (∫ x in I, F0 x ^ 2) * N_p ≤ F0_norm * ((5 / 100 : ℝ) * F0_norm + 10 * B ^ (1 / 4 : ℝ)) :=
      mul_le_mul hF0I_le hbp (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hprod3 : N_m * N_p ≤ ((5 / 100 : ℝ) * F0_norm + 10 * B ^ (1 / 4 : ℝ)) ^ 2 := by
      rw [sq]; exact mul_le_mul hbm hbp (Real.sqrt_nonneg _) (by positivity)
    have hB12 : (B ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt B := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le, Real.sqrt_eq_rpow]; norm_num
    have hAM : 21 * B ^ (1 / 4 : ℝ) * F0_norm ≤ (2 / 1000 : ℝ) * F0_sq + 75000 * Real.sqrt B := by
      have hsq2 : 0 ≤ (F0_norm / 25 - 270 * B ^ (1 / 4 : ℝ)) ^ 2 := sq_nonneg _
      rw [sub_sq, div_pow, mul_pow, hF0_norm_sq, hB12] at hsq2
      nlinarith [Real.sqrt_nonneg B, Real.sqrt_nonneg F0_sq, Real.rpow_nonneg hB_pos.le (1 / 4 : ℝ)]
    have hrt_le : Real.sqrt B ≤ B ^ (5 : ℕ) := by
      have h1 : Real.sqrt B ≤ B := Real.sqrt_le_iff.mpr ⟨hB_pos.le, by nlinarith⟩
      have h2 : B ≤ B ^ (5 : ℕ) := by simpa using pow_le_pow_right₀ hB1 (by norm_num : 1 ≤ 5)
      linarith
    have hF0I_lb : F0_sq - 10 ^ 5 * B ^ (5 : ℕ) ≤ ∫ x in I, F0 x ^ 2 := by linarith
    have hsq_exp : ((5 / 100 : ℝ) * F0_norm + 10 * B ^ (1 / 4 : ℝ)) ^ 2 =
        (25 / 10000 : ℝ) * F0_sq + B ^ (1 / 4 : ℝ) * F0_norm + 100 * Real.sqrt B := by
      rw [add_sq, mul_pow, mul_pow, hF0_norm_sq, hB12]; ring
    have hF0_mul : F0_norm * ((5 / 100 : ℝ) * F0_norm + 10 * B ^ (1 / 4 : ℝ)) =
        (5 / 100 : ℝ) * F0_sq + 10 * B ^ (1 / 4 : ℝ) * F0_norm := by
      rw [mul_add, ← mul_assoc, mul_comm F0_norm (5 / 100 : ℝ), mul_assoc, ← sq, hF0_norm_sq]; ring
    have h0 : 0 ≤ F0_sq := integral_nonneg fun _ => sq_nonneg _
    have h1 : 0 ≤ Real.sqrt B := Real.sqrt_nonneg B
    linarith [hF0I_lb, hcs1, hcs2, hcs3, hprod1, hprod2, hprod3, hAM, hrt_le, hsq_exp, hF0_mul]
  -- Combine `hI_split`, `hprod_I`, `hI_lower`, `hIc_g`, and `√(4π) < 4`:
  have hpi4 : Real.sqrt (4 * Real.pi) ≤ 4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  have hIc_lb : -(10 ^ 5 * B ^ (5 : ℕ)) ≤ ∫ x in Iᶜ, gσ x * gψ x := (abs_le.mp hIc_g).1
  have htot : (89 / 100 : ℝ) * F0_sq - 3 * 10 ^ 5 * B ^ (5 : ℕ) ≤ ∫ x : ℝ, gσ x * gψ x := by
    have h0 : 0 ≤ F0_sq := integral_nonneg fun _ => sq_nonneg _
    linarith [hI_split, hprod_I, hI_lower, hIc_lb]
  have hmul := mul_le_mul_of_nonneg_left htot (Real.sqrt_nonneg (4 * Real.pi))
  nlinarith [Real.sqrt_nonneg (4 * Real.pi), show (0 : ℝ) ≤ B ^ (5 : ℕ) by positivity]

/-! ## 3. Complete Theorem 2 (eqs. (14), (15), and (16)) -/

/-- Certified Gamma-weight lower bounds for count-coordinate flatness (eq. (16)):
    - On `[1/4, 1/2]`, `gammaWeightH (3/8) x ≥ 2 / 100`.
    - On `[1/2, 3/4]`, `gammaWeightH (5/8) x ≥ 2 / 100`. -/
lemma gammaWeightH_count_flatness_lb :
    (∀ x : ℝ, (1 / 4 : ℝ) ≤ x → x ≤ 1 / 2 → (2 / 100 : ℝ) ≤ gammaWeightH (3 / 8) x) ∧
    (∀ x : ℝ, (1 / 2 : ℝ) ≤ x → x ≤ 3 / 4 → (2 / 100 : ℝ) ≤ gammaWeightH (5 / 8) x) := by
  have hmin : ∀ {θ a b c : ℝ}, 0 < θ → 0 < a → a ≤ θ → θ ≤ b →
      c ≤ gammaWeightH θ a → c ≤ gammaWeightH θ b →
      ∀ x : ℝ, a ≤ x → x ≤ b → c ≤ gammaWeightH θ x := by
    intro θ a b c hθ ha haθ hθb hca hcb x hax hxb
    rcases le_or_gt x θ with hxθ | hxθ
    · have hmono : MonotoneOn (gammaWeightH θ) (Icc a θ) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc a θ)
          (fun t ht => (hasDerivAt_gammaWeightH hθ (lt_of_lt_of_le ha ht.1)).continuousAt.continuousWithinAt)
          (fun t ht => by
            rw [interior_Icc] at ht
            exact (hasDerivAt_gammaWeightH hθ (lt_trans ha ht.1)).differentiableAt.differentiableWithinAt)
          (fun t ht => ?_)
        rw [interior_Icc] at ht
        rw [(hasDerivAt_gammaWeightH hθ (lt_trans ha ht.1)).deriv]
        have : 1 / θ ≤ 1 / t := one_div_le_one_div_of_le (lt_trans ha ht.1) ht.2.le
        linarith
      exact hca.trans (hmono ⟨le_rfl, haθ⟩ ⟨hax, hxθ⟩ hax)
    · have hanti : AntitoneOn (gammaWeightH θ) (Icc θ b) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc θ b)
          (fun t ht => (hasDerivAt_gammaWeightH hθ (lt_of_lt_of_le hθ ht.1)).continuousAt.continuousWithinAt)
          (fun t ht => by
            rw [interior_Icc] at ht
            exact (hasDerivAt_gammaWeightH hθ (lt_trans hθ ht.1)).differentiableAt.differentiableWithinAt)
          (fun t ht => ?_)
        rw [interior_Icc] at ht
        rw [(hasDerivAt_gammaWeightH hθ (lt_trans hθ ht.1)).deriv]
        have : 1 / t ≤ 1 / θ := one_div_le_one_div_of_le hθ ht.1.le
        linarith
      exact hcb.trans (hanti ⟨hxθ.le, hxb⟩ ⟨hθb, le_rfl⟩ hxb)
  have hlog74 : Real.log (7 / 4 : ℝ) ≤ 58 / 100 := by
    have h := log_one_add_div_one_sub_le (show (0 : ℝ) ≤ 3 / 11 by norm_num) (show (3 / 11 : ℝ) < 1 by norm_num)
    have heq : (1 + (3 / 11 : ℝ)) / (1 - 3 / 11) = 7 / 4 := by norm_num
    rw [heq] at h; linarith
  have hlog72 : Real.log (7 / 2 : ℝ) ≤ 14 / 10 := by
    have h1 : Real.log (7 / 2 : ℝ) ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
    have h2 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  have hlog76 : Real.log (7 / 6 : ℝ) ≤ 1 / 6 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 7 / 6 by norm_num)]
  constructor
  · refine hmin (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    · unfold gammaWeightH
      rw [show ((1 / 4 : ℝ) / (7 / 8 : ℝ)) = (7 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv]
      linarith
    · unfold gammaWeightH
      rw [show ((1 / 2 : ℝ) / (7 / 8 : ℝ)) = (7 / 4 : ℝ)⁻¹ by norm_num, Real.log_inv]
      linarith
  · refine hmin (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    · unfold gammaWeightH
      rw [show ((1 / 2 : ℝ) / (7 / 8 : ℝ)) = (7 / 4 : ℝ)⁻¹ by norm_num, Real.log_inv]
      linarith
    · unfold gammaWeightH
      rw [show ((3 / 4 : ℝ) / (7 / 8 : ℝ)) = (7 / 6 : ℝ)⁻¹ by norm_num, Real.log_inv]
      linarith

/-- Lower bound `centralBinomWeight y ≥ (1 / 4) * √B` for `y ≥ B / 4` and `B ≥ 100`. -/
lemma centralBinomWeight_ge_quarter_sqrt {B : ℝ} {y : ℕ} (hB : 100 ≤ B) (hy : B / 4 ≤ (y : ℝ)) :
    (1 / 4 : ℝ) * Real.sqrt B ≤ centralBinomWeight y := by
  have hsq : (y : ℝ) + 1 ≤ centralBinomWeight y ^ 2 := by
    clear hy
    induction y with
    | zero => unfold centralBinomWeight; norm_num
    | succ n ih =>
      rw [centralBinomWeight_succ, mul_div_assoc, mul_pow, div_pow]
      have hpos : (0 : ℝ) < (2 * (n : ℝ) + 1) ^ 2 := by positivity
      have h1 : ((n : ℝ) + 1) * ((2 * (n : ℝ) + 2) ^ 2 / (2 * (n : ℝ) + 1) ^ 2) ≤
          centralBinomWeight n ^ 2 * ((2 * (n : ℝ) + 2) ^ 2 / (2 * (n : ℝ) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_right ih (div_nonneg (sq_nonneg _) (sq_nonneg _))
      have h2 : ((n + 1 : ℕ) : ℝ) + 1 ≤ ((n : ℝ) + 1) * ((2 * (n : ℝ) + 2) ^ 2 / (2 * (n : ℝ) + 1) ^ 2) := by
        rw [← mul_div_assoc, le_div_iff₀ hpos]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      exact h2.trans h1
  have hB_pos : 0 < B := by positivity
  refine (Real.le_sqrt_of_sq_le ?_).trans (by rw [Real.sqrt_sq (centralBinomWeight_pos y).le])
  rw [mul_pow, Real.sq_sqrt hB_pos.le]; linarith

private lemma theorem2_part3_segment_bound (hρ : DigammaInfDivInput) {lam₀ A θ K_cl C_out : ℝ}
    (hlam : 0 ≤ lam₀) (hA_pos : 0 < A) (hB24 : (10 : ℝ) ^ 24 ≤ A + lam₀)
    (hB_out : max ((10 : ℝ) ^ 9) (1000 * lam₀ + 1000) ≤ A + lam₀)
    (hB_logOut : 4800 * Real.log (C_out + 2) ≤ A + lam₀)
    (hCout_pos : 0 < C_out) (hKcl_nn : 0 ≤ K_cl)
    (hθ1 : (1 / 4 : ℝ) ≤ θ) (hθ2 : θ ≤ 3 / 4)
    (opt : ShamaiOptimizer lam₀ A)
    (hqOut_bd : ∀ {B' : ℝ} {y : ℕ}, max ((10 : ℝ) ^ 9) (1000 * lam₀ + 1000) ≤ B' →
      (1 / 100 : ℝ) * B' ≤ (y : ℝ) → (y : ℝ) ≤ (94 / 100 : ℝ) * B' → qOut hρ lam₀ B' y ≤ C_out * Real.exp (-B' / 2400))
    (hWm_bd : Real.sqrt (∑' y : ℕ, WMinus hρ opt θ y ^ 2) ≤ K_cl * (A + lam₀) ^ (5 / 2 : ℝ))
    (S : Finset ℕ)
    (hS : ∀ y ∈ S, (A + lam₀) / 4 ≤ (y : ℝ) ∧ (y : ℝ) ≤ 3 * (A + lam₀) / 4 ∧
      (2 / 100 : ℝ) ≤ gammaWeightH θ ((y : ℝ) / (A + lam₀))) :
    ∑ y ∈ S, (opt.rescaledQ y - digammaWeight y) ^ 2 ≤
      (8 * K_cl ^ 2 + 2) * (A + lam₀) ^ (9 / 2 : ℝ) * Real.exp (-(25 / 1000000 : ℝ) * (A + lam₀) ^ (1 / 3 : ℝ)) := by
  set B : ℝ := A + lam₀
  set k : ℕ := gammaWeightK B
  have hB_pos : 0 < B := by positivity
  have hB9 : (10 : ℝ) ^ 9 ≤ B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hWm_sum := (WMinus_norm_sq_le hρ hlam hA_pos hθ1 hθ2 hB9 opt).1
  have hWm_sq : ∑' y : ℕ, WMinus hρ opt θ y ^ 2 ≤ K_cl ^ 2 * B ^ (5 : ℕ) := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hWm_bd 2
    rw [Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _), mul_pow,
      ← Real.rpow_natCast (B ^ (5 / 2 : ℝ)) 2, ← Real.rpow_mul hB_pos.le] at h
    norm_num at h; exact h
  have hpt_decomp : ∀ y ∈ S, (opt.rescaledQ y - digammaWeight y) ^ 2 ≤
      2 * (∫ u, poissonPmf u y ∂(rhoBulk hρ lam₀ B) - ∫ u, poissonPmf u y ∂opt.rescaledInput) ^ 2 +
      2 * qOut hρ lam₀ B y ^ 2 := fun y _ => by
    have h1 : opt.rescaledQ y - digammaWeight y =
        -(∫ u, poissonPmf u y ∂(rhoBulk hρ lam₀ B) - ∫ u, poissonPmf u y ∂opt.rescaledInput) - qOut hρ lam₀ B y := by
      unfold qOut; rw [rescaledQ_eq_integral hlam opt y]; ring
    rw [h1]; nlinarith only [sq_nonneg ((∫ u, poissonPmf u y ∂(rhoBulk hρ lam₀ B) - ∫ u, poissonPmf u y ∂opt.rescaledInput) - qOut hρ lam₀ B y)]
  have hS_Wm : ∑ y ∈ S, matchedOutputWeight θ B y * centralBinomWeight y *
      (∫ u, poissonPmf u y ∂(rhoBulk hρ lam₀ B) - ∫ u, poissonPmf u y ∂opt.rescaledInput) ^ 2 ≤
      K_cl ^ 2 * B ^ (5 : ℕ) := by
    have hEq : ∀ y : ℕ, matchedOutputWeight θ B y * centralBinomWeight y *
        (∫ u, poissonPmf u y ∂(rhoBulk hρ lam₀ B) - ∫ u, poissonPmf u y ∂opt.rescaledInput) ^ 2 =
        WMinus hρ opt θ y ^ 2 := fun y => by
      unfold WMinus; rw [mul_pow, Real.sq_sqrt (mul_nonneg (matchedOutputWeight_pos hθ1 hθ2 hB9 y).le (centralBinomWeight_pos y).le)]
    simp_rw [hEq]
    exact (hWm_sum.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans hWm_sq
  have hB13 : (10 : ℝ) ^ 8 ≤ B ^ (1 / 3 : ℝ) := by
    have ha := Real.rpow_le_rpow (by positivity) hB24 (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    rw [← Real.rpow_natCast (10 : ℝ) 24, ← Real.rpow_mul (by norm_num)] at ha; norm_num at ha ⊢; exact ha
  have hB23 : B ^ (-(2 / 3 : ℝ)) ≤ 1 / 100 := by
    rw [Real.rpow_neg hB_pos.le, inv_le_comm₀ (Real.rpow_pos_of_pos hB_pos _) (by norm_num)]
    have ha := Real.rpow_le_rpow (by positivity) hB24 (show (0 : ℝ) ≤ 2 / 3 by norm_num)
    rw [← Real.rpow_natCast (10 : ℝ) 24, ← Real.rpow_mul (by norm_num)] at ha; norm_num at ha ⊢; linarith
  have hk_ge : (9 / 10000 : ℝ) * B ^ (1 / 3 : ℝ) ≤ (k : ℝ) := by
    have h1 := Nat.sub_one_lt_floor ((1 / 1000 : ℝ) * B ^ (1 / 3 : ℝ))
    dsimp only [k, gammaWeightK]; linarith
  have hchi_lb : ∀ y ∈ S, Real.exp ((25 / 1000000 : ℝ) * B ^ (1 / 3 : ℝ)) ≤ matchedOutputWeight θ B y := by
    intro y hy
    obtain ⟨hy1, hy2, hH⟩ := hS y hy
    have hmatched := (gamma_conjugation_factor_and_weight_bounds (y := y) hθ1 hθ2 hB9 (by linarith) (by linarith)).2.2.1
    have hy_pos : (0 : ℝ) < (y : ℝ) := by linarith
    rw [canonGammaInput_eq_exp_H (by linarith) hB_pos hy_pos] at hmatched
    have hhalf : Real.exp (-(1 : ℝ)) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]; exact (inv_le_inv₀ (Real.exp_pos 1) (by norm_num)).mpr (by linarith [Real.exp_one_gt_d9])
    calc Real.exp ((25 / 1000000 : ℝ) * B ^ (1 / 3 : ℝ))
        ≤ Real.exp (2 * (k : ℝ) * gammaWeightH θ ((y : ℝ) / B) - 1) := by
          apply Real.exp_le_exp.mpr; nlinarith
      _ = Real.exp (-(1 : ℝ)) * Real.exp (2 * (k : ℝ) * gammaWeightH θ ((y : ℝ) / B)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ (1 / 2 : ℝ) * Real.exp (2 * (k : ℝ) * gammaWeightH θ ((y : ℝ) / B)) :=
          mul_le_mul_of_nonneg_right hhalf (Real.exp_pos _).le
      _ ≤ matchedOutputWeight θ B y := hmatched
  have hbulk_bd := theorem2_count_flatness_from_weighted_l2 hB_pos (sq_nonneg K_cl)
    (show (0 : ℝ) < 1 / 4 by norm_num) hS_Wm
    (fun y hy => centralBinomWeight_ge_quarter_sqrt (by linarith) (hS y hy).1) hchi_lb
  have hqOut_sum : ∑ y ∈ S, qOut hρ lam₀ B y ^ 2 ≤ B ^ (9 / 2 : ℝ) * Real.exp (-(25 / 1000000 : ℝ) * B ^ (1 / 3 : ℝ)) := by
    have hB13_le : B ^ (1 / 3 : ℝ) ≤ B :=
      calc B ^ (1 / 3 : ℝ) ≤ B ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
        _ = B := Real.rpow_one B
    have hterm_out : ∀ y ∈ S, qOut hρ lam₀ B y ^ 2 ≤ Real.exp (-(25 / 1000000 : ℝ) * B ^ (1 / 3 : ℝ)) := by
      intro y hy
      obtain ⟨hy1, hy2, _⟩ := hS y hy
      have h1 := hqOut_bd (y := y) hB_out (by linarith) (by linarith)
      have hC_exp : C_out * Real.exp (-B / 2400) ≤ Real.exp (-B / 4800) := by
        have hC_le : C_out ≤ Real.exp (B / 4800) := by
          have hle : Real.log (C_out + 2) ≤ B / 4800 := by linarith
          have := Real.exp_le_exp.mpr hle
          rw [Real.exp_log (by linarith)] at this; linarith
        calc C_out * Real.exp (-B / 2400) ≤ Real.exp (B / 4800) * Real.exp (-B / 2400) :=
              mul_le_mul_of_nonneg_right hC_le (Real.exp_pos _).le
          _ = Real.exp (-B / 4800) := by rw [← Real.exp_add]; congr 1; ring
      have hsq := pow_le_pow_left₀ (qOut_nonneg hρ y) (h1.trans hC_exp) 2
      rw [← Real.exp_nat_mul] at hsq
      exact hsq.trans (Real.exp_le_exp.mpr (by nlinarith))
    have hcard : (S.card : ℝ) ≤ B ^ (9 / 2 : ℝ) := by
      have hsub : S ⊆ Finset.range (Nat.floor (3 * B / 4) + 1) := fun y hy => by
        rw [Finset.mem_range, Nat.lt_succ_iff]
        exact Nat.le_floor (hS y hy).2.1
      have hc1 : (S.card : ℝ) ≤ ((Nat.floor (3 * B / 4) + 1 : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
      have hc2 : ((Nat.floor (3 * B / 4) + 1 : ℕ) : ℝ) ≤ B := by
        push_cast; linarith [Nat.floor_le (show (0 : ℝ) ≤ 3 * B / 4 by positivity)]
      have hc3 : B ≤ B ^ (9 / 2 : ℝ) :=
        calc B = B ^ (1 : ℝ) := (Real.rpow_one B).symm
          _ ≤ B ^ (9 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
      linarith
    calc ∑ y ∈ S, qOut hρ lam₀ B y ^ 2 ≤ ∑ _y ∈ S, Real.exp (-(25 / 1000000 : ℝ) * B ^ (1 / 3 : ℝ)) :=
          Finset.sum_le_sum hterm_out
      _ = (S.card : ℝ) * Real.exp (-(25 / 1000000 : ℝ) * B ^ (1 / 3 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ B ^ (9 / 2 : ℝ) * Real.exp (-(25 / 1000000 : ℝ) * B ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
  calc ∑ y ∈ S, (opt.rescaledQ y - digammaWeight y) ^ 2
      ≤ ∑ y ∈ S, (2 * (∫ u, poissonPmf u y ∂(rhoBulk hρ lam₀ B) - ∫ u, poissonPmf u y ∂opt.rescaledInput) ^ 2 +
          2 * qOut hρ lam₀ B y ^ 2) := Finset.sum_le_sum hpt_decomp
    _ = 2 * (∑ y ∈ S, (∫ u, poissonPmf u y ∂(rhoBulk hρ lam₀ B) - ∫ u, poissonPmf u y ∂opt.rescaledInput) ^ 2) +
        2 * (∑ y ∈ S, qOut hρ lam₀ B y ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * ((K_cl ^ 2 / (1 / 4 : ℝ)) * B ^ (9 / 2 : ℝ) * Real.exp (-(25 / 1000000 : ℝ) * B ^ (1 / 3 : ℝ))) +
        2 * (B ^ (9 / 2 : ℝ) * Real.exp (-(25 / 1000000 : ℝ) * B ^ (1 / 3 : ℝ))) := by
        have h1 := hbulk_bd; rw [← neg_mul] at h1; linarith only [h1, hqOut_sum]
    _ = (8 * K_cl ^ 2 + 2) * B ^ (9 / 2 : ℝ) * Real.exp (-(25 / 1000000 : ℝ) * B ^ (1 / 3 : ℝ)) := by ring

set_option maxHeartbeats 1200000 in
/-- **Theorem 2 (Complete — Exponential Interior Flatness of the Optimal DTPC Output, eqs. (14)–(16)):**
    For every fixed `lam₀ ≥ 0`, there exist constants `B₀ ≥ 10^24` and `C > 0` (depending only on `lam₀`)
    such that for all `A ≥ 1` with `B := A + lam₀ ≥ B₀`, every `opt : ShamaiOptimizer lam₀ A`,
    and every `θ ∈ [1/4, 3/4]` with `s := 2 √(θ B)`:
    1. (eq. (14)) `‖φ * ν̃_θ‖_{L²(ℝ)} ≤ C * B^{5/2}` and `‖ψ_θ^{1/2} (φ * σ̃)‖_{L²(I)} ≤ C * B^{5/2}`,
    2. (eq. (15)) `∫_{s - B^{1/4}}^{s + B^{1/4}} (φ * σ̃)(x)^2 dx ≤ C * B^5 * exp(-2 k H_θ(θ))`,
    3. (eq. (16)) `∑_{B/4 ≤ y ≤ 3B/4} (q_A(y) - q(y))^2 ≤ C * B^{9/2} * exp(-(25 / 1000000) * B^{1/3})`. -/
theorem theorem2_exp_flatness_full (hρ : DigammaInfDivInput) {lam₀ : ℝ} (hlam : 0 ≤ lam₀) :
    ∃ (B₀ C : ℝ), (10 : ℝ) ^ 24 ≤ B₀ ∧ 0 < C ∧
      ∀ {A : ℝ} (hA : 1 ≤ A) (hB : B₀ ≤ A + lam₀) (opt : ShamaiOptimizer lam₀ A),
        let B := A + lam₀
        let k := gammaWeightK B
        let I : Set ℝ := {x : ℝ | (1 / 5 : ℝ) * Real.sqrt B ≤ |x| ∧ |x| ≤ (12 / 5 : ℝ) * Real.sqrt B}
        (∀ {θ : ℝ}, (1 / 4 : ℝ) ≤ θ → θ ≤ 3 / 4 →
          let F0 := fun x : ℝ =>
            evenGaussConvMeasure 1 (rhoBulkHalf hρ lam₀ B θ) x -
            evenGaussConvMeasure 1 (rescaledInputHalf opt θ) x
          let Fm := fun x : ℝ =>
            Real.sqrt (canonGammaInput θ B (x ^ 2 / 4)) *
              (evenGaussConvMeasure 1 (rhoBulk hρ lam₀ B) x -
               evenGaussConvMeasure 1 opt.rescaledInput x)
          let s := 2 * Real.sqrt (θ * B)
          Real.sqrt (∫ x : ℝ, F0 x ^ 2) ≤ C * B ^ (5 / 2 : ℝ) ∧
          Real.sqrt (∫ x in I, Fm x ^ 2) ≤ C * B ^ (5 / 2 : ℝ) ∧
          ∫ x in Icc (s - B ^ (1 / 4 : ℝ)) (s + B ^ (1 / 4 : ℝ)),
            (evenGaussConvMeasure 1 (rhoBulk hρ lam₀ B) x -
             evenGaussConvMeasure 1 opt.rescaledInput x) ^ 2 ≤
            C * B ^ (5 : ℕ) * Real.exp (-(2 * (k : ℝ) * gammaWeightH θ θ))) ∧
        (∑ y ∈ (Finset.range (Nat.floor (3 * B / 4) + 1)).filter (fun (y : ℕ) => B / 4 ≤ (y : ℝ)),
            (opt.rescaledQ y - digammaWeight y) ^ 2 ≤
          C * B ^ (9 / 2 : ℝ) * Real.exp (-(25 / 1000000 : ℝ) * B ^ (1 / 3 : ℝ))) := by
  obtain ⟨B₀_kkt, M_R, C_0, hB₀_kkt, hMR_pos, hC0_pos, hkkt⟩ := kkt_energy_and_remainder_bounds hρ hlam
  obtain ⟨C_out, hCout_pos, hqOut_bd⟩ := qOut_bulk_le_exp hρ hlam
  set B₀ : ℝ := max (max B₀_kkt ((10 : ℝ) ^ 24)) (max (1000 * lam₀ + 1000) (4800 * Real.log (C_out + 2)))
  have hB₀_24 : (10 : ℝ) ^ 24 ≤ B₀ := (le_max_right _ _).trans (le_max_left _ _)
  set K_cl : ℝ := 4 * (5 * c₀ * M_R + 2 * Real.sqrt (C_0 + 2 * 10 ^ 6 + 2 * 2000))
  have hKcl_pos : 0 < K_cl := by
    dsimp only [K_cl]; have hc₀ : 0 < c₀ := by unfold c₀; positivity
    positivity
  set C_final : ℝ := max (10 * (K_cl + 2000)) (20 * (K_cl + 2000) ^ 2 + 100)
  refine ⟨B₀, C_final, hB₀_24, by positivity, fun {A} hA hB opt => ?_⟩
  intro B k I
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hB24 : (10 : ℝ) ^ 24 ≤ B := hB₀_24.trans hB
  have hB9 : (10 : ℝ) ^ 9 ≤ B := by linarith
  have hB8 : (10 : ℝ) ^ 8 ≤ B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hA_pos : 0 < A := by linarith
  have hB_kkt : B₀_kkt ≤ B := ((le_max_left _ _).trans (le_max_left _ _)).trans hB
  have hB_out : max ((10 : ℝ) ^ 9) (1000 * lam₀ + 1000) ≤ B :=
    max_le hB9 (((le_max_left _ _).trans (le_max_right _ _)).trans hB)
  have hB_logOut : 4800 * Real.log (C_out + 2) ≤ B :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hB
  -- Core closing bound for any `θ ∈ [1/4, 3/4]`:
  have hclose : ∀ {θ : ℝ}, (1 / 4 : ℝ) ≤ θ → θ ≤ 3 / 4 →
      let F0 := fun x : ℝ =>
        evenGaussConvMeasure 1 (rhoBulkHalf hρ lam₀ B θ) x -
        evenGaussConvMeasure 1 (rescaledInputHalf opt θ) x
      Real.sqrt (∑' y : ℕ, WMinus hρ opt θ y ^ 2) ≤ K_cl * B ^ (5 / 2 : ℝ) ∧
      Real.sqrt (∫ x : ℝ, F0 x ^ 2) ≤ (K_cl + 2000) * B ^ (5 / 2 : ℝ) := by
    intro θ hθ1 hθ2 F0
    have hkkt' := hkkt hA hB_kkt hθ1 hθ2 opt
    have hWm := WMinus_norm_sq_le hρ hlam hA_pos hθ1 hθ2 hB9 opt
    have hWp := WPlus_norm_sq_le hρ hlam hA_pos hθ1 hθ2 hB9 opt
    have hlow := WMinus_WPlus_inner_lower hρ hlam hA_pos hθ1 hθ2 hB24 opt
    set sB : ℝ := B ^ (5 / 2 : ℝ)
    have hsB_pos : 0 < sB := Real.rpow_pos_of_pos hB_pos _
    have hsB_sq : sB ^ 2 = B ^ (5 : ℕ) := by
      dsimp only [sB]; rw [← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le]; norm_num
    set W_m := Real.sqrt (∑' y : ℕ, WMinus hρ opt θ y ^ 2)
    set W_p := Real.sqrt (∑' y : ℕ, WPlus hρ opt θ y ^ 2)
    set R_norm := Real.sqrt (∑' y : ℕ, kktRemainder hρ opt θ y ^ 2)
    set F0_norm := Real.sqrt (∫ x : ℝ, F0 x ^ 2)
    set inner_W := ∑' y : ℕ, WMinus hρ opt θ y * WPlus hρ opt θ y
    have hWm_sq : W_m ^ 2 = ∑' y : ℕ, WMinus hρ opt θ y ^ 2 := Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)
    have hWp_sq : W_p ^ 2 = ∑' y : ℕ, WPlus hρ opt θ y ^ 2 := Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)
    have hF0_sq : F0_norm ^ 2 = ∫ x : ℝ, (evenGaussConvMeasure 1 (rhoBulkHalf hρ lam₀ B θ) x -
        evenGaussConvMeasure 1 (rescaledInputHalf opt θ) x) ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    have hcl := theorem2_quadratic_energy_closing (B := 1)
      (W_m := W_m / sB) (W_p := W_p / sB) (R_norm := R_norm / sB) (F0 := F0_norm / sB)
      (inner_W := inner_W / sB ^ 2) (M_R := M_R) (C_0 := C_0) (C_1 := 2 * 10 ^ 6) (C_2 := 2000)
      le_rfl (by positivity) (by positivity) (by positivity) (by positivity)
      hMR_pos.le hC0_pos.le (by norm_num) (by norm_num)
      (by
        rw [div_le_iff₀ (sq_pos_of_pos hsB_pos)]
        have h1 := hkkt'.2.2
        have hEq : ((1 / 10 : ℝ) * (W_m / sB) ^ 2 + c₀ * (R_norm / sB) * (W_p / sB + W_m / sB) + C_0) * sB ^ 2 =
            (1 / 10 : ℝ) * W_m ^ 2 + c₀ * R_norm * (W_p + W_m) + C_0 * B ^ (5 : ℕ) := by
          rw [← hsB_sq]; field_simp [hsB_pos.ne']
        linarith)
      (by
        rw [Real.one_rpow, mul_one, div_le_iff₀ hsB_pos]
        have h1 := hkkt'.2.1
        have hEq : (1 / (20 * c₀) * (W_m / sB) + M_R) * sB = 1 / (20 * c₀) * W_m + M_R * sB := by
          field_simp [hsB_pos.ne']
        linarith)
      (by
        rw [div_pow, div_le_iff₀ (sq_pos_of_pos hsB_pos)]
        have h1 := hWm.2
        have hEq : ((5 / 4 : ℝ) * Real.sqrt (4 * Real.pi) * (F0_norm / sB) ^ 2 + 2000) * sB ^ 2 =
            (5 / 4 : ℝ) * Real.sqrt (4 * Real.pi) * F0_norm ^ 2 + 2000 * B ^ (5 : ℕ) := by
          rw [← hsB_sq]; field_simp [hsB_pos.ne']
        dsimp only [B, F0] at h1 hEq hWm_sq hF0_sq; rw [hWm_sq]; rw [hF0_sq] at hEq; linarith only [h1, hEq])
      (by
        rw [div_pow, div_le_iff₀ (sq_pos_of_pos hsB_pos)]
        have h1 := hWp.2
        have hEq : ((5 / 4 : ℝ) * Real.sqrt (4 * Real.pi) * (F0_norm / sB) ^ 2 + 2000) * sB ^ 2 =
            (5 / 4 : ℝ) * Real.sqrt (4 * Real.pi) * F0_norm ^ 2 + 2000 * B ^ (5 : ℕ) := by
          rw [← hsB_sq]; field_simp [hsB_pos.ne']
        dsimp only [B, F0] at h1 hEq hWp_sq hF0_sq; rw [hWp_sq]; rw [hF0_sq] at hEq; linarith only [h1, hEq])
      (by
        rw [le_div_iff₀ (sq_pos_of_pos hsB_pos)]
        have hEq : ((89 / 100 : ℝ) * Real.sqrt (4 * Real.pi) * (F0_norm / sB) ^ 2 - 2 * 10 ^ 6) * sB ^ 2 =
            (89 / 100 : ℝ) * Real.sqrt (4 * Real.pi) * F0_norm ^ 2 - 2 * 10 ^ 6 * B ^ (5 : ℕ) := by
          rw [← hsB_sq]; field_simp [hsB_pos.ne']
        dsimp only [B, F0] at hlow hEq hF0_sq; rw [hF0_sq] at hEq; linarith only [hlow, hEq])
    rw [Real.one_rpow, mul_one, div_le_iff₀ hsB_pos] at hcl
    refine ⟨hcl, ?_⟩
    have hCS_W : inner_W ≤ W_m ^ 2 + (1 / 4 : ℝ) * W_p ^ 2 := by
      have hterm : ∀ y : ℕ, WMinus hρ opt θ y * WPlus hρ opt θ y ≤
          WMinus hρ opt θ y ^ 2 + (1 / 4 : ℝ) * WPlus hρ opt θ y ^ 2 := fun y => by
        nlinarith [sq_nonneg (WMinus hρ opt θ y - (1 / 2 : ℝ) * WPlus hρ opt θ y)]
      have hprod_sum : Summable (fun y : ℕ => WMinus hρ opt θ y * WPlus hρ opt θ y) := by
        have hdom : ∀ y : ℕ, ‖WMinus hρ opt θ y * WPlus hρ opt θ y‖ ≤ WMinus hρ opt θ y ^ 2 + WPlus hρ opt θ y ^ 2 := fun y => by
          rw [Real.norm_eq_abs, abs_mul]; nlinarith [sq_nonneg (|WMinus hρ opt θ y| - |WPlus hρ opt θ y|), sq_abs (WMinus hρ opt θ y), sq_abs (WPlus hρ opt θ y)]
        exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom (hWm.1.add hWp.1)).of_norm
      have hle := hprod_sum.tsum_le_tsum hterm (hWm.1.add (hWp.1.mul_left (1 / 4 : ℝ)))
      rw [hWm.1.tsum_add (hWp.1.mul_left _), tsum_mul_left] at hle
      linarith
    have hWm_sq_le : W_m ^ 2 ≤ K_cl ^ 2 * B ^ (5 : ℕ) := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hcl 2
      rwa [mul_pow, hsB_sq] at this
    have hpi3 : (3 : ℝ) ≤ Real.sqrt (4 * Real.pi) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith [Real.pi_gt_three])
    have hF0_sq_nn : 0 ≤ F0_norm ^ 2 := sq_nonneg _
    have hS_le : (1 / 2 : ℝ) * (Real.sqrt (4 * Real.pi) * F0_norm ^ 2) ≤
        (K_cl ^ 2 + 2001000) * B ^ (5 : ℕ) := by
      have h1 := hlow; have h2 := hWp.2
      nlinarith [Real.sqrt_nonneg (4 * Real.pi)]
    have hF0_sq_le : F0_norm ^ 2 ≤ (K_cl + 2000) ^ 2 * B ^ (5 : ℕ) := by
      have h1 : (3 / 2 : ℝ) * F0_norm ^ 2 ≤ (1 / 2 : ℝ) * (Real.sqrt (4 * Real.pi) * F0_norm ^ 2) := by
        nlinarith
      nlinarith [show (0 : ℝ) ≤ B ^ (5 : ℕ) by positivity]
    have hrt := Real.sqrt_le_sqrt hF0_sq_le
    rw [Real.sqrt_sq (Real.sqrt_nonneg _), ← hsB_sq, ← mul_pow, Real.sqrt_sq (by positivity)] at hrt
    exact hrt
  haveI : IsFiniteMeasure (rhoBulk hρ lam₀ B) := rhoBulk_isFiniteMeasure hρ hlam (by dsimp [B]; linarith)
  haveI : IsFiniteMeasure opt.rescaledInput := rescaledInput_isFiniteMeasure opt
  constructor
  · -- Parts 1 & 2 (eqs. (14) and (15)) uniformly over `θ ∈ [1/4, 3/4]`:
    intro θ hθ1 hθ2 F0 Fm s
    haveI : IsFiniteMeasure (rhoBulkHalf hρ lam₀ B θ) :=
      withDensity_isFiniteMeasure_of_le (Real.sqrt_nonneg _)
        ((by rw [ae_iff]; exact measure_mono_null (fun u hu => by simpa using hu) (rhoBulk_Iio_zero hρ hlam) :
          ∀ᵐ u ∂(rhoBulk hρ lam₀ B), 0 ≤ u).mono fun u hu => Real.sqrt_le_sqrt (canonGammaInput_le_exp_diag (by linarith) hB_pos hu))
    haveI : IsFiniteMeasure (rescaledInputHalf opt θ) :=
      withDensity_isFiniteMeasure_of_le (Real.sqrt_nonneg _)
        ((by rw [ae_iff]; exact measure_mono_null (fun u hu => by simpa using hu) (rescaledInput_Iio_zero hlam opt) :
          ∀ᵐ u ∂opt.rescaledInput, 0 ≤ u).mono fun u hu => Real.sqrt_le_sqrt (canonGammaInput_le_exp_diag (by linarith) hB_pos hu))
    obtain ⟨_, hF0_le⟩ := hclose hθ1 hθ2
    obtain ⟨hIm, _, hbm, _⟩ := FMinus_FPlus_diff_l2_le hρ hlam hA_pos hθ1 hθ2 hB24 opt
    have hF0_le_C : Real.sqrt (∫ x : ℝ, F0 x ^ 2) ≤ C_final * B ^ (5 / 2 : ℝ) :=
      hF0_le.trans (mul_le_mul_of_nonneg_right
        (by linarith [le_max_left (10 * (K_cl + 2000)) (20 * (K_cl + 2000) ^ 2 + 100)]) (by positivity))
    have hFm_le : Real.sqrt (∫ x in I, Fm x ^ 2) ≤ 2 * (K_cl + 2000) * B ^ (5 / 2 : ℝ) := by
      have hF0_int : Integrable (fun x : ℝ => F0 x ^ 2) volume :=
        (evenHermiteConvDiff_l2_eq_plancherel 0 (rhoBulkHalf hρ lam₀ B θ) (rescaledInputHalf opt θ)).1.congr
          (Filter.Eventually.of_forall fun x => by simp [F0, evenHermiteConvMeasure_zero])
      have hFm_int : IntegrableOn (fun x => Fm x ^ 2) I volume := by
        have hcont : Continuous Fm := by
          have h1 : Continuous (fun x : ℝ => Real.sqrt (canonGammaInput θ B (x ^ 2 / 4))) := by
            unfold canonGammaInput gammaInputWeight; fun_prop
          exact h1.mul ((continuous_evenGaussConvMeasure_one _).sub (continuous_evenGaussConvMeasure_one _))
        refine ((hIm.const_mul 2).add (hF0_int.integrableOn.const_mul 2)).mono'
          ((hcont.pow 2).aestronglyMeasurable.restrict) (Filter.Eventually.of_forall fun x => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (Fm x - 2 * F0 x)]
      have hint_le : ∫ x in I, Fm x ^ 2 ≤ 2 * (∫ x in I, (Fm x - F0 x) ^ 2) + 2 * (∫ x : ℝ, F0 x ^ 2) := by
        have h1 : ∫ x in I, Fm x ^ 2 ≤ ∫ x in I, (2 * (Fm x - F0 x) ^ 2 + 2 * F0 x ^ 2) :=
          integral_mono hFm_int ((hIm.const_mul 2).add (hF0_int.integrableOn.const_mul 2)) fun x => by
            nlinarith [sq_nonneg (Fm x - 2 * F0 x)]
        rw [integral_add (hIm.const_mul 2) (hF0_int.integrableOn.const_mul 2),
          integral_const_mul, integral_const_mul] at h1
        have h2 : ∫ x in I, F0 x ^ 2 ≤ ∫ x : ℝ, F0 x ^ 2 :=
          setIntegral_le_integral hF0_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        linarith
      have hbm_sq : ∫ x in I, (Fm x - F0 x) ^ 2 ≤ ((5 / 100 : ℝ) * Real.sqrt (∫ x : ℝ, F0 x ^ 2) + 10 * B ^ (1 / 4 : ℝ)) ^ 2 := by
        have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hbm 2
        rwa [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at h
      have hB14_le : B ^ (1 / 4 : ℝ) ≤ B ^ (5 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
      have hF0_sq_le : ∫ x : ℝ, F0 x ^ 2 ≤ ((K_cl + 2000) * B ^ (5 / 2 : ℝ)) ^ 2 := by
        have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hF0_le 2
        rwa [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at h
      have hdm_le : (5 / 100 : ℝ) * Real.sqrt (∫ x : ℝ, F0 x ^ 2) + 10 * B ^ (1 / 4 : ℝ) ≤
          (K_cl + 2000) * B ^ (5 / 2 : ℝ) := by nlinarith [Real.rpow_pos_of_pos hB_pos (5 / 2 : ℝ)]
      have hdm_sq_le : ∫ x in I, (Fm x - F0 x) ^ 2 ≤ ((K_cl + 2000) * B ^ (5 / 2 : ℝ)) ^ 2 :=
        hbm_sq.trans (pow_le_pow_left₀ (by positivity) hdm_le 2)
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith
    have hFm_le_C : Real.sqrt (∫ x in I, Fm x ^ 2) ≤ C_final * B ^ (5 / 2 : ℝ) :=
      hFm_le.trans (mul_le_mul_of_nonneg_right
        (by linarith [le_max_left (10 * (K_cl + 2000)) (20 * (K_cl + 2000) ^ 2 + 100)]) (by positivity))
    have hlocal : ∫ x in Icc (s - B ^ (1 / 4 : ℝ)) (s + B ^ (1 / 4 : ℝ)),
        (evenGaussConvMeasure 1 (rhoBulk hρ lam₀ B) x - evenGaussConvMeasure 1 opt.rescaledInput x) ^ 2 ≤
        C_final * B ^ (5 : ℕ) * Real.exp (-(2 * (k : ℝ) * gammaWeightH θ θ)) := by
      set J : Set ℝ := Icc (s - B ^ (1 / 4 : ℝ)) (s + B ^ (1 / 4 : ℝ))
      have hB14_rt : B ^ (1 / 4 : ℝ) ≤ (1 / 100 : ℝ) * Real.sqrt B := by
        rw [Real.sqrt_eq_rpow]
        have h1 : B ^ (1 / 2 : ℝ) = B ^ (1 / 4 : ℝ) * B ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hB_pos]; norm_num
        have h2 : (100 : ℝ) ≤ B ^ (1 / 4 : ℝ) := by
          have := Real.rpow_le_rpow (by positivity) hB8 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
          rw [← Real.rpow_natCast (10 : ℝ) 8, ← Real.rpow_mul (by norm_num)] at this; norm_num at this; exact this
        nlinarith [Real.rpow_pos_of_pos hB_pos (1 / 4 : ℝ)]
      have hs_lb : Real.sqrt B ≤ s := by
        dsimp only [s]; rw [Real.sqrt_mul (by linarith)]
        have : (1 / 2 : ℝ) ≤ Real.sqrt θ := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
        nlinarith [Real.sqrt_nonneg B]
      have hs_ub : s ≤ 2 * Real.sqrt B := by
        dsimp only [s]; rw [Real.sqrt_mul (by linarith)]
        have : Real.sqrt θ ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
        nlinarith [Real.sqrt_nonneg B]
      have hJ_sub_I : J ⊆ I := fun x hx => by
        have hx1 : (1 / 5 : ℝ) * Real.sqrt B ≤ x := by linarith [hx.1]
        have hx2 : x ≤ (12 / 5 : ℝ) * Real.sqrt B := by linarith [hx.2]
        change (1 / 5 : ℝ) * Real.sqrt B ≤ |x| ∧ |x| ≤ (12 / 5 : ℝ) * Real.sqrt B
        rw [abs_of_pos (lt_of_lt_of_le (by positivity) hx1)]
        exact ⟨hx1, hx2⟩
      have hg_int_J : IntegrableOn (fun x => (evenGaussConvMeasure 1 (rhoBulk hρ lam₀ B) x -
          evenGaussConvMeasure 1 opt.rescaledInput x) ^ 2) J volume :=
        (((continuous_evenGaussConvMeasure_one _).sub (continuous_evenGaussConvMeasure_one _)).pow 2).continuousOn.integrableOn_Icc
      have hFm_int_I : IntegrableOn (fun x => Fm x ^ 2) I volume := by
        have hF0_int : Integrable (fun x : ℝ => F0 x ^ 2) volume :=
          (evenHermiteConvDiff_l2_eq_plancherel 0 (rhoBulkHalf hρ lam₀ B θ) (rescaledInputHalf opt θ)).1.congr
            (Filter.Eventually.of_forall fun x => by simp [F0, evenHermiteConvMeasure_zero])
        have hcont : Continuous Fm := by
          have h1 : Continuous (fun x : ℝ => Real.sqrt (canonGammaInput θ B (x ^ 2 / 4))) := by
            unfold canonGammaInput gammaInputWeight; fun_prop
          exact h1.mul ((continuous_evenGaussConvMeasure_one _).sub (continuous_evenGaussConvMeasure_one _))
        refine ((hIm.const_mul 2).add (hF0_int.integrableOn.const_mul 2)).mono'
          ((hcont.pow 2).aestronglyMeasurable.restrict) (Filter.Eventually.of_forall fun x => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (Fm x - 2 * F0 x)]
      have hpt_J : ∀ x ∈ J, Real.exp (2 * (k : ℝ) * gammaWeightH θ θ - 1) *
          (evenGaussConvMeasure 1 (rhoBulk hρ lam₀ B) x - evenGaussConvMeasure 1 opt.rescaledInput x) ^ 2 ≤ Fm x ^ 2 := by
        intro x hx
        have hnear := canonGammaInput_near_peak_lb (x := x) hθ1 hθ2 hB8
          (abs_le.mpr ⟨by dsimp only [J, s, Set.mem_Icc] at hx; linarith [hx.1],
            by dsimp only [J, s, Set.mem_Icc] at hx; linarith [hx.2]⟩)
        dsimp only [Fm]
        rw [mul_pow, Real.sq_sqrt (by unfold canonGammaInput gammaInputWeight gammaNormC; positivity)]
        exact mul_le_mul_of_nonneg_right hnear.2 (sq_nonneg _)
      have hint_J : Real.exp (2 * (k : ℝ) * gammaWeightH θ θ - 1) *
          ∫ x in J, (evenGaussConvMeasure 1 (rhoBulk hρ lam₀ B) x - evenGaussConvMeasure 1 opt.rescaledInput x) ^ 2 ≤
          ∫ x in I, Fm x ^ 2 := by
        rw [← integral_const_mul]
        calc ∫ x in J, Real.exp (2 * (k : ℝ) * gammaWeightH θ θ - 1) * _
            ≤ ∫ x in J, Fm x ^ 2 :=
              integral_mono_ae (hg_int_J.const_mul _) (hFm_int_I.mono_set hJ_sub_I)
                ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hpt_J))
          _ ≤ ∫ x in I, Fm x ^ 2 :=
              setIntegral_mono_set hFm_int_I (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hJ_sub_I)
      have hFm_sq_le : ∫ x in I, Fm x ^ 2 ≤ (2 * (K_cl + 2000)) ^ 2 * B ^ (5 : ℕ) := by
        have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hFm_le 2
        rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), mul_pow,
          ← Real.rpow_natCast (B ^ (5 / 2 : ℝ)) 2, ← Real.rpow_mul hB_pos.le] at h
        norm_num at h; exact h
      have hdiv := (le_div_iff₀' (Real.exp_pos (2 * (k : ℝ) * gammaWeightH θ θ - 1))).mpr (hint_J.trans hFm_sq_le)
      have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hC_ge : 3 * (2 * (K_cl + 2000)) ^ 2 ≤ C_final := by
        have h1 : 20 * (K_cl + 2000) ^ 2 + 100 ≤ C_final := le_max_right _ _
        nlinarith [sq_nonneg (K_cl + 2000)]
      calc ∫ x in J, _ ≤ (2 * (K_cl + 2000)) ^ 2 * B ^ (5 : ℕ) / Real.exp (2 * (k : ℝ) * gammaWeightH θ θ - 1) := hdiv
        _ = (Real.exp 1 * (2 * (K_cl + 2000)) ^ 2) * B ^ (5 : ℕ) * Real.exp (-(2 * (k : ℝ) * gammaWeightH θ θ)) := by
            rw [Real.exp_sub, div_div_eq_mul_div, Real.exp_neg, div_eq_mul_inv]; ring
        _ ≤ C_final * B ^ (5 : ℕ) * Real.exp (-(2 * (k : ℝ) * gammaWeightH θ θ)) := by
            gcongr; nlinarith [sq_nonneg (2 * (K_cl + 2000))]
    exact ⟨hF0_le_C, hFm_le_C, hlocal⟩
  · -- Part 3 (eq. (16)): apply `‖W_-‖^2 ≤ K_cl^2 B^5` at `θ = 3/8` on `[B/4, B/2]` and `θ = 5/8` on `[B/2, 3B/4]`!
    set S_all := (Finset.range (Nat.floor (3 * B / 4) + 1)).filter (fun (y : ℕ) => B / 4 ≤ (y : ℝ))
    set S_lo := S_all.filter (fun (y : ℕ) => (y : ℝ) ≤ B / 2)
    set S_hi := S_all.filter (fun (y : ℕ) => ¬ (y : ℝ) ≤ B / 2)
    have hsplit : ∑ y ∈ S_all, (opt.rescaledQ y - digammaWeight y) ^ 2 =
        (∑ y ∈ S_lo, (opt.rescaledQ y - digammaWeight y) ^ 2) +
        (∑ y ∈ S_hi, (opt.rescaledQ y - digammaWeight y) ^ 2) :=
      (Finset.sum_filter_add_sum_filter_not S_all (fun (y : ℕ) => (y : ℝ) ≤ B / 2) _).symm
    have hseg : ∀ (θ : ℝ) (hθ1 : (1 / 4 : ℝ) ≤ θ) (hθ2 : θ ≤ 3 / 4) (S : Finset ℕ),
        (∀ y ∈ S, B / 4 ≤ (y : ℝ) ∧ (y : ℝ) ≤ 3 * B / 4 ∧ (2 / 100 : ℝ) ≤ gammaWeightH θ ((y : ℝ) / B)) →
        ∑ y ∈ S, (opt.rescaledQ y - digammaWeight y) ^ 2 ≤
          (8 * K_cl ^ 2 + 2) * B ^ (9 / 2 : ℝ) * Real.exp (-(25 / 1000000 : ℝ) * B ^ (1 / 3 : ℝ)) :=
      fun θ hθ1 hθ2 S hS => theorem2_part3_segment_bound hρ hlam hA_pos hB24 hB_out hB_logOut
        hCout_pos hKcl_pos.le hθ1 hθ2 opt (fun h1 h2 h3 => hqOut_bd h1 h2 h3) (hclose hθ1 hθ2).1 S hS
    have h1 := hseg (3 / 8) (by norm_num) (by norm_num) S_lo (fun y hy => by
      have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
      have hb := (Finset.mem_filter.mp hy).2
      have hc : (y : ℝ) ≤ 3 * B / 4 := (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1))).trans (Nat.floor_le (by positivity))
      exact ⟨ha, hc, gammaWeightH_count_flatness_lb.1 ((y : ℝ) / B) ((le_div_iff₀ hB_pos).mpr (by linarith)) ((div_le_iff₀ hB_pos).mpr (by linarith))⟩)
    have h2 := hseg (5 / 8) (by norm_num) (by norm_num) S_hi (fun y hy => by
      have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
      have hb : B / 2 < (y : ℝ) := not_le.mp (Finset.mem_filter.mp hy).2
      have hc : (y : ℝ) ≤ 3 * B / 4 := (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1))).trans (Nat.floor_le (by positivity))
      exact ⟨ha, hc, gammaWeightH_count_flatness_lb.2 ((y : ℝ) / B) ((le_div_iff₀ hB_pos).mpr (by linarith)) ((div_le_iff₀ hB_pos).mpr (by linarith))⟩)
    have hC_ge : 2 * (8 * K_cl ^ 2 + 2) ≤ C_final := by
      have h1' : 20 * (K_cl + 2000) ^ 2 + 100 ≤ C_final := le_max_right _ _
      nlinarith
    calc ∑ y ∈ S_all, (opt.rescaledQ y - digammaWeight y) ^ 2
        ≤ 2 * (8 * K_cl ^ 2 + 2) * B ^ (9 / 2 : ℝ) * Real.exp (-(25 / 1000000 : ℝ) * B ^ (1 / 3 : ℝ)) := by linarith
      _ ≤ C_final * B ^ (9 / 2 : ℝ) * Real.exp (-(25 / 1000000 : ℝ) * B ^ (1 / 3 : ℝ)) := by gcongr

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
