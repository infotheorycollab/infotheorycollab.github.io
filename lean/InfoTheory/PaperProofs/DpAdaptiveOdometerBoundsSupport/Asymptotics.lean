import InfoTheory.PaperProofs.DpAdaptiveOdometerBoundsSupport.LogGrid

/-!
# Asymptotic Optimality, Exact KPEF Constant, and (D1)-vs-(D2) Separation (Theorem 4)

Formalizes all three parts of Theorem 4 (`thm:asymptotic`) of the paper:
* Part (a): `asymptotic_opt_ratio` (eq. (10)) — uniform `1 + O(log log(1/δ_g) / (η log(1/δ_g)))`
  competitive ratio over `OPT_Gauss` on `v ≥ δ_g^{2(1-η)}`.
* Part (b): `asymptotic_kpef_upper` — exact KPEF constant `1`:
  `Ū^{HS,μ}_{δ_g}(v) ≤ v/2 + (1 + o(1)) √(2 v log log v)` as `v → ∞`.
* Part (c): `asymptotic_d1_d2_separation` (eq. (11)) — every **(D1)** small-step limit `g_{δ_g}`
  satisfies `g_{δ_g}(δ_g^{2α'}) / OPT_Gauss(δ_g^{2α'}) ≥ (1 - α')^{-1/2} - o(1)` as `δ_g → 0`.
-/

namespace InfoTheory.PaperProofs.DpAdaptiveOdometerBounds

open MeasureTheory Set Filter
open scoped BigOperators Classical

/-! ## Elementary Numeric and Log Helpers -/

lemma log_sqrt_div_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log (Real.sqrt (a / b)) = (Real.log a - Real.log b) / 2 := by
  rw [Real.sqrt_eq_rpow, Real.log_rpow (div_pos ha hb), Real.log_div (ne_of_gt ha) (ne_of_gt hb)]
  ring

lemma log_four_le_two : Real.log 4 ≤ 2 := by
  have h : (4 : ℝ) ≤ Real.exp 2 := by
    have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h2]; nlinarith
  calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h
    _ = 2 := Real.log_exp 2

lemma log_eight_le_three : Real.log 8 ≤ 3 := by
  have h : (8 : ℝ) ≤ Real.exp 3 := by
    have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    rw [h3]; nlinarith
  calc Real.log 8 ≤ Real.log (Real.exp 3) := Real.log_le_log (by norm_num) h
    _ = 3 := Real.log_exp 3

lemma log_twenty_le_four : Real.log 20 ≤ 4 := by
  have h : (20 : ℝ) ≤ Real.exp 4 := by
    have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he2 : (7 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
    have h4 : Real.exp 4 = (Real.exp 1 * Real.exp 1) * (Real.exp 1 * Real.exp 1) := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    rw [h4]; nlinarith
  calc Real.log 20 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) h
    _ = 4 := Real.log_exp 4

lemma log_two_sqrt_two_pi_le_two : Real.log (2 * Real.sqrt (2 * Real.pi)) ≤ 2 := by
  have hlt : 2 * Real.sqrt (2 * Real.pi) ≤ Real.exp 2 := by
    have hsq : Real.sqrt (2 * Real.pi) < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_four]
    have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h2]; nlinarith
  calc Real.log (2 * Real.sqrt (2 * Real.pi)) ≤ Real.log (Real.exp 2) :=
        Real.log_le_log (by positivity) hlt
    _ = 2 := Real.log_exp 2

lemma logGridM_bounds {δ_g : ℝ} (hδ0 : 0 < δ_g) (hL : 10 < Real.log (1 / δ_g)) :
    let L := Real.log (1 / δ_g)
    Real.sqrt L ≤ (logGridM δ_g : ℝ) ∧ (logGridM δ_g : ℝ) ≤ Real.sqrt L + 2 := by
  intro L
  have hLpos : 0 < L := by linarith
  have h1 : L ≤ Real.log (Real.exp 1 + 1 / δ_g) :=
    Real.log_le_log (by positivity) (by linarith [Real.exp_pos 1])
  have hlb : Real.sqrt L ≤ (logGridM δ_g : ℝ) :=
    calc Real.sqrt L ≤ Real.sqrt (Real.log (Real.exp 1 + 1 / δ_g)) := Real.sqrt_le_sqrt h1
      _ ≤ (⌈Real.sqrt (Real.log (Real.exp 1 + 1 / δ_g))⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (logGridM δ_g : ℝ) := by exact_mod_cast le_max_right 2 _
  have hub : (logGridM δ_g : ℝ) ≤ Real.sqrt L + 2 := by
    have hlog_le : Real.log (Real.exp 1 + 1 / δ_g) ≤ L + 1 := by
      have he_le : Real.exp 1 ≤ 1 / δ_g := by
        have hlt : Real.exp 1 < Real.exp L := Real.exp_lt_exp.mpr (by linarith)
        have hexpL : Real.exp L = 1 / δ_g := Real.exp_log (by positivity)
        linarith
      calc Real.log (Real.exp 1 + 1 / δ_g)
          ≤ Real.log (2 * (1 / δ_g)) := Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 2 + L := Real.log_mul (by norm_num) (by positivity)
        _ ≤ L + 1 := by linarith [Real.log_two_lt_d9]
    have hsq_le : Real.sqrt (Real.log (Real.exp 1 + 1 / δ_g)) ≤ Real.sqrt L + 1 := by
      have hsq1 : Real.sqrt (Real.log (Real.exp 1 + 1 / δ_g)) ≤ Real.sqrt (L + 1) :=
        Real.sqrt_le_sqrt hlog_le
      have hsq2 : Real.sqrt (L + 1) ≤ Real.sqrt L + 1 := by
        rw [Real.sqrt_le_left (by positivity)]
        have := Real.sq_sqrt (le_of_lt hLpos)
        nlinarith [Real.sqrt_nonneg L]
      linarith
    have hceil : (⌈Real.sqrt (Real.log (Real.exp 1 + 1 / δ_g))⌉₊ : ℝ) ≤ Real.sqrt L + 2 := by
      have := Nat.ceil_lt_add_one (Real.sqrt_nonneg (Real.log (Real.exp 1 + 1 / δ_g)))
      linarith
    have hm_cast : (logGridM δ_g : ℝ) =
        max (2 : ℝ) (⌈Real.sqrt (Real.log (Real.exp 1 + 1 / δ_g))⌉₊ : ℝ) := by
      simp only [logGridM]; push_cast; rfl
    rw [hm_cast]
    exact max_le (by linarith [Real.sqrt_nonneg L]) hceil
  exact ⟨hlb, hub⟩

/-! ## Theorem 4(a): Range 1, Range 2, and Uniform Ratio -/

set_option maxHeartbeats 800000 in
lemma asymptotic_opt_ratio_range1 {α η δ_g v : ℝ} (hα : 0 < α) (hη0 : 0 < η) (hη1 : η < 1)
    (hδ0 : 0 < δ_g) (hδ1 : δ_g < 1)
    (hK_L : let K₁ := max 1 (|Real.log (∑' j : ℤ, logGridRawW α j)| + 20 * (2 + α))
            max ((100 * (K₁ + 2) / η) ^ 2) (Real.exp 4) < Real.log (1 / δ_g))
    (hv_lo : δ_g ^ (2 * (1 - η)) ≤ v) (hv_hi : v ≤ Real.exp ((Real.log (1 / δ_g)) ^ 2)) :
    let K₁ := max 1 (|Real.log (∑' j : ℤ, logGridRawW α j)| + 20 * (2 + α))
    UbarHS (logGridMixture α hα δ_g) δ_g v / OPT_Gauss δ_g v ≤
      1 + 20 * (K₁ + 20) * (Real.log (Real.log (1 / δ_g)) / (η * Real.log (1 / δ_g))) := by
  intro K₁
  set Z := ∑' j : ℤ, logGridRawW α j
  set L := Real.log (1 / δ_g)
  have hK1_ge1 : 1 ≤ K₁ := le_max_left _ _
  have hsqrtL_gt : 100 * (K₁ + 2) / η < Real.sqrt L := by
    rw [Real.lt_sqrt (by positivity)]; exact lt_of_le_of_lt (le_max_left _ _) hK_L
  have hL_gt100 : 10000 < L := by
    have h1 : 300 < 100 * (K₁ + 2) / η := by rw [lt_div_iff₀ hη0]; nlinarith
    have h2 : (300 : ℝ) ^ 2 < L := lt_trans (by nlinarith) (lt_of_le_of_lt (le_max_left _ _) hK_L)
    linarith
  have hη_sqrtL : 100 * (K₁ + 2) < η * Real.sqrt L := by
    have h1 := (div_lt_iff₀ hη0).mp hsqrtL_gt
    linarith only [h1, mul_comm η (Real.sqrt L)]
  have hηL : 1000 < η * L := by
    have hsq100 : 100 ≤ Real.sqrt L := by rw [Real.le_sqrt (by norm_num) (by linarith only [hL_gt100])]; linarith only [hL_gt100]
    have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (by linarith only [hL_gt100])
    have hmul : η * L = (η * Real.sqrt L) * Real.sqrt L := by rw [mul_assoc, hsq]
    nlinarith only [hη_sqrtL, hsq100, hK1_ge1, hmul]
  have hlogL_gt4 : 4 < Real.log L := by
    calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
      _ < Real.log L := Real.log_lt_log (Real.exp_pos 4) (lt_of_le_of_lt (le_max_right _ _) hK_L)
  have hlogL_le_2sqrt : Real.log L ≤ 2 * Real.sqrt L := by
    have h1 : Real.log (Real.sqrt L) ≤ Real.sqrt L - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith only [hL_gt100]))
    have h2 : Real.log (Real.sqrt L) = (1 / 2) * Real.log L := by
      rw [Real.sqrt_eq_rpow, Real.log_rpow (by linarith only [hL_gt100])]
    linarith only [h1, h2]
  have hvpos : 0 < v := lt_of_lt_of_le (Real.rpow_pos_of_pos hδ0 _) hv_lo
  have hsqv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hvpos
  set Lv := L - (1 / 2) * max 0 (Real.log (1 / v))
  have hLv_ge : η * L ≤ Lv := by
    simp only [Lv]
    by_cases hv1 : 1 ≤ v
    · have hlog0 : Real.log (1 / v) ≤ 0 := Real.log_nonpos (by positivity) ((div_le_one hvpos).mpr hv1)
      rw [max_eq_left hlog0]; nlinarith
    · push Not at hv1
      have hlog0 : 0 ≤ Real.log (1 / v) := Real.log_nonneg ((one_le_div hvpos).mpr (le_of_lt hv1))
      rw [max_eq_right hlog0]
      have h1 : 1 / v ≤ (1 / δ_g) ^ (2 * (1 - η)) := by
        rw [one_div, one_div, Real.inv_rpow (le_of_lt hδ0)]
        exact inv_anti₀ (Real.rpow_pos_of_pos hδ0 _) hv_lo
      have hlogv : Real.log (1 / v) ≤ 2 * (1 - η) * L :=
        calc Real.log (1 / v) ≤ Real.log ((1 / δ_g) ^ (2 * (1 - η))) := Real.log_le_log (by positivity) h1
          _ = 2 * (1 - η) * L := Real.log_rpow (by positivity) _
      linarith
  have hLv_le : Lv ≤ L := by simp only [Lv]; linarith [le_max_left (0 : ℝ) (Real.log (1 / v))]
  have hLv_pos : 0 < Lv := by linarith
  obtain ⟨hz_gt1, _, hz2_lb⟩ := opt_gauss_z_bounds hδ0 hδ1 hη0 hη1 (by linarith) hv_lo
  set z := (OPT_Gauss δ_g v - v / 2) / Real.sqrt v
  have hOPT_eq : OPT_Gauss δ_g v = v / 2 + z * Real.sqrt v := by
    simp only [z]; field_simp [ne_of_gt hsqv]; ring
  have hOPT_pos : 0 < OPT_Gauss δ_g v := by rw [hOPT_eq]; positivity
  set m := logGridM δ_g
  have hm2 : 2 ≤ m := le_max_left _ _
  obtain ⟨hm_ge_sqrtL, hm_le⟩ := logGridM_bounds hδ0 (by linarith)
  set lam_star := Real.sqrt (2 * Lv / v)
  have hls_pos : 0 < lam_star := Real.sqrt_pos.mpr (by positivity)
  set u_star := Real.log lam_star
  obtain ⟨k, hku, _, _⟩ := logGrid_exists_close hm2 u_star
  have hku_le : |logGridU m k - u_star| ≤ 1 / (2 * Real.sqrt L) :=
    le_trans hku (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith))
  have hku_le1 : |logGridU m k - u_star| ≤ 1 := by
    have : 1 ≤ 2 * Real.sqrt L := by
      have : 1 ≤ Real.sqrt L := by rw [Real.le_sqrt zero_le_one (by linarith)]; linarith
      linarith
    exact le_trans hku_le ((div_le_one (by positivity)).mpr this)
  have hu_star_bd : |u_star| ≤ L ^ 2 := by
    have hu_eq : u_star = (Real.log (2 * Lv) - Real.log v) / 2 :=
      log_sqrt_div_eq (by positivity) hvpos
    have hlogv_ub : Real.log v ≤ L ^ 2 :=
      calc Real.log v ≤ Real.log (Real.exp (L ^ 2)) := Real.log_le_log hvpos hv_hi
        _ = L ^ 2 := Real.log_exp _
    have hlogv_lb : -(2 * L) ≤ Real.log v := by
      have h1 : δ_g ^ (2 : ℝ) ≤ v :=
        le_trans (Real.rpow_le_rpow_of_exponent_ge hδ0 (le_of_lt hδ1) (by linarith)) hv_lo
      have h2 := Real.log_le_log (Real.rpow_pos_of_pos hδ0 _) h1
      rw [Real.log_rpow hδ0, show Real.log δ_g = -L by simp [L, one_div, Real.log_inv]] at h2
      linarith
    have hlog2Lv_ub : Real.log (2 * Lv) ≤ 2 * L := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 2 * Lv by linarith)]
    have hlog2Lv_lb : 0 ≤ Real.log (2 * Lv) := Real.log_nonneg (by linarith)
    rw [hu_eq, abs_le]; constructor <;> nlinarith
  have huk_bd : |logGridU m k| ≤ L ^ 2 + 1 := by
    have := abs_add_le (logGridU m k - u_star) u_star; simp only [sub_add_cancel] at this; linarith
  have hlog_w : Real.log (1 / (logGridMixture α hα δ_g).w k) ≤ K₁ * Real.log L := by
    have hwb := logGridMixture_neg_log_w_bound hα δ_g k
    have harg_le : Real.exp 1 + 2 * |logGridU m k| * (m : ℝ) + 1024 * (|logGridU m k| ^ 2 + 1) ≤ L ^ 6 := by
      have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have hm_le_L : (m : ℝ) ≤ L := by
        have hsq : Real.sqrt L ≤ L / 2 := by
          rw [Real.sqrt_le_left (by linarith only [hL_gt100])]; nlinarith only [hL_gt100]
        linarith only [hm_le, hsq, hL_gt100]
      have hu2 : |logGridU m k| ^ 2 ≤ (L ^ 2 + 1) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) huk_bd 2
      have h1 : 2 * |logGridU m k| * (m : ℝ) ≤ 2 * (L ^ 2 + 1) * L := by
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by positivity
        nlinarith only [huk_bd, hm_le_L, hm_nn, abs_nonneg (logGridU m k), hL_gt100]
      have hL2 : L ^ 2 + 1 ≤ 2 * L ^ 2 := by nlinarith only [hL_gt100]
      have hsq : (L ^ 2 + 1) ^ 2 ≤ 4 * L ^ 4 := by nlinarith only [hL2, hL_gt100]
      have h6 : 8000 * L ^ 4 ≤ L ^ 6 := by
        have h8 : 8000 ≤ L ^ 2 := by nlinarith only [hL_gt100]
        have h4 : 0 ≤ L ^ 4 := by positivity
        have hpow : L ^ 6 = L ^ 4 * L ^ 2 := by ring
        nlinarith only [h8, h4, hpow]
      nlinarith only [he3, hu2, h1, hsq, h6, hL_gt100]
    have hlog_arg : Real.log (Real.exp 1 + 2 * |logGridU m k| * (m : ℝ) +
        1024 * (|logGridU m k| ^ 2 + 1)) ≤ 6 * Real.log L :=
      calc Real.log _ ≤ Real.log (L ^ 6) := Real.log_le_log (by positivity) harg_le
        _ = 6 * Real.log L := by rw [Real.log_pow]; ring
    have hlog_pos : 0 < Real.log (Real.exp 1 + 2 * |logGridU m k| * (m : ℝ) +
        1024 * (|logGridU m k| ^ 2 + 1)) := by
      rw [add_assoc]; exact log_exp_add_pos (by positivity)
    have hloglog_arg : Real.log (Real.log (Real.exp 1 + 2 * |logGridU m k| * (m : ℝ) +
        1024 * (|logGridU m k| ^ 2 + 1))) ≤ 6 * Real.log L := by
      linarith only [hlog_arg, Real.log_le_sub_one_of_pos hlog_pos]
    have hK1_ge : |Real.log Z| + 20 * (2 + α) ≤ K₁ := le_max_right _ _
    have hZ_le : Real.log Z ≤ |Real.log Z| := le_abs_self _
    have hZ_abs : 0 ≤ |Real.log Z| := abs_nonneg _
    dsimp only at hwb
    nlinarith only [hwb, hlog_arg, hloglog_arg, hK1_ge, hZ_le, hZ_abs, hα, hlogL_gt4]
  have hlog_num : Real.log (cHS ((logGridMixture α hα δ_g).lam k) /
      ((logGridMixture α hα δ_g).w k * δ_g)) ≤ Lv + (K₁ + 2) * Real.log L := by
    have hlam_pos : 0 < (logGridMixture α hα δ_g).lam k := Real.exp_pos _
    have hw_pos : 0 < (logGridMixture α hα δ_g).w k := logGridMixture_w_pos hα δ_g k
    have hsplit : Real.log (cHS ((logGridMixture α hα δ_g).lam k) /
        ((logGridMixture α hα δ_g).w k * δ_g)) =
        Real.log (cHS ((logGridMixture α hα δ_g).lam k)) +
        Real.log (1 / (logGridMixture α hα δ_g).w k) + L := by
      rw [Real.log_div (ne_of_gt (cHS_pos hlam_pos)) (ne_of_gt (mul_pos hw_pos hδ0)),
        Real.log_mul (ne_of_gt hw_pos) (ne_of_gt hδ0),
        Real.log_div one_ne_zero (ne_of_gt hw_pos), Real.log_one, zero_sub,
        show Real.log δ_g = -L by simp [L, one_div, Real.log_inv]]
      ring
    rw [hsplit]
    have hc_le := cHS_upper_bound hlam_pos
    by_cases hv1 : 1 ≤ v
    · have hlog0 : Real.log (1 / v) ≤ 0 := Real.log_nonpos (by positivity) ((div_le_one hvpos).mpr hv1)
      have hLv_eq : Lv = L := by simp only [Lv, max_eq_left hlog0]; ring
      have hc1 : cHS ((logGridMixture α hα δ_g).lam k) ≤ 1 :=
        le_trans (le_trans hc_le (min_le_left _ _)) ((div_le_one (by linarith)).mpr (by linarith))
      linarith [Real.log_nonpos (le_of_lt (cHS_pos hlam_pos)) hc1]
    · push Not at hv1
      have hlog0 : 0 ≤ Real.log (1 / v) := Real.log_nonneg ((one_le_div hvpos).mpr (le_of_lt hv1))
      have hLv_eq : Lv = L - (1 / 2) * Real.log (1 / v) := by simp only [Lv, max_eq_right hlog0]
      have hlogc_le : Real.log (cHS ((logGridMixture α hα δ_g).lam k)) ≤ -1 - logGridU m k := by
        have hc2 : cHS ((logGridMixture α hα δ_g).lam k) ≤
            1 / (Real.exp 1 * Real.exp (logGridU m k)) := le_trans hc_le (min_le_right _ _)
        calc Real.log (cHS ((logGridMixture α hα δ_g).lam k))
            ≤ Real.log (1 / (Real.exp 1 * Real.exp (logGridU m k))) :=
              Real.log_le_log (cHS_pos hlam_pos) hc2
          _ = -1 - logGridU m k := by
              rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub,
                Real.log_mul (ne_of_gt (Real.exp_pos 1)) (ne_of_gt (Real.exp_pos _)),
                Real.log_exp, Real.log_exp]; ring
      have hu_star_ge : (1 / 2) * Real.log (1 / v) ≤ u_star := by
        have h1 : 1 / v ≤ 2 * Lv / v := div_le_div_of_nonneg_right (by linarith) (le_of_lt hvpos)
        calc (1 / 2) * Real.log (1 / v)
            ≤ (1 / 2) * Real.log (2 * Lv / v) := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) h1) (by norm_num)
          _ = u_star := by
              rw [show u_star = (Real.log (2 * Lv) - Real.log v) / 2 from log_sqrt_div_eq (by positivity) hvpos,
                Real.log_div (by positivity) (ne_of_gt hvpos)]; ring
      have huk_ge : u_star - 1 ≤ logGridU m k := by linarith [(abs_le.mp hku_le1).1]
      linarith
  set A := Lv + (K₁ + 2) * Real.log L
  have hA_pos : 0 < A := by positivity
  have hU_le := UbarHS_quad_bound (logGridMixture α hα δ_g) hδ0 hvpos k hA_pos hlog_num
  set ε₁ := (K₁ + 2) * Real.log L / Lv
  have hε1_pos : 0 < ε₁ := by positivity
  have hε1_le : ε₁ ≤ 1 / 50 := by
    have h1 : (K₁ + 2) * Real.log L ≤ (K₁ + 2) * (2 * Real.sqrt L) :=
      mul_le_mul_of_nonneg_left hlogL_le_2sqrt (by positivity)
    have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (by linarith)
    have h2 : 100 * (K₁ + 2) * Real.sqrt L < η * L := by
      have := mul_lt_mul_of_pos_right hη_sqrtL (Real.sqrt_pos.mpr (by linarith : 0 < L))
      linarith [show η * Real.sqrt L * Real.sqrt L = η * L by rw [mul_assoc, hsq]]
    rw [div_le_iff₀ hLv_pos]; linarith
  have hlog_A_Lv : 0 ≤ Real.log (A / Lv) ∧ Real.log (A / Lv) ≤ ε₁ := by
    have hge1 : 1 ≤ A / Lv := by
      rw [one_le_div hLv_pos]; simp only [A]; nlinarith only [hK1_ge1, hlogL_gt4]
    refine ⟨Real.log_nonneg hge1, ?_⟩
    have h1 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hge1)
    have h2 : A / Lv - 1 = ε₁ := by simp only [A, ε₁]; field_simp [ne_of_gt hLv_pos]; ring
    linarith only [h1, h2]
  set δu_A := Real.log ((logGridMixture α hα δ_g).lam k) - Real.log (Real.sqrt (2 * A / v))
  have hδu_A : |δu_A| ≤ 1 / (2 * Real.sqrt L) + ε₁ / 2 := by
    have hlam_log : Real.log ((logGridMixture α hα δ_g).lam k) = logGridU m k := Real.log_exp _
    have hdiff : Real.log (Real.sqrt (2 * A / v)) - u_star = (1 / 2) * Real.log (A / Lv) := by
      rw [log_sqrt_div_eq (by positivity) hvpos,
        show u_star = (Real.log (2 * Lv) - Real.log v) / 2 from log_sqrt_div_eq (by positivity) hvpos,
        Real.log_div (ne_of_gt hA_pos) (ne_of_gt hLv_pos),
        Real.log_mul (by norm_num) (ne_of_gt hA_pos),
        Real.log_mul (by norm_num) (ne_of_gt hLv_pos)]
      ring
    have heq : δu_A = (logGridU m k - u_star) - (1 / 2) * Real.log (A / Lv) := by
      simp only [δu_A, hlam_log]; linarith only [hdiff]
    rw [heq]
    calc |(logGridU m k - u_star) - 1 / 2 * Real.log (A / Lv)|
        ≤ |logGridU m k - u_star| + |1 / 2 * Real.log (A / Lv)| := abs_sub _ _
      _ = |logGridU m k - u_star| + (1 / 2) * Real.log (A / Lv) := by
          rw [abs_of_nonneg (mul_nonneg (by norm_num) hlog_A_Lv.1)]
      _ ≤ 1 / (2 * Real.sqrt L) + ε₁ / 2 := by linarith only [hku_le, hlog_A_Lv.2]
  have hcosh_le : Real.cosh δu_A ≤ 1 + ε₁ := by
    have h1 : 1 / (2 * Real.sqrt L) ≤ 1 / 200 := by
      have hsq100 : 100 ≤ Real.sqrt L := by
        rw [Real.le_sqrt (by norm_num) (by linarith only [hL_gt100])]; linarith only [hL_gt100]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hsq100]
    have hδu_le1 : |δu_A| ≤ 1 := by linarith only [hδu_A, h1, hε1_le]
    have h1_le : δu_A ^ 2 ≤ 1 / (2 * L) + ε₁ ^ 2 / 2 := by
      have hsq : δu_A ^ 2 ≤ (1 / (2 * Real.sqrt L) + ε₁ / 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hδu_A 2
      have ham : (1 / (2 * Real.sqrt L) + ε₁ / 2) ^ 2 ≤
          2 * ((1 / (2 * Real.sqrt L)) ^ 2 + (ε₁ / 2) ^ 2) := by
        nlinarith only [sq_nonneg (1 / (2 * Real.sqrt L) - ε₁ / 2)]
      have hsqL : (1 / (2 * Real.sqrt L)) ^ 2 = 1 / (4 * L) := by
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by linarith only [hL_gt100])]; ring
      have h2eq : 2 * (1 / (4 * L) + (ε₁ / 2) ^ 2) = 1 / (2 * L) + ε₁ ^ 2 / 2 := by ring
      rw [hsqL, h2eq] at ham
      linarith only [hsq, ham]
    have hinvL_le : 1 / (2 * L) ≤ ε₁ / 2 := by
      have h1' : 1 ≤ (K₁ + 2) * Real.log L := by nlinarith only [hK1_ge1, hlogL_gt4]
      calc 1 / (2 * L) ≤ 1 / (2 * Lv) := div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hLv_le])
        _ ≤ ((K₁ + 2) * Real.log L) / (2 * Lv) := div_le_div_of_nonneg_right h1' (by positivity)
        _ = ε₁ / 2 := by simp only [ε₁]; ring
    linarith only [cosh_le_one_add_sq hδu_le1, h1_le, hinvL_le, show ε₁ ^ 2 / 2 ≤ ε₁ / 2 by nlinarith only [hε1_pos, hε1_le]]
  have hsqrtA : Real.sqrt (2 * v * A) ≤ (1 + ε₁) * Real.sqrt (2 * v * Lv) := by
    have h1 : A = Lv * (1 + ε₁) := by simp only [A, ε₁]; field_simp [ne_of_gt hLv_pos]
    rw [show 2 * v * A = (2 * v * Lv) * (1 + ε₁) by rw [h1]; ring, Real.sqrt_mul (by positivity)]
    have hsq : Real.sqrt (1 + ε₁) ≤ 1 + ε₁ := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith only [hε1_pos]
    have hnn := Real.sqrt_nonneg (2 * v * Lv)
    nlinarith only [hsq, hnn]
  set ε₂ := 4 * Real.log L / Lv
  have hK1_ge10 : 10 ≤ K₁ :=
    le_trans (by linarith only [hα, abs_nonneg (Real.log Z)]) (le_max_right _ _)
  have hε2_le : ε₂ ≤ 1 / 10 := by
    have : ε₂ ≤ ε₁ := div_le_div_of_nonneg_right (by nlinarith only [hK1_ge10, hlogL_gt4]) (le_of_lt hLv_pos)
    linarith only [this, hε1_le]
  have hz_ge : (1 - ε₂) * Real.sqrt (2 * Lv) ≤ z := by
    have hlog8 : Real.log (8 * L) + 3 / 2 + Real.log (2 * Real.sqrt (2 * Real.pi)) ≤ 4 * Real.log L := by
      rw [Real.log_mul (by norm_num) (by linarith only [hL_gt100])]
      linarith only [log_eight_le_three, log_two_sqrt_two_pi_le_two, hlogL_gt4]
    have h2 : (1 - ε₂) * (2 * Lv) = 2 * Lv - 8 * Real.log L := by
      simp only [ε₂]; field_simp [ne_of_gt hLv_pos]; ring
    have hz2_lb' : Lv - Real.log (8 * L) - 3 / 2 - Real.log (2 * Real.sqrt (2 * Real.pi)) ≤ z ^ 2 / 2 := hz2_lb
    have hz2_ge : (1 - ε₂) * (2 * Lv) ≤ z ^ 2 := by linarith only [hz2_lb', hlog8, h2]
    have hε2_nn : 0 ≤ ε₂ := div_nonneg (by linarith only [hlogL_gt4]) (le_of_lt hLv_pos)
    have hsq_le : ((1 - ε₂) * Real.sqrt (2 * Lv)) ^ 2 ≤ z ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith only [hLv_pos])]
      have h1m : (1 - ε₂) ^ 2 ≤ 1 - ε₂ := by nlinarith only [hε2_nn, hε2_le]
      nlinarith only [h1m, hz2_ge, hLv_pos]
    have hnn := mul_nonneg (show 0 ≤ 1 - ε₂ by linarith only [hε2_le]) (Real.sqrt_nonneg (2 * Lv))
    nlinarith only [hsq_le, hnn, hz_gt1]
  have hU_final : UbarHS (logGridMixture α hα δ_g) δ_g v ≤
      v / 2 + (1 + 3 * ε₁) * Real.sqrt (2 * v * Lv) := by
    have hprod := mul_le_mul hcosh_le hsqrtA (Real.sqrt_nonneg _) (by positivity)
    have hsq : (1 + ε₁) * (1 + ε₁) ≤ 1 + 3 * ε₁ := by nlinarith only [hε1_pos, hε1_le]
    have hmul : (1 + ε₁) * ((1 + ε₁) * Real.sqrt (2 * v * Lv)) ≤
        (1 + 3 * ε₁) * Real.sqrt (2 * v * Lv) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)
    linarith only [hU_le, hprod, hmul]
  have hOPT_final : v / 2 + (1 - ε₂) * Real.sqrt (2 * v * Lv) ≤ OPT_Gauss δ_g v := by
    have hsq_eq : Real.sqrt (2 * Lv) * Real.sqrt v = Real.sqrt (2 * v * Lv) := by
      rw [← Real.sqrt_mul (by linarith)]; congr 1; ring
    rw [hOPT_eq, ← hsq_eq]; nlinarith [hz_ge, hsqv]
  rw [div_le_iff₀ hOPT_pos]
  have hε1_rat : ε₁ ≤ (K₁ + 2) * (Real.log L / (η * L)) := by
    simp only [ε₁]; rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by linarith) (by positivity) hLv_ge) (by positivity)
  have hε2_rat : ε₂ ≤ 4 * (Real.log L / (η * L)) := by
    simp only [ε₂]; rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by linarith) (by positivity) hLv_ge) (by norm_num)
  have hrat_nn : 0 ≤ Real.log L / (η * L) := by positivity
  have hratio_num : 1 + 3 * ε₁ ≤ (1 + 20 * (K₁ + 20) * (Real.log L / (η * L))) * (1 - ε₂) := by
    have hsum : 3 * ε₁ + ε₂ ≤ 10 * (K₁ + 20) * (Real.log L / (η * L)) := by
      nlinarith only [hε1_rat, hε2_rat, hrat_nn, hK1_ge1]
    have hnn : 0 ≤ 10 * (K₁ + 20) * (Real.log L / (η * L)) := by positivity
    have hmul_e : 10 * (K₁ + 20) * (Real.log L / (η * L)) ≤
        (20 * (K₁ + 20) * (Real.log L / (η * L))) * (1 - ε₂) := by
      nlinarith only [hε2_le, hnn]
    linarith only [hsum, hmul_e]
  have h1 : v / 2 + (1 + 3 * ε₁) * Real.sqrt (2 * v * Lv) ≤
      (1 + 20 * (K₁ + 20) * (Real.log L / (η * L))) * (v / 2 + (1 - ε₂) * Real.sqrt (2 * v * Lv)) := by
    have hmul_S := mul_le_mul_of_nonneg_right hratio_num (Real.sqrt_nonneg (2 * v * Lv))
    have hge1 : 1 ≤ 1 + 20 * (K₁ + 20) * (Real.log L / (η * L)) := by
      nlinarith only [hrat_nn, hK1_ge1]
    have hmul_v : v / 2 ≤ (1 + 20 * (K₁ + 20) * (Real.log L / (η * L))) * (v / 2) := by
      nlinarith only [hge1, hvpos]
    linarith only [hmul_v, hmul_S]
  have h2 := mul_le_mul_of_nonneg_left hOPT_final
    (show 0 ≤ 1 + 20 * (K₁ + 20) * (Real.log L / (η * L)) by positivity)
  linarith

set_option maxHeartbeats 800000 in
lemma asymptotic_opt_ratio_range2 {α η δ_g v : ℝ} (hα : 0 < α) (hη0 : 0 < η) (hη1 : η < 1)
    (hδ0 : 0 < δ_g) (hδ1 : δ_g < 1)
    (hK_L : let K₁ := max 1 (|Real.log (∑' j : ℤ, logGridRawW α j)| + 20 * (2 + α))
            max ((100 * (K₁ + 2) / η) ^ 2) (Real.exp 4) < Real.log (1 / δ_g))
    (hv_lo : δ_g ^ (2 * (1 - η)) ≤ v) (hv_hi : Real.exp ((Real.log (1 / δ_g)) ^ 2) < v) :
    let K₁ := max 1 (|Real.log (∑' j : ℤ, logGridRawW α j)| + 20 * (2 + α))
    UbarHS (logGridMixture α hα δ_g) δ_g v / OPT_Gauss δ_g v ≤
      1 + 20 * (K₁ + 20) * (Real.log (Real.log (1 / δ_g)) / (η * Real.log (1 / δ_g))) := by
  intro K₁
  set Z := ∑' j : ℤ, logGridRawW α j
  set L := Real.log (1 / δ_g)
  have hK1_ge1 : 1 ≤ K₁ := le_max_left _ _
  have hsqrtL_gt : 100 * (K₁ + 2) / η < Real.sqrt L := by
    rw [Real.lt_sqrt (by positivity)]; exact lt_of_le_of_lt (le_max_left _ _) hK_L
  have hL_gt100 : 10000 < L := by
    have h1 : 300 < 100 * (K₁ + 2) / η := by rw [lt_div_iff₀ hη0]; nlinarith
    have h2 : (300 : ℝ) ^ 2 < L := lt_trans (by nlinarith) (lt_of_le_of_lt (le_max_left _ _) hK_L)
    linarith
  have hηL : 1000 < η * L := by
    have h1 : 100 * (K₁ + 2) < η * Real.sqrt L := by
      have := (div_lt_iff₀ hη0).mp hsqrtL_gt; linarith only [this, mul_comm η (Real.sqrt L)]
    have hsq100 : 100 ≤ Real.sqrt L := by rw [Real.le_sqrt (by norm_num) (by linarith only [hL_gt100])]; linarith only [hL_gt100]
    have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (by linarith only [hL_gt100])
    have hmul : η * L = (η * Real.sqrt L) * Real.sqrt L := by rw [mul_assoc, hsq]
    nlinarith only [h1, hsq100, hK1_ge1, hmul]
  have hlogL_gt4 : 4 < Real.log L := by
    calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
      _ < Real.log L := Real.log_lt_log (Real.exp_pos 4) (lt_of_le_of_lt (le_max_right _ _) hK_L)
  have hvpos : 0 < v := lt_trans (Real.exp_pos _) hv_hi
  have hsqv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hvpos
  obtain ⟨hz_gt1, _, _⟩ := opt_gauss_z_bounds hδ0 hδ1 hη0 hη1 (by linarith) hv_lo
  have hOPT_ge : v / 2 ≤ OPT_Gauss δ_g v := by
    have h1 : 1 < (OPT_Gauss δ_g v - v / 2) / Real.sqrt v := hz_gt1
    rw [lt_div_iff₀ hsqv] at h1; linarith
  have hOPT_pos : 0 < OPT_Gauss δ_g v := by linarith
  have hlogv_gt : L ^ 2 < Real.log v :=
    calc L ^ 2 = Real.log (Real.exp (L ^ 2)) := (Real.log_exp _).symm
      _ < Real.log v := Real.log_lt_log (Real.exp_pos _) hv_hi
  have hlogv_gt100 : 100 < Real.log v := by nlinarith
  have hloglogv_pos : 0 < Real.log (Real.log v) := Real.log_pos (by linarith)
  set m := logGridM δ_g
  have hm2 : 2 ≤ m := le_max_left _ _
  obtain ⟨_, hm_le⟩ := logGridM_bounds hδ0 (by linarith)
  set A := L + 10 * K₁ * Real.log (Real.log v)
  have hA_pos : 0 < A := by positivity
  set lam_star := Real.sqrt (2 * A / v)
  set u_star := Real.log lam_star
  obtain ⟨k, hku, _, _⟩ := logGrid_exists_close hm2 u_star
  have hku_le1 : |logGridU m k - u_star| ≤ 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    exact le_trans hku ((div_le_one (by positivity)).mpr (by linarith))
  have h2A_le : 2 * A ≤ Real.log v * Real.log v := by
    have hll_le : Real.log (Real.log v) ≤ Real.log v :=
      le_trans (Real.log_le_sub_one_of_pos (by linarith only [hlogv_gt100])) (by linarith only [hlogv_gt100])
    have hK1_le_L : 10 * K₁ ≤ L := by
      have h1 : 100 * (K₁ + 2) < η * Real.sqrt L := by
        have := (div_lt_iff₀ hη0).mp hsqrtL_gt; linarith only [this, mul_comm η (Real.sqrt L)]
      have h2 : Real.sqrt L ≤ L := by rw [Real.sqrt_le_left (by linarith only [hL_gt100])]; nlinarith only [hL_gt100]
      nlinarith only [h1, h2, hη1, hK1_ge1, Real.sqrt_nonneg L]
    have hA_def : A = L + 10 * K₁ * Real.log (Real.log v) := rfl
    have hL_le_lv : 2 * L ≤ Real.log v / 2 := by nlinarith only [hlogv_gt, hL_gt100]
    have hprod : 20 * K₁ * Real.log (Real.log v) ≤ 2 * L * Real.log v := by
      nlinarith only [hK1_le_L, hll_le, hloglogv_pos, hL_gt100, hK1_ge1]
    nlinarith only [hA_def, hL_le_lv, hprod, hlogv_gt100]
  have hu_star_bd : |u_star| ≤ Real.log v := by
    have hu_eq : u_star = (Real.log (2 * A) - Real.log v) / 2 := log_sqrt_div_eq (by positivity) hvpos
    have hlog2A_lb : 0 ≤ Real.log (2 * A) := Real.log_nonneg (by
      have hA_def : A = L + 10 * K₁ * Real.log (Real.log v) := rfl
      nlinarith only [hA_def, hL_gt100, hK1_ge1, hloglogv_pos])
    have hlog2A_ub : Real.log (2 * A) ≤ 2 * Real.log (Real.log v) :=
      calc Real.log (2 * A) ≤ Real.log (Real.log v * Real.log v) := Real.log_le_log (by positivity) h2A_le
        _ = 2 * Real.log (Real.log v) := by rw [Real.log_mul (by linarith only [hlogv_gt100]) (by linarith only [hlogv_gt100])]; ring
    have hll_le : Real.log (Real.log v) ≤ Real.log v :=
      le_trans (Real.log_le_sub_one_of_pos (by linarith only [hlogv_gt100])) (by linarith only [hlogv_gt100])
    rw [hu_eq, abs_le]; constructor <;> linarith only [hlog2A_lb, hlog2A_ub, hll_le, hlogv_gt100]
  have huk_bd : |logGridU m k| ≤ Real.log v + 1 := by
    have := abs_add_le (logGridU m k - u_star) u_star; simp only [sub_add_cancel] at this; linarith only [this, hku_le1, hu_star_bd]
  have hlog_w : Real.log (1 / (logGridMixture α hα δ_g).w k) ≤ 10 * K₁ * Real.log (Real.log v) := by
    have hwb := logGridMixture_neg_log_w_bound hα δ_g k
    have harg_le : Real.exp 1 + 2 * |logGridU m k| * (m : ℝ) + 1024 * (|logGridU m k| ^ 2 + 1) ≤
        (Real.log v) ^ 4 := by
      have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have hm_le_lv : (m : ℝ) ≤ Real.log v := by
        have hsq : Real.sqrt L ≤ L := by rw [Real.sqrt_le_left (by linarith only [hL_gt100])]; nlinarith only [hL_gt100]
        nlinarith only [hm_le, hsq, hlogv_gt, hL_gt100]
      have hu2 : |logGridU m k| ^ 2 ≤ (Real.log v + 1) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) huk_bd 2
      have h1 : 2 * |logGridU m k| * (m : ℝ) ≤ 2 * (Real.log v + 1) * Real.log v := by
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by positivity
        nlinarith only [huk_bd, hm_le_lv, hm_nn, abs_nonneg (logGridU m k), hlogv_gt100]
      have hsq : (Real.log v + 1) ^ 2 ≤ 4 * (Real.log v) ^ 2 := by nlinarith only [hlogv_gt100]
      have h4 : 5000 * (Real.log v) ^ 2 ≤ (Real.log v) ^ 4 := by
        have h5 : 5000 ≤ (Real.log v) ^ 2 := by nlinarith only [hlogv_gt100]
        have hpow : (Real.log v) ^ 4 = (Real.log v) ^ 2 * (Real.log v) ^ 2 := by ring
        nlinarith only [h5, hpow, sq_nonneg (Real.log v)]
      nlinarith only [he3, hu2, h1, hsq, h4, hlogv_gt100]
    have hlog_arg : Real.log (Real.exp 1 + 2 * |logGridU m k| * (m : ℝ) +
        1024 * (|logGridU m k| ^ 2 + 1)) ≤ 4 * Real.log (Real.log v) :=
      calc Real.log _ ≤ Real.log ((Real.log v) ^ 4) := Real.log_le_log (by positivity) harg_le
        _ = 4 * Real.log (Real.log v) := by rw [Real.log_pow]; ring
    have hlog_pos : 0 < Real.log (Real.exp 1 + 2 * |logGridU m k| * (m : ℝ) +
        1024 * (|logGridU m k| ^ 2 + 1)) := by
      rw [add_assoc]; exact log_exp_add_pos (by positivity)
    have hloglog_arg : Real.log (Real.log (Real.exp 1 + 2 * |logGridU m k| * (m : ℝ) +
        1024 * (|logGridU m k| ^ 2 + 1))) ≤ 4 * Real.log (Real.log v) := by
      linarith only [hlog_arg, Real.log_le_sub_one_of_pos hlog_pos]
    have hK1_ge : |Real.log Z| + 20 * (2 + α) ≤ K₁ := le_max_right _ _
    have hZ_le : Real.log Z ≤ |Real.log Z| := le_abs_self _
    have hZ_abs : 0 ≤ |Real.log Z| := abs_nonneg _
    have hll_ge1 : 1 ≤ Real.log (Real.log v) :=
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (Real.log v) := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    dsimp only at hwb
    nlinarith only [hwb, hlog_arg, hloglog_arg, hK1_ge, hZ_le, hZ_abs, hll_ge1, hα]
  have hlog_num : Real.log (cHS ((logGridMixture α hα δ_g).lam k) /
      ((logGridMixture α hα δ_g).w k * δ_g)) ≤ A := by
    have hlam_pos : 0 < (logGridMixture α hα δ_g).lam k := Real.exp_pos _
    have hw_pos : 0 < (logGridMixture α hα δ_g).w k := logGridMixture_w_pos hα δ_g k
    have hsplit : Real.log (cHS ((logGridMixture α hα δ_g).lam k) /
        ((logGridMixture α hα δ_g).w k * δ_g)) =
        Real.log (cHS ((logGridMixture α hα δ_g).lam k)) +
        Real.log (1 / (logGridMixture α hα δ_g).w k) + L := by
      rw [Real.log_div (ne_of_gt (cHS_pos hlam_pos)) (ne_of_gt (mul_pos hw_pos hδ0)),
        Real.log_mul (ne_of_gt hw_pos) (ne_of_gt hδ0),
        Real.log_div one_ne_zero (ne_of_gt hw_pos), Real.log_one, zero_sub,
        show Real.log δ_g = -L by simp [L, one_div, Real.log_inv]]
      ring
    have hc1 : cHS ((logGridMixture α hα δ_g).lam k) ≤ 1 :=
      le_trans (le_trans (cHS_upper_bound hlam_pos) (min_le_left _ _))
        ((div_le_one (by linarith)).mpr (by linarith))
    linarith [Real.log_nonpos (le_of_lt (cHS_pos hlam_pos)) hc1]
  have hU_le := UbarHS_quad_bound (logGridMixture α hα δ_g) hδ0 hvpos k hA_pos hlog_num
  have hcosh_le2 : Real.cosh (Real.log ((logGridMixture α hα δ_g).lam k) - Real.log lam_star) ≤ 2 := by
    rw [show Real.log ((logGridMixture α hα δ_g).lam k) = logGridU m k from Real.log_exp _]
    have hsq : (logGridU m k - u_star) ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact le_trans (pow_le_pow_left₀ (abs_nonneg _) hku_le1 2) (by norm_num)
    linarith [cosh_le_one_add_sq hku_le1]
  have hratio2 : 2 * Real.sqrt (2 * v * A) ≤ (v / 2) * (Real.log L / (η * L)) := by
    have hlv_le := log_le_four_rpow_quarter hvpos
    have h2A_le_sq : 2 * A ≤ 16 * Real.sqrt v := by
      have hsq := pow_le_pow_left₀ (by linarith) hlv_le 2
      have hpow : (v ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt v := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hvpos)]
        congr 1; norm_num
      rw [mul_pow, hpow] at hsq
      linarith [show Real.log v * Real.log v = (Real.log v) ^ 2 by ring]
    have hsq_2vA : Real.sqrt (2 * v * A) ≤ 4 * v ^ (3 / 4 : ℝ) := by
      have h2 : Real.sqrt (16 * (v * Real.sqrt v)) = 4 * v ^ (3 / 4 : ℝ) := by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 16 = 4 by
          rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
        congr 1
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_one_add' (le_of_lt hvpos) (by norm_num),
          ← Real.rpow_mul (le_of_lt hvpos)]
        congr 1; norm_num
      rw [← h2]; exact Real.sqrt_le_sqrt (by nlinarith only [h2A_le_sq, hvpos])
    have hv_quarter : 16 * L ≤ v ^ (1 / 4 : ℝ) := by
      have h1 : Real.exp (L ^ 2 / 4) ≤ v ^ (1 / 4 : ℝ) := by
        rw [Real.rpow_def_of_pos hvpos]; exact Real.exp_le_exp.mpr (by linarith only [hlogv_gt])
      linarith only [h1, Real.add_one_le_exp (L ^ 2 / 4), show 16 * L ≤ L ^ 2 / 4 by nlinarith only [hL_gt100]]
    have hmul_v : v ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) = v := by
      rw [← Real.rpow_add hvpos]; norm_num
    have h8 : 2 * (4 * v ^ (3 / 4 : ℝ)) ≤ v / (2 * L) := by
      rw [le_div_iff₀ (by positivity)]
      calc 2 * (4 * v ^ (3 / 4 : ℝ)) * (2 * L) = v ^ (3 / 4 : ℝ) * (16 * L) := by ring
        _ ≤ v ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left hv_quarter (Real.rpow_nonneg (le_of_lt hvpos) _)
        _ = v := hmul_v
    have hrat_ge : 1 / L ≤ Real.log L / (η * L) := by
      rw [div_le_div_iff₀ (by linarith) (by positivity)]; nlinarith
    calc 2 * Real.sqrt (2 * v * A) ≤ 2 * (4 * v ^ (3 / 4 : ℝ)) := by linarith
      _ ≤ v / (2 * L) := h8
      _ = (v / 2) * (1 / L) := by ring
      _ ≤ (v / 2) * (Real.log L / (η * L)) := mul_le_mul_of_nonneg_left hrat_ge (by positivity)
  rw [div_le_iff₀ hOPT_pos]
  have hU2 : UbarHS (logGridMixture α hα δ_g) δ_g v ≤ v / 2 + 2 * Real.sqrt (2 * v * A) := by
    have := mul_le_mul_of_nonneg_right hcosh_le2 (Real.sqrt_nonneg (2 * v * A))
    linarith
  have hrat_nn : 0 ≤ Real.log L / (η * L) := by positivity
  have hOPT_ge : v / 2 ≤ OPT_Gauss δ_g v := by
    have h1 : 1 < (OPT_Gauss δ_g v - v / 2) / Real.sqrt v := hz_gt1
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr hvpos)] at h1
    linarith only [h1, Real.sqrt_pos.mpr hvpos]
  have h1 : UbarHS (logGridMixture α hα δ_g) δ_g v ≤ (1 + Real.log L / (η * L)) * (v / 2) := by
    linarith only [hU2, hratio2]
  have h2 : 1 + Real.log L / (η * L) ≤ 1 + 20 * (K₁ + 20) * (Real.log L / (η * L)) := by
    nlinarith only [hrat_nn, hK1_ge1]
  exact le_trans h1 (mul_le_mul h2 hOPT_ge (by positivity) (by positivity))

/-- **Theorem 4(a) (eq. (10)):** For every `α > 0` and `η ∈ (0, 1)`, there exist constants
`C > 0` and `δ₀ ∈ (0, 1)` such that for all `δ_g ∈ (0, δ₀)` and all `v ≥ δ_g^{2(1-η)}`,
`0 < OPT_Gauss δ_g v` and
`Ū^{HS,μ}_{δ_g}(v) / OPT_Gauss δ_g v ≤ 1 + C * (log log(1/δ_g) / (η * log(1/δ_g)))`. -/
theorem asymptotic_opt_ratio {α η : ℝ} (hα : 0 < α) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ C > 0, ∃ δ₀ ∈ Ioo (0 : ℝ) 1,
      ∀ δ_g ∈ Ioo (0 : ℝ) δ₀, ∀ v : ℝ, δ_g ^ (2 * (1 - η)) ≤ v →
        0 < OPT_Gauss δ_g v ∧
        UbarHS (logGridMixture α hα δ_g) δ_g v / OPT_Gauss δ_g v ≤
          1 + C * (Real.log (Real.log (1 / δ_g)) / (η * Real.log (1 / δ_g))) := by
  let K₁ : ℝ := max 1 (|Real.log (∑' j : ℤ, logGridRawW α j)| + 20 * (2 + α))
  let L₀ : ℝ := max ((100 * (K₁ + 2) / η) ^ 2) (Real.exp 4)
  have hK1_ge1 : 1 ≤ K₁ := le_max_left _ _
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le (Real.exp_pos 4) (le_max_right _ _)
  let δ₀ : ℝ := Real.exp (-L₀)
  refine ⟨20 * (K₁ + 20), by positivity, δ₀, ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩, ?_⟩
  intro δ_g ⟨hδ0, hδ_lt⟩ v hv
  have hδ1 : δ_g < 1 := lt_trans hδ_lt (Real.exp_lt_one_iff.mpr (by linarith))
  have hL_ge : L₀ < Real.log (1 / δ_g) := by
    have h1 : Real.exp L₀ < 1 / δ_g := by
      rw [lt_div_iff₀ hδ0]
      have hprod : δ₀ * Real.exp L₀ = 1 := by
        simp only [δ₀, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linarith [mul_lt_mul_of_pos_right hδ_lt (Real.exp_pos L₀)]
    calc L₀ = Real.log (Real.exp L₀) := (Real.log_exp L₀).symm
      _ < Real.log (1 / δ_g) := Real.log_lt_log (Real.exp_pos L₀) h1
  have hηL : 5 < η * Real.log (1 / δ_g) := by
    have h1 : (100 * (K₁ + 2) / η) ^ 2 < Real.log (1 / δ_g) := lt_of_le_of_lt (le_max_left _ _) hL_ge
    have h2 : 100 / η < Real.sqrt (Real.log (1 / δ_g)) := by
      rw [Real.lt_sqrt (by positivity)]
      have : 100 / η ≤ 100 * (K₁ + 2) / η := div_le_div_of_nonneg_right (by linarith) (le_of_lt hη0)
      have : (100 / η) ^ 2 ≤ (100 * (K₁ + 2) / η) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
      linarith
    have h3 : 100 < η * Real.sqrt (Real.log (1 / δ_g)) := by
      have := (div_lt_iff₀ hη0).mp h2; linarith only [this, mul_comm η (Real.sqrt (Real.log (1 / δ_g)))]
    have hL_gt1 : 1 ≤ Real.log (1 / δ_g) := by
      have he4 : (1 : ℝ) < Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
      have hmax : Real.exp 4 ≤ L₀ := le_max_right _ _
      linarith only [he4, hmax, hL_ge]
    have h4 : 1 ≤ Real.sqrt (Real.log (1 / δ_g)) := by
      rw [Real.le_sqrt zero_le_one (by linarith only [hL_gt1]), one_pow]; exact hL_gt1
    have hsq : Real.sqrt (Real.log (1 / δ_g)) * Real.sqrt (Real.log (1 / δ_g)) = Real.log (1 / δ_g) :=
      Real.mul_self_sqrt (by linarith only [hL_gt1])
    have hmul : η * Real.log (1 / δ_g) = (η * Real.sqrt (Real.log (1 / δ_g))) * Real.sqrt (Real.log (1 / δ_g)) := by
      rw [mul_assoc, hsq]
    nlinarith only [h3, h4, hmul]
  have hvpos : 0 < v := lt_of_lt_of_le (Real.rpow_pos_of_pos hδ0 _) hv
  obtain ⟨hz_gt1, _, _⟩ := opt_gauss_z_bounds hδ0 hδ1 hη0 hη1 hηL hv
  have hOPT_pos : 0 < OPT_Gauss δ_g v := by
    have h1 : 1 < (OPT_Gauss δ_g v - v / 2) / Real.sqrt v := hz_gt1
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr hvpos)] at h1; linarith [Real.sqrt_pos.mpr hvpos]
  refine ⟨hOPT_pos, ?_⟩
  by_cases hrange : v ≤ Real.exp ((Real.log (1 / δ_g)) ^ 2)
  · exact asymptotic_opt_ratio_range1 hα hη0 hη1 hδ0 hδ1 (by simpa [L₀, K₁] using hL_ge) hv hrange
  · push Not at hrange
    exact asymptotic_opt_ratio_range2 hα hη0 hη1 hδ0 hδ1 (by simpa [L₀, K₁] using hL_ge) hv hrange

/-! ## Theorem 4(b): Exact KPEF Constant `1` as `v → ∞` -/

set_option maxHeartbeats 800000 in
/-- **Theorem 4(b):** For every fixed `α > 0`, `δ_g ∈ (0, 1)`, and `ε > 0`, there exists
`v₀ > e` such that for all `v ≥ v₀`,
`Ū^{HS,μ}_{δ_g}(v) ≤ v / 2 + (1 + ε) * √(2 v log log v)`. -/
theorem asymptotic_kpef_upper {α δ_g ε : ℝ} (hα : 0 < α) (hδ0 : 0 < δ_g) (hδ1 : δ_g < 1)
    (hε : 0 < ε) :
    ∃ v₀ > Real.exp 1, ∀ v ≥ v₀,
      UbarHS (logGridMixture α hα δ_g) δ_g v ≤
        v / 2 + (1 + ε) * Real.sqrt (2 * v * Real.log (Real.log v)) := by
  set Z := ∑' j : ℤ, logGridRawW α j
  have hZ : 0 < Z := logGridZ_pos hα
  set m := logGridM δ_g
  have hm2 : 2 ≤ m := le_max_left _ _
  set L := Real.log (1 / δ_g)
  have hLpos : 0 < L := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  set ε' := min (ε / 4) (1 / 4)
  have hε'_pos : 0 < ε' := lt_min (by linarith) (by norm_num)
  have hε'_le1 : ε' ≤ ε / 4 := min_le_left _ _
  have hε'_le2 : ε' ≤ 1 / 4 := min_le_right _ _
  set C₀ : ℝ := max 10 (L + |Real.log Z| + (m : ℝ) + 20 * (2 + α))
  set T_ll : ℝ := (100 * C₀ / ε') ^ 4
  have hC₀_ge10 : 10 ≤ C₀ := le_max_left _ _
  have hT_ll_ge : 100 ≤ T_ll := by
    have h1 : 100 ≤ 100 * C₀ / ε' := by rw [le_div_iff₀ hε'_pos]; nlinarith
    have h2 : (100 : ℝ) ^ 4 ≤ T_ll := pow_le_pow_left₀ (by norm_num) h1 4
    linarith
  set v₀ := Real.exp (Real.exp T_ll)
  have hv₀_gt : Real.exp 1 < v₀ := by
    apply Real.exp_lt_exp.mpr
    calc (1 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      _ < Real.exp T_ll := Real.exp_lt_exp.mpr (by linarith)
  refine ⟨v₀, hv₀_gt, ?_⟩
  intro v hv
  have hv_pos : 0 < v := lt_trans (Real.exp_pos 1) (lt_of_lt_of_le hv₀_gt hv)
  have hlogv_ge : Real.exp T_ll ≤ Real.log v :=
    calc Real.exp T_ll = Real.log v₀ := (Real.log_exp _).symm
      _ ≤ Real.log v := Real.log_le_log (Real.exp_pos _) hv
  have hlv_gt100 : 100 < Real.log v := by linarith [Real.add_one_le_exp T_ll]
  have hll_ge : T_ll ≤ Real.log (Real.log v) :=
    calc T_ll = Real.log (Real.exp T_ll) := (Real.log_exp _).symm
      _ ≤ Real.log (Real.log v) := Real.log_le_log (Real.exp_pos _) hlogv_ge
  set ll := Real.log (Real.log v)
  have hll_pos : 0 < ll := by linarith
  set A := (1 + ε') * ll
  have hA_pos : 0 < A := by positivity
  set lam_star := Real.sqrt (2 * A / v)
  set u_star := Real.log lam_star
  obtain ⟨k, hku_m, _, hbrack⟩ := logGrid_exists_close hm2 u_star
  have hku_le1 : |logGridU m k - u_star| ≤ 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    exact le_trans hku_m ((div_le_one (by positivity)).mpr (by linarith))
  have hlog2A_le : 0 ≤ Real.log (2 * A) ∧ Real.log (2 * A) ≤ ll := by
    refine ⟨Real.log_nonneg (by
      have hA_def : A = (1 + ε') * ll := rfl
      nlinarith only [hA_def, hε'_pos, hll_ge, hT_ll_ge]), ?_⟩
    have h1 : 2 * A ≤ 4 * ll := by simp only [A]; nlinarith
    have h3 : Real.log (2 * A) ≤ Real.log (4 * ll) := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) (ne_of_gt hll_pos)] at h3
    have h6 : Real.log ll ≤ ll / 2 := by
      have := Real.log_le_sub_one_of_pos (show 0 < ll / 2 by linarith)
      rw [Real.log_div (ne_of_gt hll_pos) (by norm_num)] at this
      linarith [Real.log_two_lt_d9]
    linarith [log_four_le_two]
  have hu_star_eq : u_star = (Real.log (2 * A) - Real.log v) / 2 := log_sqrt_div_eq (by positivity) hv_pos
  have hll_le_lv : ll ≤ Real.log v / 4 := by
    have h8 : Real.log (Real.log v / 8) ≤ Real.log v / 8 - 1 :=
      Real.log_le_sub_one_of_pos (by linarith)
    rw [Real.log_div (by linarith) (by norm_num)] at h8
    linarith [log_eight_le_three]
  have hu_star_neg : -(Real.log v / 2) ≤ u_star ∧ u_star ≤ -(Real.log v / 4) := by
    rw [hu_star_eq]; constructor <;> linarith
  have huk_bounds : Real.log v / 8 ≤ |logGridU m k| ∧ |logGridU m k| ≤ Real.log v := by
    have hab := abs_le.mp hku_le1
    rw [abs_of_neg (by linarith)]
    constructor <;> linarith
  have hlog_num : Real.log (cHS ((logGridMixture α hα δ_g).lam k) /
      ((logGridMixture α hα δ_g).w k * δ_g)) ≤ A := by
    have hlam_pos : 0 < (logGridMixture α hα δ_g).lam k := Real.exp_pos _
    have hw_pos : 0 < (logGridMixture α hα δ_g).w k := logGridMixture_w_pos hα δ_g k
    have hsplit : Real.log (cHS ((logGridMixture α hα δ_g).lam k) /
        ((logGridMixture α hα δ_g).w k * δ_g)) =
        Real.log (cHS ((logGridMixture α hα δ_g).lam k)) +
        Real.log (1 / (logGridMixture α hα δ_g).w k) + L := by
      rw [Real.log_div (ne_of_gt (cHS_pos hlam_pos)) (ne_of_gt (mul_pos hw_pos hδ0)),
        Real.log_mul (ne_of_gt hw_pos) (ne_of_gt hδ0),
        Real.log_div one_ne_zero (ne_of_gt hw_pos), Real.log_one, zero_sub,
        show Real.log δ_g = -L by simp [L, one_div, Real.log_inv]]
      ring
    have hc1 : cHS ((logGridMixture α hα δ_g).lam k) ≤ 1 :=
      le_trans (le_trans (cHS_upper_bound hlam_pos) (min_le_left _ _))
        ((div_le_one (by linarith)).mpr (by linarith))
    have hlogc_le := Real.log_nonpos (le_of_lt (cHS_pos hlam_pos)) hc1
    have hsharp := logGridMixture_neg_log_w_sharp hα δ_g k
    set u := |logGridU m k|
    set Lpoly := Real.log (Real.exp 1 + 2 * u * (m : ℝ) + 1024 * (u ^ 2 + 1))
    have hC0_ge : L + |Real.log Z| + (m : ℝ) + 20 * (2 + α) ≤ C₀ := le_max_right _ _
    have hC0_le_ll : C₀ ≤ ll := by
      have h1 : 1 ≤ 100 * C₀ / ε' := by rw [one_le_div hε'_pos]; nlinarith
      have h2 : 100 * C₀ / ε' ≤ T_ll := by
        have h3 : 1 ≤ (100 * C₀ / ε') ^ 3 := one_le_pow₀ h1
        simp only [T_ll]; nlinarith
      have h3 : C₀ ≤ 100 * C₀ / ε' := by rw [le_div_iff₀ hε'_pos]; nlinarith
      linarith
    have hLpoly_le : Lpoly ≤ 4 * ll := by
      have harg : Real.exp 1 + 2 * u * (m : ℝ) + 1024 * (u ^ 2 + 1) ≤ (Real.log v) ^ 4 := by
        have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        have hu2 : u ^ 2 ≤ (Real.log v) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) huk_bounds.2 2
        have hm_le_lv : (m : ℝ) ≤ Real.log v := by
          linarith only [hC0_ge, hC0_le_ll, hll_le_lv, hLpos, abs_nonneg (Real.log Z), hα]
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by positivity
        have h1 : 2 * u * (m : ℝ) ≤ 2 * Real.log v * Real.log v := by
          nlinarith only [huk_bounds.2, hm_le_lv, hm_nn, abs_nonneg (logGridU m k), hlv_gt100]
        have h4 : 2000 * (Real.log v) ^ 2 ≤ (Real.log v) ^ 4 := by
          have h2000 : 2000 ≤ (Real.log v) ^ 2 := by nlinarith only [hlv_gt100]
          have hpow : (Real.log v) ^ 4 = (Real.log v) ^ 2 * (Real.log v) ^ 2 := by ring
          nlinarith only [h2000, hpow, sq_nonneg (Real.log v)]
        nlinarith only [he3, hu2, h1, h4, hlv_gt100]
      calc Lpoly ≤ Real.log ((Real.log v) ^ 4) := Real.log_le_log (by positivity) harg
        _ = 4 * ll := by rw [Real.log_pow]; ring
    have hLpoly_ge1 : 1 ≤ Lpoly := by
      simp only [Lpoly]
      rw [add_assoc]
      exact one_le_log_exp_add (by positivity)
    have hlog_main : Real.log (Real.exp 1 + u * ((m : ℝ) + Lpoly ^ 2)) ≤
        ll + Real.log (20 * ll ^ 2) := by
      have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have hLpoly2 : Lpoly ^ 2 ≤ 16 * ll ^ 2 := by
        have := pow_le_pow_left₀ (by linarith only [hLpoly_ge1]) hLpoly_le 2; linarith only [this]
      have hm_le_ll : (m : ℝ) ≤ ll := by
        linarith only [hC0_ge, hC0_le_ll, hLpos, abs_nonneg (Real.log Z), hα]
      have harg : Real.exp 1 + u * ((m : ℝ) + Lpoly ^ 2) ≤ Real.log v * (20 * ll ^ 2) := by
        have h1 : (m : ℝ) + Lpoly ^ 2 ≤ 18 * ll ^ 2 := by nlinarith only [hm_le_ll, hLpoly2, hll_ge, hT_ll_ge]
        have h2 := mul_le_mul huk_bounds.2 h1 (by positivity) (by linarith only [hlv_gt100])
        nlinarith only [he3, h2, hlv_gt100, hll_ge, hT_ll_ge]
      calc Real.log (Real.exp 1 + u * ((m : ℝ) + Lpoly ^ 2))
          ≤ Real.log (Real.log v * (20 * ll ^ 2)) := Real.log_le_log (by positivity) harg
        _ = ll + Real.log (20 * ll ^ 2) := Real.log_mul (by linarith only [hlv_gt100]) (by positivity)
    have hq_ge1 : 1 ≤ ll ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hlog_extra : Real.log (20 * ll ^ 2) + (1 + α) * Real.log Lpoly ≤
        (18 + 6 * α) * ll ^ (1 / 4 : ℝ) := by
      have h1 : Real.log (20 * ll ^ 2) = Real.log 20 + 2 * Real.log ll := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; ring
      have hll_q := log_le_four_rpow_quarter hll_pos
      have hLpoly_log : Real.log Lpoly ≤ Real.log 4 + Real.log ll :=
        calc Real.log Lpoly ≤ Real.log (4 * ll) := Real.log_le_log (by linarith only [hLpoly_ge1]) hLpoly_le
          _ = Real.log 4 + Real.log ll := Real.log_mul (by norm_num) (ne_of_gt hll_pos)
      have hα_nn : 0 ≤ α := le_of_lt hα
      nlinarith only [h1, hll_q, hLpoly_log, hq_ge1, hα_nn, log_twenty_le_four, log_four_le_two]
    have h2C0_le : 2 * C₀ * ll ^ (1 / 4 : ℝ) ≤ ε' * ll := by
      have hq3 : 100 * C₀ / ε' ≤ ll ^ (3 / 4 : ℝ) := by
        have h1 : (100 * C₀ / ε') ^ (4 : ℝ) ≤ ll := by
          have heq : (100 * C₀ / ε') ^ (4 : ℝ) = T_ll := by
            simp only [T_ll]
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          rw [heq]; exact hll_ge
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 3 / 4)
        rw [← Real.rpow_mul (by positivity), show (4 : ℝ) * (3 / 4 : ℝ) = 3 by norm_num,
          Real.rpow_ofNat] at h2
        have hge1 : 1 ≤ 100 * C₀ / ε' := by rw [one_le_div hε'_pos]; nlinarith only [hC₀_ge10, hε'_le2, hε'_pos]
        have hpow : 100 * C₀ / ε' ≤ (100 * C₀ / ε') ^ 3 := by
          have h12 := one_le_pow₀ hge1 (n := 2)
          have hcube : (100 * C₀ / ε') ^ 3 = (100 * C₀ / ε') * (100 * C₀ / ε') ^ 2 := by ring
          nlinarith only [hge1, h12, hcube]
        linarith only [h2, hpow]
      have hmul : ll ^ (1 / 4 : ℝ) * ll ^ (3 / 4 : ℝ) = ll := by rw [← Real.rpow_add hll_pos]; norm_num
      have h1 : 100 * C₀ / ε' * ll ^ (1 / 4 : ℝ) ≤ ll :=
        calc 100 * C₀ / ε' * ll ^ (1 / 4 : ℝ)
            ≤ ll ^ (3 / 4 : ℝ) * ll ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right hq3 (Real.rpow_nonneg (le_of_lt hll_pos) _)
          _ = ll := by rw [mul_comm, hmul]
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hε'_pos)
      have h3 : ε' * (100 * C₀ / ε' * ll ^ (1 / 4 : ℝ)) = 100 * C₀ * ll ^ (1 / 4 : ℝ) := by
        field_simp [ne_of_gt hε'_pos]
      rw [h3] at h2
      nlinarith only [h2, hC₀_ge10, Real.rpow_nonneg (le_of_lt hll_pos) (1 / 4 : ℝ)]
    have hZ_le : Real.log Z ≤ |Real.log Z| := le_abs_self _
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by positivity
    have hC0_bd : L + |Real.log Z| + (18 + 6 * α) * ll ^ (1 / 4 : ℝ) ≤ 2 * C₀ * ll ^ (1 / 4 : ℝ) := by
      nlinarith only [hC0_ge, hq_ge1, hLpos, hm_nn, hα, abs_nonneg (Real.log Z)]
    linarith only [hsplit, hlogc_le, hsharp, hlog_main, hlog_extra, h2C0_le, hZ_le, hC0_bd]
  have hku_small : |logGridU m k - u_star| ≤ Real.sqrt ε' / 2 := by
    have hk_large : Real.log v / 4 ≤ (k.natAbs : ℝ) := by
      have hden_ge2 : (2 : ℝ) ≤ (m : ℝ) + (Real.log (Real.exp 1 + (k.natAbs : ℝ))) ^ 2 := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        nlinarith [sq_nonneg (Real.log (Real.exp 1 + (k.natAbs : ℝ)))]
      have hmul : |logGridU m k| * ((m : ℝ) + (Real.log (Real.exp 1 + (k.natAbs : ℝ))) ^ 2) = (k.natAbs : ℝ) := by
        rw [← logGridF_natAbs_eq_abs_U (m := m) k]; unfold logGridF
        field_simp [ne_of_gt (by linarith : 0 < (m : ℝ) + (Real.log (Real.exp 1 + (k.natAbs : ℝ))) ^ 2)]
      nlinarith [huk_bounds.1]
    rcases hbrack with ⟨j, hj1, hj2, hkj⟩
    have hsp_j := logGrid_spacing_bound hm2 j
    have habs_le_sp : |logGridU m k - u_star| ≤ logGridU m (j + 1) - logGridU m j := by
      rcases hkj with rfl | rfl <;> (rw [abs_le]; constructor <;> linarith)
    have hmin_ge : (k.natAbs : ℝ) - 1 ≤ min (j.natAbs : ℝ) ((j + 1).natAbs : ℝ) := by
      apply le_min
      · rcases hkj with rfl | rfl
        · linarith only []
        · have hle : (j + 1).natAbs ≤ j.natAbs + 1 := by omega
          have hleR : ((j + 1).natAbs : ℝ) ≤ (j.natAbs : ℝ) + 1 := by exact_mod_cast hle
          linarith only [hleR]
      · rcases hkj with rfl | rfl
        · have hle : k.natAbs ≤ (k + 1).natAbs + 1 := by omega
          have hleR : (k.natAbs : ℝ) ≤ ((k + 1).natAbs : ℝ) + 1 := by exact_mod_cast hle
          linarith only [hleR]
        · linarith only []
    have hlog_min : T_ll / 2 ≤ Real.log (Real.exp 1 + min (j.natAbs : ℝ) ((j + 1).natAbs : ℝ)) := by
      have h1 : Real.exp (T_ll / 2) ≤ Real.exp T_ll / 8 := by
        have h2 : (8 : ℝ) ≤ Real.exp (T_ll / 2) := by linarith [Real.add_one_le_exp (T_ll / 2)]
        rw [le_div_iff₀ (by norm_num)]
        have hmul : Real.exp (T_ll / 2) * Real.exp (T_ll / 2) = Real.exp T_ll := by
          rw [← Real.exp_add]; congr 1; ring
        linarith [mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg (T_ll / 2))]
      have he1 : 1 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc T_ll / 2 = Real.log (Real.exp (T_ll / 2)) := (Real.log_exp _).symm
        _ ≤ Real.log (Real.exp 1 + min (j.natAbs : ℝ) ((j + 1).natAbs : ℝ)) :=
            Real.log_le_log (Real.exp_pos _) (by linarith)
    have hden_ge : (T_ll / 2) ^ 2 ≤
        (m : ℝ) + (Real.log (Real.exp 1 + min (j.natAbs : ℝ) ((j + 1).natAbs : ℝ))) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by linarith) hlog_min 2
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by positivity
      linarith
    have hinv_le : 1 / ((T_ll / 2) ^ 2) ≤ Real.sqrt ε' / 2 := by
      have hT_ge : 4 / ε' ≤ T_ll := by
        have h1 : 4 / ε' ≤ 100 * C₀ / ε' :=
          div_le_div_of_nonneg_right (by linarith only [hC₀_ge10]) (le_of_lt hε'_pos)
        have h2 : 1 ≤ 100 * C₀ / ε' := by
          rw [one_le_div hε'_pos]; nlinarith only [hC₀_ge10, hε'_le2, hε'_pos]
        have h3 : 100 * C₀ / ε' ≤ T_ll := by
          have h13 := one_le_pow₀ h2 (n := 3)
          have hpow4 : T_ll = (100 * C₀ / ε') * (100 * C₀ / ε') ^ 3 := by simp only [T_ll]; ring
          nlinarith only [h2, h13, hpow4]
        linarith only [h1, h3]
      have hT2 : 2 / Real.sqrt ε' ≤ (T_ll / 2) ^ 2 := by
        have hsq : Real.sqrt ε' ≤ 1 := by rw [Real.sqrt_le_one]; linarith only [hε'_le2]
        have h2 : 2 / Real.sqrt ε' ≤ 2 / ε' := by
          rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hε'_pos) hε'_pos]
          have hmul_sq : ε' = Real.sqrt ε' * Real.sqrt ε' := (Real.mul_self_sqrt (le_of_lt hε'_pos)).symm
          have hsq_pos := Real.sqrt_pos.mpr hε'_pos
          nlinarith only [hsq, hmul_sq, hsq_pos]
        have h3 : T_ll / 2 ≤ (T_ll / 2) ^ 2 := by nlinarith only [hT_ll_ge]
        have h4 : (4 / ε') / 2 = 2 / ε' := by ring
        linarith only [hT_ge, h2, h3, h4]
      rw [div_le_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hT2 (Real.sqrt_nonneg ε')
      rw [show Real.sqrt ε' * (2 / Real.sqrt ε') = 2 by
        field_simp [ne_of_gt (Real.sqrt_pos.mpr hε'_pos)]] at hmul
      linarith only [hmul]
    calc |logGridU m k - u_star| ≤ logGridU m (j + 1) - logGridU m j := habs_le_sp
      _ ≤ 1 / ((m : ℝ) + (Real.log (Real.exp 1 + min (j.natAbs : ℝ) ((j + 1).natAbs : ℝ))) ^ 2) := hsp_j
      _ ≤ 1 / ((T_ll / 2) ^ 2) := div_le_div_of_nonneg_left zero_le_one (by positivity) hden_ge
      _ ≤ Real.sqrt ε' / 2 := hinv_le
  have hU_le := UbarHS_quad_bound (logGridMixture α hα δ_g) hδ0 hv_pos k hA_pos hlog_num
  have hcosh_le : Real.cosh (Real.log ((logGridMixture α hα δ_g).lam k) - Real.log lam_star) ≤ 1 + ε' := by
    rw [show Real.log ((logGridMixture α hα δ_g).lam k) = logGridU m k from Real.log_exp _]
    have hsq : (logGridU m k - u_star) ^ 2 ≤ ε' / 4 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hku_small 2
      rw [sq_abs, div_pow, Real.sq_sqrt (le_of_lt hε'_pos)] at h1; linarith
    linarith [cosh_le_one_add_sq hku_le1]
  have hsqrtA : Real.sqrt (2 * v * A) ≤ (1 + ε') * Real.sqrt (2 * v * ll) := by
    rw [show 2 * v * A = (2 * v * ll) * (1 + ε') by simp only [A]; ring, Real.sqrt_mul (by positivity)]
    have hsq : Real.sqrt (1 + ε') ≤ 1 + ε' := by rw [Real.sqrt_le_left (by positivity)]; nlinarith
    nlinarith [Real.sqrt_nonneg (2 * v * ll)]
  have hprod : Real.cosh (Real.log ((logGridMixture α hα δ_g).lam k) - Real.log lam_star) *
      Real.sqrt (2 * v * A) ≤ (1 + ε) * Real.sqrt (2 * v * ll) := by
    have h1 := mul_le_mul hcosh_le hsqrtA (Real.sqrt_nonneg _) (by positivity)
    have hsq : (1 + ε') * (1 + ε') ≤ 1 + ε := by nlinarith only [hε'_pos, hε'_le1, hε'_le2]
    calc Real.cosh (Real.log ((logGridMixture α hα δ_g).lam k) - Real.log lam_star) *
            Real.sqrt (2 * v * A)
        ≤ (1 + ε') * ((1 + ε') * Real.sqrt (2 * v * ll)) := h1
      _ = ((1 + ε') * (1 + ε')) * Real.sqrt (2 * v * ll) := by ring
      _ ≤ (1 + ε) * Real.sqrt (2 * v * ll) :=
          mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)
  linarith only [hU_le, hprod]

/-! ## Theorem 4(c): `(D1)`-vs-`(D2)` Separation at `v = δ_g^{2α'}` -/

/-- **Theorem 4(c) (eq. (11)):** For every fixed `α' ∈ (0, 1)` and every family of **(D1)**
small-step limits `g : ℝ → ℝ → ℝ` satisfying the single-time Gaussian tail bound
`stdNormalCDF (-(g δ_g v - v / 2) / √v) ≤ δ_g` for all `δ_g ∈ (0, 1)` and `v > 0`,
for every `ε > 0` there exists `δ₀ ∈ (0, 1)` such that for all `δ_g ∈ (0, δ₀)`,
`g δ_g (δ_g^{2α'}) / OPT_Gauss δ_g (δ_g^{2α'}) ≥ 1 / √(1 - α') - ε`. -/
theorem asymptotic_d1_d2_separation {α' ε : ℝ} (hα'0 : 0 < α') (hα'1 : α' < 1) (hε : 0 < ε)
    (g : ℝ → ℝ → ℝ)
    (hg_tail : ∀ δ_g ∈ Ioo (0 : ℝ) 1, ∀ v > 0,
      stdNormalCDF (-(g δ_g v - v / 2) / Real.sqrt v) ≤ δ_g) :
    ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∀ δ_g ∈ Ioo (0 : ℝ) δ₀,
      0 < OPT_Gauss δ_g (δ_g ^ (2 * α')) ∧
      1 / Real.sqrt (1 - α') - ε ≤
        g δ_g (δ_g ^ (2 * α')) / OPT_Gauss δ_g (δ_g ^ (2 * α')) := by
  set η := 1 - α'
  have hη0 : 0 < η := by linarith
  have hη1 : η < 1 := by linarith
  set R := 1 / Real.sqrt η
  have hR_pos : 0 < R := by positivity
  set γ := min (1 / 4) (ε / (4 * R))
  have hγ_pos : 0 < γ := lt_min (by norm_num) (by positivity)
  have hγ_le1 : γ ≤ 1 / 4 := min_le_left _ _
  have hγ_le2 : γ ≤ ε / (4 * R) := min_le_right _ _
  set L₀ : ℝ := max (100 / η) (max (100 / (α' * γ)) ((100 / γ) ^ 2))
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set δ₀ := Real.exp (-L₀)
  refine ⟨δ₀, ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩, ?_⟩
  intro δ_g ⟨hδ0, hδ_lt⟩
  have hδ1 : δ_g < 1 := lt_trans hδ_lt (Real.exp_lt_one_iff.mpr (by linarith))
  set L := Real.log (1 / δ_g)
  have hL_ge : L₀ < L := by
    have h1 : Real.exp L₀ < 1 / δ_g := by
      rw [lt_div_iff₀ hδ0]
      have hprod : δ₀ * Real.exp L₀ = 1 := by
        simp only [δ₀, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linarith [mul_lt_mul_of_pos_right hδ_lt (Real.exp_pos L₀)]
    calc L₀ = Real.log (Real.exp L₀) := (Real.log_exp L₀).symm
      _ < Real.log (1 / δ_g) := Real.log_lt_log (Real.exp_pos L₀) h1
  have hηL : 100 < η * L := by
    have : 100 / η < L := lt_of_le_of_lt (le_max_left _ _) hL_ge
    rwa [div_lt_iff₀ hη0, mul_comm] at this
  have hL_gt100 : 100 < L := by nlinarith
  set v := δ_g ^ (2 * α')
  have hv_pos : 0 < v := Real.rpow_pos_of_pos hδ0 _
  have hsqv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
  have hv_eq : v = δ_g ^ (2 * (1 - η)) := by simp only [v, η]; congr 1; ring
  have hlog_δ : Real.log δ_g = -L := by simp [L, one_div, Real.log_inv]
  have hsqv_eq : Real.sqrt v = Real.exp (-α' * L) := by
    rw [Real.sqrt_eq_rpow, show v = δ_g ^ (2 * α') from rfl,
      ← Real.rpow_mul (le_of_lt hδ0), Real.rpow_def_of_pos hδ0, hlog_δ]
    congr 1; ring
  set z_ub := Real.sqrt (2 * η * L)
  have hz_ub_ge1 : 1 ≤ z_ub := by rw [Real.le_sqrt zero_le_one (by positivity)]; linarith
  have hdg_ub : deltaGauss (v / 2 + z_ub * Real.sqrt v) v ≤ δ_g := by
    have hub := delta_gauss_upper_bound hv_pos (by linarith : 0 < z_ub)
    have hsq2pi : 1 ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.le_sqrt zero_le_one (by positivity)]; linarith [Real.pi_gt_three]
    have hexp_eq : Real.exp (-z_ub ^ 2 / 2) * Real.sqrt v = δ_g := by
      rw [hsqv_eq, Real.sq_sqrt (by positivity), ← Real.exp_add]
      have : -(2 * η * L) / 2 + -α' * L = Real.log δ_g := by simp only [η, hlog_δ]; ring
      rw [this, Real.exp_log hδ0]
    have hz2_ge1 : 1 ≤ z_ub ^ 2 := one_le_pow₀ hz_ub_ge1
    calc deltaGauss (v / 2 + z_ub * Real.sqrt v) v
        ≤ (Real.exp (-z_ub ^ 2 / 2) / Real.sqrt (2 * Real.pi)) * (Real.sqrt v / z_ub ^ 2) :=
          le_trans hub (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
      _ = (Real.exp (-z_ub ^ 2 / 2) * Real.sqrt v) / (Real.sqrt (2 * Real.pi) * z_ub ^ 2) := by ring
      _ = δ_g / (Real.sqrt (2 * Real.pi) * z_ub ^ 2) := by rw [hexp_eq]
      _ ≤ δ_g / 1 := div_le_div_of_nonneg_left (le_of_lt hδ0) zero_lt_one (by nlinarith)
      _ = δ_g := div_one δ_g
  have hOPT_le : OPT_Gauss δ_g v ≤ v / 2 + z_ub * Real.sqrt v :=
    csInf_le ⟨0, fun x hx => hx.1⟩ ⟨by positivity, hdg_ub⟩
  obtain ⟨hz_gt1, _, _⟩ := opt_gauss_z_bounds hδ0 hδ1 hη0 hη1 (by linarith) (le_of_eq hv_eq.symm)
  have hOPT_pos : 0 < OPT_Gauss δ_g v := by
    have h1 : 1 < (OPT_Gauss δ_g v - v / 2) / Real.sqrt v := hz_gt1
    rw [lt_div_iff₀ hsqv] at h1; linarith
  refine ⟨hOPT_pos, ?_⟩
  set z_lb := (1 - γ) * Real.sqrt (2 * L)
  have hz_lb_ge1 : 1 ≤ z_lb := by
    have : 10 ≤ Real.sqrt (2 * L) := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    nlinarith
  have hcdf_gt : δ_g < stdNormalCDF (-z_lb) := by
    have hlb := stdNormalCDF_tail_lower hz_lb_ge1
    have hlog_lhs : -L < Real.log ((Real.exp (-3 / 2) / (2 * Real.sqrt (2 * Real.pi))) *
        (1 / z_lb) * Real.exp (-z_lb ^ 2 / 2)) := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_div one_ne_zero (by linarith),
        Real.log_one, zero_sub, Real.log_exp, Real.log_exp]
      have hz_lb_le : z_lb ≤ Real.sqrt (2 * L) := by nlinarith [Real.sqrt_nonneg (2 * L)]
      have hlog_zlb : Real.log z_lb ≤ 2 * Real.sqrt L := by
        have hsq2 : Real.sqrt (2 * L) ≤ 2 * Real.sqrt L := by
          rw [Real.sqrt_mul (by norm_num)]
          have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
          nlinarith [Real.sqrt_nonneg L]
        calc Real.log z_lb ≤ Real.log (Real.sqrt (2 * L)) := Real.log_le_log (by linarith) hz_lb_le
          _ ≤ Real.sqrt (2 * L) - 1 := Real.log_le_sub_one_of_pos (by positivity)
          _ ≤ 2 * Real.sqrt L := by linarith
      have hγL : 10 * Real.sqrt L < γ * L := by
        have h1 : (100 / γ) ^ 2 < L :=
          lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hL_ge
        have h2 : 100 / γ < Real.sqrt L := by rw [Real.lt_sqrt (by positivity)]; exact h1
        have h3 : 100 < γ * Real.sqrt L := by
          have := (div_lt_iff₀ hγ_pos).mp h2; linarith only [this, mul_comm γ (Real.sqrt L)]
        have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (by linarith only [hL_gt100])
        have hmul : γ * L = (γ * Real.sqrt L) * Real.sqrt L := by rw [mul_assoc, hsq]
        nlinarith only [h3, hmul, Real.sqrt_pos.mpr (by linarith only [hL_gt100] : 0 < L)]
      have hz2 : z_lb ^ 2 / 2 ≤ (1 - γ) * L := by
        have h1 : z_lb ^ 2 = (1 - γ) ^ 2 * (2 * L) := by
          simp only [z_lb, mul_pow, Real.sq_sqrt (by linarith only [hL_gt100] : 0 ≤ 2 * L)]
        have h2 : (1 - γ) ^ 2 ≤ 1 - γ := by nlinarith only [hγ_pos, hγ_le1]
        nlinarith only [h1, h2, hL_gt100]
      have hsqrtL_ge1 : 1 ≤ Real.sqrt L := by
        rw [Real.le_sqrt zero_le_one (by linarith only [hL_gt100])]; linarith only [hL_gt100]
      linarith only [log_two_sqrt_two_pi_le_two, hlog_zlb, hγL, hz2, hsqrtL_ge1]
    have hδ_lt_lb : δ_g < (Real.exp (-3 / 2) / (2 * Real.sqrt (2 * Real.pi))) *
        (1 / z_lb) * Real.exp (-z_lb ^ 2 / 2) := by
      have h1 := Real.exp_lt_exp.mpr hlog_lhs
      rw [← hlog_δ, Real.exp_log hδ0, Real.exp_log (by positivity)] at h1
      exact h1
    exact lt_of_lt_of_le hδ_lt_lb hlb
  have hg_ge : v / 2 + z_lb * Real.sqrt v ≤ g δ_g v := by
    by_contra hlt; push Not at hlt
    have hzg_lt : (g δ_g v - v / 2) / Real.sqrt v < z_lb := by rw [div_lt_iff₀ hsqv]; linarith
    have hmono : stdNormalCDF (-z_lb) ≤ stdNormalCDF (-(g δ_g v - v / 2) / Real.sqrt v) := by
      unfold stdNormalCDF
      apply setIntegral_mono_set integrable_stdNormalPDF.integrableOn
        (Eventually.of_forall (fun _ => by unfold stdNormalPDF; positivity))
      exact Eventually.of_forall (Iic_subset_Iic.mpr (by rw [neg_div]; linarith))
    linarith [hg_tail δ_g ⟨hδ0, hδ1⟩ v hv_pos]
  have hv_tiny : v / 2 ≤ γ * (z_ub * Real.sqrt v) := by
    have h1 : Real.sqrt v ≤ 2 * γ := by
      rw [hsqv_eq]
      have hαL : 100 / γ < α' * L := by
        have h1 : 100 / (α' * γ) < L :=
          lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hL_ge
        have h2 : 100 / (α' * γ) = (100 / γ) / α' := by ring
        rw [h2, div_lt_iff₀ hα'0, mul_comm] at h1; exact h1
      have hγ_inv : 1 / (2 * γ) < Real.exp (α' * L) := by
        have : 1 / (2 * γ) < 100 / γ := by rw [div_lt_div_iff₀ (by positivity) hγ_pos]; linarith
        linarith [Real.add_one_le_exp (α' * L)]
      rw [show -α' * L = -(α' * L) by ring, Real.exp_neg]
      have hinv := inv_anti₀ (by positivity) (le_of_lt hγ_inv)
      rwa [one_div, inv_inv] at hinv
    have hv_sq : v = Real.sqrt v * Real.sqrt v := (Real.mul_self_sqrt (le_of_lt hv_pos)).symm
    calc v / 2 = Real.sqrt v * Real.sqrt v / 2 := by rw [← hv_sq]
      _ ≤ (2 * γ) * Real.sqrt v / 2 := by nlinarith only [h1, hsqv]
      _ = γ * Real.sqrt v := by ring
      _ ≤ γ * (z_ub * Real.sqrt v) :=
          mul_le_mul_of_nonneg_left (by nlinarith only [hz_ub_ge1, hsqv]) (le_of_lt hγ_pos)
  have hOPT_ub : OPT_Gauss δ_g v ≤ (1 + γ) * (z_ub * Real.sqrt v) := by linarith only [hOPT_le, hv_tiny]
  have hrat_z : z_lb / z_ub = (1 - γ) * R := by
    simp only [z_lb, z_ub, R]
    rw [show 2 * η * L = η * (2 * L) by ring, Real.sqrt_mul (le_of_lt hη0)]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hη0), ne_of_gt (Real.sqrt_pos.mpr (by linarith only [hL_gt100] : 0 < 2 * L))]
  rw [le_div_iff₀ hOPT_pos]
  by_cases hRε : R - ε ≤ 0
  · have h1' : (R - ε) * OPT_Gauss δ_g v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hRε (le_of_lt hOPT_pos)
    have h2' : 0 ≤ g δ_g v := by linarith only [hg_ge, hv_pos, mul_pos (by linarith only [hz_lb_ge1] : 0 < z_lb) hsqv]
    linarith only [h1', h2']
  · push Not at hRε
    have h1 : (R - ε) * (1 + γ) ≤ (1 - γ) * R := by
      have hmul : γ * (4 * R) ≤ ε := (le_div_iff₀ (by positivity)).mp hγ_le2
      nlinarith only [hmul, hγ_pos, hγ_le1, hR_pos, hε]
    calc (R - ε) * OPT_Gauss δ_g v
        ≤ (R - ε) * ((1 + γ) * (z_ub * Real.sqrt v)) :=
          mul_le_mul_of_nonneg_left hOPT_ub (le_of_lt hRε)
      _ = ((R - ε) * (1 + γ)) * (z_ub * Real.sqrt v) := by ring
      _ ≤ ((1 - γ) * R) * (z_ub * Real.sqrt v) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = z_lb * Real.sqrt v := by
          rw [← hrat_z]; field_simp [ne_of_gt (by linarith : 0 < z_ub)]
      _ ≤ g δ_g v := by linarith

end InfoTheory.PaperProofs.DpAdaptiveOdometerBounds
