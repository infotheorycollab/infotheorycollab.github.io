import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.EllipticCurvature

/-!
# Analytic Potential `F_s`, Closed-Form Cubic Curvature `a(s)`, and Uniform Remainder (Theorem 2(b))

Formalizes **Theorem 2(b)** and Appendix A (parts 2–3) of the manuscript:
- Closed-form cubic curvature `cubicCurvature s = a(s) > 0` (eq. (18)),
- Endpoint asymptotics `a(s) ~ 1/(6s)` as `s ↓ 0` and `a(s) ~ (16/3) δ^2` as `s ↑ 1` (`δ = (1-s)/2`),
- The `u`-form analytic derivative `FsDeriv s z` (eq. (25)) and primitive `Fs s z`,
- Oddness, conjugate symmetry (real Taylor coefficients), `FsDeriv s 0 = s`, `[z^3] Fs s z = a(s)`,
- Joint continuity in `(s, z)` across `s = 2/π` (`c = 1`),
- Holomorphicity on a common disk `|z| < ρ₀` and the uniform cubic remainder bound
  `|(Fs s (x + iy) - s*(x+iy) - a(s)*(x+iy)^3).re| ≤ C_R * x * (x^2 + y^2)^2`
  on any compact subinterval of `(0, 1)`.
-/

namespace InfoTheory.PaperProofs.DelsarteLpAirySecondOrder

open MeasureTheory Complex Real Filter Topology

/-! ### Closed-form cubic curvature `a(s)` and positivity -/

/-- Closed-form cubic curvature `a(s)` (eq. (18) of the manuscript) on `(0, 1)`. -/
noncomputable def cubicCurvature (s : ℝ) : ℝ :=
  if 2 / Real.pi < s then
    (4 / (9 * Real.pi)) * ((2 - kPlus s ^ 2) * ellipticE (kPlus s) - 2 * (1 - kPlus s ^ 2) * ellipticK (kPlus s))
  else if s < 2 / Real.pi then
    (4 / (9 * Real.pi * kMinus s ^ 3)) *
      ((2 * kMinus s ^ 2 - 1) * ellipticE (kMinus s) + (1 - kMinus s ^ 2) * ellipticK (kMinus s))
  else
    4 / (9 * Real.pi)

/-- Exact integral identity (eq. (26) of the manuscript):
`∫_0^{π/2} k^2 sin^2 θ Δ(θ) dθ = (1/3) ((2 k^2 - 1) E(k) + (1 - k^2) K(k))`. -/
lemma integral_k_sq_sin_sq_mul_delta {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), k ^ 2 * Real.sin θ ^ 2 * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) =
      (1 / 3 : ℝ) * ((2 * k ^ 2 - 1) * ellipticE k + (1 - k ^ 2) * ellipticK k) := by
  have hident : ∀ θ : ℝ, k ^ 2 * Real.sin θ ^ 2 * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) =
      Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) - (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)) ^ 3 := by
    intro θ
    have hnn : 0 ≤ 1 - k ^ 2 * Real.sin θ ^ 2 := by nlinarith [Real.sin_sq_le_one θ, sq_nonneg (Real.sin θ)]
    have hsq : Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ^ 2 = 1 - k ^ 2 * Real.sin θ ^ 2 := Real.sq_sqrt hnn
    have h3 : Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ^ 3 =
        (1 - k ^ 2 * Real.sin θ ^ 2) * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) := by
      rw [pow_succ, hsq]
    linarith
  simp_rw [hident]
  have hint1 : IntervalIntegrable (fun θ => Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)) volume 0 (Real.pi / 2) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint3 : IntervalIntegrable (fun θ => Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ^ 3) volume 0 (Real.pi / 2) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hint1 hint3, ← ellipticE, integral_delta_cube hk0 hk1]
  ring

/-- Exact integral identity (eq. (27) of the manuscript):
`∫_0^{π/2} k^4 sin^2 θ cos^2 θ / Δ(θ) dθ = (1/3) ((2 - k^2) E(k) - 2 (1 - k^2) K(k))`. -/
lemma integral_k_pow_four_sin_sq_cos_sq_div_delta {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2),
        k ^ 4 * Real.sin θ ^ 2 * Real.cos θ ^ 2 / Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) =
      (1 / 3 : ℝ) * ((2 - k ^ 2) * ellipticE k - 2 * (1 - k ^ 2) * ellipticK k) := by
  have hpos_den : ∀ θ : ℝ, 0 < Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) := fun θ =>
    Real.sqrt_pos.mpr (by nlinarith [Real.sin_sq_le_one θ, sq_nonneg (Real.sin θ)])
  have hident : ∀ θ : ℝ,
      k ^ 4 * Real.sin θ ^ 2 * Real.cos θ ^ 2 / Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) =
      -(Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)) ^ 3 +
      (2 - k ^ 2) * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) -
      (1 - k ^ 2) * (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))⁻¹ := by
    intro θ
    set d := Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)
    have hd_pos : 0 < d := hpos_den θ
    have hnn : 0 ≤ 1 - k ^ 2 * Real.sin θ ^ 2 := by nlinarith [Real.sin_sq_le_one θ, sq_nonneg (Real.sin θ)]
    have hd2 : d ^ 2 = 1 - k ^ 2 * Real.sin θ ^ 2 := Real.sq_sqrt hnn
    have hcs : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
    field_simp [hd_pos.ne']
    have hpow : d ^ 3 * d = (d ^ 2) ^ 2 := by ring
    have h4 : -(d ^ 3 * d) + (2 - k ^ 2) * d ^ 2 - (1 - k ^ 2) = k ^ 4 * Real.sin θ ^ 2 * Real.cos θ ^ 2 := by
      rw [hpow, hd2, hcs]; ring
    linarith
  simp_rw [hident]
  have hint3 : IntervalIntegrable (fun θ => -(Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ^ 3)) volume 0 (Real.pi / 2) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint1 : IntervalIntegrable (fun θ => (2 - k ^ 2) * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)) volume 0 (Real.pi / 2) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hintK : IntervalIntegrable (fun θ => (1 - k ^ 2) * (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))⁻¹)
      volume 0 (Real.pi / 2) :=
    (continuous_const.mul (Continuous.inv₀ (by fun_prop) fun θ => (hpos_den θ).ne')).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (hint3.add hint1) hintK,
    intervalIntegral.integral_add hint3 hint1,
    intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_delta_cube hk0 hk1, ← ellipticE, ← ellipticK]
  ring

/-- Positivity of the minus-branch numerator `(2k^2 - 1)E(k) + (1 - k^2)K(k) > 0` for `k ∈ (0, 1)`. -/
lemma minus_curvature_num_pos {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    0 < (2 * k ^ 2 - 1) * ellipticE k + (1 - k ^ 2) * ellipticK k := by
  have hint := integral_k_sq_sin_sq_mul_delta hk0 hk1
  have hpos : 0 < ∫ θ in (0 : ℝ)..(Real.pi / 2),
      k ^ 2 * Real.sin θ ^ 2 * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) := by
    apply intervalIntegral.integral_pos (by positivity)
    · exact (by fun_prop : Continuous _).continuousOn
    · intro θ _; positivity
    · refine ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
      have hs : 0 < Real.sin (Real.pi / 4) := by
        rw [Real.sin_pi_div_four]; positivity
      have hd : 0 < Real.sqrt (1 - k ^ 2 * Real.sin (Real.pi / 4) ^ 2) :=
        Real.sqrt_pos.mpr (by nlinarith [Real.sin_sq_le_one (Real.pi / 4), sq_nonneg (Real.sin (Real.pi / 4))])
      positivity
  linarith

/-- Positivity of the plus-branch numerator `(2 - k^2)E(k) - 2(1 - k^2)K(k) > 0` for `k ∈ (0, 1)`. -/
lemma plus_curvature_num_pos {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    0 < (2 - k ^ 2) * ellipticE k - 2 * (1 - k ^ 2) * ellipticK k := by
  have hint := integral_k_pow_four_sin_sq_cos_sq_div_delta hk0 hk1
  have hpos_den : ∀ θ : ℝ, 0 < Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) := fun θ =>
    Real.sqrt_pos.mpr (by nlinarith [Real.sin_sq_le_one θ, sq_nonneg (Real.sin θ)])
  have hpos : 0 < ∫ θ in (0 : ℝ)..(Real.pi / 2),
      k ^ 4 * Real.sin θ ^ 2 * Real.cos θ ^ 2 / Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) := by
    apply intervalIntegral.integral_pos (by positivity)
    · exact ((by fun_prop : Continuous _).div (by fun_prop) fun θ => (hpos_den θ).ne').continuousOn
    · intro θ _; exact div_nonneg (by positivity) (hpos_den θ).le
    · refine ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
      have hs : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
      have hc : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
      exact div_pos (by positivity) (hpos_den _)
  linarith

/-- Strict positivity `a(s) > 0` for all `s ∈ (0, 1)`. -/
theorem cubicCurvature_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : 0 < cubicCurvature s := by
  unfold cubicCurvature
  split_ifs with h1 h2
  · have hk := (kPlus_spec h1 hs1).1
    exact mul_pos (by positivity) (plus_curvature_num_pos hk.1 hk.2)
  · have hk := (kMinus_spec hs0 h2).1
    exact mul_pos (div_pos (by norm_num) (mul_pos (mul_pos (by norm_num) Real.pi_pos) (pow_pos hk.1 3)))
      (minus_curvature_num_pos hk.1 hk.2)
  · positivity

/-! ### Endpoint asymptotics of `a(s)` as `s ↓ 0` and `s ↑ 1` -/

lemma tendsto_kMinus_zero : Tendsto kMinus (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let k₀ : ℝ := min (1 / 2) (ε / 2)
  have hk₀_mem : k₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_min (by norm_num) (by linarith),
    lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
  have hs₀_pos : 0 < sMinus k₀ := by
    unfold sMinus
    exact mul_pos (div_pos (by norm_num) (mul_pos Real.pi_pos hk₀_mem.1))
      (sub_pos.mpr (one_sub_sq_mul_ellipticK_lt_ellipticE hk₀_mem.1 hk₀_mem.2))
  have hs₀_lt : sMinus k₀ < 2 / Real.pi := by
    have := kMinus_sMinus hk₀_mem.1 hk₀_mem.2
    have hmid : (k₀ + 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hk₀_mem.1], by linarith [hk₀_mem.2]⟩
    have hlt := sMinus_strictMonoOn hk₀_mem hmid (by linarith [hk₀_mem.2])
    have hle : sMinus ((k₀ + 1) / 2) ≤ 2 / Real.pi := by
      by_contra hgt; push Not at hgt
      have hev : {k' : ℝ | sMinus k' < sMinus ((k₀ + 1) / 2)} ∈ nhdsWithin 1 (Set.Iio 1) :=
        tendsto_sMinus_one.eventually (Iio_mem_nhds hgt)
      rw [Metric.mem_nhdsWithin_iff] at hev
      obtain ⟨δ, hδ, h⟩ := hev
      let k' := max ((k₀ + 1) / 2 + (1 - (k₀ + 1) / 2) / 2) (1 - δ / 2)
      have hk'lt1 : k' < 1 := max_lt (by linarith [hk₀_mem.2]) (by linarith)
      have hk'gt : (k₀ + 1) / 2 < k' := lt_of_lt_of_le (by linarith [hk₀_mem.2]) (le_max_left _ _)
      have hk'ge : 1 - δ / 2 ≤ k' := le_max_right _ _
      have hk'ball : k' ∈ Metric.ball (1 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith
      have hsm_lt : sMinus k' < sMinus ((k₀ + 1) / 2) := h ⟨hk'ball, hk'lt1⟩
      have hsm_gt := sMinus_strictMonoOn hmid ⟨by linarith [hk₀_mem.1], hk'lt1⟩ hk'gt
      linarith
    linarith
  refine ⟨sMinus k₀, hs₀_pos, fun s hs0 hs_dist => ?_⟩
  have hspos : 0 < s := hs0
  rw [Real.dist_eq, sub_zero, abs_of_pos hspos] at hs_dist
  have hs_lt : s < 2 / Real.pi := lt_trans hs_dist hs₀_lt
  have hk_lt : kMinus s < k₀ := by
    have := kMinus_strictMonoOn ⟨hspos, hs_lt⟩ ⟨hs₀_pos, hs₀_lt⟩ hs_dist
    rwa [kMinus_sMinus hk₀_mem.1 hk₀_mem.2] at this
  have hk_pos : 0 < kMinus s := (kMinus_spec hspos hs_lt).1.1
  rw [Real.dist_eq, sub_zero, abs_of_pos hk_pos]
  exact lt_of_lt_of_le hk_lt (le_trans (min_le_right _ _) (by linarith))

lemma tendsto_kPlus_one : Tendsto kPlus (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let k₀ : ℝ := min (1 / 2) (ε / 2)
  have hk₀_mem : k₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_min (by norm_num) (by linarith),
    lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
  have hs₀_gt : 2 / Real.pi < sPlus k₀ := by
    have hmid : (k₀ + 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hk₀_mem.1], by linarith [hk₀_mem.2]⟩
    have hlt := sPlus_strictAntiOn hk₀_mem hmid (by linarith [hk₀_mem.2])
    have hge : 2 / Real.pi ≤ sPlus ((k₀ + 1) / 2) := by
      unfold sPlus
      have := (ellipticE_sub_one_le hmid.1.le hmid.2.le).1
      have hpi : 0 < 2 / Real.pi := by positivity
      nlinarith
    linarith
  have hs₀_lt : sPlus k₀ < 1 := by
    have hmid : k₀ / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hk₀_mem.1], by linarith [hk₀_mem.2]⟩
    have hlt := sPlus_strictAntiOn hmid hk₀_mem (by linarith [hk₀_mem.1])
    have hE_le : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sqrt (1 - (k₀ / 2) ^ 2 * Real.sin θ ^ 2) ≤ Real.pi / 2 := by
      calc
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sqrt (1 - (k₀ / 2) ^ 2 * Real.sin θ ^ 2)
            ≤ ∫ _ in (0 : ℝ)..(Real.pi / 2), (1 : ℝ) := by
              apply intervalIntegral.integral_mono_on (by positivity)
                ((by fun_prop : Continuous _).intervalIntegrable _ _) intervalIntegrable_const
              intro θ _; rw [Real.sqrt_le_one]; nlinarith [sq_nonneg (k₀ / 2 * Real.sin θ)]
        _ = Real.pi / 2 := by simp
    have h2pi : 2 / Real.pi * (Real.pi / 2) = 1 := by field_simp [Real.pi_ne_zero]
    have hle : sPlus (k₀ / 2) ≤ 1 := by
      unfold sPlus ellipticE
      have hpi : 0 < 2 / Real.pi := by positivity
      nlinarith
    linarith
  refine ⟨1 - sPlus k₀, by linarith, fun s hs1 hs_dist => ?_⟩
  have hslt1 : s < 1 := hs1
  rw [Real.dist_eq, abs_of_neg (by linarith)] at hs_dist
  have hs_gt : sPlus k₀ < s := by linarith
  have hs_gt_join : 2 / Real.pi < s := lt_trans hs₀_gt hs_gt
  have hk_lt : kPlus s < k₀ := by
    have := kPlus_strictAntiOn ⟨hs₀_gt, hs₀_lt⟩ ⟨hs_gt_join, hslt1⟩ hs_gt
    rwa [kPlus_sPlus hk₀_mem.1 hk₀_mem.2] at this
  have hk_pos : 0 < kPlus s := (kPlus_spec hs_gt_join hslt1).1.1
  rw [Real.dist_eq, sub_zero, abs_of_pos hk_pos]
  exact lt_of_lt_of_le hk_lt (le_trans (min_le_right _ _) (by linarith))

/-- Endpoint asymptotic as `s ↓ 0` (`δ ↑ 1/2`): `6 s * a(s) → 1`, i.e., `a(s) ~ 1 / (6 s)`. -/
theorem tendsto_cubicCurvature_zero :
    Tendsto (fun s : ℝ => 6 * s * cubicCurvature s) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  -- Express `6 * s * a(s)` in terms of `k = kMinus s → 0⁺`
  have hsmall : ∀ k : ℝ, 0 < k → k ≤ 1 / 2 →
      |6 * sMinus k * ((4 / (9 * Real.pi * k ^ 3)) * ((2 * k ^ 2 - 1) * ellipticE k + (1 - k ^ 2) * ellipticK k)) - 1| ≤
        64 * k ^ 2 := by
    intro k hk0 hk1
    have hpi : 0 < Real.pi := Real.pi_pos
    have hE := ellipticE_small_k hk0.le hk1
    have hK := ellipticK_small_k hk0.le hk1
    have hs := sMinus_small_k hk0 hk1
    -- First bound `(2k^2 - 1) E + (1 - k^2) K - (3π/4) k^2 = O(k^4)`
    have hnum : |(2 * k ^ 2 - 1) * ellipticE k + (1 - k ^ 2) * ellipticK k - (3 * Real.pi / 4) * k ^ 2| ≤
        3 * Real.pi * k ^ 4 := by
      have hcomb : (2 * k ^ 2 - 1) * ellipticE k + (1 - k ^ 2) * ellipticK k - (3 * Real.pi / 4) * k ^ 2 =
          (2 * k ^ 2 - 1) * (ellipticE k - (Real.pi / 2) * (1 - k ^ 2 / 4 - 3 * k ^ 4 / 64)) +
          (1 - k ^ 2) * (ellipticK k - (Real.pi / 2) * (1 + k ^ 2 / 4 + 9 * k ^ 4 / 64)) -
          Real.pi * (9 * k ^ 4 / 32 + 15 * k ^ 6 / 128) := by ring
      rw [hcomb]
      have h1 : |2 * k ^ 2 - 1| ≤ 1 := by rw [abs_le]; exact ⟨by nlinarith, by nlinarith⟩
      have h2 : |1 - k ^ 2| ≤ 1 := by rw [abs_le]; exact ⟨by nlinarith, by nlinarith⟩
      have hk2 : k ^ 2 ≤ 1 / 4 := by nlinarith
      have hk6 : k ^ 6 ≤ k ^ 4 := by nlinarith [pow_nonneg hk0.le 4]
      have htri1 := abs_sub
        ((2 * k ^ 2 - 1) * (ellipticE k - (Real.pi / 2) * (1 - k ^ 2 / 4 - 3 * k ^ 4 / 64)) +
          (1 - k ^ 2) * (ellipticK k - (Real.pi / 2) * (1 + k ^ 2 / 4 + 9 * k ^ 4 / 64)))
        (Real.pi * (9 * k ^ 4 / 32 + 15 * k ^ 6 / 128))
      have htri2 := abs_add_le
        ((2 * k ^ 2 - 1) * (ellipticE k - (Real.pi / 2) * (1 - k ^ 2 / 4 - 3 * k ^ 4 / 64)))
        ((1 - k ^ 2) * (ellipticK k - (Real.pi / 2) * (1 + k ^ 2 / 4 + 9 * k ^ 4 / 64)))
      rw [abs_mul, abs_mul] at htri2
      have hm1 : |2 * k ^ 2 - 1| * |ellipticE k - (Real.pi / 2) * (1 - k ^ 2 / 4 - 3 * k ^ 4 / 64)| ≤
          (Real.pi / 2) * k ^ 6 := by
        have hnn := abs_nonneg (ellipticE k - (Real.pi / 2) * (1 - k ^ 2 / 4 - 3 * k ^ 4 / 64))
        exact le_trans (mul_le_of_le_one_left hnn h1) hE
      have hm2 : |1 - k ^ 2| * |ellipticK k - (Real.pi / 2) * (1 + k ^ 2 / 4 + 9 * k ^ 4 / 64)| ≤
          Real.pi * k ^ 6 := by
        have hnn := abs_nonneg (ellipticK k - (Real.pi / 2) * (1 + k ^ 2 / 4 + 9 * k ^ 4 / 64))
        exact le_trans (mul_le_of_le_one_left hnn h2) hK
      have hrem : |Real.pi * (9 * k ^ 4 / 32 + 15 * k ^ 6 / 128)| = Real.pi * (9 * k ^ 4 / 32 + 15 * k ^ 6 / 128) :=
        abs_of_nonneg (by positivity)
      have h1' : |2 * k ^ 2 - 1| * |ellipticE k - (Real.pi / 2) * (1 - k ^ 2 / 4 - 3 * k ^ 4 / 64)| ≤
          (Real.pi / 2) * k ^ 4 := by nlinarith [hm1, hk6, hpi]
      have h2' : |1 - k ^ 2| * |ellipticK k - (Real.pi / 2) * (1 + k ^ 2 / 4 + 9 * k ^ 4 / 64)| ≤
          Real.pi * k ^ 4 := by nlinarith [hm2, hk6, hpi]
      have h3' : Real.pi * (9 * k ^ 4 / 32 + 15 * k ^ 6 / 128) ≤ Real.pi * k ^ 4 := by
        nlinarith [hk6, hpi, pow_nonneg hk0.le 4]
      linarith
    -- Now `6 * sMinus k * (4 / (9 π k^3)) * num - 1`
    let A := (4 / (9 * Real.pi * k ^ 3)) * ((2 * k ^ 2 - 1) * ellipticE k + (1 - k ^ 2) * ellipticK k)
    have hA : |A - 1 / (3 * k)| ≤ (4 / 3) * k := by
      have heq : A - 1 / (3 * k) =
          (4 / (9 * Real.pi * k ^ 3)) *
            ((2 * k ^ 2 - 1) * ellipticE k + (1 - k ^ 2) * ellipticK k - (3 * Real.pi / 4) * k ^ 2) := by
        dsimp only [A]; field_simp [hk0.ne', hpi.ne']; ring
      rw [heq, abs_mul, abs_of_pos (by positivity)]
      calc
        4 / (9 * Real.pi * k ^ 3) *
            |(2 * k ^ 2 - 1) * ellipticE k + (1 - k ^ 2) * ellipticK k - (3 * Real.pi / 4) * k ^ 2|
            ≤ 4 / (9 * Real.pi * k ^ 3) * (3 * Real.pi * k ^ 4) := mul_le_mul_of_nonneg_left hnum (by positivity)
        _ = (4 / 3) * k := by field_simp [hk0.ne', hpi.ne']; ring
    have hA_def : A = (4 / (9 * Real.pi * k ^ 3)) * ((2 * k ^ 2 - 1) * ellipticE k + (1 - k ^ 2) * ellipticK k) := rfl
    have hdecomp : 6 * sMinus k * A - 1 =
        6 * (sMinus k - k / 2) * (A - 1 / (3 * k)) +
        6 * (sMinus k - k / 2) * (1 / (3 * k)) +
        6 * (k / 2) * (A - 1 / (3 * k)) := by
      field_simp [hk0.ne']; ring
    rw [hdecomp]
    have ht1 := abs_add_le
      (6 * (sMinus k - k / 2) * (A - 1 / (3 * k)) + 6 * (sMinus k - k / 2) * (1 / (3 * k)))
      (6 * (k / 2) * (A - 1 / (3 * k)))
    have ht2 := abs_add_le
      (6 * (sMinus k - k / 2) * (A - 1 / (3 * k)))
      (6 * (sMinus k - k / 2) * (1 / (3 * k)))
    have hb1 : |6 * (sMinus k - k / 2) * (A - 1 / (3 * k))| ≤ 64 * k ^ 4 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      have hmul := mul_le_mul hs hA (abs_nonneg _) (by positivity)
      nlinarith
    have hb2 : |6 * (sMinus k - k / 2) * (1 / (3 * k))| ≤ 16 * k ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_pos (by positivity : 0 < 1 / (3 * k))]
      calc
        6 * |sMinus k - k / 2| * (1 / (3 * k)) ≤ 6 * (8 * k ^ 3) * (1 / (3 * k)) := by
          have : 0 ≤ 1 / (3 * k) := by positivity
          nlinarith
        _ = 16 * k ^ 2 := by field_simp [hk0.ne']; ring
    have hb3 : |6 * (k / 2) * (A - 1 / (3 * k))| ≤ 4 * k ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_pos (by linarith : 0 < k / 2)]
      nlinarith
    have hk2 : k ^ 2 ≤ 1 / 4 := by nlinarith
    have hk4 : k ^ 4 ≤ k ^ 2 / 4 := by nlinarith [sq_nonneg k]
    have hsum : 64 * k ^ 4 + 16 * k ^ 2 + 4 * k ^ 2 ≤ 64 * k ^ 2 := by nlinarith [sq_nonneg k]
    clear_value A
    linarith [ht1, ht2, hb1, hb2, hb3, hsum]
  have hcomp : Tendsto (fun s : ℝ => 64 * kMinus s ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (tendsto_kMinus_zero.pow 2).const_mul (64 : ℝ)
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε => ?_
  have hev1 : {s : ℝ | kMinus s < 1 / 2} ∈ nhdsWithin 0 (Set.Ioi 0) :=
    tendsto_kMinus_zero.eventually (Iio_mem_nhds (by norm_num))
  have hev2 : {s : ℝ | 64 * kMinus s ^ 2 < ε} ∈ nhdsWithin 0 (Set.Ioi 0) :=
    hcomp.eventually (Iio_mem_nhds hε)
  have hev3 : {s : ℝ | s < 2 / Real.pi} ∈ nhdsWithin 0 (Set.Ioi 0) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < 2 / Real.pi))
  have hinter : ({s : ℝ | kMinus s < 1 / 2} ∩ {s : ℝ | 64 * kMinus s ^ 2 < ε} ∩ {s : ℝ | s < 2 / Real.pi}) ∈
      nhdsWithin 0 (Set.Ioi 0) := Filter.inter_mem (Filter.inter_mem hev1 hev2) hev3
  rw [Metric.mem_nhdsWithin_iff] at hinter
  obtain ⟨δ, hδ, hsub⟩ := hinter
  refine ⟨δ, hδ, fun s hs0 hs_dist => ?_⟩
  have hs_mem := hsub ⟨Metric.mem_ball.mpr hs_dist, hs0⟩
  have hk_half : kMinus s ≤ 1 / 2 := hs_mem.1.1.le
  have hk_eps : 64 * kMinus s ^ 2 < ε := hs_mem.1.2
  have hs_lt : s < 2 / Real.pi := hs_mem.2
  have hs_pos : 0 < s := hs0
  have hk_pos : 0 < kMinus s := (kMinus_spec hs_pos hs_lt).1.1
  have hks : sMinus (kMinus s) = s := (kMinus_spec hs_pos hs_lt).2
  have hcurv : cubicCurvature s =
      (4 / (9 * Real.pi * kMinus s ^ 3)) *
        ((2 * kMinus s ^ 2 - 1) * ellipticE (kMinus s) + (1 - kMinus s ^ 2) * ellipticK (kMinus s)) := by
    unfold cubicCurvature; rw [if_neg (not_lt.mpr hs_lt.le), if_pos hs_lt]
  rw [Real.dist_eq, hcurv]
  have hbd := hsmall (kMinus s) hk_pos hk_half
  rw [hks] at hbd
  exact lt_of_le_of_lt hbd hk_eps

/-- Endpoint asymptotic as `s ↑ 1` (`δ ↓ 0`, `δ = (1 - s)/2`):
`a(s) / ((16/3) δ^2) → 1`, i.e., `a(s) ~ (16/3) δ^2`. -/
theorem tendsto_cubicCurvature_one :
    Tendsto (fun s : ℝ => cubicCurvature s / ((16 / 3 : ℝ) * ((1 - s) / 2) ^ 2))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
  have hsmall : ∀ k : ℝ, 0 < k → k ≤ 1 / 2 →
      |((4 / (9 * Real.pi)) * ((2 - k ^ 2) * ellipticE k - 2 * (1 - k ^ 2) * ellipticK k)) /
        ((16 / 3 : ℝ) * ((1 - sPlus k) / 2) ^ 2) - 1| ≤ 200 * k ^ 2 := by
    intro k hk0 hk1
    have hE := ellipticE_small_k hk0.le hk1
    have hK := ellipticK_small_k hk0.le hk1
    have hpi : 0 < Real.pi := Real.pi_pos
    -- Numerator: `(2 - k^2) E - 2 (1 - k^2) K = (3π/16) k^4 + O(k^6)`
    have hnum : |(2 - k ^ 2) * ellipticE k - 2 * (1 - k ^ 2) * ellipticK k - (3 * Real.pi / 16) * k ^ 4| ≤
        4 * Real.pi * k ^ 6 := by
      have hcomb : (2 - k ^ 2) * ellipticE k - 2 * (1 - k ^ 2) * ellipticK k - (3 * Real.pi / 16) * k ^ 4 =
          (2 - k ^ 2) * (ellipticE k - (Real.pi / 2) * (1 - k ^ 2 / 4 - 3 * k ^ 4 / 64)) -
          2 * (1 - k ^ 2) * (ellipticK k - (Real.pi / 2) * (1 + k ^ 2 / 4 + 9 * k ^ 4 / 64)) +
          Real.pi * (21 * k ^ 6 / 128) := by ring
      rw [hcomb]
      have hq0 : 0 ≤ 2 - k ^ 2 := by nlinarith
      have hq1 : 2 - k ^ 2 ≤ 2 := by nlinarith
      have hr0 : 0 ≤ 1 - k ^ 2 := by nlinarith
      have hr1 : 1 - k ^ 2 ≤ 1 := by nlinarith
      have htri1 := abs_add_le
        ((2 - k ^ 2) * (ellipticE k - (Real.pi / 2) * (1 - k ^ 2 / 4 - 3 * k ^ 4 / 64)) -
          2 * (1 - k ^ 2) * (ellipticK k - (Real.pi / 2) * (1 + k ^ 2 / 4 + 9 * k ^ 4 / 64)))
        (Real.pi * (21 * k ^ 6 / 128))
      have htri2 := abs_sub
        ((2 - k ^ 2) * (ellipticE k - (Real.pi / 2) * (1 - k ^ 2 / 4 - 3 * k ^ 4 / 64)))
        (2 * (1 - k ^ 2) * (ellipticK k - (Real.pi / 2) * (1 + k ^ 2 / 4 + 9 * k ^ 4 / 64)))
      rw [abs_mul, abs_mul, abs_of_nonneg hq0, abs_of_nonneg (by linarith : 0 ≤ 2 * (1 - k ^ 2))] at htri2
      have hm1 : (2 - k ^ 2) * |ellipticE k - (Real.pi / 2) * (1 - k ^ 2 / 4 - 3 * k ^ 4 / 64)| ≤
          Real.pi * k ^ 6 := by nlinarith [abs_nonneg (ellipticE k - (Real.pi / 2) * (1 - k ^ 2 / 4 - 3 * k ^ 4 / 64))]
      have hm2 : 2 * (1 - k ^ 2) * |ellipticK k - (Real.pi / 2) * (1 + k ^ 2 / 4 + 9 * k ^ 4 / 64)| ≤
          2 * Real.pi * k ^ 6 := by nlinarith [abs_nonneg (ellipticK k - (Real.pi / 2) * (1 + k ^ 2 / 4 + 9 * k ^ 4 / 64))]
      have hrem : |Real.pi * (21 * k ^ 6 / 128)| = Real.pi * (21 * k ^ 6 / 128) := abs_of_nonneg (by positivity)
      nlinarith [pow_nonneg hk0.le 6]
    have hdel' : |(1 - sPlus k) / 2 - k ^ 2 / 8| ≤ (1 / 4) * k ^ 4 := by
      unfold sPlus
      have heq : (1 - 2 / Real.pi * ellipticE k) / 2 - k ^ 2 / 8 =
          -(1 / Real.pi) * (ellipticE k - (Real.pi / 2) * (1 - k ^ 2 / 4 - 3 * k ^ 4 / 64)) +
          3 * k ^ 4 / 128 := by field_simp [hpi.ne']; ring
      rw [heq]
      have htri := abs_add_le
        (-(1 / Real.pi) * (ellipticE k - (Real.pi / 2) * (1 - k ^ 2 / 4 - 3 * k ^ 4 / 64)))
        (3 * k ^ 4 / 128)
      rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / Real.pi)] at htri
      have hm : 1 / Real.pi * |ellipticE k - (Real.pi / 2) * (1 - k ^ 2 / 4 - 3 * k ^ 4 / 64)| ≤ k ^ 6 / 2 := by
        calc
          1 / Real.pi * |ellipticE k - (Real.pi / 2) * (1 - k ^ 2 / 4 - 3 * k ^ 4 / 64)|
              ≤ 1 / Real.pi * ((Real.pi / 2) * k ^ 6) := mul_le_mul_of_nonneg_left hE (by positivity)
          _ = k ^ 6 / 2 := by field_simp [hpi.ne']
      have hk6 : k ^ 6 ≤ k ^ 4 / 4 := by
        have hk2 : k ^ 2 ≤ 1 / 4 := by nlinarith
        calc k ^ 6 = k ^ 4 * k ^ 2 := by ring
          _ ≤ k ^ 4 * (1 / 4) := mul_le_mul_of_nonneg_left hk2 (pow_nonneg hk0.le 4)
          _ = k ^ 4 / 4 := by ring
      have hrem : |3 * k ^ 4 / 128| = 3 * k ^ 4 / 128 := abs_of_nonneg (by positivity)
      nlinarith [pow_nonneg hk0.le 4]
    let d := (1 - sPlus k) / 2
    have hd_def : d = (1 - sPlus k) / 2 := rfl
    have hk2 : k ^ 2 ≤ 1 / 4 := by nlinarith
    have hd_lo : k ^ 2 / 16 ≤ d := by
      have h1 := (abs_le.mp hdel').1
      have hk4 : k ^ 4 ≤ k ^ 2 / 4 := by nlinarith [sq_nonneg k]
      linarith
    have hd_hi : d ≤ 3 * k ^ 2 / 16 := by
      have h2 := (abs_le.mp hdel').2
      have hk4 : k ^ 4 ≤ k ^ 2 / 4 := by nlinarith [sq_nonneg k]
      linarith
    have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd_lo
    have hd2 : |(16 / 3 : ℝ) * d ^ 2 - k ^ 4 / 12| ≤ k ^ 6 := by
      have heq : (16 / 3 : ℝ) * d ^ 2 - k ^ 4 / 12 = (16 / 3 : ℝ) * (d - k ^ 2 / 8) * (d + k ^ 2 / 8) := by ring
      rw [heq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16 / 3),
        abs_of_pos (add_pos hd_pos (by positivity))]
      have hsum : d + k ^ 2 / 8 ≤ 5 * k ^ 2 / 16 := by linarith
      have hm := mul_le_mul (show |d - k ^ 2 / 8| ≤ (1 / 4) * k ^ 4 by rwa [hd_def]) hsum (by positivity) (by positivity)
      nlinarith [pow_nonneg hk0.le 6]
    let N := (4 / (9 * Real.pi)) * ((2 - k ^ 2) * ellipticE k - 2 * (1 - k ^ 2) * ellipticK k)
    have hN : |N - k ^ 4 / 12| ≤ 2 * k ^ 6 := by
      have heq : N - k ^ 4 / 12 =
          (4 / (9 * Real.pi)) * ((2 - k ^ 2) * ellipticE k - 2 * (1 - k ^ 2) * ellipticK k - (3 * Real.pi / 16) * k ^ 4) := by
        dsimp only [N]; field_simp [hpi.ne']; ring
      rw [heq, abs_mul, abs_of_pos (by positivity)]
      calc
        4 / (9 * Real.pi) * |(2 - k ^ 2) * ellipticE k - 2 * (1 - k ^ 2) * ellipticK k - (3 * Real.pi / 16) * k ^ 4|
            ≤ 4 / (9 * Real.pi) * (4 * Real.pi * k ^ 6) := mul_le_mul_of_nonneg_left hnum (by positivity)
        _ = 16 / 9 * k ^ 6 := by field_simp [hpi.ne']; ring
        _ ≤ 2 * k ^ 6 := by nlinarith [pow_nonneg hk0.le 6]
    have hden_lo : k ^ 4 / 48 ≤ (16 / 3 : ℝ) * d ^ 2 := by nlinarith [sq_nonneg k, hd_lo]
    have hden_pos : 0 < (16 / 3 : ℝ) * d ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hd_pos)
    have hdiff : |N - (16 / 3 : ℝ) * d ^ 2| ≤ 3 * k ^ 6 := by
      have := abs_sub_le N (k ^ 4 / 12) ((16 / 3 : ℝ) * d ^ 2)
      rw [abs_sub_comm (k ^ 4 / 12) ((16 / 3 : ℝ) * d ^ 2)] at this
      linarith
    have hdiv_eq : N / ((16 / 3 : ℝ) * d ^ 2) - 1 = (N - (16 / 3 : ℝ) * d ^ 2) / ((16 / 3 : ℝ) * d ^ 2) := by
      field_simp [hden_pos.ne']
    rw [hdiv_eq, abs_div, abs_of_pos hden_pos]
    exact le_trans (div_le_div₀ (by positivity) hdiff (by positivity) hden_lo) (by
      have : 3 * k ^ 6 / (k ^ 4 / 48) = 144 * k ^ 2 := by field_simp [hk0.ne']; ring
      nlinarith [sq_nonneg k])
  have hcomp : Tendsto (fun s : ℝ => 200 * kPlus s ^ 2) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    simpa using (tendsto_kPlus_one.pow 2).const_mul (200 : ℝ)
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε => ?_
  have hev1 : {s : ℝ | kPlus s < 1 / 2} ∈ nhdsWithin 1 (Set.Iio 1) :=
    tendsto_kPlus_one.eventually (Iio_mem_nhds (by norm_num))
  have hev2 : {s : ℝ | 200 * kPlus s ^ 2 < ε} ∈ nhdsWithin 1 (Set.Iio 1) :=
    hcomp.eventually (Iio_mem_nhds hε)
  have h2pi_lt1 : 2 / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  have hev3 : {s : ℝ | 2 / Real.pi < s} ∈ nhdsWithin 1 (Set.Iio 1) :=
    nhdsWithin_le_nhds (Ioi_mem_nhds h2pi_lt1)
  have hinter : ({s : ℝ | kPlus s < 1 / 2} ∩ {s : ℝ | 200 * kPlus s ^ 2 < ε} ∩ {s : ℝ | 2 / Real.pi < s}) ∈
      nhdsWithin 1 (Set.Iio 1) := Filter.inter_mem (Filter.inter_mem hev1 hev2) hev3
  rw [Metric.mem_nhdsWithin_iff] at hinter
  obtain ⟨δ, hδ, hsub⟩ := hinter
  refine ⟨δ, hδ, fun s hs1 hs_dist => ?_⟩
  have hs_mem := hsub ⟨Metric.mem_ball.mpr hs_dist, hs1⟩
  have hk_half : kPlus s ≤ 1 / 2 := hs_mem.1.1.le
  have hk_eps : 200 * kPlus s ^ 2 < ε := hs_mem.1.2
  have hs_gt : 2 / Real.pi < s := hs_mem.2
  have hs_lt1 : s < 1 := hs1
  have hk_pos : 0 < kPlus s := (kPlus_spec hs_gt hs_lt1).1.1
  have hks : sPlus (kPlus s) = s := (kPlus_spec hs_gt hs_lt1).2
  have hcurv : cubicCurvature s =
      (4 / (9 * Real.pi)) * ((2 - kPlus s ^ 2) * ellipticE (kPlus s) - 2 * (1 - kPlus s ^ 2) * ellipticK (kPlus s)) := by
    unfold cubicCurvature; rw [if_pos hs_gt]
  rw [Real.dist_eq, hcurv]
  have hbd := hsmall (kPlus s) hk_pos hk_half
  rw [hks] at hbd
  exact lt_of_le_of_lt (le_trans hbd (by nlinarith [sq_nonneg (kPlus s)])) hk_eps

/-! ### The analytic function `F_s(z)` via the `u`-form (eq. (25)) -/

/-- Weight function `f_c(u) = √(max(0, 1 - 1/(c^2 + u^2)))` from eq. (25). -/
noncomputable def fWeight (c u : ℝ) : ℝ :=
  Real.sqrt (max 0 (1 - 1 / (c ^ 2 + u ^ 2)))

lemma fWeight_nonneg (c u : ℝ) : 0 ≤ fWeight c u := Real.sqrt_nonneg _

lemma fWeight_le_one (c u : ℝ) : fWeight c u ≤ 1 := by
  unfold fWeight
  rw [Real.sqrt_le_one]
  apply max_le (by norm_num)
  have hnn : 0 ≤ 1 / (c ^ 2 + u ^ 2) := by positivity
  linarith

lemma continuous_fWeight {c : ℝ} (hc : 0 < c) : Continuous (fWeight c) := by
  unfold fWeight
  refine Real.continuous_sqrt.comp (continuous_const.max (continuous_const.sub ?_))
  exact continuous_const.div (continuous_const.add (continuous_pow 2)) fun u =>
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos hc) (sq_nonneg u)).ne'

lemma continuousOn_fWeight_div {c : ℝ} (hc : 0 < c) (A B : ℂ)
    (hB : ∀ u ∈ Set.Ioi (0 : ℝ), (u : ℂ) ^ 2 + B ≠ 0) :
    ContinuousOn (fun u : ℝ => (A * (fWeight c u : ℂ)) / ((u : ℂ) ^ 2 + B)) (Set.Ioi 0) :=
  ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_fWeight hc))).continuousOn).div
    (((Complex.continuous_ofReal.pow 2).add continuous_const).continuousOn) hB

/-- Helper for `ContinuousOn` of the quadratic-term integrand in `FsDeriv_uniform_quartic_remainder`. -/
lemma continuousOn_fWeight_quad {c : ℝ} (hc : 0 < c) (Z : ℂ) :
    ContinuousOn (fun u : ℝ =>
      Z * ((1 / (2 * (c : ℂ) * ((u : ℂ) ^ 2 + (c : ℂ) ^ 2)) -
        (c : ℂ) / ((u : ℂ) ^ 2 + (c : ℂ) ^ 2) ^ 2) * (fWeight c u : ℂ))) (Set.Ioi 0) := by
  have hreal : Continuous (fun u : ℝ =>
      (1 / (2 * c * (u ^ 2 + c ^ 2)) - c / (u ^ 2 + c ^ 2) ^ 2) * fWeight c u) := by
    have hden : Continuous (fun u : ℝ => u ^ 2 + c ^ 2) := (continuous_id.pow 2).add continuous_const
    have hden_ne : ∀ u : ℝ, u ^ 2 + c ^ 2 ≠ 0 := fun u => (by positivity : 0 < u ^ 2 + c ^ 2).ne'
    have h1 : Continuous (fun u : ℝ => 1 / (2 * c * (u ^ 2 + c ^ 2))) :=
      Continuous.div continuous_const (continuous_const.mul hden) fun u =>
        mul_ne_zero (mul_ne_zero two_ne_zero hc.ne') (hden_ne u)
    have h2 : Continuous (fun u : ℝ => c / (u ^ 2 + c ^ 2) ^ 2) :=
      Continuous.div continuous_const (hden.pow 2) fun u => pow_ne_zero 2 (hden_ne u)
    exact (h1.sub h2).mul (continuous_fWeight hc)
  have hcmplx : Continuous (fun u : ℝ =>
      Z * (((1 / (2 * c * (u ^ 2 + c ^ 2)) - c / (u ^ 2 + c ^ 2) ^ 2) * fWeight c u : ℝ) : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp hreal)
  refine hcmplx.continuousOn.congr fun u _ => ?_
  push_cast; rfl

/-- Helper for `ContinuousOn` of the derivative integrand in `hasDerivAt_FsDerivC`. -/
lemma continuousOn_fWeight_deriv {c : ℝ} (hc : 0 < c) (A B C : ℂ)
    (hC : ∀ u ∈ Set.Ioi (0 : ℝ), (u : ℂ) ^ 2 + C ≠ 0) :
    ContinuousOn (fun u : ℝ =>
      (A * ((u : ℂ) ^ 2 + C) - B) * (fWeight c u : ℂ) / ((u : ℂ) ^ 2 + C) ^ 2) (Set.Ioi 0) := by
  have hden : Continuous (fun u : ℝ => (u : ℂ) ^ 2 + C) :=
    (Complex.continuous_ofReal.pow 2).add continuous_const
  have hnum : Continuous (fun u : ℝ => (A * ((u : ℂ) ^ 2 + C) - B) * (fWeight c u : ℂ)) :=
    ((continuous_const.mul hden).sub continuous_const).mul
      (Complex.continuous_ofReal.comp (continuous_fWeight hc))
  exact hnum.continuousOn.div (hden.pow 2).continuousOn fun u hu => pow_ne_zero 2 (hC u hu)

/-- Square root `L_c(z) = (c^2 + sinh(2z)^2)^{1/2}` (principal branch). -/
noncomputable def Lc (c : ℝ) (z : ℂ) : ℂ :=
  ((c : ℂ) ^ 2 + Complex.sinh (2 * z) ^ 2) ^ (1 / 2 : ℂ)

/-- Analytic derivative `F_s'(z)` via the `u`-form (eq. (25) of the manuscript). -/
noncomputable def FsDerivC (c : ℝ) (z : ℂ) : ℂ :=
  (2 / (Real.pi : ℂ)) * ∫ u in Set.Ioi (0 : ℝ),
    (Lc c z * (fWeight c u : ℂ)) / ((u : ℂ) ^ 2 + ((c : ℂ) ^ 2 + Complex.sinh (2 * z) ^ 2))

noncomputable def FsDeriv (s : ℝ) (z : ℂ) : ℂ := FsDerivC (salmonC s) z

/-- Analytic potential `F_s(z) = ∫_0^1 F_s'(t z) z dt` (primitive of `F_s'` with `F_s(0) = 0`). -/
noncomputable def Fs (s : ℝ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..(1 : ℝ), FsDeriv s ((t : ℂ) * z) * z

lemma Fs_zero (s : ℝ) : Fs s 0 = 0 := by
  simp [Fs]

lemma Lc_neg (c : ℝ) (z : ℂ) : Lc c (-z) = Lc c z := by
  unfold Lc
  rw [mul_neg, Complex.sinh_neg, neg_sq]

lemma FsDerivC_neg (c : ℝ) (z : ℂ) : FsDerivC c (-z) = FsDerivC c z := by
  unfold FsDerivC
  simp only [Lc_neg, mul_neg, Complex.sinh_neg, neg_sq]

lemma Fs_neg (s : ℝ) (z : ℂ) : Fs s (-z) = -Fs s z := by
  unfold Fs FsDeriv
  have h : ∀ t : ℝ, FsDerivC (salmonC s) ((t : ℂ) * -z) * -z = -(FsDerivC (salmonC s) ((t : ℂ) * z) * z) := by
    intro t
    have h1 : (t : ℂ) * -z = -((t : ℂ) * z) := by ring
    rw [h1, FsDerivC_neg]
    ring
  simp_rw [h, intervalIntegral.integral_neg]

lemma conj_sinh (z : ℂ) : starRingEnd ℂ (Complex.sinh z) = Complex.sinh (starRingEnd ℂ z) := by
  rw [Complex.sinh, Complex.sinh, map_div₀, map_sub, map_ofNat, ← Complex.exp_conj,
    ← Complex.exp_conj, map_neg]

lemma Lc_conj {c : ℝ} (_hc : 0 < c) {z : ℂ} (hre : 0 < ((c : ℂ) ^ 2 + Complex.sinh (2 * z) ^ 2).re) :
    Lc c (starRingEnd ℂ z) = starRingEnd ℂ (Lc c z) := by
  unfold Lc
  have harg : (c : ℂ) ^ 2 + Complex.sinh (2 * starRingEnd ℂ z) ^ 2 =
      starRingEnd ℂ ((c : ℂ) ^ 2 + Complex.sinh (2 * z) ^ 2) := by
    rw [map_add, map_pow, map_pow, Complex.conj_ofReal, conj_sinh, map_mul, map_ofNat]
  rw [harg]
  have hns : ((c : ℂ) ^ 2 + Complex.sinh (2 * z) ^ 2).arg ≠ Real.pi := by
    intro hpi
    have hneg : ((c : ℂ) ^ 2 + Complex.sinh (2 * z) ^ 2).re ≤ 0 := by
      have := Complex.arg_eq_pi_iff.mp hpi
      linarith [this.1]
    linarith
  have hcp := Complex.cpow_conj ((c : ℂ) ^ 2 + Complex.sinh (2 * z) ^ 2) (1 / 2 : ℂ) hns
  have h12 : (starRingEnd ℂ) (1 / 2 : ℂ) = (1 / 2 : ℂ) := by rw [map_div₀, map_one, map_ofNat]
  rw [h12] at hcp
  have hcp' := congrArg (starRingEnd ℂ) hcp
  simpa using hcp'.symm

lemma FsDerivC_conj {c : ℝ} (hc : 0 < c) {z : ℂ} (hre : 0 < ((c : ℂ) ^ 2 + Complex.sinh (2 * z) ^ 2).re) :
    FsDerivC c (starRingEnd ℂ z) = starRingEnd ℂ (FsDerivC c z) := by
  unfold FsDerivC
  rw [map_mul, map_div₀, map_ofNat, Complex.conj_ofReal]
  apply congrArg ((2 / (Real.pi : ℂ)) * ·)
  rw [← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  have hnum : Lc c (starRingEnd ℂ z) * (fWeight c u : ℂ) =
      starRingEnd ℂ (Lc c z * (fWeight c u : ℂ)) := by
    rw [map_mul, Lc_conj hc hre, Complex.conj_ofReal]
  have hden : (u : ℂ) ^ 2 + ((c : ℂ) ^ 2 + Complex.sinh (2 * starRingEnd ℂ z) ^ 2) =
      starRingEnd ℂ ((u : ℂ) ^ 2 + ((c : ℂ) ^ 2 + Complex.sinh (2 * z) ^ 2)) := by
    rw [map_add, map_add, map_pow, map_pow, map_pow, Complex.conj_ofReal, Complex.conj_ofReal,
      conj_sinh, map_mul, map_ofNat]
  rw [hnum, hden, ← map_div₀]

/-- Real part of `F_s(iy)` vanishes identically whenever `c(s)^2 + sinh(2 t i y)^2` has positive real part
on `t ∈ [0, 1]` (i.e. `sin(2 t y)^2 < c(s)^2`). -/
lemma Fs_pure_imag_re_eq_zero {s y : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hre : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < ((salmonC s : ℂ) ^ 2 + Complex.sinh (2 * ((t : ℂ) * ((y : ℂ) * Complex.I))) ^ 2).re) :
    (Fs s ((y : ℂ) * Complex.I)).re = 0 := by
  have hc : 0 < salmonC s := salmonC_pos hs0 hs1
  have hconj : starRingEnd ℂ (Fs s ((y : ℂ) * Complex.I)) = -Fs s ((y : ℂ) * Complex.I) := by
    have h1 : Fs s (starRingEnd ℂ ((y : ℂ) * Complex.I)) = -Fs s ((y : ℂ) * Complex.I) := by
      have : starRingEnd ℂ ((y : ℂ) * Complex.I) = -((y : ℂ) * Complex.I) := by simp
      rw [this, Fs_neg]
    rw [← h1]
    unfold Fs FsDeriv
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one, ← integral_conj]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [map_mul, ← FsDerivC_conj hc (hre t ⟨ht.1.le, ht.2⟩)]
    simp only [map_mul, Complex.conj_ofReal]
  have hre_eq : (starRingEnd ℂ (Fs s ((y : ℂ) * Complex.I))).re = (-Fs s ((y : ℂ) * Complex.I)).re :=
    congrArg Complex.re hconj
  simp only [Complex.conj_re, Complex.neg_re] at hre_eq
  linarith

/-! ### Exact evaluation of `F_s'(0) = s` and the `w^2` coefficient `3 a(s)` -/

/-- General cotangent substitution `u = c cos θ / sin θ` on `Ioi 0` for `c > 0`. -/
lemma integral_Ioi_cot_subst {c : ℝ} (hc : 0 < c) (g : ℝ → ℝ) :
    ∫ u in Set.Ioi (0 : ℝ), g u =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), (c / Real.sin θ ^ 2) * g (c * (Real.cos θ / Real.sin θ)) := by
  let φ : ℝ → ℝ := fun θ => c * (Real.cos θ / Real.sin θ)
  have hderiv : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt φ (-(c / Real.sin θ ^ 2)) (Set.Ioo 0 (Real.pi / 2)) θ := by
    intro θ hθ
    have hs : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])).ne'
    have hq := (Real.hasDerivAt_cos θ).div (Real.hasDerivAt_sin θ) hs
    have h := hq.const_mul c
    convert h.hasDerivWithinAt using 1
    field_simp [hs]
    nlinarith [Real.cos_sq_add_sin_sq θ]
  have hinj : Set.InjOn φ (Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
    have hanti : StrictAntiOn φ (Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
      apply strictAntiOn_of_deriv_neg (convex_Ioo 0 (Real.pi / 2))
      · intro θ hθ; exact (hderiv θ hθ).continuousWithinAt
      · intro θ hθ
        rw [interior_Ioo] at hθ
        have hd := (hderiv θ hθ).hasDerivAt (Ioo_mem_nhds hθ.1 hθ.2)
        rw [hd.deriv]
        have hs : 0 < Real.sin θ ^ 2 := sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos]))
        exact neg_neg_of_pos (div_pos hc hs)
    exact hanti.injOn
  have himg : φ '' Set.Ioo (0 : ℝ) (Real.pi / 2) = Set.Ioi (0 : ℝ) := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi]
    constructor
    · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
      have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
      have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
      exact mul_pos hc (div_pos hcos hs)
    · intro hu
      refine ⟨Real.arctan (c / u), ⟨Real.arctan_pos.mpr (div_pos hc hu), Real.arctan_lt_pi_div_two _⟩, ?_⟩
      unfold φ
      have htan : Real.tan (Real.arctan (c / u)) = c / u := Real.tan_arctan _
      rw [Real.tan_eq_sin_div_cos] at htan
      have hdiv : Real.cos (Real.arctan (c / u)) / Real.sin (Real.arctan (c / u)) = u / c := by
        rw [← inv_div, htan, inv_div]
      rw [hdiv]
      field_simp [hc.ne']
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  rw [intervalIntegral.integral_of_le (by positivity), MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hs : 0 < Real.sin θ ^ 2 := sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos]))
  rw [smul_eq_mul, abs_neg, abs_of_pos (div_pos hc hs)]

/-- General minus-branch substitution `u = √(1/sin^2 θ - k^2)` on `Ioi (√(1 - k^2))` for `k ∈ (0, 1)`. -/
lemma integral_Ioi_minus_subst {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (g : ℝ → ℝ) :
    ∫ u in Set.Ioi (Real.sqrt (1 - k ^ 2)), g u =
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (Real.cos θ / (Real.sin θ ^ 2 * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))) *
          g (Real.sqrt (1 / Real.sin θ ^ 2 - k ^ 2)) := by
  let φ : ℝ → ℝ := fun θ => Real.sqrt (1 / Real.sin θ ^ 2 - k ^ 2)
  have hpos_arg : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), 0 < 1 / Real.sin θ ^ 2 - k ^ 2 := by
    intro θ hθ
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hs1 : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
    have hge : 1 ≤ 1 / Real.sin θ ^ 2 := (one_le_div (sq_pos_of_pos hs)).mpr hs1
    nlinarith
  have hderiv : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt φ (-(Real.cos θ / (Real.sin θ ^ 2 * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))))
        (Set.Ioo 0 (Real.pi / 2)) θ := by
    intro θ hθ
    have hs_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hsq_pos : 0 < Real.sin θ ^ 2 := sq_pos_of_pos hs_pos
    have h1 : HasDerivAt (fun t => Real.sin t ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
      convert (Real.hasDerivAt_sin θ).pow 2 using 1; ring
    have h2 : HasDerivAt (fun t => (Real.sin t ^ 2)⁻¹) (-(2 * Real.sin θ * Real.cos θ) / (Real.sin θ ^ 2) ^ 2) θ :=
      h1.inv hsq_pos.ne'
    have h3 : HasDerivAt (fun t => 1 / Real.sin t ^ 2 - k ^ 2)
        (-(2 * Real.sin θ * Real.cos θ) / (Real.sin θ ^ 2) ^ 2) θ := by
      simpa [one_div] using h2.sub_const (k ^ 2)
    have h4 := h3.sqrt (hpos_arg θ hθ).ne'
    convert h4.hasDerivWithinAt using 1
    have hsqrt_eq : Real.sqrt (1 / Real.sin θ ^ 2 - k ^ 2) =
        Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) / Real.sin θ := by
      have harg : 1 / Real.sin θ ^ 2 - k ^ 2 = (1 - k ^ 2 * Real.sin θ ^ 2) / Real.sin θ ^ 2 := by
        field_simp [hs_pos.ne']
      rw [harg, Real.sqrt_div (by nlinarith [Real.sin_sq_le_one θ, sq_nonneg (Real.sin θ)]),
        Real.sqrt_sq hs_pos.le]
    rw [hsqrt_eq]
    have hd_pos : 0 < Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith [Real.sin_sq_le_one θ, sq_nonneg (Real.sin θ)])
    field_simp [hs_pos.ne', hd_pos.ne']
  have hinj : Set.InjOn φ (Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
    have hanti : StrictAntiOn φ (Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
      apply strictAntiOn_of_deriv_neg (convex_Ioo 0 (Real.pi / 2))
      · intro θ hθ; exact (hderiv θ hθ).continuousWithinAt
      · intro θ hθ
        rw [interior_Ioo] at hθ
        have hd := (hderiv θ hθ).hasDerivAt (Ioo_mem_nhds hθ.1 hθ.2)
        rw [hd.deriv]
        have hs : 0 < Real.sin θ ^ 2 := sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos]))
        have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
        have hd_pos : 0 < Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) :=
          Real.sqrt_pos.mpr (by nlinarith [Real.sin_sq_le_one θ, sq_nonneg (Real.sin θ)])
        exact neg_neg_of_pos (div_pos hc (mul_pos hs hd_pos))
    exact hanti.injOn
  have himg : φ '' Set.Ioo (0 : ℝ) (Real.pi / 2) = Set.Ioi (Real.sqrt (1 - k ^ 2)) := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi]
    constructor
    · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
      have hs_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
      have hs_lt1 : Real.sin θ < 1 := by
        rw [← Real.sin_pi_div_two]
        exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (le_refl _) h1
      have hlt : 1 - k ^ 2 < 1 / Real.sin θ ^ 2 - k ^ 2 := by
        have : 1 < 1 / Real.sin θ ^ 2 := (one_lt_div (sq_pos_of_pos hs_pos)).mpr (by nlinarith)
        linarith
      exact Real.sqrt_lt_sqrt (by nlinarith) hlt
    · intro hu
      have hu0 : 0 < u := lt_of_le_of_lt (Real.sqrt_nonneg _) hu
      have hu2 : 1 - k ^ 2 < u ^ 2 := by
        have hsq := Real.sq_sqrt (by nlinarith : 0 ≤ 1 - k ^ 2)
        nlinarith [Real.sqrt_nonneg (1 - k ^ 2)]
      have hden_gt1 : 1 < u ^ 2 + k ^ 2 := by linarith
      let s := (Real.sqrt (u ^ 2 + k ^ 2))⁻¹
      have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
      have hs_lt1 : s < 1 := by
        rw [inv_lt_one_iff₀]; right
        rw [Real.lt_sqrt zero_le_one]; linarith
      refine ⟨Real.arcsin s, ⟨Real.arcsin_pos.mpr hs_pos,
        Real.arcsin_lt_pi_div_two.mpr hs_lt1⟩, ?_⟩
      unfold φ
      rw [Real.sin_arcsin (by linarith) hs_lt1.le]
      have hs2 : 1 / s ^ 2 = u ^ 2 + k ^ 2 := by
        unfold s
        rw [inv_pow, one_div, inv_inv, Real.sq_sqrt (by linarith)]
      rw [hs2, add_sub_cancel_right, Real.sqrt_sq hu0.le]
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  rw [intervalIntegral.integral_of_le (by positivity), MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hs : 0 < Real.sin θ ^ 2 := sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos]))
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hd : 0 < Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [Real.sin_sq_le_one θ, sq_nonneg (Real.sin θ)])
  rw [smul_eq_mul, abs_neg, abs_of_pos (div_pos hc (mul_pos hs hd))]

/-- Exact value of the `0`-th moment `(2/π) ∫_{Ioi 0} c f_c(u) / (u^2 + c^2) du = s` for all `s ∈ (0, 1)`. -/
lemma integral_moment0_eq_s {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (2 / Real.pi) * ∫ u in Set.Ioi (0 : ℝ), salmonC s * fWeight (salmonC s) u / (u ^ 2 + salmonC s ^ 2) = s := by
  rcases lt_trichotomy s (2 / Real.pi) with hlt | heq | hgt
  · -- Minus branch: `c = kMinus s ∈ (0, 1)`
    set k := kMinus s
    have hk := (kMinus_spec hs0 hlt).1
    have hks := (kMinus_spec hs0 hlt).2
    have hc : salmonC s = k := by unfold salmonC; rw [if_neg (not_lt.mpr hlt.le), if_pos hlt]
    rw [hc]
    -- Split off `[0, √(1 - k^2)]` where `fWeight k u = 0`
    have hsplit : ∫ u in Set.Ioi (0 : ℝ), k * fWeight k u / (u ^ 2 + k ^ 2) =
        ∫ u in Set.Ioi (Real.sqrt (1 - k ^ 2)), k * fWeight k u / (u ^ 2 + k ^ 2) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      congr 1; ext u
      by_cases hu1 : Real.sqrt (1 - k ^ 2) < u
      · have hu0 : 0 < u := lt_of_le_of_lt (Real.sqrt_nonneg _) hu1
        simp [Set.indicator, hu0, hu1]
      · simp only [Set.indicator, Set.mem_Ioi, ite_eq_right_iff, if_neg hu1]
        intro hu0
        have hu_le : u ≤ Real.sqrt (1 - k ^ 2) := not_lt.mp hu1
        have hsq : u ^ 2 ≤ 1 - k ^ 2 := by
          have := sq_le_sq' (by linarith [Real.sqrt_nonneg (1 - k ^ 2)]) hu_le
          rwa [Real.sq_sqrt (by nlinarith [hk.1, hk.2])] at this
        have hge1 : 1 ≤ 1 / (k ^ 2 + u ^ 2) := (one_le_div (by positivity)).mpr (by linarith)
        have hfw : fWeight k u = 0 := by unfold fWeight; rw [max_eq_left (by linarith), Real.sqrt_zero]
        simp [hfw]
    rw [hsplit, integral_Ioi_minus_subst hk.1 hk.2]
    have hcongr : ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (Real.cos θ / (Real.sin θ ^ 2 * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))) *
          (k * fWeight k (Real.sqrt (1 / Real.sin θ ^ 2 - k ^ 2)) /
            (Real.sqrt (1 / Real.sin θ ^ 2 - k ^ 2) ^ 2 + k ^ 2)) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          k * Real.cos θ ^ 2 / Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) := by
      rw [intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le (by positivity),
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
      have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
      have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      have harg_nn : 0 ≤ 1 / Real.sin θ ^ 2 - k ^ 2 := by
        have : 1 ≤ 1 / Real.sin θ ^ 2 := (one_le_div (sq_pos_of_pos hs)).mpr (Real.sin_sq_le_one θ)
        nlinarith [hk.1, hk.2]
      have hsq : Real.sqrt (1 / Real.sin θ ^ 2 - k ^ 2) ^ 2 = 1 / Real.sin θ ^ 2 - k ^ 2 := Real.sq_sqrt harg_nn
      have hfw : fWeight k (Real.sqrt (1 / Real.sin θ ^ 2 - k ^ 2)) = Real.cos θ := by
        unfold fWeight
        rw [hsq]
        have h1 : k ^ 2 + (1 / Real.sin θ ^ 2 - k ^ 2) = 1 / Real.sin θ ^ 2 := by ring
        rw [h1, one_div_one_div, max_eq_right (by linarith [Real.sin_sq_le_one θ])]
        have hcs : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
        rw [hcs, Real.sqrt_sq hcos.le]
      rw [hfw, hsq]
      have hd : Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ≠ 0 :=
        (Real.sqrt_pos.mpr (by nlinarith [Real.sin_sq_le_one θ, hk.1, hk.2])).ne'
      field_simp [hs.ne', hd]
      ring
    rw [hcongr]
    -- `k cos^2 θ / Δ = (1/k) (Δ - (1 - k^2) / Δ)`
    have hident : ∀ θ : ℝ, k * Real.cos θ ^ 2 / Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) =
        k⁻¹ * (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) - (1 - k ^ 2) * (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))⁻¹) := by
      intro θ
      have hd_pos : 0 < Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) :=
        Real.sqrt_pos.mpr (by nlinarith [Real.sin_sq_le_one θ, hk.1, hk.2])
      have hd2 : Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ^ 2 = 1 - k ^ 2 * Real.sin θ ^ 2 :=
        Real.sq_sqrt (by nlinarith [Real.sin_sq_le_one θ, hk.1, hk.2])
      have hcs : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
      have hk_ne : k ≠ 0 := hk.1.ne'
      field_simp [hk_ne, hd_pos.ne']
      rw [hd2, hcs]
      field_simp [hk_ne]
      ring
    simp_rw [hident]
    have hpos_den : ∀ θ : ℝ, 0 < Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) := fun θ =>
      Real.sqrt_pos.mpr (by nlinarith [Real.sin_sq_le_one θ, hk.1, hk.2])
    have hint1 : IntervalIntegrable (fun θ => Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)) volume 0 (Real.pi / 2) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun θ => (1 - k ^ 2) * (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))⁻¹)
        volume 0 (Real.pi / 2) :=
      (continuous_const.mul (Continuous.inv₀ (by fun_prop) fun θ => (hpos_den θ).ne')).intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_const_mul, ← ellipticE, ← ellipticK]
    have hks' : sMinus k = s := hks
    rw [← hks']; unfold sMinus
    field_simp [hk.1.ne', Real.pi_ne_zero]
  · -- Join: `s = 2/π`, `c = 1`
    subst heq
    have hc : salmonC (2 / Real.pi) = 1 := by unfold salmonC; simp
    rw [hc, integral_Ioi_cot_subst one_pos]
    have hcongr : ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (1 / Real.sin θ ^ 2) *
          (1 * fWeight 1 (1 * (Real.cos θ / Real.sin θ)) / ((1 * (Real.cos θ / Real.sin θ)) ^ 2 + 1 ^ 2)) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ := by
      rw [intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le (by positivity),
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
      have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
      have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      have hsum : (Real.cos θ / Real.sin θ) ^ 2 + 1 = 1 / Real.sin θ ^ 2 := by
        field_simp [hs.ne']; linarith [Real.cos_sq_add_sin_sq θ]
      have hfw : fWeight 1 (1 * (Real.cos θ / Real.sin θ)) = Real.cos θ := by
        unfold fWeight
        have : 1 ^ 2 + (1 * (Real.cos θ / Real.sin θ)) ^ 2 = 1 / Real.sin θ ^ 2 := by
          simpa [one_mul, add_comm] using hsum
        rw [this, one_div_one_div, max_eq_right (by linarith [Real.sin_sq_le_one θ])]
        have hcs : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
        rw [hcs, Real.sqrt_sq hcos.le]
      rw [hfw]; simp only [one_mul, one_pow]; rw [hsum]; field_simp [hs.ne']
    rw [hcongr, integral_cos, Real.sin_pi_div_two, Real.sin_zero, sub_zero, mul_one]
  · -- Plus branch: `c = (kPlus s)⁻¹ > 1`
    set k := kPlus s
    have hk := (kPlus_spec hgt hs1).1
    have hks := (kPlus_spec hgt hs1).2
    have hc : salmonC s = k⁻¹ := by unfold salmonC; rw [if_pos hgt]
    rw [hc, integral_Ioi_cot_subst (inv_pos.mpr hk.1)]
    have hcongr : ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (k⁻¹ / Real.sin θ ^ 2) *
          (k⁻¹ * fWeight k⁻¹ (k⁻¹ * (Real.cos θ / Real.sin θ)) /
            ((k⁻¹ * (Real.cos θ / Real.sin θ)) ^ 2 + k⁻¹ ^ 2)) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) := by
      rw [intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le (by positivity),
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
      have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
      have hsum : (k⁻¹ * (Real.cos θ / Real.sin θ)) ^ 2 + k⁻¹ ^ 2 = k⁻¹ ^ 2 / Real.sin θ ^ 2 := by
        have hcs := Real.cos_sq_add_sin_sq θ
        field_simp [hs.ne', hk.1.ne']
        rw [hcs]
      have hdiv : 1 / (k⁻¹ ^ 2 / Real.sin θ ^ 2) = k ^ 2 * Real.sin θ ^ 2 := by
        field_simp [hs.ne', hk.1.ne']
      have hfw : fWeight k⁻¹ (k⁻¹ * (Real.cos θ / Real.sin θ)) = Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) := by
        unfold fWeight
        have hadd : k⁻¹ ^ 2 + (k⁻¹ * (Real.cos θ / Real.sin θ)) ^ 2 = k⁻¹ ^ 2 / Real.sin θ ^ 2 := by
          linarith [hsum]
        rw [hadd, hdiv, max_eq_right (by nlinarith [Real.sin_sq_le_one θ, hk.1, hk.2])]
      rw [hfw, hsum]
      have hk_ne : k ≠ 0 := hk.1.ne'
      field_simp [hs.ne', hk_ne]
    have hks' : sPlus k = s := hks
    rw [hcongr, ← ellipticE, ← hks']; rfl

/-- Exact value of the cubic coefficient `4 * (2/π) * ∫_{Ioi 0} (1/(2c(u^2+c^2)) - c/(u^2+c^2)^2) f_c(u) du = 3 a(s)`. -/
lemma integral_moment1_eq_three_a {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    4 * ((2 / Real.pi) * ∫ u in Set.Ioi (0 : ℝ),
      (1 / (2 * salmonC s * (u ^ 2 + salmonC s ^ 2)) - salmonC s / (u ^ 2 + salmonC s ^ 2) ^ 2) *
        fWeight (salmonC s) u) =
      3 * cubicCurvature s := by
  have hc_pos : 0 < salmonC s := salmonC_pos hs0 hs1
  have hm0 := integral_moment0_eq_s hs0 hs1
  -- First compute `I₁ := (2/π) * ∫ u in Ioi 0, c f_c(u) / (u^2 + c^2)^2` on each branch!
  have hint0 : IntegrableOn (fun u : ℝ => salmonC s * fWeight (salmonC s) u / (u ^ 2 + salmonC s ^ 2))
      (Set.Ioi 0) volume := by
    have hdom : IntegrableOn (fun u : ℝ => salmonC s / (u ^ 2 + salmonC s ^ 2)) (Set.Ioi 0) volume := by
      have h : Integrable (fun u : ℝ => (1 + (u / salmonC s) ^ 2)⁻¹ * (salmonC s)⁻¹) volume := by
        have h1 : Integrable (fun t : ℝ => (1 + t ^ 2)⁻¹) volume := integrable_inv_one_add_sq
        simpa [div_eq_mul_inv] using (h1.comp_div hc_pos.ne').mul_const (salmonC s)⁻¹
      refine (h.integrableOn).congr_fun (fun u _ => ?_) measurableSet_Ioi
      field_simp [hc_pos.ne']; ring
    refine hdom.mono' ((continuous_const.mul (continuous_fWeight hc_pos)).div (by fun_prop) fun u => by positivity).aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg hc_pos.le (fWeight_nonneg _ _)) (by positivity))]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hc_pos.le (fWeight_le_one _ _)) (by positivity)
  have hint1 : IntegrableOn (fun u : ℝ => salmonC s * fWeight (salmonC s) u / (u ^ 2 + salmonC s ^ 2) ^ 2)
      (Set.Ioi 0) volume := by
    refine (hint0.const_mul (salmonC s ^ 2)⁻¹).mono'
      ((continuous_const.mul (continuous_fWeight hc_pos)).div (by fun_prop) fun u => by positivity).aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg hc_pos.le (fWeight_nonneg _ _)) (by positivity))]
    have hle : salmonC s ^ 2 ≤ u ^ 2 + salmonC s ^ 2 := by nlinarith [sq_nonneg u]
    have hinv : (u ^ 2 + salmonC s ^ 2)⁻¹ ≤ (salmonC s ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hc_pos) hle
    have hnn : 0 ≤ salmonC s * fWeight (salmonC s) u / (u ^ 2 + salmonC s ^ 2) :=
      div_nonneg (mul_nonneg hc_pos.le (fWeight_nonneg _ _)) (by positivity)
    calc
      salmonC s * fWeight (salmonC s) u / (u ^ 2 + salmonC s ^ 2) ^ 2
          = (u ^ 2 + salmonC s ^ 2)⁻¹ * (salmonC s * fWeight (salmonC s) u / (u ^ 2 + salmonC s ^ 2)) := by
            rw [sq, div_mul_eq_div_div, div_eq_inv_mul]
      _ ≤ (salmonC s ^ 2)⁻¹ * (salmonC s * fWeight (salmonC s) u / (u ^ 2 + salmonC s ^ 2)) :=
            mul_le_mul_of_nonneg_right hinv hnn
  have hsplit_int : ∫ u in Set.Ioi (0 : ℝ),
        (1 / (2 * salmonC s * (u ^ 2 + salmonC s ^ 2)) - salmonC s / (u ^ 2 + salmonC s ^ 2) ^ 2) *
          fWeight (salmonC s) u =
      (2 * salmonC s ^ 2)⁻¹ * (∫ u in Set.Ioi (0 : ℝ), salmonC s * fWeight (salmonC s) u / (u ^ 2 + salmonC s ^ 2)) -
      (∫ u in Set.Ioi (0 : ℝ), salmonC s * fWeight (salmonC s) u / (u ^ 2 + salmonC s ^ 2) ^ 2) := by
    have hfun : (fun u : ℝ =>
        (1 / (2 * salmonC s * (u ^ 2 + salmonC s ^ 2)) - salmonC s / (u ^ 2 + salmonC s ^ 2) ^ 2) *
          fWeight (salmonC s) u) =
        fun u => (2 * salmonC s ^ 2)⁻¹ * (salmonC s * fWeight (salmonC s) u / (u ^ 2 + salmonC s ^ 2)) -
          (salmonC s * fWeight (salmonC s) u / (u ^ 2 + salmonC s ^ 2) ^ 2) := by
      ext u; field_simp [hc_pos.ne', (by positivity : u ^ 2 + salmonC s ^ 2 ≠ 0)]
    rw [hfun, integral_sub (hint0.const_mul _) hint1, integral_const_mul]
  rw [hsplit_int, mul_sub]
  have hterm0 : (2 / Real.pi) * ((2 * salmonC s ^ 2)⁻¹ *
      ∫ u in Set.Ioi (0 : ℝ), salmonC s * fWeight (salmonC s) u / (u ^ 2 + salmonC s ^ 2)) =
      s / (2 * salmonC s ^ 2) := by
    have : (2 / Real.pi) * ((2 * salmonC s ^ 2)⁻¹ *
        ∫ u in Set.Ioi (0 : ℝ), salmonC s * fWeight (salmonC s) u / (u ^ 2 + salmonC s ^ 2)) =
        (2 * salmonC s ^ 2)⁻¹ * ((2 / Real.pi) *
          ∫ u in Set.Ioi (0 : ℝ), salmonC s * fWeight (salmonC s) u / (u ^ 2 + salmonC s ^ 2)) := by ring
    rw [this, hm0, div_eq_inv_mul]
  rw [hterm0]
  -- Now evaluate `(2/π) * ∫ u in Ioi 0, c f_c(u) / (u^2 + c^2)^2` on each branch!
  rcases lt_trichotomy s (2 / Real.pi) with hlt | heq | hgt
  · set k := kMinus s
    have hk := (kMinus_spec hs0 hlt).1
    have hks := (kMinus_spec hs0 hlt).2
    have hc : salmonC s = k := by unfold salmonC; rw [if_neg (not_lt.mpr hlt.le), if_pos hlt]
    have hcurv : cubicCurvature s =
        (4 / (9 * Real.pi * k ^ 3)) * ((2 * k ^ 2 - 1) * ellipticE k + (1 - k ^ 2) * ellipticK k) := by
      unfold cubicCurvature; rw [if_neg (not_lt.mpr hlt.le), if_pos hlt]
    rw [hc, hcurv]
    have hsplit : ∫ u in Set.Ioi (0 : ℝ), k * fWeight k u / (u ^ 2 + k ^ 2) ^ 2 =
        ∫ u in Set.Ioi (Real.sqrt (1 - k ^ 2)), k * fWeight k u / (u ^ 2 + k ^ 2) ^ 2 := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      congr 1; ext u
      by_cases hu1 : Real.sqrt (1 - k ^ 2) < u
      · have hu0 : 0 < u := lt_of_le_of_lt (Real.sqrt_nonneg _) hu1
        simp [Set.indicator, hu0, hu1]
      · simp only [Set.indicator, Set.mem_Ioi, ite_eq_right_iff, if_neg hu1]
        intro hu0
        have hu_le : u ≤ Real.sqrt (1 - k ^ 2) := not_lt.mp hu1
        have hsq : u ^ 2 ≤ 1 - k ^ 2 := by
          have := sq_le_sq' (by linarith [Real.sqrt_nonneg (1 - k ^ 2)]) hu_le
          rwa [Real.sq_sqrt (by nlinarith [hk.1, hk.2])] at this
        have hge1 : 1 ≤ 1 / (k ^ 2 + u ^ 2) := (one_le_div (by positivity)).mpr (by linarith)
        have hfw : fWeight k u = 0 := by unfold fWeight; rw [max_eq_left (by linarith), Real.sqrt_zero]
        simp [hfw]
    rw [hsplit, integral_Ioi_minus_subst hk.1 hk.2]
    have hcongr : ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (Real.cos θ / (Real.sin θ ^ 2 * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))) *
          (k * fWeight k (Real.sqrt (1 / Real.sin θ ^ 2 - k ^ 2)) /
            (Real.sqrt (1 / Real.sin θ ^ 2 - k ^ 2) ^ 2 + k ^ 2) ^ 2) =
        (k ^ 3)⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          k ^ 4 * Real.sin θ ^ 2 * Real.cos θ ^ 2 / Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) := by
      rw [← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le (by positivity),
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
      have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
      have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      have harg_nn : 0 ≤ 1 / Real.sin θ ^ 2 - k ^ 2 := by
        have : 1 ≤ 1 / Real.sin θ ^ 2 := (one_le_div (sq_pos_of_pos hs)).mpr (Real.sin_sq_le_one θ)
        nlinarith [hk.1, hk.2]
      have hsq : Real.sqrt (1 / Real.sin θ ^ 2 - k ^ 2) ^ 2 = 1 / Real.sin θ ^ 2 - k ^ 2 := Real.sq_sqrt harg_nn
      have hfw : fWeight k (Real.sqrt (1 / Real.sin θ ^ 2 - k ^ 2)) = Real.cos θ := by
        unfold fWeight; rw [hsq]
        have h1 : k ^ 2 + (1 / Real.sin θ ^ 2 - k ^ 2) = 1 / Real.sin θ ^ 2 := by ring
        rw [h1, one_div_one_div, max_eq_right (by linarith [Real.sin_sq_le_one θ])]
        have hcs : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
        rw [hcs, Real.sqrt_sq hcos.le]
      rw [hfw, hsq]
      have hd : Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ≠ 0 :=
        (Real.sqrt_pos.mpr (by nlinarith [Real.sin_sq_le_one θ, hk.1, hk.2])).ne'
      field_simp [hs.ne', hk.1.ne', hd]
      ring
    have hks' : sMinus k = s := hks
    have hk' : k ∈ Set.Ioo 0 1 := hk
    rw [hcongr, integral_k_pow_four_sin_sq_cos_sq_div_delta hk'.1 hk'.2]
    clear_value k
    rw [← hks']
    unfold sMinus
    field_simp [hk'.1.ne', Real.pi_ne_zero]
    ring
  · subst heq
    have hc : salmonC (2 / Real.pi) = 1 := by unfold salmonC; simp
    have hcurv : cubicCurvature (2 / Real.pi) = 4 / (9 * Real.pi) := by unfold cubicCurvature; simp
    rw [hc, hcurv, integral_Ioi_cot_subst one_pos]
    have hcongr : ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (1 / Real.sin θ ^ 2) *
          (1 * fWeight 1 (1 * (Real.cos θ / Real.sin θ)) /
            ((1 * (Real.cos θ / Real.sin θ)) ^ 2 + 1 ^ 2) ^ 2) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 * Real.cos θ := by
      rw [intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le (by positivity),
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
      have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
      have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      have hsum : (Real.cos θ / Real.sin θ) ^ 2 + 1 = 1 / Real.sin θ ^ 2 := by
        field_simp [hs.ne']; linarith [Real.cos_sq_add_sin_sq θ]
      have hfw : fWeight 1 (1 * (Real.cos θ / Real.sin θ)) = Real.cos θ := by
        unfold fWeight
        have : 1 ^ 2 + (1 * (Real.cos θ / Real.sin θ)) ^ 2 = 1 / Real.sin θ ^ 2 := by
          simpa [one_mul, add_comm] using hsum
        rw [this, one_div_one_div, max_eq_right (by linarith [Real.sin_sq_le_one θ])]
        have hcs : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
        rw [hcs, Real.sqrt_sq hcos.le]
      rw [hfw]; simp only [one_mul, one_pow]; rw [hsum]; field_simp [hs.ne']
    have hint_sin2 : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 * Real.cos θ = 1 / 3 := by
      have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
          HasDerivAt (fun t => Real.sin t ^ 3 / 3) (Real.sin θ ^ 2 * Real.cos θ) θ := by
        intro θ _
        convert ((Real.hasDerivAt_sin θ).pow 3).div_const 3 using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
        Real.sin_pi_div_two, Real.sin_zero]
      norm_num
    rw [hcongr, hint_sin2]
    field_simp [Real.pi_ne_zero]
    ring
  · set k := kPlus s
    have hk := (kPlus_spec hgt hs1).1
    have hks := (kPlus_spec hgt hs1).2
    have hc : salmonC s = k⁻¹ := by unfold salmonC; rw [if_pos hgt]
    have hcurv : cubicCurvature s =
        (4 / (9 * Real.pi)) * ((2 - k ^ 2) * ellipticE k - 2 * (1 - k ^ 2) * ellipticK k) := by
      unfold cubicCurvature; rw [if_pos hgt]
    rw [hc, hcurv, integral_Ioi_cot_subst (inv_pos.mpr hk.1)]
    have hcongr : ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (k⁻¹ / Real.sin θ ^ 2) *
          (k⁻¹ * fWeight k⁻¹ (k⁻¹ * (Real.cos θ / Real.sin θ)) /
            ((k⁻¹ * (Real.cos θ / Real.sin θ)) ^ 2 + k⁻¹ ^ 2) ^ 2) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          k ^ 2 * Real.sin θ ^ 2 * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) := by
      rw [intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le (by positivity),
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
      have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
      have hsum : (k⁻¹ * (Real.cos θ / Real.sin θ)) ^ 2 + k⁻¹ ^ 2 = k⁻¹ ^ 2 / Real.sin θ ^ 2 := by
        have hcs := Real.cos_sq_add_sin_sq θ
        field_simp [hs.ne', hk.1.ne']
        rw [hcs]
      have hdiv : 1 / (k⁻¹ ^ 2 / Real.sin θ ^ 2) = k ^ 2 * Real.sin θ ^ 2 := by
        field_simp [hs.ne', hk.1.ne']
      have hfw : fWeight k⁻¹ (k⁻¹ * (Real.cos θ / Real.sin θ)) = Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) := by
        unfold fWeight
        have hadd : k⁻¹ ^ 2 + (k⁻¹ * (Real.cos θ / Real.sin θ)) ^ 2 = k⁻¹ ^ 2 / Real.sin θ ^ 2 := by
          linarith [hsum]
        rw [hadd, hdiv, max_eq_right (by nlinarith [Real.sin_sq_le_one θ, hk.1, hk.2])]
      rw [hfw, hsum]
      field_simp [hs.ne', hk.1.ne']
    have hks' : sPlus k = s := hks
    have hk' : k ∈ Set.Ioo 0 1 := hk
    rw [hcongr, integral_k_sq_sin_sq_mul_delta hk'.1 hk'.2]
    clear_value k
    rw [← hks']
    unfold sPlus
    field_simp [hk'.1.ne', Real.pi_ne_zero]
    ring

/-- `F_s'(0) = s` for every `s ∈ (0, 1)`. -/
theorem FsDeriv_zero_eq {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    FsDeriv s 0 = (s : ℂ) := by
  have hc : 0 < salmonC s := salmonC_pos hs0 hs1
  unfold FsDeriv FsDerivC Lc
  simp only [mul_zero, Complex.sinh_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
  have hcpow : ((salmonC s : ℂ) ^ 2) ^ (1 / 2 : ℂ) = (salmonC s : ℂ) := by
    have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [← Complex.ofReal_pow, h12, ← Complex.ofReal_cpow (sq_nonneg _), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq hc.le]
  rw [hcpow]
  have hreal : ∫ u in Set.Ioi (0 : ℝ),
      ((salmonC s : ℂ) * (fWeight (salmonC s) u : ℂ)) / ((u : ℂ) ^ 2 + (salmonC s : ℂ) ^ 2) =
      ((∫ u in Set.Ioi (0 : ℝ), salmonC s * fWeight (salmonC s) u / (u ^ 2 + salmonC s ^ 2) : ℝ) : ℂ) := by
    have hfn : (fun u : ℝ => ((salmonC s : ℂ) * (fWeight (salmonC s) u : ℂ)) / ((u : ℂ) ^ 2 + (salmonC s : ℂ) ^ 2)) =
        fun u : ℝ => ((salmonC s * fWeight (salmonC s) u / (u ^ 2 + salmonC s ^ 2) : ℝ) : ℂ) := by
      ext u; push_cast; rfl
    rw [hfn]
    exact integral_ofReal
  rw [hreal]
  have hm0 := integral_moment0_eq_s hs0 hs1
  calc
    (2 / (Real.pi : ℂ)) * ((∫ u in Set.Ioi (0 : ℝ), salmonC s * fWeight (salmonC s) u / (u ^ 2 + salmonC s ^ 2) : ℝ) : ℂ)
        = (((2 / Real.pi) * ∫ u in Set.Ioi (0 : ℝ), salmonC s * fWeight (salmonC s) u / (u ^ 2 + salmonC s ^ 2) : ℝ) : ℂ) := by
          push_cast; rfl
    _ = (s : ℂ) := by rw [hm0]

/-! ### Algebraic cubic remainder bound and uniform analyticity (Theorem 2(b)) -/

/-- Elementary bound on `sinh(2z)` and `sinh(2z)^2 - 4 z^2` for `‖z‖ ≤ 1/2`. -/
lemma norm_sinh_two_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.sinh (2 * z)‖ ≤ 4 * ‖z‖ ∧ ‖Complex.sinh (2 * z) ^ 2 - 4 * z ^ 2‖ ≤ 32 * ‖z‖ ^ 4 := by
  -- Use `sinh(w) = w + (w^3 / 6) * ...` via `Complex.norm_exp_sub_sum_le` or `Complex.sinh_eq`
  have h2z : ‖2 * z‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_ofNat]; linarith
  have hsinh_sub : ‖Complex.sinh (2 * z) - 2 * z‖ ≤ 4 * ‖z‖ ^ 3 := by
    -- `sinh(w) - w = (1/2) ((e^w - 1 - w - w^2/2) - (e^{-w} - 1 + w - w^2/2))`
    have h1 := Complex.exp_bound (x := 2 * z) h2z (n := 3) (by norm_num)
    have h2 := Complex.exp_bound (x := -(2 * z)) (by simpa using h2z) (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at h1 h2
    have hfact3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hfact3] at h1 h2
    have hdiff : Complex.sinh (2 * z) - 2 * z =
        ((Complex.exp (2 * z) - (1 + 2 * z + (2 * z) ^ 2 / 2)) -
         (Complex.exp (-(2 * z)) - (1 + -(2 * z) + (-(2 * z)) ^ 2 / 2))) / 2 := by
      rw [Complex.sinh]; ring
    rw [hdiff, norm_div, Complex.norm_ofNat]
    have htri := norm_sub_le
      (Complex.exp (2 * z) - (1 + 2 * z + (2 * z) ^ 2 / 2))
      (Complex.exp (-(2 * z)) - (1 + -(2 * z) + (-(2 * z)) ^ 2 / 2))
    have hnorm2z : ‖2 * z‖ ^ 3 = 8 * ‖z‖ ^ 3 := by
      rw [norm_mul, Complex.norm_ofNat]; ring
    have hnormn2z : ‖-(2 * z)‖ ^ 3 = 8 * ‖z‖ ^ 3 := by
      rw [norm_neg, norm_mul, Complex.norm_ofNat]; ring
    have h1' : ‖Complex.exp (2 * z) - (1 + 2 * z + (2 * z) ^ 2 / 2)‖ ≤
        8 * ‖z‖ ^ 3 * (4 / (6 * 3)) := by
      have : (Nat.succ 3 : ℝ) / ((6 : ℝ) * (3 : ℝ)) = 4 / (6 * 3) := by norm_num
      linarith [norm_nonneg z]
    have h2' : ‖Complex.exp (-(2 * z)) - (1 + -(2 * z) + (-(2 * z)) ^ 2 / 2)‖ ≤
        8 * ‖z‖ ^ 3 * (4 / (6 * 3)) := by
      have : (Nat.succ 3 : ℝ) / ((6 : ℝ) * (3 : ℝ)) = 4 / (6 * 3) := by norm_num
      linarith [norm_nonneg z]
    nlinarith [pow_nonneg (norm_nonneg z) 3]
  have hsinh_le : ‖Complex.sinh (2 * z)‖ ≤ 4 * ‖z‖ := by
    have h1 := norm_le_norm_sub_add (Complex.sinh (2 * z)) (2 * z)
    have h2 : ‖2 * z‖ = 2 * ‖z‖ := by rw [norm_mul, Complex.norm_ofNat]
    have hz3 : ‖z‖ ^ 3 ≤ ‖z‖ / 4 := by
      have hz2 : ‖z‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg z]
      nlinarith [norm_nonneg z]
    linarith [norm_nonneg z]
  refine ⟨hsinh_le, ?_⟩
  have hfac : Complex.sinh (2 * z) ^ 2 - 4 * z ^ 2 =
      (Complex.sinh (2 * z) - 2 * z) * (Complex.sinh (2 * z) + 2 * z) := by ring
  rw [hfac, norm_mul]
  have hsum : ‖Complex.sinh (2 * z) + 2 * z‖ ≤ 6 * ‖z‖ := by
    have := norm_add_le (Complex.sinh (2 * z)) (2 * z)
    have h2 : ‖2 * z‖ = 2 * ‖z‖ := by rw [norm_mul, Complex.norm_ofNat]
    linarith
  have hm := mul_le_mul hsinh_sub hsum (norm_nonneg _) (by positivity)
  nlinarith [pow_nonneg (norm_nonneg z) 4]

/-- Algebraic properties of `L = (c^2 + w)^{1/2}` when `c > 0` and `‖w‖ ≤ c^2 / 4`:
`L^2 = c^2 + w`, `L.re ≥ c / 2`, `‖L + c‖ ≥ c`, and `‖L - c‖ ≤ ‖w‖ / c`. -/
lemma cpow_half_bounds {c : ℝ} (hc : 0 < c) {w : ℂ} (hw : ‖w‖ ≤ c ^ 2 / 4) :
    let L : ℂ := ((c : ℂ) ^ 2 + w) ^ (1 / 2 : ℂ)
    L ^ 2 = (c : ℂ) ^ 2 + w ∧ c / 2 ≤ L.re ∧ c ≤ ‖L + (c : ℂ)‖ ∧ ‖L - (c : ℂ)‖ ≤ ‖w‖ / c := by
  intro L
  have hre_pos : (3 / 4 : ℝ) * c ^ 2 ≤ ((c : ℂ) ^ 2 + w).re := by
    have h1 : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
    have h2 := (abs_le.mp h1).1
    simp only [Complex.add_re, sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    nlinarith
  have hne : (c : ℂ) ^ 2 + w ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp only [Complex.zero_re] at this
    nlinarith [sq_pos_of_pos hc]
  have harg_abs : |((c : ℂ) ^ 2 + w).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by nlinarith [sq_pos_of_pos hc]))
  have harg_lo : -(Real.pi / 2) < ((c : ℂ) ^ 2 + w).arg := (abs_lt.mp harg_abs).1
  have harg_hi : ((c : ℂ) ^ 2 + w).arg < Real.pi / 2 := (abs_lt.mp harg_abs).2
  have h12_re : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
  have h12_im : ((1 / 2 : ℂ)).im = 0 := by norm_num
  have hsq : L ^ 2 = (c : ℂ) ^ 2 + w := by
    unfold L
    rw [← Complex.cpow_natCast, ← Complex.cpow_mul]
    · norm_num
    · rw [Complex.mul_im, Complex.log_im, h12_re, h12_im, mul_zero, zero_add]; linarith [Real.pi_pos]
    · rw [Complex.mul_im, Complex.log_im, h12_re, h12_im, mul_zero, zero_add]; linarith [Real.pi_pos]
  have hLre_nonneg : 0 ≤ L.re := by
    unfold L
    rw [Complex.cpow_def_of_ne_zero hne, Complex.exp_re]
    have hcos : 0 ≤ Real.cos ((Complex.log ((c : ℂ) ^ 2 + w) * (1 / 2 : ℂ)).im) := by
      have him : (Complex.log ((c : ℂ) ^ 2 + w) * (1 / 2 : ℂ)).im = ((c : ℂ) ^ 2 + w).arg / 2 := by
        rw [Complex.mul_im, Complex.log_im, h12_re, h12_im, mul_zero, zero_add]; ring
      rw [him]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    exact mul_nonneg (Real.exp_nonneg _) hcos
  have hLre : c / 2 ≤ L.re := by
    -- `L.re^2 - L.im^2 = ((c^2 + w)).re ≥ (3/4) c^2`, so `L.re^2 ≥ (3/4) c^2 ≥ (c/2)^2`!
    have hre_sq : L.re ^ 2 - L.im ^ 2 = ((c : ℂ) ^ 2 + w).re := by
      have := congrArg Complex.re hsq
      simpa [sq, Complex.mul_re] using this
    nlinarith [sq_nonneg L.im, sq_nonneg (L.re - c / 2)]
  have hnorm_add : c ≤ ‖L + (c : ℂ)‖ := by
    have hre : c ≤ (L + (c : ℂ)).re := by simp; linarith
    exact le_trans hre (Complex.re_le_norm _)
  have hnorm_sub : ‖L - (c : ℂ)‖ ≤ ‖w‖ / c := by
    have hfac : (L - (c : ℂ)) * (L + (c : ℂ)) = w := by
      have : (L - (c : ℂ)) * (L + (c : ℂ)) = L ^ 2 - (c : ℂ) ^ 2 := by ring
      rw [this, hsq]; ring
    have hmul : ‖L - (c : ℂ)‖ * ‖L + (c : ℂ)‖ = ‖w‖ := by rw [← norm_mul, hfac]
    rw [le_div_iff₀ hc]
    nlinarith [norm_nonneg (L - (c : ℂ))]
  exact ⟨hsq, hLre, hnorm_add, hnorm_sub⟩

set_option maxHeartbeats 800000 in
/-- Uniform cubic remainder bound on `F_s'(z) - (s + 3 a(s) z^2)` on any compact subinterval
`[s_min, s_max] ⊂ (0, 1)`: there exist `ρ₀ > 0` and `C_R > 0` depending only on `[s_min, s_max]`
such that for all `s ∈ [s_min, s_max]` and all `‖z‖ ≤ ρ₀`:
`‖FsDeriv s z - (s + 3 * a(s) * z^2)‖ ≤ C_R * ‖z‖^4`. -/
theorem FsDeriv_uniform_quartic_remainder {s_min s_max : ℝ}
    (hmin : 0 < s_min) (hmax : s_max < 1) (hle : s_min ≤ s_max) :
    ∃ ρ₀ > 0, ∃ C_R > 0, ∀ s ∈ Set.Icc s_min s_max, ∀ z : ℂ, ‖z‖ ≤ ρ₀ →
      0 < ((salmonC s : ℂ) ^ 2 + Complex.sinh (2 * z) ^ 2).re ∧
      ‖FsDeriv s z - ((s : ℂ) + (3 * cubicCurvature s : ℂ) * z ^ 2)‖ ≤ C_R * ‖z‖ ^ 4 := by
  -- Since `salmonC` is continuous and positive on compact `[s_min, s_max]`, it has `0 < c_min ≤ salmonC s ≤ c_max`
  have hcomp : IsCompact (Set.Icc s_min s_max) := isCompact_Icc
  have hne : (Set.Icc s_min s_max).Nonempty := ⟨s_min, Set.left_mem_Icc.mpr hle⟩
  have hcontC : ContinuousOn salmonC (Set.Icc s_min s_max) :=
    continuousOn_salmonC.mono fun s hs => ⟨lt_of_lt_of_le hmin hs.1, lt_of_le_of_lt hs.2 hmax⟩
  obtain ⟨s_lo, hs_lo, hmin_c⟩ := hcomp.exists_isMinOn hne hcontC
  obtain ⟨s_hi, hs_hi, hmax_c⟩ := hcomp.exists_isMaxOn hne hcontC
  let c_min := salmonC s_lo
  let c_max := salmonC s_hi
  have hc_min : 0 < c_min := salmonC_pos (lt_of_lt_of_le hmin hs_lo.1) (lt_of_le_of_lt hs_lo.2 hmax)
  have hc_max : 0 < c_max := salmonC_pos (lt_of_lt_of_le hmin hs_hi.1) (lt_of_le_of_lt hs_hi.2 hmax)
  let ρ₀ : ℝ := min (1 / 2) (c_min / 8)
  have hρ₀ : 0 < ρ₀ := lt_min (by norm_num) (by positivity)
  -- Explicit uniform constant `C_R`
  let K_bd : ℝ := 256 / c_min ^ 3 + 1024 / c_min ^ 3 + 128 / c_min ^ 3 + 32 * (1 / (2 * c_min) + 1 / c_min)
  let C_R : ℝ := (2 / Real.pi) * (Real.pi / (2 * c_min)) * K_bd
  refine ⟨ρ₀, hρ₀, C_R, by positivity, fun s hs z hz => ?_⟩
  have hs0 : 0 < s := lt_of_lt_of_le hmin hs.1
  have hs1 : s < 1 := lt_of_le_of_lt hs.2 hmax
  let c := salmonC s
  have hc_lo : c_min ≤ c := hmin_c hs
  have hc_hi : c ≤ c_max := hmax_c hs
  have hc : 0 < c := lt_of_lt_of_le hc_min hc_lo
  have hz_half : ‖z‖ ≤ 1 / 2 := le_trans hz (min_le_left _ _)
  have hz_c : ‖z‖ ≤ c / 8 := le_trans hz (le_trans (min_le_right _ _) (by linarith))
  obtain ⟨hsinh_le, hsinh_rem⟩ := norm_sinh_two_le hz_half
  let w : ℂ := Complex.sinh (2 * z) ^ 2
  have hw_le : ‖w‖ ≤ 16 * ‖z‖ ^ 2 := by
    dsimp only [w]; rw [norm_pow]; nlinarith [norm_nonneg z, norm_nonneg (Complex.sinh (2 * z))]
  have hw_c : ‖w‖ ≤ c ^ 2 / 4 := by
    have : 16 * ‖z‖ ^ 2 ≤ c ^ 2 / 4 := by nlinarith [norm_nonneg z]
    linarith
  have hre_pos : (3 / 4 : ℝ) * c ^ 2 ≤ ((c : ℂ) ^ 2 + w).re := by
    have h1 := (abs_le.mp (Complex.abs_re_le_norm w)).1
    simp only [Complex.add_re, sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    nlinarith
  refine ⟨by nlinarith [sq_pos_of_pos hc], ?_⟩
  -- Use `cpow_half_bounds` for `L = Lc c z`
  obtain ⟨hL_sq, hL_re, hL_add, hL_sub⟩ := cpow_half_bounds hc hw_c
  let L : ℂ := Lc c z
  -- Express `(s : ℂ) + (3 * a(s)) * z^2` as the `(2/π) * ∫_0^∞` of the quadratic expansion
  have h0_eq := FsDeriv_zero_eq hs0 hs1
  have h1_eq := integral_moment1_eq_three_a hs0 hs1
  -- Pointwise algebraic identity on `u > 0`:
  -- `L / (u^2 + c^2 + w) - [c / (u^2 + c^2) + 4 z^2 * (1/(2c(u^2+c^2)) - c/(u^2+c^2)^2)]`
  -- `= [L / (u^2 + c^2 + w) - c / (u^2 + c^2) - w * (1/(2c(u^2+c^2)) - c/(u^2+c^2)^2)]`
  -- `  + (w - 4 z^2) * (1/(2c(u^2+c^2)) - c/(u^2+c^2)^2)`
  have hden_ge : ∀ u : ℝ, (u ^ 2 + c ^ 2) / 2 ≤ ‖(u : ℂ) ^ 2 + ((c : ℂ) ^ 2 + w)‖ := by
    intro u
    have hre_u : (u ^ 2 + c ^ 2) / 2 ≤ ((u : ℂ) ^ 2 + ((c : ℂ) ^ 2 + w)).re := by
      have : ((u : ℂ) ^ 2 + ((c : ℂ) ^ 2 + w)).re = u ^ 2 + ((c : ℂ) ^ 2 + w).re := by
        simp [sq, Complex.mul_re]
      rw [this]; nlinarith [sq_nonneg u, sq_nonneg c]
    exact le_trans hre_u (Complex.re_le_norm _)
  have hpt : ∀ u : ℝ, 0 < u →
      ‖(L * (fWeight c u : ℂ)) / ((u : ℂ) ^ 2 + ((c : ℂ) ^ 2 + w)) -
        ((c : ℂ) * (fWeight c u : ℂ) / ((u : ℂ) ^ 2 + (c : ℂ) ^ 2) +
          4 * z ^ 2 * ((1 / (2 * (c : ℂ) * ((u : ℂ) ^ 2 + (c : ℂ) ^ 2)) -
            (c : ℂ) / ((u : ℂ) ^ 2 + (c : ℂ) ^ 2) ^ 2) * (fWeight c u : ℂ)))‖ ≤
        (K_bd * ‖z‖ ^ 4) / (u ^ 2 + c_min ^ 2) := by
    intro u hu
    set D0 : ℂ := (u : ℂ) ^ 2 + (c : ℂ) ^ 2
    set Dw : ℂ := (u : ℂ) ^ 2 + ((c : ℂ) ^ 2 + w)
    have hD0_real : D0 = ((u ^ 2 + c ^ 2 : ℝ) : ℂ) := by unfold D0; push_cast; rfl
    have hD0_norm : ‖D0‖ = u ^ 2 + c ^ 2 := by
      rw [hD0_real, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hD0_ne : D0 ≠ 0 := by rw [← norm_ne_zero_iff, hD0_norm]; positivity
    have hDw_norm : (u ^ 2 + c ^ 2) / 2 ≤ ‖Dw‖ := hden_ge u
    have hDw_ne : Dw ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hDw_norm; linarith [show 0 < (u ^ 2 + c ^ 2) / 2 by positivity]
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    have halg : L / Dw - ((c : ℂ) / D0 + w * (1 / (2 * (c : ℂ) * D0) - (c : ℂ) / D0 ^ 2)) =
        (-(L - (c : ℂ)) ^ 2 / (2 * (c : ℂ))) / Dw +
        ((c : ℂ) + w / (2 * (c : ℂ))) * (w ^ 2 / (D0 ^ 2 * Dw)) -
        w ^ 2 / (2 * (c : ℂ) * D0 ^ 2) := by
      have hDw_eq : Dw = D0 + w := by unfold Dw D0; ring
      have hLsub : -(L - (c : ℂ)) ^ 2 = 2 * (c : ℂ) * L - 2 * (c : ℂ) ^ 2 - w := by
        have hL_sq' : L ^ 2 = (c : ℂ) ^ 2 + w := hL_sq
        linear_combination -hL_sq'
      rw [hLsub, hDw_eq]
      field_simp [hc_ne, hD0_ne, show D0 + w ≠ 0 by rwa [← hDw_eq]]
      ring
    have htot_eq : (L * (fWeight c u : ℂ)) / Dw -
          ((c : ℂ) * (fWeight c u : ℂ) / D0 +
            4 * z ^ 2 * ((1 / (2 * (c : ℂ) * D0) - (c : ℂ) / D0 ^ 2) * (fWeight c u : ℂ))) =
        ((L / Dw - ((c : ℂ) / D0 + w * (1 / (2 * (c : ℂ) * D0) - (c : ℂ) / D0 ^ 2))) +
          (w - 4 * z ^ 2) * (1 / (2 * (c : ℂ) * D0) - (c : ℂ) / D0 ^ 2)) * (fWeight c u : ℂ) := by
      ring
    rw [htot_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fWeight_nonneg _ _)]
    refine le_trans (mul_le_of_le_one_right (norm_nonneg _) (fWeight_le_one _ _)) ?_
    rw [halg]
    have huc_ge : u ^ 2 + c_min ^ 2 ≤ u ^ 2 + c ^ 2 := by nlinarith
    have huc_pos : 0 < u ^ 2 + c ^ 2 := by positivity
    have hucm_pos : 0 < u ^ 2 + c_min ^ 2 := by positivity
    have huc_ge_c2 : c ^ 2 ≤ u ^ 2 + c ^ 2 := by nlinarith [sq_nonneg u]
    have hw2_le : ‖w‖ ^ 2 ≤ 256 * ‖z‖ ^ 4 := by nlinarith [norm_nonneg w, norm_nonneg z]
    -- Term 1: `‖(-(L - c)^2 / (2 c)) / Dw‖ ≤ (256 / c_min^3) * ‖z‖^4 / (u^2 + c_min^2)`
    have ht1 : ‖(-(L - (c : ℂ)) ^ 2 / (2 * (c : ℂ))) / Dw‖ ≤ (256 / c_min ^ 3) * ‖z‖ ^ 4 / (u ^ 2 + c_min ^ 2) := by
      rw [norm_div, norm_div, norm_neg, norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hc]
      have hnum : ‖L - (c : ℂ)‖ ^ 2 ≤ ‖w‖ ^ 2 / c ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hL_sub 2
        rwa [div_pow] at this
      have h1 : ‖L - (c : ℂ)‖ ^ 2 / (2 * c) / ‖Dw‖ ≤ (‖w‖ ^ 2 / c ^ 2) / (2 * c) / ((u ^ 2 + c ^ 2) / 2) :=
        div_le_div₀ (by positivity) (div_le_div_of_nonneg_right hnum (by positivity)) (by positivity) hDw_norm
      have h2 : (‖w‖ ^ 2 / c ^ 2) / (2 * c) / ((u ^ 2 + c ^ 2) / 2) = ‖w‖ ^ 2 / (c ^ 3 * (u ^ 2 + c ^ 2)) := by
        field_simp [hc.ne', huc_pos.ne']
      rw [h2] at h1
      have h3 : ‖w‖ ^ 2 / (c ^ 3 * (u ^ 2 + c ^ 2)) ≤ 256 * ‖z‖ ^ 4 / (c_min ^ 3 * (u ^ 2 + c_min ^ 2)) :=
        div_le_div₀ (by positivity) hw2_le (by positivity)
          (mul_le_mul (pow_le_pow_left₀ hc_min.le hc_lo 3) huc_ge hucm_pos.le (pow_nonneg hc.le 3))
      have h4 : 256 * ‖z‖ ^ 4 / (c_min ^ 3 * (u ^ 2 + c_min ^ 2)) =
          (256 / c_min ^ 3) * ‖z‖ ^ 4 / (u ^ 2 + c_min ^ 2) := by
        field_simp [hc_min.ne', hucm_pos.ne']
      linarith
    -- Term 2: `‖(c + w/(2c)) * (w^2 / (D0^2 * Dw))‖ ≤ (1024 / c_min^3) * ‖z‖^4 / (u^2 + c_min^2)`
    have ht2 : ‖((c : ℂ) + w / (2 * (c : ℂ))) * (w ^ 2 / (D0 ^ 2 * Dw))‖ ≤
        (1024 / c_min ^ 3) * ‖z‖ ^ 4 / (u ^ 2 + c_min ^ 2) := by
      rw [norm_mul, norm_div, norm_mul, norm_pow w 2, norm_pow D0 2, hD0_norm]
      have hfac1 : ‖(c : ℂ) + w / (2 * (c : ℂ))‖ ≤ 2 * c := by
        have htri := norm_add_le (c : ℂ) (w / (2 * (c : ℂ)))
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, norm_div, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc] at htri
        have hdiv : ‖w‖ / (2 * c) ≤ c := by
          rw [div_le_iff₀ (by positivity)]; nlinarith
        linarith
      have hfac2 : ‖w‖ ^ 2 / ((u ^ 2 + c ^ 2) ^ 2 * ‖Dw‖) ≤
          2 * ‖w‖ ^ 2 / (c ^ 4 * (u ^ 2 + c ^ 2)) := by
        have hden : c ^ 4 * (u ^ 2 + c ^ 2) / 2 ≤ (u ^ 2 + c ^ 2) ^ 2 * ‖Dw‖ := by
          have hc4 : c ^ 4 ≤ (u ^ 2 + c ^ 2) ^ 2 := by nlinarith [sq_nonneg u, sq_nonneg c]
          have hm := mul_le_mul hc4 hDw_norm (by positivity) (by positivity)
          linarith
        calc
          ‖w‖ ^ 2 / ((u ^ 2 + c ^ 2) ^ 2 * ‖Dw‖) ≤ ‖w‖ ^ 2 / (c ^ 4 * (u ^ 2 + c ^ 2) / 2) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
          _ = 2 * ‖w‖ ^ 2 / (c ^ 4 * (u ^ 2 + c ^ 2)) := by field_simp [hc.ne', huc_pos.ne']
      have hmul := mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
      have hsimp : (2 * c) * (2 * ‖w‖ ^ 2 / (c ^ 4 * (u ^ 2 + c ^ 2))) = 4 * ‖w‖ ^ 2 / (c ^ 3 * (u ^ 2 + c ^ 2)) := by
        field_simp [hc.ne', huc_pos.ne']; ring
      rw [hsimp] at hmul
      have h3 : 4 * ‖w‖ ^ 2 / (c ^ 3 * (u ^ 2 + c ^ 2)) ≤ 1024 * ‖z‖ ^ 4 / (c_min ^ 3 * (u ^ 2 + c_min ^ 2)) :=
        div_le_div₀ (by positivity) (by linarith) (by positivity)
          (mul_le_mul (pow_le_pow_left₀ hc_min.le hc_lo 3) huc_ge hucm_pos.le (pow_nonneg hc.le 3))
      have h4 : 1024 * ‖z‖ ^ 4 / (c_min ^ 3 * (u ^ 2 + c_min ^ 2)) =
          (1024 / c_min ^ 3) * ‖z‖ ^ 4 / (u ^ 2 + c_min ^ 2) := by
        field_simp [hc_min.ne', hucm_pos.ne']
      linarith
    -- Term 3: `‖w^2 / (2 c D0^2)‖ ≤ (128 / c_min^3) * ‖z‖^4 / (u^2 + c_min^2)`
    have ht3 : ‖w ^ 2 / (2 * (c : ℂ) * D0 ^ 2)‖ ≤ (128 / c_min ^ 3) * ‖z‖ ^ 4 / (u ^ 2 + c_min ^ 2) := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hc, norm_pow w 2, norm_pow D0 2, hD0_norm]
      have hden : 2 * c_min ^ 3 * (u ^ 2 + c_min ^ 2) ≤ 2 * c * (u ^ 2 + c ^ 2) ^ 2 := by
        have h1 : c_min ^ 3 * (u ^ 2 + c_min ^ 2) ≤ c * c ^ 2 * (u ^ 2 + c ^ 2) := by
          have hc3 : c_min ^ 3 ≤ c ^ 3 := pow_le_pow_left₀ hc_min.le hc_lo 3
          have hm := mul_le_mul hc3 huc_ge hucm_pos.le (pow_nonneg hc.le 3)
          linarith
        have h2 : c ^ 2 * (u ^ 2 + c ^ 2) ≤ (u ^ 2 + c ^ 2) ^ 2 := by nlinarith [sq_nonneg u, sq_nonneg c]
        nlinarith
      have h3 : ‖w‖ ^ 2 / (2 * c * (u ^ 2 + c ^ 2) ^ 2) ≤
          256 * ‖z‖ ^ 4 / (2 * c_min ^ 3 * (u ^ 2 + c_min ^ 2)) :=
        div_le_div₀ (by positivity) hw2_le (by positivity) hden
      have h4 : 256 * ‖z‖ ^ 4 / (2 * c_min ^ 3 * (u ^ 2 + c_min ^ 2)) =
          (128 / c_min ^ 3) * ‖z‖ ^ 4 / (u ^ 2 + c_min ^ 2) := by
        field_simp [hc_min.ne', hucm_pos.ne']; ring
      linarith
    -- Term 4: `‖(w - 4 z^2) * (1/(2c D0) - c / D0^2)‖ ≤ 32 * (1/(2 c_min) + 1/c_min) * ‖z‖^4 / (u^2 + c_min^2)`
    have ht4 : ‖(w - 4 * z ^ 2) * (1 / (2 * (c : ℂ) * D0) - (c : ℂ) / D0 ^ 2)‖ ≤
        (32 * (1 / (2 * c_min) + 1 / c_min)) * ‖z‖ ^ 4 / (u ^ 2 + c_min ^ 2) := by
      rw [norm_mul]
      have hfac : ‖1 / (2 * (c : ℂ) * D0) - (c : ℂ) / D0 ^ 2‖ ≤ (1 / (2 * c_min) + 1 / c_min) / (u ^ 2 + c_min ^ 2) := by
        have htri := norm_sub_le (1 / (2 * (c : ℂ) * D0)) ((c : ℂ) / D0 ^ 2)
        have ha : ‖1 / (2 * (c : ℂ) * D0)‖ ≤ (1 / (2 * c_min)) / (u ^ 2 + c_min ^ 2) := by
          rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hc, hD0_norm]
          have hden : 2 * c_min * (u ^ 2 + c_min ^ 2) ≤ 2 * c * (u ^ 2 + c ^ 2) := by
            have := mul_le_mul hc_lo huc_ge hucm_pos.le hc.le; linarith
          calc
            1 / (2 * c * (u ^ 2 + c ^ 2)) ≤ 1 / (2 * c_min * (u ^ 2 + c_min ^ 2)) :=
              div_le_div_of_nonneg_left zero_le_one (by positivity) hden
            _ = (1 / (2 * c_min)) / (u ^ 2 + c_min ^ 2) := by field_simp [hc_min.ne', hucm_pos.ne']
        have hb : ‖(c : ℂ) / D0 ^ 2‖ ≤ (1 / c_min) / (u ^ 2 + c_min ^ 2) := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, norm_pow, hD0_norm]
          have hden : c * c_min * (u ^ 2 + c_min ^ 2) ≤ (u ^ 2 + c ^ 2) ^ 2 := by
            have h1 : c * c_min ≤ c ^ 2 := by nlinarith
            have h2 : c * c_min ≤ u ^ 2 + c ^ 2 := by linarith
            calc
              c * c_min * (u ^ 2 + c_min ^ 2) ≤ (u ^ 2 + c ^ 2) * (u ^ 2 + c ^ 2) :=
                mul_le_mul h2 huc_ge hucm_pos.le huc_pos.le
              _ = (u ^ 2 + c ^ 2) ^ 2 := (sq _).symm
          calc
            c / (u ^ 2 + c ^ 2) ^ 2 ≤ c / (c * c_min * (u ^ 2 + c_min ^ 2)) :=
              div_le_div_of_nonneg_left hc.le (by positivity) hden
            _ = (1 / c_min) / (u ^ 2 + c_min ^ 2) := by field_simp [hc.ne', hc_min.ne', hucm_pos.ne']
        have hadd_eq : (1 / (2 * c_min)) / (u ^ 2 + c_min ^ 2) + (1 / c_min) / (u ^ 2 + c_min ^ 2) =
            (1 / (2 * c_min) + 1 / c_min) / (u ^ 2 + c_min ^ 2) := by ring
        linarith
      have hmul := mul_le_mul hsinh_rem hfac (norm_nonneg _) (by positivity)
      have heq : 32 * ‖z‖ ^ 4 * ((1 / (2 * c_min) + 1 / c_min) / (u ^ 2 + c_min ^ 2)) =
          (32 * (1 / (2 * c_min) + 1 / c_min)) * ‖z‖ ^ 4 / (u ^ 2 + c_min ^ 2) := by ring
      linarith
    have htri_all := norm_add_le
      ((-(L - (c : ℂ)) ^ 2 / (2 * (c : ℂ))) / Dw +
        ((c : ℂ) + w / (2 * (c : ℂ))) * (w ^ 2 / (D0 ^ 2 * Dw)) -
        w ^ 2 / (2 * (c : ℂ) * D0 ^ 2))
      ((w - 4 * z ^ 2) * (1 / (2 * (c : ℂ) * D0) - (c : ℂ) / D0 ^ 2))
    have htri_a := norm_sub_le
      ((-(L - (c : ℂ)) ^ 2 / (2 * (c : ℂ))) / Dw +
        ((c : ℂ) + w / (2 * (c : ℂ))) * (w ^ 2 / (D0 ^ 2 * Dw)))
      (w ^ 2 / (2 * (c : ℂ) * D0 ^ 2))
    have htri_b := norm_add_le
      ((-(L - (c : ℂ)) ^ 2 / (2 * (c : ℂ))) / Dw)
      (((c : ℂ) + w / (2 * (c : ℂ))) * (w ^ 2 / (D0 ^ 2 * Dw)))
    have hsum_eq : (256 / c_min ^ 3) * ‖z‖ ^ 4 / (u ^ 2 + c_min ^ 2) +
        (1024 / c_min ^ 3) * ‖z‖ ^ 4 / (u ^ 2 + c_min ^ 2) +
        (128 / c_min ^ 3) * ‖z‖ ^ 4 / (u ^ 2 + c_min ^ 2) +
        (32 * (1 / (2 * c_min) + 1 / c_min)) * ‖z‖ ^ 4 / (u ^ 2 + c_min ^ 2) =
        (K_bd * ‖z‖ ^ 4) / (u ^ 2 + c_min ^ 2) := by
      unfold K_bd; ring
    linarith
  -- Integrate `hpt` over `u ∈ Ioi 0` using `∫_0^∞ 1/(u^2 + c_min^2) du = π / (2 c_min)`!
  have hint_dom : IntegrableOn (fun u : ℝ => (u ^ 2 + c_min ^ 2)⁻¹) (Set.Ioi 0) volume := by
    have h : Integrable (fun u : ℝ => (1 + (u / c_min) ^ 2)⁻¹ * (c_min ^ 2)⁻¹) volume :=
      (integrable_inv_one_add_sq.comp_div hc_min.ne').mul_const _
    refine h.integrableOn.congr_fun (fun u _ => ?_) measurableSet_Ioi
    field_simp [hc_min.ne']; ring
  have hint_dom_val : ∫ u in Set.Ioi (0 : ℝ), (u ^ 2 + c_min ^ 2)⁻¹ = Real.pi / (2 * c_min) := by
    rw [integral_Ioi_cot_subst hc_min]
    have hcongr : ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (c_min / Real.sin θ ^ 2) * ((c_min * (Real.cos θ / Real.sin θ)) ^ 2 + c_min ^ 2)⁻¹ =
        ∫ _ in (0 : ℝ)..(Real.pi / 2), c_min⁻¹ := by
      rw [intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le (by positivity),
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
      have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
      have hsum : (c_min * (Real.cos θ / Real.sin θ)) ^ 2 + c_min ^ 2 = c_min ^ 2 / Real.sin θ ^ 2 := by
        field_simp [hs.ne', hc_min.ne']; linarith [Real.cos_sq_add_sin_sq θ]
      rw [hsum]; field_simp [hs.ne', hc_min.ne']
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    field_simp [hc_min.ne']
  -- Integrability of the three pieces in `FsDeriv s z - (s + 3 a(s) z^2)`
  have hfw_c : Continuous (fun u : ℝ => (fWeight c u : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_fWeight hc)
  have hint_L : IntegrableOn (fun u : ℝ => (L * (fWeight c u : ℂ)) / ((u : ℂ) ^ 2 + ((c : ℂ) ^ 2 + w)))
      (Set.Ioi 0) volume := by
    refine (hint_dom.const_mul (2 * ‖L‖)).mono' ?_ ?_
    · have hcont : ContinuousOn (fun u : ℝ => (L * (fWeight c u : ℂ)) / ((u : ℂ) ^ 2 + ((c : ℂ) ^ 2 + w))) (Set.Ioi 0) :=
        continuousOn_fWeight_div hc L ((c : ℂ) ^ 2 + w) fun u _ h0 => by
          have h := hden_ge u; rw [h0, norm_zero] at h; linarith [show 0 < (u ^ 2 + c ^ 2) / 2 by positivity]
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fWeight_nonneg _ _)]
      have hden : (u ^ 2 + c_min ^ 2) / 2 ≤ ‖(u : ℂ) ^ 2 + ((c : ℂ) ^ 2 + w)‖ :=
        le_trans (by nlinarith) (hden_ge u)
      calc
        ‖L‖ * fWeight c u / ‖(u : ℂ) ^ 2 + ((c : ℂ) ^ 2 + w)‖
            ≤ ‖L‖ / ((u ^ 2 + c_min ^ 2) / 2) :=
              div_le_div₀ (norm_nonneg L) (mul_le_of_le_one_right (norm_nonneg L) (fWeight_le_one _ _))
                (by positivity) hden
        _ = (2 * ‖L‖) * (u ^ 2 + c_min ^ 2)⁻¹ := by field_simp [(by positivity : u ^ 2 + c_min ^ 2 ≠ 0)]
  have hint_0 : IntegrableOn (fun u : ℝ => (c : ℂ) * (fWeight c u : ℂ) / ((u : ℂ) ^ 2 + (c : ℂ) ^ 2))
      (Set.Ioi 0) volume := by
    refine (hint_dom.const_mul c).mono' ?_ ?_
    · have hcont : ContinuousOn (fun u : ℝ => (c : ℂ) * (fWeight c u : ℂ) / ((u : ℂ) ^ 2 + (c : ℂ) ^ 2)) (Set.Ioi 0) :=
        continuousOn_fWeight_div hc (c : ℂ) ((c : ℂ) ^ 2) fun u _ h0 => by
          have : ((u : ℂ) ^ 2 + (c : ℂ) ^ 2) = ((u ^ 2 + c ^ 2 : ℝ) : ℂ) := by push_cast; rfl
          rw [this, Complex.ofReal_eq_zero] at h0; nlinarith [sq_pos_of_pos hc, sq_nonneg u]
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      have hreal : (u : ℂ) ^ 2 + (c : ℂ) ^ 2 = ((u ^ 2 + c ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hreal, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hc,
        abs_of_nonneg (fWeight_nonneg _ _), abs_of_pos (by positivity)]
      calc
        c * fWeight c u / (u ^ 2 + c ^ 2) ≤ c / (u ^ 2 + c_min ^ 2) :=
          div_le_div₀ hc.le (mul_le_of_le_one_right hc.le (fWeight_le_one _ _)) (by positivity) (by nlinarith)
        _ = c * (u ^ 2 + c_min ^ 2)⁻¹ := by rw [div_eq_mul_inv]
  have hint_1 : IntegrableOn (fun u : ℝ =>
      4 * z ^ 2 * ((1 / (2 * (c : ℂ) * ((u : ℂ) ^ 2 + (c : ℂ) ^ 2)) -
        (c : ℂ) / ((u : ℂ) ^ 2 + (c : ℂ) ^ 2) ^ 2) * (fWeight c u : ℂ))) (Set.Ioi 0) volume := by
    refine (hint_dom.const_mul (4 * ‖z‖ ^ 2 * (1 / (2 * c_min) + 1 / c_min))).mono' ?_ ?_
    · exact (continuousOn_fWeight_quad hc (4 * z ^ 2)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      have hreal : (u : ℂ) ^ 2 + (c : ℂ) ^ 2 = ((u ^ 2 + c ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (fWeight_nonneg _ _)]
      have htri := norm_sub_le (1 / (2 * (c : ℂ) * ((u : ℂ) ^ 2 + (c : ℂ) ^ 2)))
        ((c : ℂ) / ((u : ℂ) ^ 2 + (c : ℂ) ^ 2) ^ 2)
      have ha : ‖1 / (2 * (c : ℂ) * ((u : ℂ) ^ 2 + (c : ℂ) ^ 2))‖ ≤ (1 / (2 * c_min)) / (u ^ 2 + c_min ^ 2) := by
        rw [hreal, norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hc, abs_of_pos (by positivity)]
        have hden : 2 * c_min * (u ^ 2 + c_min ^ 2) ≤ 2 * c * (u ^ 2 + c ^ 2) := by
          have := mul_le_mul hc_lo (by nlinarith : u ^ 2 + c_min ^ 2 ≤ u ^ 2 + c ^ 2) (by positivity) hc.le; linarith
        calc
          1 / (2 * c * (u ^ 2 + c ^ 2)) ≤ 1 / (2 * c_min * (u ^ 2 + c_min ^ 2)) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) hden
          _ = (1 / (2 * c_min)) / (u ^ 2 + c_min ^ 2) := by field_simp [hc_min.ne', (by positivity : u ^ 2 + c_min ^ 2 ≠ 0)]
      have hb : ‖(c : ℂ) / ((u : ℂ) ^ 2 + (c : ℂ) ^ 2) ^ 2‖ ≤ (1 / c_min) / (u ^ 2 + c_min ^ 2) := by
        rw [hreal, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by positivity)]
        have hden : c * c_min * (u ^ 2 + c_min ^ 2) ≤ (u ^ 2 + c ^ 2) ^ 2 := by
          have h1 : c * c_min ≤ u ^ 2 + c ^ 2 := by nlinarith [sq_nonneg u]
          calc
            c * c_min * (u ^ 2 + c_min ^ 2) ≤ (u ^ 2 + c ^ 2) * (u ^ 2 + c ^ 2) :=
              mul_le_mul h1 (by nlinarith) (by positivity) (by positivity)
            _ = (u ^ 2 + c ^ 2) ^ 2 := (sq _).symm
        calc
          c / (u ^ 2 + c ^ 2) ^ 2 ≤ c / (c * c_min * (u ^ 2 + c_min ^ 2)) :=
            div_le_div_of_nonneg_left hc.le (by positivity) hden
          _ = (1 / c_min) / (u ^ 2 + c_min ^ 2) := by field_simp [hc.ne', hc_min.ne', (by positivity : u ^ 2 + c_min ^ 2 ≠ 0)]
      have hadd_eq : (1 / (2 * c_min)) / (u ^ 2 + c_min ^ 2) + (1 / c_min) / (u ^ 2 + c_min ^ 2) =
          (1 / (2 * c_min) + 1 / c_min) / (u ^ 2 + c_min ^ 2) := by ring
      have hbd1 : ‖1 / (2 * (c : ℂ) * ((u : ℂ) ^ 2 + (c : ℂ) ^ 2)) -
          (c : ℂ) / ((u : ℂ) ^ 2 + (c : ℂ) ^ 2) ^ 2‖ * fWeight c u ≤
          (1 / (2 * c_min) + 1 / c_min) / (u ^ 2 + c_min ^ 2) :=
        le_trans (mul_le_of_le_one_right (norm_nonneg _) (fWeight_le_one _ _)) (by linarith [htri, ha, hb, hadd_eq])
      have hmul := mul_le_mul_of_nonneg_left hbd1 (by positivity : 0 ≤ 4 * ‖z‖ ^ 2)
      simpa [div_eq_mul_inv, mul_assoc] using hmul
  -- Combine integrals
  have hdiff_int : FsDeriv s z - ((s : ℂ) + (3 * cubicCurvature s : ℂ) * z ^ 2) =
      (2 / (Real.pi : ℂ)) * ∫ u in Set.Ioi (0 : ℝ),
        ((L * (fWeight c u : ℂ)) / ((u : ℂ) ^ 2 + ((c : ℂ) ^ 2 + w)) -
          ((c : ℂ) * (fWeight c u : ℂ) / ((u : ℂ) ^ 2 + (c : ℂ) ^ 2) +
            4 * z ^ 2 * ((1 / (2 * (c : ℂ) * ((u : ℂ) ^ 2 + (c : ℂ) ^ 2)) -
              (c : ℂ) / ((u : ℂ) ^ 2 + (c : ℂ) ^ 2) ^ 2) * (fWeight c u : ℂ)))) := by
    have hsub_int := integral_sub hint_L (hint_0.add hint_1)
    have hadd_int := integral_add hint_0 hint_1
    dsimp only [Pi.add_apply] at hsub_int
    rw [hsub_int, hadd_int, mul_sub, mul_add]
    have hs_eq : (2 / (Real.pi : ℂ)) * ∫ u in Set.Ioi (0 : ℝ),
        (c : ℂ) * (fWeight c u : ℂ) / ((u : ℂ) ^ 2 + (c : ℂ) ^ 2) = (s : ℂ) := by
      have hre_int : ∫ u in Set.Ioi (0 : ℝ), (c : ℂ) * (fWeight c u : ℂ) / ((u : ℂ) ^ 2 + (c : ℂ) ^ 2) =
          ((∫ u in Set.Ioi (0 : ℝ), c * fWeight c u / (u ^ 2 + c ^ 2) : ℝ) : ℂ) := by
        have hfn : (fun u : ℝ => (c : ℂ) * (fWeight c u : ℂ) / ((u : ℂ) ^ 2 + (c : ℂ) ^ 2)) =
            fun u : ℝ => ((c * fWeight c u / (u ^ 2 + c ^ 2) : ℝ) : ℂ) := by ext u; push_cast; rfl
        rw [hfn]; exact integral_ofReal
      rw [hre_int, show (2 / (Real.pi : ℂ)) * ((∫ u in Set.Ioi (0 : ℝ), c * fWeight c u / (u ^ 2 + c ^ 2) : ℝ) : ℂ) =
          (((2 / Real.pi) * ∫ u in Set.Ioi (0 : ℝ), c * fWeight c u / (u ^ 2 + c ^ 2) : ℝ) : ℂ) by push_cast; rfl]
      exact_mod_cast integral_moment0_eq_s hs0 hs1
    have ha_eq : (2 / (Real.pi : ℂ)) * ∫ u in Set.Ioi (0 : ℝ),
        4 * z ^ 2 * ((1 / (2 * (c : ℂ) * ((u : ℂ) ^ 2 + (c : ℂ) ^ 2)) -
          (c : ℂ) / ((u : ℂ) ^ 2 + (c : ℂ) ^ 2) ^ 2) * (fWeight c u : ℂ)) =
        (3 * cubicCurvature s : ℂ) * z ^ 2 := by
      rw [integral_const_mul]
      have hre_int : ∫ u in Set.Ioi (0 : ℝ),
          (1 / (2 * (c : ℂ) * ((u : ℂ) ^ 2 + (c : ℂ) ^ 2)) -
            (c : ℂ) / ((u : ℂ) ^ 2 + (c : ℂ) ^ 2) ^ 2) * (fWeight c u : ℂ) =
          ((∫ u in Set.Ioi (0 : ℝ),
            (1 / (2 * c * (u ^ 2 + c ^ 2)) - c / (u ^ 2 + c ^ 2) ^ 2) * fWeight c u : ℝ) : ℂ) := by
        have hfn : (fun u : ℝ =>
            (1 / (2 * (c : ℂ) * ((u : ℂ) ^ 2 + (c : ℂ) ^ 2)) -
              (c : ℂ) / ((u : ℂ) ^ 2 + (c : ℂ) ^ 2) ^ 2) * (fWeight c u : ℂ)) =
            fun u : ℝ =>
              (((1 / (2 * c * (u ^ 2 + c ^ 2)) - c / (u ^ 2 + c ^ 2) ^ 2) * fWeight c u : ℝ) : ℂ) := by
          ext u; push_cast; rfl
        rw [hfn]; exact integral_ofReal
      rw [hre_int]
      have hmul_eq : (2 / (Real.pi : ℂ)) * (4 * z ^ 2 *
          ((∫ u in Set.Ioi (0 : ℝ),
            (1 / (2 * c * (u ^ 2 + c ^ 2)) - c / (u ^ 2 + c ^ 2) ^ 2) * fWeight c u : ℝ) : ℂ)) =
          ((4 * ((2 / Real.pi) * ∫ u in Set.Ioi (0 : ℝ),
            (1 / (2 * c * (u ^ 2 + c ^ 2)) - c / (u ^ 2 + c ^ 2) ^ 2) * fWeight c u) : ℝ) : ℂ) * z ^ 2 := by
        push_cast; ring
      rw [hmul_eq, h1_eq]
      push_cast; ring
    rw [hs_eq, ha_eq]
    rfl
  rw [hdiff_int, norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hint_le : ‖∫ u in Set.Ioi (0 : ℝ),
      ((L * (fWeight c u : ℂ)) / ((u : ℂ) ^ 2 + ((c : ℂ) ^ 2 + w)) -
        ((c : ℂ) * (fWeight c u : ℂ) / ((u : ℂ) ^ 2 + (c : ℂ) ^ 2) +
          4 * z ^ 2 * ((1 / (2 * (c : ℂ) * ((u : ℂ) ^ 2 + (c : ℂ) ^ 2)) -
            (c : ℂ) / ((u : ℂ) ^ 2 + (c : ℂ) ^ 2) ^ 2) * (fWeight c u : ℂ))))‖ ≤
      (K_bd * ‖z‖ ^ 4) * (Real.pi / (2 * c_min)) := by
    calc
      ‖∫ u in Set.Ioi (0 : ℝ), _‖
          ≤ ∫ u in Set.Ioi (0 : ℝ), ‖(L * (fWeight c u : ℂ)) / ((u : ℂ) ^ 2 + ((c : ℂ) ^ 2 + w)) -
              ((c : ℂ) * (fWeight c u : ℂ) / ((u : ℂ) ^ 2 + (c : ℂ) ^ 2) +
                4 * z ^ 2 * ((1 / (2 * (c : ℂ) * ((u : ℂ) ^ 2 + (c : ℂ) ^ 2)) -
                  (c : ℂ) / ((u : ℂ) ^ 2 + (c : ℂ) ^ 2) ^ 2) * (fWeight c u : ℂ)))‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ u in Set.Ioi (0 : ℝ), (K_bd * ‖z‖ ^ 4) * (u ^ 2 + c_min ^ 2)⁻¹ := by
            apply setIntegral_mono_on (hint_L.sub (hint_0.add hint_1)).norm
              (hint_dom.const_mul _) measurableSet_Ioi
            intro u hu
            simpa [div_eq_mul_inv] using hpt u hu
      _ = (K_bd * ‖z‖ ^ 4) * (Real.pi / (2 * c_min)) := by
            rw [integral_const_mul, hint_dom_val]
  calc
    (2 / Real.pi) * ‖∫ u in Set.Ioi (0 : ℝ), _‖
        ≤ (2 / Real.pi) * ((K_bd * ‖z‖ ^ 4) * (Real.pi / (2 * c_min))) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = C_R * ‖z‖ ^ 4 := by unfold C_R; ring

set_option maxHeartbeats 800000 in
/-- **Theorem 2(b) (Uniform Cubic Remainder Bound):**
Holomorphicity of `FsDerivC c` on `‖z‖ < ρ` when `ρ ≤ min (1/2) (c/8)`. -/
lemma hasDerivAt_FsDerivC {c : ℝ} (hc : 0 < c) {ρ : ℝ} (_hρ : 0 < ρ)
    (hρ_half : ρ ≤ min (1 / 2) (c / 8)) {z : ℂ} (hz : ‖z‖ < ρ) :
    DifferentiableAt ℂ (FsDerivC c) z := by
  let r : ℝ := (ρ - ‖z‖) / 2
  have hr_def : r = (ρ - ‖z‖) / 2 := rfl
  have hr : 0 < r := by linarith
  have hball_sub : ∀ ζ ∈ Metric.ball z r, ‖ζ‖ ≤ ρ := by
    intro ζ hζ
    rw [Metric.mem_ball, dist_eq_norm] at hζ
    have := norm_le_norm_sub_add ζ z
    linarith
  have hre_pos : ∀ ζ ∈ Metric.ball z r, (3 / 4 : ℝ) * c ^ 2 ≤ ((c : ℂ) ^ 2 + Complex.sinh (2 * ζ) ^ 2).re := by
    intro ζ hζ
    have hζ_le : ‖ζ‖ ≤ ρ := hball_sub ζ hζ
    have hζ_half : ‖ζ‖ ≤ 1 / 2 := le_trans hζ_le (le_trans hρ_half (min_le_left _ _))
    have hζ_c : ‖ζ‖ ≤ c / 8 := le_trans hζ_le (le_trans hρ_half (min_le_right _ _))
    have hsinh := (norm_sinh_two_le hζ_half).1
    have hw : ‖Complex.sinh (2 * ζ) ^ 2‖ ≤ c ^ 2 / 4 := by
      rw [norm_pow]; nlinarith [norm_nonneg ζ, norm_nonneg (Complex.sinh (2 * ζ))]
    have h1 := (abs_le.mp (Complex.abs_re_le_norm (Complex.sinh (2 * ζ) ^ 2))).1
    rw [Complex.add_re, show ((c : ℂ) ^ 2).re = c ^ 2 by simp [sq]]
    linarith
  let F : ℂ → ℝ → ℂ := fun ζ u =>
    (Lc c ζ * (fWeight c u : ℂ)) / ((u : ℂ) ^ 2 + ((c : ℂ) ^ 2 + Complex.sinh (2 * ζ) ^ 2))
  let F' : ℂ → ℝ → ℂ := fun ζ u =>
    let g := (c : ℂ) ^ 2 + Complex.sinh (2 * ζ) ^ 2
    let g' := 4 * Complex.sinh (2 * ζ) * Complex.cosh (2 * ζ)
    let L := Lc c ζ
    let D := (u : ℂ) ^ 2 + g
    ((1 / (2 * L) * g') * D - L * g') * (fWeight c u : ℂ) / D ^ 2
  have hF_deriv : ∀ u : ℝ, ∀ ζ ∈ Metric.ball z r, HasDerivAt (fun ξ => F ξ u) (F' ζ u) ζ := by
    intro u ζ hζ
    have hre := hre_pos ζ hζ
    have hre_strict : 0 < ((c : ℂ) ^ 2 + Complex.sinh (2 * ζ) ^ 2).re := by nlinarith [sq_pos_of_pos hc]
    have hslit : (c : ℂ) ^ 2 + Complex.sinh (2 * ζ) ^ 2 ∈ Complex.slitPlane := Or.inl hre_strict
    have hg : HasDerivAt (fun ξ => (c : ℂ) ^ 2 + Complex.sinh (2 * ξ) ^ 2)
        (4 * Complex.sinh (2 * ζ) * Complex.cosh (2 * ζ)) ζ := by
      have h1 : HasDerivAt (fun ξ => 2 * ξ) 2 ζ := by simpa using (hasDerivAt_id ζ).const_mul (2 : ℂ)
      have h2 : HasDerivAt (fun ξ => Complex.sinh (2 * ξ)) (Complex.cosh (2 * ζ) * 2) ζ :=
        (Complex.hasDerivAt_sinh (2 * ζ)).comp ζ h1
      have h3 := (h2.pow 2).const_add ((c : ℂ) ^ 2)
      convert h3 using 1; ring
    have hL : HasDerivAt (Lc c) (1 / (2 * Lc c ζ) * (4 * Complex.sinh (2 * ζ) * Complex.cosh (2 * ζ))) ζ := by
      unfold Lc
      have hcp := hg.cpow_const hslit (c := (1 / 2 : ℂ))
      convert hcp using 1
      have hζ_le : ‖ζ‖ ≤ ρ := hball_sub ζ hζ
      have hsinh := (norm_sinh_two_le (le_trans hζ_le (le_trans hρ_half (min_le_left _ _)))).1
      have hw : ‖Complex.sinh (2 * ζ) ^ 2‖ ≤ c ^ 2 / 4 := by
        rw [norm_pow]
        have := le_trans hζ_le (le_trans hρ_half (min_le_right _ _))
        nlinarith [norm_nonneg ζ, norm_nonneg (Complex.sinh (2 * ζ))]
      obtain ⟨hLsq, hLre, _, _⟩ := cpow_half_bounds hc hw
      have hLne : ((c : ℂ) ^ 2 + Complex.sinh (2 * ζ) ^ 2) ^ (1 / 2 : ℂ) ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this; linarith
      have hpow_neg : ((c : ℂ) ^ 2 + Complex.sinh (2 * ζ) ^ 2) ^ ((1 / 2 : ℂ) - 1) =
          (((c : ℂ) ^ 2 + Complex.sinh (2 * ζ) ^ 2) ^ (1 / 2 : ℂ))⁻¹ := by
        rw [show (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) by norm_num, Complex.cpow_neg]
      rw [hpow_neg]
      field_simp [hLne]
    have hDne : (u : ℂ) ^ 2 + ((c : ℂ) ^ 2 + Complex.sinh (2 * ζ) ^ 2) ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      have hre_u : ((u : ℂ) ^ 2 + ((c : ℂ) ^ 2 + Complex.sinh (2 * ζ) ^ 2)).re =
          u ^ 2 + ((c : ℂ) ^ 2 + Complex.sinh (2 * ζ) ^ 2).re := by simp [sq, Complex.mul_re]
      rw [hre_u] at this
      simp only [Complex.zero_re] at this
      nlinarith [sq_nonneg u, sq_pos_of_pos hc]
    have hD : HasDerivAt (fun ξ => (u : ℂ) ^ 2 + ((c : ℂ) ^ 2 + Complex.sinh (2 * ξ) ^ 2))
        (4 * Complex.sinh (2 * ζ) * Complex.cosh (2 * ζ)) ζ := hg.const_add ((u : ℂ) ^ 2)
    have hdiv := (hL.mul_const (fWeight c u : ℂ)).div hD hDne
    convert hdiv using 1
    dsimp only [F']
    ring
  have hM_bound : ∃ M > 0, ∀ u : ℝ, ∀ ζ ∈ Metric.ball z r,
      ‖F' ζ u‖ ≤ M * (u ^ 2 + c ^ 2)⁻¹ := by
    refine ⟨(64 / c + 256 * c) / c ^ 2 + 128 / c, by positivity, fun u ζ hζ => ?_⟩
    have hζ_le : ‖ζ‖ ≤ ρ := hball_sub ζ hζ
    have hζ_half : ‖ζ‖ ≤ 1 / 2 := le_trans hζ_le (le_trans hρ_half (min_le_left _ _))
    have hζ_c : ‖ζ‖ ≤ c / 8 := le_trans hζ_le (le_trans hρ_half (min_le_right _ _))
    have hsinh := (norm_sinh_two_le hζ_half).1
    have hsinh2 : ‖Complex.sinh (2 * ζ)‖ ≤ 2 := by linarith
    have hcosh4 : ‖Complex.cosh (2 * ζ)‖ ≤ 4 := by
      rw [Complex.cosh, norm_div, Complex.norm_ofNat]
      have h2ζ : ‖2 * ζ‖ ≤ 1 := by rw [norm_mul, Complex.norm_ofNat]; linarith
      have he1 : ‖Complex.exp (2 * ζ)‖ ≤ Real.exp 1 := by
        rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (le_trans (Complex.re_le_norm _) h2ζ)
      have he2 : ‖Complex.exp (-(2 * ζ))‖ ≤ Real.exp 1 := by
        rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (le_trans (Complex.re_le_norm _) (by simpa using h2ζ))
      have hexp1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      linarith [norm_add_le (Complex.exp (2 * ζ)) (Complex.exp (-(2 * ζ)))]
    have hg'_le : ‖4 * Complex.sinh (2 * ζ) * Complex.cosh (2 * ζ)‖ ≤ 32 := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      have := mul_le_mul hsinh2 hcosh4 (norm_nonneg _) (by norm_num)
      linarith
    have hw : ‖Complex.sinh (2 * ζ) ^ 2‖ ≤ c ^ 2 / 4 := by
      rw [norm_pow]; nlinarith [norm_nonneg ζ, norm_nonneg (Complex.sinh (2 * ζ))]
    obtain ⟨hLsq, hLre, _, hLsub⟩ := cpow_half_bounds hc hw
    have hL_ge : c / 2 ≤ ‖Lc c ζ‖ := le_trans hLre (Complex.re_le_norm _)
    have hL_le : ‖Lc c ζ‖ ≤ 2 * c := by
      have h1 := norm_le_norm_sub_add (Lc c ζ) (c : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc] at h1
      have h2 : ‖Complex.sinh (2 * ζ) ^ 2‖ / c ≤ c / 4 := by rw [div_le_iff₀ hc]; linarith
      have hLsub' : ‖Lc c ζ - (c : ℂ)‖ ≤ ‖Complex.sinh (2 * ζ) ^ 2‖ / c := hLsub
      linarith
    have hD_ge : (u ^ 2 + c ^ 2) / 2 ≤ ‖(u : ℂ) ^ 2 + ((c : ℂ) ^ 2 + Complex.sinh (2 * ζ) ^ 2)‖ := by
      have hre := hre_pos ζ hζ
      have hre_u : (u ^ 2 + c ^ 2) / 2 ≤ ((u : ℂ) ^ 2 + ((c : ℂ) ^ 2 + Complex.sinh (2 * ζ) ^ 2)).re := by
        have : ((u : ℂ) ^ 2 + ((c : ℂ) ^ 2 + Complex.sinh (2 * ζ) ^ 2)).re =
            u ^ 2 + ((c : ℂ) ^ 2 + Complex.sinh (2 * ζ) ^ 2).re := by simp [sq, Complex.mul_re]
        rw [this]; nlinarith [sq_nonneg u, sq_nonneg c]
      exact le_trans hre_u (Complex.re_le_norm _)
    have hD_ne : (u : ℂ) ^ 2 + ((c : ℂ) ^ 2 + Complex.sinh (2 * ζ) ^ 2) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hD_ge; linarith [show 0 < (u ^ 2 + c ^ 2) / 2 by positivity]
    dsimp only [F']
    let g' := 4 * Complex.sinh (2 * ζ) * Complex.cosh (2 * ζ)
    let L := Lc c ζ
    let D := (u : ℂ) ^ 2 + ((c : ℂ) ^ 2 + Complex.sinh (2 * ζ) ^ 2)
    have hsplit : ((1 / (2 * L) * g') * D - L * g') * (fWeight c u : ℂ) / D ^ 2 =
        ((1 / (2 * L) * g') / D - (L * g') / D ^ 2) * (fWeight c u : ℂ) := by
      field_simp [hD_ne]
    rw [hsplit, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fWeight_nonneg _ _)]
    refine le_trans (mul_le_of_le_one_right (norm_nonneg _) (fWeight_le_one _ _)) ?_
    have htri := norm_sub_le ((1 / (2 * L) * g') / D) ((L * g') / D ^ 2)
    have hg'_le' : ‖g'‖ ≤ 32 := hg'_le
    have ha : ‖(1 / (2 * L) * g') / D‖ ≤ (64 / c) * (u ^ 2 + c ^ 2)⁻¹ := by
      rw [norm_div, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat]
      have h1 : 1 / (2 * ‖L‖) ≤ 1 / c := div_le_div_of_nonneg_left zero_le_one hc (by linarith [hL_ge])
      have hnum : 1 / (2 * ‖L‖) * ‖g'‖ ≤ 32 / c := by
        have hmul := mul_le_mul h1 hg'_le' (norm_nonneg _) (by positivity)
        have hrew : 1 / c * 32 = 32 / c := by ring
        linarith
      calc
        1 / (2 * ‖L‖) * ‖g'‖ / ‖D‖ ≤ (32 / c) / ((u ^ 2 + c ^ 2) / 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) hD_ge
        _ = (64 / c) * (u ^ 2 + c ^ 2)⁻¹ := by field_simp [hc.ne', (by positivity : u ^ 2 + c ^ 2 ≠ 0)]; ring
    have hb : ‖(L * g') / D ^ 2‖ ≤ (256 * c / c ^ 2) * (u ^ 2 + c ^ 2)⁻¹ := by
      rw [norm_div, norm_mul, norm_pow]
      have hnum : ‖L‖ * ‖g'‖ ≤ 64 * c := by
        have := mul_le_mul hL_le hg'_le' (norm_nonneg _) (by positivity); linarith
      have hden : c ^ 2 * (u ^ 2 + c ^ 2) / 4 ≤ ‖D‖ ^ 2 := by
        have h1 : c ^ 2 / 2 ≤ (u ^ 2 + c ^ 2) / 2 := by nlinarith [sq_nonneg u]
        have h2 : (c ^ 2 / 2) * ((u ^ 2 + c ^ 2) / 2) ≤ ‖D‖ * ‖D‖ :=
          mul_le_mul (le_trans h1 hD_ge) hD_ge (by positivity) (norm_nonneg _)
        linarith [sq ‖D‖]
      calc
        ‖L‖ * ‖g'‖ / ‖D‖ ^ 2 ≤ (64 * c) / (c ^ 2 * (u ^ 2 + c ^ 2) / 4) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = (256 * c / c ^ 2) * (u ^ 2 + c ^ 2)⁻¹ := by
          field_simp [hc.ne', (by positivity : u ^ 2 + c ^ 2 ≠ 0)]; ring
    have huc_pos : 0 < (u ^ 2 + c ^ 2)⁻¹ := by positivity
    have hcoeff : 64 / c + 256 * c / c ^ 2 ≤ (64 / c + 256 * c) / c ^ 2 + 128 / c := by
      have h0 : 0 ≤ 64 / c ^ 3 := by positivity
      have h0' : 0 ≤ 64 / c := by positivity
      have h1 : (64 / c + 256 * c) / c ^ 2 = 64 / c ^ 3 + 256 * c / c ^ 2 := by field_simp [hc.ne']
      have h2 : 128 / c = 64 / c + 64 / c := by ring
      linarith
    nlinarith
  obtain ⟨M, hM, hF'_bd⟩ := hM_bound
  have hfw_c : Continuous (fun u : ℝ => (fWeight c u : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_fWeight hc)
  have hint_dom : IntegrableOn (fun u : ℝ => M * (u ^ 2 + c ^ 2)⁻¹) (Set.Ioi 0) volume := by
    have h : Integrable (fun u : ℝ => M * ((1 + (u / c) ^ 2)⁻¹ * (c ^ 2)⁻¹)) volume :=
      ((integrable_inv_one_add_sq.comp_div hc.ne').mul_const _).const_mul M
    refine h.integrableOn.congr_fun (fun u _ => ?_) measurableSet_Ioi
    field_simp [hc.ne']; ring
  have hcont_den : ∀ ζ ∈ Metric.ball z r,
      ContinuousOn (fun u : ℝ => (u : ℂ) ^ 2 + ((c : ℂ) ^ 2 + Complex.sinh (2 * ζ) ^ 2)) (Set.Ioi 0) := fun ζ _ =>
    ((Complex.continuous_ofReal.pow 2).add continuous_const).continuousOn
  have hden_ne : ∀ ζ ∈ Metric.ball z r, ∀ u : ℝ,
      (u : ℂ) ^ 2 + ((c : ℂ) ^ 2 + Complex.sinh (2 * ζ) ^ 2) ≠ 0 := by
    intro ζ hζ u h0
    have hre := hre_pos ζ hζ
    have hre_u := congrArg Complex.re h0
    simp only [Complex.zero_re, Complex.add_re, sq, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero] at hre_u hre
    nlinarith [sq_nonneg u, sq_pos_of_pos hc]
  have hint_z : IntegrableOn (F z) (Set.Ioi 0) volume := by
    refine (hint_dom.const_mul (2 * ‖Lc c z‖ / M)).mono' ?_ ?_
    · have hcont : ContinuousOn (F z) (Set.Ioi 0) :=
        continuousOn_fWeight_div hc (Lc c z) ((c : ℂ) ^ 2 + Complex.sinh (2 * z) ^ 2)
          fun u _ => hden_ne z (Metric.mem_ball_self hr) u
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      dsimp only [F]
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fWeight_nonneg _ _)]
      have hD_ge : (u ^ 2 + c ^ 2) / 2 ≤ ‖(u : ℂ) ^ 2 + ((c : ℂ) ^ 2 + Complex.sinh (2 * z) ^ 2)‖ := by
        have hre := hre_pos z (Metric.mem_ball_self hr)
        have hre_u : (u ^ 2 + c ^ 2) / 2 ≤ ((u : ℂ) ^ 2 + ((c : ℂ) ^ 2 + Complex.sinh (2 * z) ^ 2)).re := by
          have : ((u : ℂ) ^ 2 + ((c : ℂ) ^ 2 + Complex.sinh (2 * z) ^ 2)).re =
              u ^ 2 + ((c : ℂ) ^ 2 + Complex.sinh (2 * z) ^ 2).re := by simp [sq, Complex.mul_re]
          rw [this]; nlinarith [sq_nonneg u, sq_nonneg c]
        exact le_trans hre_u (Complex.re_le_norm _)
      calc
        ‖Lc c z‖ * fWeight c u / ‖(u : ℂ) ^ 2 + ((c : ℂ) ^ 2 + Complex.sinh (2 * z) ^ 2)‖
            ≤ ‖Lc c z‖ / ((u ^ 2 + c ^ 2) / 2) :=
              div_le_div₀ (norm_nonneg _) (mul_le_of_le_one_right (norm_nonneg _) (fWeight_le_one _ _))
                (by positivity) hD_ge
        _ = (2 * ‖Lc c z‖ / M) * (M * (u ^ 2 + c ^ 2)⁻¹) := by
              field_simp [hM.ne', (by positivity : u ^ 2 + c ^ 2 ≠ 0)]
  have hmeas_F : ∀ᶠ ζ in nhds z, AEStronglyMeasurable (F ζ) (volume.restrict (Set.Ioi 0)) := by
    filter_upwards [Metric.ball_mem_nhds z hr] with ζ hζ
    have hcont : ContinuousOn (F ζ) (Set.Ioi 0) :=
      continuousOn_fWeight_div hc (Lc c ζ) ((c : ℂ) ^ 2 + Complex.sinh (2 * ζ) ^ 2)
        fun u _ => hden_ne ζ hζ u
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hmeas_F' : AEStronglyMeasurable (F' z) (volume.restrict (Set.Ioi 0)) := by
    have hcont : ContinuousOn (F' z) (Set.Ioi 0) :=
      continuousOn_fWeight_deriv hc
        (1 / (2 * Lc c z) * (4 * Complex.sinh (2 * z) * Complex.cosh (2 * z)))
        (Lc c z * (4 * Complex.sinh (2 * z) * Complex.cosh (2 * z)))
        ((c : ℂ) ^ 2 + Complex.sinh (2 * z) ^ 2)
        fun u _ => hden_ne z (Metric.mem_ball_self hr) u
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hdiff_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z hr)
    hmeas_F hint_z hmeas_F' (Filter.Eventually.of_forall fun u ζ hζ => hF'_bd u ζ hζ) hint_dom
    (Filter.Eventually.of_forall fun u ζ hζ => hF_deriv u ζ hζ)).2
  exact (hdiff_int.const_mul (2 / (Real.pi : ℂ))).differentiableAt

set_option maxHeartbeats 800000 in
/-- On `‖z‖ < ρ`, `Fs s` is holomorphic with derivative `FsDeriv s z`. -/
lemma hasDerivAt_Fs {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ_half : ρ ≤ min (1 / 2) (salmonC s / 8)) {z : ℂ} (hz : ‖z‖ < ρ) :
    HasDerivAt (Fs s) (FsDeriv s z) z := by
  have hc : 0 < salmonC s := salmonC_pos hs0 hs1
  let r : ℝ := (ρ - ‖z‖) / 2
  have hr_def : r = (ρ - ‖z‖) / 2 := rfl
  have hr : 0 < r := by linarith
  have hball_sub : ∀ ζ ∈ Metric.ball z r, ‖ζ‖ < ρ := by
    intro ζ hζ
    rw [Metric.mem_ball, dist_eq_norm] at hζ
    have := norm_le_norm_sub_add ζ z
    linarith
  have hdiff_on : DifferentiableOn ℂ (FsDeriv s) (Metric.ball 0 ρ) := fun w hw =>
    (hasDerivAt_FsDerivC hc hρ hρ_half (by simpa using hw)).differentiableWithinAt
  have hcont_d : ContinuousOn (deriv (FsDeriv s)) (Metric.ball 0 ρ) :=
    (hdiff_on.deriv Metric.isOpen_ball).continuousOn
  have hcont_f : ContinuousOn (FsDeriv s) (Metric.ball 0 ρ) := hdiff_on.continuousOn
  have hrad_lt : ‖z‖ + r < ρ := by linarith
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : ℂ) (‖z‖ + r)).exists_bound_of_continuousOn
    (hcont_f.mono fun w hw => Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hw) hrad_lt))
  obtain ⟨M2, hM2⟩ := (isCompact_closedBall (0 : ℂ) (‖z‖ + r)).exists_bound_of_continuousOn
    (hcont_d.mono fun w hw => Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hw) hrad_lt))
  let G : ℂ → ℝ → ℂ := fun ζ t => FsDeriv s ((t : ℂ) * ζ) * ζ
  let G' : ℂ → ℝ → ℂ := fun ζ t => deriv (FsDeriv s) ((t : ℂ) * ζ) * ((t : ℂ) * ζ) + FsDeriv s ((t : ℂ) * ζ)
  have hG_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ∀ ζ ∈ Metric.ball z r, HasDerivAt (fun ξ => G ξ t) (G' ζ t) ζ := by
    intro t ht ζ hζ
    rw [Set.uIcc_of_le zero_le_one] at ht
    have htζ : (t : ℂ) * ζ ∈ Metric.ball (0 : ℂ) ρ := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) (hball_sub ζ hζ)
    have hd := (hdiff_on.differentiableAt (Metric.isOpen_ball.mem_nhds htζ)).hasDerivAt
    have hcomp : HasDerivAt (fun ξ => FsDeriv s ((t : ℂ) * ξ)) (deriv (FsDeriv s) ((t : ℂ) * ζ) * (t : ℂ)) ζ :=
      hd.comp ζ (by simpa using (hasDerivAt_id ζ).const_mul (t : ℂ))
    have hprod := hcomp.mul (hasDerivAt_id ζ)
    have hfun : (fun ξ => G ξ t) = (fun ξ => FsDeriv s ((t : ℂ) * ξ)) * id := rfl
    rw [hfun]
    convert hprod using 1
    dsimp only [G', id_eq]; ring
  have hG'_bd : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ∀ ζ ∈ Metric.ball z r, ‖G' ζ t‖ ≤ M2 * (‖z‖ + r) + M1 := by
    intro t ht ζ hζ
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hζ_le : ‖ζ‖ ≤ ‖z‖ + r := by
      rw [Metric.mem_ball, dist_eq_norm] at hζ
      linarith [norm_le_norm_sub_add ζ z]
    have htζ : (t : ℂ) * ζ ∈ Metric.closedBall (0 : ℂ) (‖z‖ + r) := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
      exact le_trans (mul_le_of_le_one_left (norm_nonneg _) ht.2) hζ_le
    dsimp only [G']
    have h1 := hM2 _ htζ
    have h2 := hM1 _ htζ
    have h3 : ‖(t : ℂ) * ζ‖ ≤ ‖z‖ + r := by simpa [Metric.mem_closedBall, dist_zero_right] using htζ
    have htri := norm_add_le (deriv (FsDeriv s) ((t : ℂ) * ζ) * ((t : ℂ) * ζ)) (FsDeriv s ((t : ℂ) * ζ))
    rw [norm_mul] at htri
    have hmul := mul_le_mul h1 h3 (norm_nonneg _) (le_trans (norm_nonneg _) h1)
    linarith
  have hG_meas : ∀ᶠ ζ in nhds z, AEStronglyMeasurable (G ζ) (volume.restrict (Set.uIoc 0 1)) := by
    filter_upwards [Metric.ball_mem_nhds z hr] with ζ hζ
    have hcont : ContinuousOn (G ζ) (Set.Icc 0 1) := by
      refine ContinuousOn.mul (hcont_f.comp (by fun_prop) fun t ht => ?_) continuousOn_const
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) (hball_sub ζ hζ)
    exact (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hG_int : IntervalIntegrable (G z) volume 0 1 := by
    have hcont : ContinuousOn (G z) (Set.Icc 0 1) := by
      refine ContinuousOn.mul (hcont_f.comp (by fun_prop) fun t ht => ?_) continuousOn_const
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hz
    exact hcont.intervalIntegrable_of_Icc zero_le_one
  have hG'_meas : AEStronglyMeasurable (G' z) (volume.restrict (Set.uIoc 0 1)) := by
    have hcont : ContinuousOn (G' z) (Set.Icc 0 1) := by
      refine ContinuousOn.add (ContinuousOn.mul (hcont_d.comp (by fun_prop) fun t ht => ?_) (by fun_prop))
        (hcont_f.comp (by fun_prop) fun t ht => ?_)
      · rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hz
      · rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hz
    exact (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hdiff := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z hr)
    hG_meas hG_int hG'_meas
    (Filter.Eventually.of_forall fun t ht ζ hζ => hG'_bd t ht ζ hζ)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t ht ζ hζ => hG_deriv t (Set.uIoc_subset_uIcc ht) ζ hζ)).2
  have hftc : ∫ t in (0 : ℝ)..(1 : ℝ), G' z t = FsDeriv s z := by
    have hderiv_t : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => (u : ℂ) * FsDeriv s ((u : ℂ) * z)) (G' z t) t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have htz : (t : ℂ) * z ∈ Metric.ball (0 : ℂ) ρ := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hz
      have hd := (hdiff_on.differentiableAt (Metric.isOpen_ball.mem_nhds htz)).hasDerivAt
      have hofR : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have hmulz : HasDerivAt (fun u : ℝ => (u : ℂ) * z) z t := by simpa using hofR.mul_const z
      have hcomp' : HasDerivAt (fun u : ℝ => FsDeriv s ((u : ℂ) * z)) (deriv (FsDeriv s) ((t : ℂ) * z) * z) t :=
        hd.comp t hmulz
      have hprod := hofR.mul hcomp'
      convert hprod using 1
      dsimp only [G']; ring
    have hint_G' : IntervalIntegrable (G' z) volume 0 1 := by
      have hcont : ContinuousOn (G' z) (Set.Icc 0 1) := by
        refine ContinuousOn.add (ContinuousOn.mul (hcont_d.comp (by fun_prop) fun t ht => ?_) (by fun_prop))
          (hcont_f.comp (by fun_prop) fun t ht => ?_)
        · rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
          exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hz
        · rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
          exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hz
      exact hcont.intervalIntegrable_of_Icc zero_le_one
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_t hint_G']
    simp
  rwa [hftc] at hdiff

set_option maxHeartbeats 800000 in
/-- **Theorem 2(b) (Uniform Cubic Remainder Bound):**
On any compact subinterval `[s_min, s_max] ⊂ (0, 1)`, there exist `ρ₀ > 0` and `C_R > 0`
such that for all `s ∈ [s_min, s_max]`, `x ∈ [0, ρ₀ / 2]`, and `|y| ≤ ρ₀ / 2`:
`|(Fs s (x + iy) - s*(x+iy) - a(s)*(x+iy)^3).re| ≤ C_R * x * (x^2 + y^2)^2`. -/
theorem Fs_uniform_cubic_remainder {s_min s_max : ℝ}
    (hmin : 0 < s_min) (hmax : s_max < 1) (hle : s_min ≤ s_max) :
    ∃ ρ₀ > 0, ∃ C_R > 0, ∀ s ∈ Set.Icc s_min s_max,
      (∀ z : ℂ, ‖z‖ < ρ₀ → HasDerivAt (Fs s) (FsDeriv s z) z) ∧
      (∀ x y : ℝ, 0 ≤ x → x ≤ ρ₀ / 2 → |y| ≤ ρ₀ / 2 →
        |(Fs s ((x : ℂ) + (y : ℂ) * Complex.I) -
          (s : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) -
          (cubicCurvature s : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ 3).re| ≤
          C_R * x * (x ^ 2 + y ^ 2) ^ 2) := by
  obtain ⟨ρ₀, hρ₀, C_R, hCR, hrem⟩ := FsDeriv_uniform_quartic_remainder hmin hmax hle
  -- Note: `ρ₀` in `FsDeriv_uniform_quartic_remainder` was `min (1/2) (c_min/8) ≤ min (1/2) (salmonC s / 8)`!
  -- Shrink `ρ₀` slightly if needed so `ρ₀ / √2 < ρ₀` (already true since `1 / √2 < 1`!).
  -- To avoid exposing `c_min`, we can re-verify `ρ₀' := min ρ₀ (min (1/2) (c_min/8))`!
  have hcomp : IsCompact (Set.Icc s_min s_max) := isCompact_Icc
  have hne : (Set.Icc s_min s_max).Nonempty := ⟨s_min, Set.left_mem_Icc.mpr hle⟩
  have hcontC : ContinuousOn salmonC (Set.Icc s_min s_max) :=
    continuousOn_salmonC.mono fun s hs => ⟨lt_of_lt_of_le hmin hs.1, lt_of_le_of_lt hs.2 hmax⟩
  obtain ⟨s_lo, hs_lo, hmin_c⟩ := hcomp.exists_isMinOn hne hcontC
  let c_min := salmonC s_lo
  have hc_min : 0 < c_min := salmonC_pos (lt_of_lt_of_le hmin hs_lo.1) (lt_of_le_of_lt hs_lo.2 hmax)
  let ρ₁ : ℝ := min ρ₀ (min (1 / 2) (c_min / 8))
  have hρ₁ : 0 < ρ₁ := lt_min hρ₀ (lt_min (by norm_num) (by positivity))
  refine ⟨ρ₁, hρ₁, C_R, hCR, fun s hs => ?_⟩
  have hs0 : 0 < s := lt_of_lt_of_le hmin hs.1
  have hs1 : s < 1 := lt_of_le_of_lt hs.2 hmax
  have hρ₁_le : ρ₁ ≤ min (1 / 2) (salmonC s / 8) := by
    have h1 := min_le_right ρ₀ (min (1 / 2) (c_min / 8))
    have hc_le : c_min ≤ salmonC s := hmin_c hs
    exact le_min (le_trans h1 (min_le_left _ _)) (le_trans (le_trans h1 (min_le_right _ _)) (by linarith))
  have hholo : ∀ z : ℂ, ‖z‖ < ρ₁ → HasDerivAt (Fs s) (FsDeriv s z) z :=
    fun z hz => hasDerivAt_Fs hs0 hs1 hρ₁ hρ₁_le hz
  refine ⟨hholo, fun x y hx0 hx_le hy_le => ?_⟩
  let R : ℂ → ℂ := fun z => Fs s z - (s : ℂ) * z - (cubicCurvature s : ℂ) * z ^ 3
  let R' : ℂ → ℂ := fun z => FsDeriv s z - ((s : ℂ) + (3 * cubicCurvature s : ℂ) * z ^ 2)
  have hR_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun u : ℝ => (R ((u : ℂ) + (y : ℂ) * Complex.I)).re)
        (R' ((t : ℂ) + (y : ℂ) * Complex.I)).re t := by
    intro t ht
    rw [Set.uIcc_of_le hx0] at ht
    have hnorm : ‖(t : ℂ) + (y : ℂ) * Complex.I‖ < ρ₁ := by
      have hsq : ‖(t : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = t ^ 2 + y ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
      have hlt : t ^ 2 + y ^ 2 < ρ₁ ^ 2 := by
        have ht2 : t ^ 2 ≤ (ρ₁ / 2) ^ 2 := by nlinarith [ht.1, ht.2]
        have hy2 : y ^ 2 ≤ (ρ₁ / 2) ^ 2 := by nlinarith [(abs_le.mp hy_le).1, (abs_le.mp hy_le).2]
        nlinarith [sq_pos_of_pos hρ₁]
      nlinarith [norm_nonneg ((t : ℂ) + (y : ℂ) * Complex.I), hρ₁]
    have hFs_d := hholo _ hnorm
    have hR_c : HasDerivAt R (R' ((t : ℂ) + (y : ℂ) * Complex.I)) ((t : ℂ) + (y : ℂ) * Complex.I) := by
      unfold R R'
      have h1 : HasDerivAt (fun z : ℂ => (s : ℂ) * z) (s : ℂ) ((t : ℂ) + (y : ℂ) * Complex.I) := by
        simpa using (hasDerivAt_id _).const_mul (s : ℂ)
      have h2 : HasDerivAt (fun z : ℂ => (cubicCurvature s : ℂ) * z ^ 3)
          ((3 * cubicCurvature s : ℂ) * ((t : ℂ) + (y : ℂ) * Complex.I) ^ 2) ((t : ℂ) + (y : ℂ) * Complex.I) := by
        convert ((hasDerivAt_pow 3 _).const_mul (cubicCurvature s : ℂ)) using 1; push_cast; ring
      convert (hFs_d.sub h1).sub h2 using 1; ring
    have hline : HasDerivAt (fun u : ℝ => (u : ℂ) + (y : ℂ) * Complex.I) 1 t :=
      Complex.ofRealCLM.hasDerivAt.add_const _
    have hcomp : HasDerivAt (fun u : ℝ => R ((u : ℂ) + (y : ℂ) * Complex.I))
        (R' ((t : ℂ) + (y : ℂ) * Complex.I)) t := by
      simpa [Function.comp_def] using (hR_c.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hline
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcomp
  have hR_imag : (R ((0 : ℝ) + (y : ℂ) * Complex.I)).re = 0 := by
    unfold R
    simp only [Complex.ofReal_zero, zero_add, Complex.sub_re]
    have hFs_im : (Fs s ((y : ℂ) * Complex.I)).re = 0 := by
      apply Fs_pure_imag_re_eq_zero hs0 hs1
      intro t ht
      have hnorm : ‖(t : ℂ) * ((y : ℂ) * Complex.I)‖ ≤ ρ₀ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1]
        have h1 : t * |y| ≤ 1 * (ρ₁ / 2) := mul_le_mul ht.2 hy_le (abs_nonneg y) zero_le_one
        have h2 : ρ₁ ≤ ρ₀ := min_le_left _ _
        linarith
      exact (hrem s hs _ hnorm).1
    have hlin : ((s : ℂ) * ((y : ℂ) * Complex.I)).re = 0 := by simp
    have hcub : ((cubicCurvature s : ℂ) * ((y : ℂ) * Complex.I) ^ 3).re = 0 := by
      have h3 : ((y : ℂ) * Complex.I) ^ 3 = -((y ^ 3 : ℝ) : ℂ) * Complex.I := by
        calc
          ((y : ℂ) * Complex.I) ^ 3 = (y : ℂ) ^ 3 * (Complex.I * Complex.I * Complex.I) := by ring
          _ = (y : ℂ) ^ 3 * (-Complex.I) := by rw [Complex.I_mul_I]; ring
          _ = -((y ^ 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h3]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero]; ring
    linarith
  have hint_R' : IntervalIntegrable (fun t : ℝ => (R' ((t : ℂ) + (y : ℂ) * Complex.I)).re) volume 0 x := by
    have hcont : ContinuousOn (fun t : ℝ => (R' ((t : ℂ) + (y : ℂ) * Complex.I)).re) (Set.Icc 0 x) := by
      refine Complex.continuous_re.comp_continuousOn ?_
      intro t ht
      have hnorm : ‖(t : ℂ) + (y : ℂ) * Complex.I‖ < ρ₁ := by
        have hsq : ‖(t : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = t ^ 2 + y ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
        have hlt : t ^ 2 + y ^ 2 < ρ₁ ^ 2 := by
          have ht2 : t ^ 2 ≤ (ρ₁ / 2) ^ 2 := by nlinarith [ht.1, ht.2]
          have hy2 : y ^ 2 ≤ (ρ₁ / 2) ^ 2 := by nlinarith [(abs_le.mp hy_le).1, (abs_le.mp hy_le).2]
          nlinarith [sq_pos_of_pos hρ₁]
        nlinarith [norm_nonneg ((t : ℂ) + (y : ℂ) * Complex.I), hρ₁]
      have hdiff_d := hasDerivAt_FsDerivC (salmonC_pos hs0 hs1) hρ₁ hρ₁_le hnorm
      have hcont_d : ContinuousAt R' ((t : ℂ) + (y : ℂ) * Complex.I) := by
        unfold R' FsDeriv
        exact hdiff_d.continuousAt.sub (continuousAt_const.add (continuousAt_const.mul (continuousAt_id.pow 2)))
      have hline_c : ContinuousAt (fun u : ℝ => (u : ℂ) + (y : ℂ) * Complex.I) t :=
        (Complex.continuous_ofReal.add continuous_const).continuousAt
      have hcomp_c : ContinuousAt (fun u : ℝ => R' ((u : ℂ) + (y : ℂ) * Complex.I)) t :=
        hcont_d.tendsto.comp hline_c.tendsto
      exact hcomp_c.continuousWithinAt
    exact hcont.intervalIntegrable_of_Icc hx0
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hR_deriv hint_R'
  rw [hR_imag, sub_zero] at hftc
  change |(R ((x : ℂ) + (y : ℂ) * Complex.I)).re| ≤ C_R * x * (x ^ 2 + y ^ 2) ^ 2
  rw [← hftc]
  calc
    |∫ t in (0 : ℝ)..x, (R' ((t : ℂ) + (y : ℂ) * Complex.I)).re|
        ≤ ∫ t in (0 : ℝ)..x, |(R' ((t : ℂ) + (y : ℂ) * Complex.I)).re| :=
          intervalIntegral.abs_integral_le_integral_abs hx0
    _ ≤ ∫ _ in (0 : ℝ)..x, C_R * (x ^ 2 + y ^ 2) ^ 2 := by
          apply intervalIntegral.integral_mono_on hx0 hint_R'.abs intervalIntegrable_const
          intro t ht
          have hnorm_le : ‖(t : ℂ) + (y : ℂ) * Complex.I‖ ≤ ρ₀ := by
            have hsq : ‖(t : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = t ^ 2 + y ^ 2 := by
              rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
            have hlt : t ^ 2 + y ^ 2 ≤ ρ₁ ^ 2 := by
              have ht2 : t ^ 2 ≤ (ρ₁ / 2) ^ 2 := by nlinarith [ht.1, ht.2]
              have hy2 : y ^ 2 ≤ (ρ₁ / 2) ^ 2 := by nlinarith [(abs_le.mp hy_le).1, (abs_le.mp hy_le).2]
              nlinarith [sq_pos_of_pos hρ₁]
            have h1 : ‖(t : ℂ) + (y : ℂ) * Complex.I‖ ≤ ρ₁ := by nlinarith [norm_nonneg ((t : ℂ) + (y : ℂ) * Complex.I)]
            exact le_trans h1 (min_le_left _ _)
          have h1 := Complex.abs_re_le_norm (R' ((t : ℂ) + (y : ℂ) * Complex.I))
          have h2 := (hrem s hs ((t : ℂ) + (y : ℂ) * Complex.I) hnorm_le).2
          have hsq : ‖(t : ℂ) + (y : ℂ) * Complex.I‖ ^ 4 = (t ^ 2 + y ^ 2) ^ 2 := by
            have hsq2 : ‖(t : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = t ^ 2 + y ^ 2 := by
              rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
            have : ‖(t : ℂ) + (y : ℂ) * Complex.I‖ ^ 4 = (‖(t : ℂ) + (y : ℂ) * Complex.I‖ ^ 2) ^ 2 := by ring
            rw [this, hsq2]
          have hle_xy : (t ^ 2 + y ^ 2) ^ 2 ≤ (x ^ 2 + y ^ 2) ^ 2 := by
            have ht2 : t ^ 2 ≤ x ^ 2 := by nlinarith [ht.1, ht.2]
            nlinarith [sq_nonneg t, sq_nonneg y, sq_nonneg x]
          have h3 : ‖R' ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C_R * (t ^ 2 + y ^ 2) ^ 2 := by
            simpa [hsq] using h2
          nlinarith [hCR]
    _ = C_R * x * (x ^ 2 + y ^ 2) ^ 2 := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring

end InfoTheory.PaperProofs.DelsarteLpAirySecondOrder

