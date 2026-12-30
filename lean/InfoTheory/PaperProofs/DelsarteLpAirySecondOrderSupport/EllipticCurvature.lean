import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.EllipticIntegrals

/-!
# Elliptic Rate Parametrization, `C^1` Join, and Cubic Curvature (Theorem 2(a)–(b))

Formalizes:
- Salmon's elliptic parametrization `(s, r(s), c(s))` (eq. (5) of the manuscript) on `(0, 1)`,
- **Theorem 2(a)**: `r ∈ C^1(0, 1)` with exact derivative `r'(s)` (eq. (17)) across both
  branches and the join `s = 2/π`,
- The analytic function `F_s` (eqs. (16), (25)),
- **Theorem 2(b)**: closed-form cubic curvature `a(s) = [z^3] F_s(z) > 0` (eq. (18)),
  endpoint asymptotics as `s → 0⁺` and `s → 1⁻`, and the uniform cubic remainder bound
  `|(R_s (x + iy)).re| ≤ C_R x (x^2 + y^2)^2` on compact subintervals of `(0, 1)`.
-/

namespace InfoTheory.PaperProofs.DelsarteLpAirySecondOrder

open MeasureTheory Complex Real Filter Topology

/-! ### Auxiliary function `B(k)` and branch maps `s_+(k), s_-(k)` -/

/-- Auxiliary elliptic function `B(k) = (1/4) ln k + (1 - k^2) K(k) K_c(k) / (2π)`. -/
noncomputable def salmonB (k : ℝ) : ℝ :=
  (1 / 4 : ℝ) * Real.log k + (1 - k ^ 2) * ellipticK k * ellipticKc k / (2 * Real.pi)

/-- Derivative of `B(k)` on `(0, 1)`: `B'(k) = (E(k) - K(k)) K_c(k) / (π k)`.
The `1/(4k)` term cancels identically via Legendre's relation. -/
theorem hasDerivAt_salmonB {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    HasDerivAt salmonB ((ellipticE k - ellipticK k) * ellipticKc k / (Real.pi * k)) k := by
  have hq : 1 - k ^ 2 ≠ 0 := by nlinarith
  have hlog : HasDerivAt (fun t : ℝ => (1 / 4 : ℝ) * Real.log t) ((1 / 4 : ℝ) * k⁻¹) k :=
    (Real.hasDerivAt_log hk0.ne').const_mul (1 / 4 : ℝ)
  have h1q : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * k)) k := by
    convert (hasDerivAt_const k (1 : ℝ)).sub (hasDerivAt_pow 2 k) using 1; ring
  have hK := hasDerivAt_ellipticK hk0 hk1
  have hKc := hasDerivAt_ellipticKc hk0 hk1
  have hprod := ((h1q.mul hK).mul hKc).div_const (2 * Real.pi)
  have htot : HasDerivAt salmonB
      ((1 / 4 : ℝ) * k⁻¹ +
        ((-(2 * k) * ellipticK k + (1 - k ^ 2) * ((ellipticE k - (1 - k ^ 2) * ellipticK k) / (k * (1 - k ^ 2)))) *
          ellipticKc k + (1 - k ^ 2) * ellipticK k * (-(ellipticEc k - k ^ 2 * ellipticKc k) / (k * (1 - k ^ 2)))) /
        (2 * Real.pi)) k := hlog.add hprod
  convert htot using 1
  have hc1 : (1 - k ^ 2) * ((ellipticE k - (1 - k ^ 2) * ellipticK k) / (k * (1 - k ^ 2))) =
      (ellipticE k - (1 - k ^ 2) * ellipticK k) / k := by
    field_simp [hk0.ne', hq]
  have hc2 : (1 - k ^ 2) * ellipticK k * (-(ellipticEc k - k ^ 2 * ellipticKc k) / (k * (1 - k ^ 2))) =
      ellipticK k * (-(ellipticEc k - k ^ 2 * ellipticKc k) / k) := by
    field_simp [hk0.ne', hq]
  rw [hc1, hc2]
  have hleg := legendre_relation hk0 hk1
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp [hk0.ne', hpi]
  linarith [hleg]

/-- Plus-branch map `s_+(k) = (2/π) E(k)` on `(0, 1)`. -/
noncomputable def sPlus (k : ℝ) : ℝ := (2 / Real.pi) * ellipticE k

/-- Minus-branch map `s_-(k) = (2 / (π k)) (E(k) - (1 - k^2) K(k))` on `(0, 1)`. -/
noncomputable def sMinus (k : ℝ) : ℝ :=
  (2 / (Real.pi * k)) * (ellipticE k - (1 - k ^ 2) * ellipticK k)

theorem hasDerivAt_sPlus {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    HasDerivAt sPlus (2 * (ellipticE k - ellipticK k) / (Real.pi * k)) k := by
  have h : HasDerivAt sPlus ((2 / Real.pi) * ((ellipticE k - ellipticK k) / k)) k :=
    (hasDerivAt_ellipticE hk0 hk1).const_mul (2 / Real.pi)
  convert h using 1
  ring

theorem hasDerivAt_sMinus {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    HasDerivAt sMinus (2 * (ellipticK k - ellipticE k) / (Real.pi * k ^ 2)) k := by
  have hq : 1 - k ^ 2 ≠ 0 := by nlinarith
  have h1q : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * k)) k := by
    convert (hasDerivAt_const k (1 : ℝ)).sub (hasDerivAt_pow 2 k) using 1; ring
  have hE := hasDerivAt_ellipticE hk0 hk1
  have hK := hasDerivAt_ellipticK hk0 hk1
  have hnum : HasDerivAt (fun t => ellipticE t - (1 - t ^ 2) * ellipticK t) (k * ellipticK k) k := by
    have h := hE.sub (h1q.mul hK)
    convert h using 1
    field_simp [hk0.ne', hq]
    ring
  have hden : HasDerivAt (fun t => (2 / (Real.pi * t))) (-(2 / (Real.pi * k ^ 2))) k := by
    have h1 : HasDerivAt (fun t => Real.pi * t) Real.pi k := by
      simpa using (hasDerivAt_id k).const_mul Real.pi
    have h2 : HasDerivAt (fun t => 2 / (Real.pi * t)) (2 * (-Real.pi / (Real.pi * k) ^ 2)) k := by
      simpa [div_eq_mul_inv] using (h1.inv (mul_pos Real.pi_pos hk0).ne').const_mul (2 : ℝ)
    convert h2 using 1
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hk0.ne', hpi]
  have hprod : HasDerivAt sMinus
      (-(2 / (Real.pi * k ^ 2)) * (ellipticE k - (1 - k ^ 2) * ellipticK k) +
        2 / (Real.pi * k) * (k * ellipticK k)) k := hden.mul hnum
  convert hprod using 1
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hk0.ne', hpi]
  ring

lemma sPlus_strictAntiOn : StrictAntiOn sPlus (Set.Ioo (0 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo (0 : ℝ) 1)
  · exact fun k hk => (hasDerivAt_sPlus hk.1 hk.2).continuousAt.continuousWithinAt
  · intro k hk
    rw [interior_Ioo] at hk
    rw [(hasDerivAt_sPlus hk.1 hk.2).deriv]
    have hlt : ellipticE k - ellipticK k < 0 := sub_neg.mpr (ellipticE_lt_ellipticK hk.1 hk.2)
    have hden : 0 < Real.pi * k := mul_pos Real.pi_pos hk.1
    exact div_neg_of_neg_of_pos (by linarith) hden

lemma sMinus_strictMonoOn : StrictMonoOn sMinus (Set.Ioo (0 : ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo (0 : ℝ) 1)
  · exact fun k hk => (hasDerivAt_sMinus hk.1 hk.2).continuousAt.continuousWithinAt
  · intro k hk
    rw [interior_Ioo] at hk
    rw [(hasDerivAt_sMinus hk.1 hk.2).deriv]
    have hpos : 0 < ellipticK k - ellipticE k := sub_pos.mpr (ellipticE_lt_ellipticK hk.1 hk.2)
    have hden : 0 < Real.pi * k ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos hk.1)
    exact div_pos (by linarith) hden

/-! ### Elementary `k → 0⁺` asymptotic expansions and `k → 1⁻` boundary limits -/

lemma sqrt_one_sub_approx {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4) :
    |Real.sqrt (1 - u) - (1 - u / 2 - u ^ 2 / 8)| ≤ u ^ 3 := by
  have h1u : 0 ≤ 1 - u := by linarith
  have hpoly_pos : 0 < 1 - u / 2 - u ^ 2 / 8 := by nlinarith
  have hsq_lo : (1 - u / 2 - u ^ 2 / 8 - u ^ 3) ^ 2 ≤ 1 - u := by
    have hfac : (1 - u) - (1 - u / 2 - u ^ 2 / 8 - u ^ 3) ^ 2 =
        u ^ 3 * (15 / 8 - 65 / 64 * u - u ^ 2 / 4 - u ^ 3) := by ring
    have hu2 : u ^ 2 ≤ 1 / 16 := by nlinarith
    have hu3 : u ^ 3 ≤ 1 / 64 := by nlinarith
    have hpos : 0 ≤ 15 / 8 - 65 / 64 * u - u ^ 2 / 4 - u ^ 3 := by linarith
    have hmul : 0 ≤ u ^ 3 * (15 / 8 - 65 / 64 * u - u ^ 2 / 4 - u ^ 3) := mul_nonneg (pow_nonneg hu0 3) hpos
    linarith
  have hsq_hi : 1 - u ≤ (1 - u / 2 - u ^ 2 / 8) ^ 2 := by
    have hfac : (1 - u / 2 - u ^ 2 / 8) ^ 2 - (1 - u) = u ^ 3 * (1 / 8 + u / 64) := by ring
    have hmul : 0 ≤ u ^ 3 * (1 / 8 + u / 64) := mul_nonneg (pow_nonneg hu0 3) (by linarith)
    linarith
  have hle : Real.sqrt (1 - u) ≤ 1 - u / 2 - u ^ 2 / 8 := by
    rw [Real.sqrt_le_left hpoly_pos.le]; exact hsq_hi
  have hge : 1 - u / 2 - u ^ 2 / 8 - u ^ 3 ≤ Real.sqrt (1 - u) := by
    by_cases hnn : 0 ≤ 1 - u / 2 - u ^ 2 / 8 - u ^ 3
    · rw [Real.le_sqrt hnn h1u]; exact hsq_lo
    · exact le_trans (le_of_not_ge hnn) (Real.sqrt_nonneg _)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

lemma inv_sqrt_one_sub_approx {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4) :
    |(Real.sqrt (1 - u))⁻¹ - (1 + u / 2 + 3 * u ^ 2 / 8)| ≤ 2 * u ^ 3 := by
  have h1u : 0 < 1 - u := by linarith
  have hsq_pos : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr h1u
  have h1 : 1 ≤ (1 - u) * (1 + u / 2 + 3 * u ^ 2 / 8 + 2 * u ^ 3) ^ 2 := by
    have hfac : (1 - u) * (1 + u / 2 + 3 * u ^ 2 / 8 + 2 * u ^ 3) ^ 2 - 1 =
        u ^ 3 * (27 / 8 - 143 / 64 * u - 41 / 64 * u ^ 2 + 5 / 2 * u ^ 3 - 4 * u ^ 4) := by ring
    have hu2 : u ^ 2 ≤ 1 / 16 := by nlinarith
    have hu3 : 0 ≤ u ^ 3 := pow_nonneg hu0 3
    have hu4 : u ^ 4 ≤ 1 / 256 := by nlinarith
    have hpos : 0 ≤ 27 / 8 - 143 / 64 * u - 41 / 64 * u ^ 2 + 5 / 2 * u ^ 3 - 4 * u ^ 4 := by linarith
    have hmul : 0 ≤ u ^ 3 * (27 / 8 - 143 / 64 * u - 41 / 64 * u ^ 2 + 5 / 2 * u ^ 3 - 4 * u ^ 4) :=
      mul_nonneg hu3 hpos
    linarith
  have h2 : (1 - u) * (1 + u / 2 + 3 * u ^ 2 / 8) ^ 2 ≤ 1 := by
    have hfac : 1 - (1 - u) * (1 + u / 2 + 3 * u ^ 2 / 8) ^ 2 =
        u ^ 3 * (5 / 8 + 15 / 64 * u + 9 / 64 * u ^ 2) := by ring
    have hmul : 0 ≤ u ^ 3 * (5 / 8 + 15 / 64 * u + 9 / 64 * u ^ 2) :=
      mul_nonneg (pow_nonneg hu0 3) (by nlinarith [sq_nonneg u])
    linarith
  have hhi : (Real.sqrt (1 - u))⁻¹ ≤ 1 + u / 2 + 3 * u ^ 2 / 8 + 2 * u ^ 3 := by
    rw [inv_le_iff_one_le_mul₀' hsq_pos]
    have hnn : 0 ≤ Real.sqrt (1 - u) * (1 + u / 2 + 3 * u ^ 2 / 8 + 2 * u ^ 3) := by positivity
    nlinarith [Real.sq_sqrt h1u.le, sq_nonneg (Real.sqrt (1 - u) * (1 + u / 2 + 3 * u ^ 2 / 8 + 2 * u ^ 3) - 1)]
  have hlo : 1 + u / 2 + 3 * u ^ 2 / 8 ≤ (Real.sqrt (1 - u))⁻¹ := by
    rw [← one_div, le_div_iff₀ hsq_pos]
    have hnn : 0 ≤ (1 + u / 2 + 3 * u ^ 2 / 8) * Real.sqrt (1 - u) := by positivity
    nlinarith [Real.sq_sqrt h1u.le, sq_nonneg ((1 + u / 2 + 3 * u ^ 2 / 8) * Real.sqrt (1 - u) - 1)]
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Asymptotic expansion of `E(k)` near `k = 0`:
`|E(k) - (π/2)(1 - k^2/4 - 3 k^4/64)| ≤ (π/2) k^6` for `k ∈ [0, 1/2]`. -/
lemma ellipticE_small_k {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1 / 2) :
    |ellipticE k - (Real.pi / 2) * (1 - k ^ 2 / 4 - 3 * k ^ 4 / 64)| ≤ (Real.pi / 2) * k ^ 6 := by
  have hint_poly : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (1 - k ^ 2 * Real.sin θ ^ 2 / 2 - k ^ 4 * Real.sin θ ^ 4 / 8) =
      (Real.pi / 2) * (1 - k ^ 2 / 4 - 3 * k ^ 4 / 64) := by
    have hc1 : IntervalIntegrable (fun θ : ℝ => (1 : ℝ) - k ^ 2 * Real.sin θ ^ 2 / 2) volume 0 (Real.pi / 2) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hc2 : IntervalIntegrable (fun θ : ℝ => k ^ 4 * Real.sin θ ^ 4 / 8) volume 0 (Real.pi / 2) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hc3 : IntervalIntegrable (fun θ : ℝ => k ^ 2 * Real.sin θ ^ 2 / 2) volume 0 (Real.pi / 2) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hc1 hc2, intervalIntegral.integral_sub intervalIntegrable_const hc3]
    have h1 : ∫ θ in (0 : ℝ)..(Real.pi / 2), (1 : ℝ) = Real.pi / 2 := by simp
    have h2 : ∫ θ in (0 : ℝ)..(Real.pi / 2), k ^ 2 * Real.sin θ ^ 2 / 2 =
        (k ^ 2 / 2) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext θ; ring
    have h3 : ∫ θ in (0 : ℝ)..(Real.pi / 2), k ^ 4 * Real.sin θ ^ 4 / 8 =
        (k ^ 4 / 8) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 4 := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext θ; ring
    rw [h1, h2, h3, integral_sin_sq_pi_div_two, integral_sin_pow_four_pi_div_two]
    ring
  rw [← hint_poly]
  unfold ellipticE
  have hintE : IntervalIntegrable (fun θ => Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)) volume 0 (Real.pi / 2) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hintP : IntervalIntegrable (fun θ => 1 - k ^ 2 * Real.sin θ ^ 2 / 2 - k ^ 4 * Real.sin θ ^ 4 / 8)
      volume 0 (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hintE hintP]
  calc
    |∫ θ in (0 : ℝ)..(Real.pi / 2),
        (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) - (1 - k ^ 2 * Real.sin θ ^ 2 / 2 - k ^ 4 * Real.sin θ ^ 4 / 8))|
        ≤ ∫ θ in (0 : ℝ)..(Real.pi / 2),
          |Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) - (1 - k ^ 2 * Real.sin θ ^ 2 / 2 - k ^ 4 * Real.sin θ ^ 4 / 8)| :=
          intervalIntegral.abs_integral_le_integral_abs (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    _ ≤ ∫ _ in (0 : ℝ)..(Real.pi / 2), k ^ 6 := by
          apply intervalIntegral.integral_mono_on (by positivity)
            ((by fun_prop : Continuous _).intervalIntegrable _ _) intervalIntegrable_const
          intro θ _
          have hu0 : 0 ≤ k ^ 2 * Real.sin θ ^ 2 := by positivity
          have hu1 : k ^ 2 * Real.sin θ ^ 2 ≤ 1 / 4 := by
            have hs : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
            have hk : k ^ 2 ≤ 1 / 4 := by nlinarith
            nlinarith
          have h := sqrt_one_sub_approx hu0 hu1
          have heq : (k ^ 2 * Real.sin θ ^ 2) ^ 2 / 8 = k ^ 4 * Real.sin θ ^ 4 / 8 := by ring
          rw [heq] at h
          have hle : (k ^ 2 * Real.sin θ ^ 2) ^ 3 ≤ k ^ 6 := by
            have hs : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
            have hs3 : (Real.sin θ ^ 2) ^ 3 ≤ 1 := pow_le_one₀ (sq_nonneg _) hs
            have : (k ^ 2 * Real.sin θ ^ 2) ^ 3 = k ^ 6 * (Real.sin θ ^ 2) ^ 3 := by ring
            rw [this]
            nlinarith [pow_nonneg hk0 6]
          exact le_trans h hle
    _ = (Real.pi / 2) * k ^ 6 := by simp

/-- Asymptotic expansion of `K(k)` near `k = 0`:
`|K(k) - (π/2)(1 + k^2/4 + 9 k^4/64)| ≤ π k^6` for `k ∈ [0, 1/2]`. -/
lemma ellipticK_small_k {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1 / 2) :
    |ellipticK k - (Real.pi / 2) * (1 + k ^ 2 / 4 + 9 * k ^ 4 / 64)| ≤ Real.pi * k ^ 6 := by
  have hint_poly : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (1 + k ^ 2 * Real.sin θ ^ 2 / 2 + 3 * k ^ 4 * Real.sin θ ^ 4 / 8) =
      (Real.pi / 2) * (1 + k ^ 2 / 4 + 9 * k ^ 4 / 64) := by
    have hc1 : IntervalIntegrable (fun θ : ℝ => (1 : ℝ) + k ^ 2 * Real.sin θ ^ 2 / 2) volume 0 (Real.pi / 2) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hc2 : IntervalIntegrable (fun θ : ℝ => 3 * k ^ 4 * Real.sin θ ^ 4 / 8) volume 0 (Real.pi / 2) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hc3 : IntervalIntegrable (fun θ : ℝ => k ^ 2 * Real.sin θ ^ 2 / 2) volume 0 (Real.pi / 2) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hc1 hc2, intervalIntegral.integral_add intervalIntegrable_const hc3]
    have h1 : ∫ θ in (0 : ℝ)..(Real.pi / 2), (1 : ℝ) = Real.pi / 2 := by simp
    have h2 : ∫ θ in (0 : ℝ)..(Real.pi / 2), k ^ 2 * Real.sin θ ^ 2 / 2 =
        (k ^ 2 / 2) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext θ; ring
    have h3 : ∫ θ in (0 : ℝ)..(Real.pi / 2), 3 * k ^ 4 * Real.sin θ ^ 4 / 8 =
        (3 * k ^ 4 / 8) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 4 := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext θ; ring
    rw [h1, h2, h3, integral_sin_sq_pi_div_two, integral_sin_pow_four_pi_div_two]
    ring
  rw [← hint_poly]
  unfold ellipticK
  have hpos_den : ∀ θ : ℝ, Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ≠ 0 := by
    intro θ
    apply (Real.sqrt_pos.mpr _).ne'
    have hs : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
    have hk : k ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith
  have hintK : IntervalIntegrable (fun θ => (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))⁻¹) volume 0 (Real.pi / 2) := by
    have hcont : Continuous (fun θ : ℝ => (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))⁻¹) :=
      Continuous.inv₀ (by fun_prop) hpos_den
    exact hcont.intervalIntegrable _ _
  have hintP : IntervalIntegrable (fun θ => 1 + k ^ 2 * Real.sin θ ^ 2 / 2 + 3 * k ^ 4 * Real.sin θ ^ 4 / 8)
      volume 0 (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hintK hintP]
  calc
    |∫ θ in (0 : ℝ)..(Real.pi / 2),
        ((Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))⁻¹ - (1 + k ^ 2 * Real.sin θ ^ 2 / 2 + 3 * k ^ 4 * Real.sin θ ^ 4 / 8))|
        ≤ ∫ θ in (0 : ℝ)..(Real.pi / 2),
          |(Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))⁻¹ - (1 + k ^ 2 * Real.sin θ ^ 2 / 2 + 3 * k ^ 4 * Real.sin θ ^ 4 / 8)| :=
          intervalIntegral.abs_integral_le_integral_abs (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    _ ≤ ∫ _ in (0 : ℝ)..(Real.pi / 2), 2 * k ^ 6 := by
          apply intervalIntegral.integral_mono_on (by positivity)
            ((Continuous.abs (Continuous.sub (Continuous.inv₀ (by fun_prop) hpos_den) (by fun_prop))).intervalIntegrable _ _)
            intervalIntegrable_const
          intro θ _
          have hu0 : 0 ≤ k ^ 2 * Real.sin θ ^ 2 := by positivity
          have hu1 : k ^ 2 * Real.sin θ ^ 2 ≤ 1 / 4 := by
            have hs : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
            have hk : k ^ 2 ≤ 1 / 4 := by nlinarith
            nlinarith
          have h := inv_sqrt_one_sub_approx hu0 hu1
          have heq : 3 * (k ^ 2 * Real.sin θ ^ 2) ^ 2 / 8 = 3 * k ^ 4 * Real.sin θ ^ 4 / 8 := by ring
          rw [heq] at h
          have hle : 2 * (k ^ 2 * Real.sin θ ^ 2) ^ 3 ≤ 2 * k ^ 6 := by
            have hs : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
            have hs3 : (Real.sin θ ^ 2) ^ 3 ≤ 1 := pow_le_one₀ (sq_nonneg _) hs
            have : (k ^ 2 * Real.sin θ ^ 2) ^ 3 = k ^ 6 * (Real.sin θ ^ 2) ^ 3 := by ring
            rw [this]
            nlinarith [pow_nonneg hk0 6]
          exact le_trans h hle
    _ = Real.pi * k ^ 6 := by simp; ring

lemma tendsto_ellipticE_zero : Tendsto ellipticE (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi / 2)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min (1 / 2) (Real.sqrt (ε / (Real.pi / 2 + 1))), by positivity, fun k hk0 hkdist => ?_⟩
  have hkpos : 0 < k := hk0
  rw [Real.dist_eq, sub_zero, abs_of_pos hkpos] at hkdist
  have hk_half : k ≤ 1 / 2 := (lt_of_lt_of_le hkdist (min_le_left _ _)).le
  have hk_sq : k ^ 2 < ε / (Real.pi / 2 + 1) := by
    have hlt : k < Real.sqrt (ε / (Real.pi / 2 + 1)) := lt_of_lt_of_le hkdist (min_le_right _ _)
    have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (ε / (Real.pi / 2 + 1))]) hlt
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hE := ellipticE_small_k hkpos.le hk_half
  rw [Real.dist_eq]
  have h1 : |ellipticE k - Real.pi / 2| ≤
      |ellipticE k - (Real.pi / 2) * (1 - k ^ 2 / 4 - 3 * k ^ 4 / 64)| +
      |(Real.pi / 2) * (1 - k ^ 2 / 4 - 3 * k ^ 4 / 64) - Real.pi / 2| :=
    abs_sub_le _ _ _
  have h2 : |(Real.pi / 2) * (1 - k ^ 2 / 4 - 3 * k ^ 4 / 64) - Real.pi / 2| =
      (Real.pi / 2) * (k ^ 2 / 4 + 3 * k ^ 4 / 64) := by
    have heq : (Real.pi / 2) * (1 - k ^ 2 / 4 - 3 * k ^ 4 / 64) - Real.pi / 2 =
        -((Real.pi / 2) * (k ^ 2 / 4 + 3 * k ^ 4 / 64)) := by ring
    rw [heq, abs_neg, abs_of_nonneg (by positivity)]
  have h3 : (Real.pi / 2) * k ^ 6 + (Real.pi / 2) * (k ^ 2 / 4 + 3 * k ^ 4 / 64) ≤
      (Real.pi / 2) * k ^ 2 := by
    have hk2 : k ^ 2 ≤ 1 / 4 := by nlinarith
    have hk4 : k ^ 4 ≤ k ^ 2 / 4 := by nlinarith
    have hk6 : k ^ 6 ≤ k ^ 2 / 16 := by nlinarith
    nlinarith [Real.pi_pos]
  have h4 : (Real.pi / 2) * k ^ 2 < ε := by
    have hmul := mul_lt_mul_of_pos_left hk_sq (by positivity : 0 < Real.pi / 2 + 1)
    rw [mul_div_cancel₀ _ (by positivity)] at hmul
    nlinarith [sq_nonneg k]
  linarith

lemma tendsto_ellipticK_zero : Tendsto ellipticK (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi / 2)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min (1 / 2) (Real.sqrt (ε / (Real.pi + 1))), by positivity, fun k hk0 hkdist => ?_⟩
  have hkpos : 0 < k := hk0
  rw [Real.dist_eq, sub_zero, abs_of_pos hkpos] at hkdist
  have hk_half : k ≤ 1 / 2 := (lt_of_lt_of_le hkdist (min_le_left _ _)).le
  have hk_sq : k ^ 2 < ε / (Real.pi + 1) := by
    have hlt : k < Real.sqrt (ε / (Real.pi + 1)) := lt_of_lt_of_le hkdist (min_le_right _ _)
    have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (ε / (Real.pi + 1))]) hlt
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hK := ellipticK_small_k hkpos.le hk_half
  rw [Real.dist_eq]
  have h1 : |ellipticK k - Real.pi / 2| ≤
      |ellipticK k - (Real.pi / 2) * (1 + k ^ 2 / 4 + 9 * k ^ 4 / 64)| +
      |(Real.pi / 2) * (1 + k ^ 2 / 4 + 9 * k ^ 4 / 64) - Real.pi / 2| :=
    abs_sub_le _ _ _
  have h2 : |(Real.pi / 2) * (1 + k ^ 2 / 4 + 9 * k ^ 4 / 64) - Real.pi / 2| =
      (Real.pi / 2) * (k ^ 2 / 4 + 9 * k ^ 4 / 64) := by
    have heq : (Real.pi / 2) * (1 + k ^ 2 / 4 + 9 * k ^ 4 / 64) - Real.pi / 2 =
        (Real.pi / 2) * (k ^ 2 / 4 + 9 * k ^ 4 / 64) := by ring
    rw [heq, abs_of_nonneg (by positivity)]
  have h3 : Real.pi * k ^ 6 + (Real.pi / 2) * (k ^ 2 / 4 + 9 * k ^ 4 / 64) ≤ Real.pi * k ^ 2 := by
    have hk2 : k ^ 2 ≤ 1 / 4 := by nlinarith
    have hk4 : k ^ 4 ≤ k ^ 2 / 4 := by nlinarith
    have hk6 : k ^ 6 ≤ k ^ 2 / 16 := by nlinarith
    nlinarith [Real.pi_pos]
  have h4 : Real.pi * k ^ 2 < ε := by
    have hmul := mul_lt_mul_of_pos_left hk_sq (by positivity : 0 < Real.pi + 1)
    rw [mul_div_cancel₀ _ (by positivity)] at hmul
    nlinarith [sq_nonneg k]
  linarith

lemma ellipticE_sub_one_le {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    0 ≤ ellipticE k - 1 ∧ ellipticE k - 1 ≤ (Real.pi / 2) * Real.sqrt (1 - k ^ 2) := by
  have hcos_int : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ = 1 := by
    rw [integral_cos, Real.sin_pi_div_two, Real.sin_zero, sub_zero]
  have hint1 : IntervalIntegrable (fun θ => Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)) volume 0 (Real.pi / 2) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint2 : IntervalIntegrable Real.cos volume 0 (Real.pi / 2) :=
    Real.continuous_cos.intervalIntegrable _ _
  have hdiff : ellipticE k - 1 =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) - Real.cos θ) := by
    rw [intervalIntegral.integral_sub hint1 hint2, hcos_int, ellipticE]
  rw [hdiff]
  constructor
  · have hnn : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
        0 ≤ Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) - Real.cos θ := by
      intro θ hθ
      have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      have hle : Real.cos θ ^ 2 ≤ 1 - k ^ 2 * Real.sin θ ^ 2 := by
        have hk2 : k ^ 2 ≤ 1 := by nlinarith
        nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.sin θ)]
      have : Real.cos θ ≤ Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) := by
        rw [← Real.sqrt_sq hcos_nn]; exact Real.sqrt_le_sqrt hle
      linarith
    exact intervalIntegral.integral_nonneg (by positivity) hnn
  · calc
      ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) - Real.cos θ)
          ≤ ∫ _ in (0 : ℝ)..(Real.pi / 2), Real.sqrt (1 - k ^ 2) := by
            apply intervalIntegral.integral_mono_on (by positivity) (hint1.sub hint2) intervalIntegrable_const
            intro θ hθ
            have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
            have hle : 1 - k ^ 2 * Real.sin θ ^ 2 ≤ (Real.cos θ + Real.sqrt (1 - k ^ 2)) ^ 2 := by
              have hq : 0 ≤ 1 - k ^ 2 := by nlinarith
              have h1 : 1 - k ^ 2 * Real.sin θ ^ 2 = Real.cos θ ^ 2 + (1 - k ^ 2) * Real.sin θ ^ 2 := by
                nlinarith [Real.cos_sq_add_sin_sq θ]
              have hs : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
              have hsq : Real.sqrt (1 - k ^ 2) ^ 2 = 1 - k ^ 2 := Real.sq_sqrt hq
              nlinarith [mul_nonneg hcos_nn (Real.sqrt_nonneg (1 - k ^ 2))]
            have : Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ≤ Real.cos θ + Real.sqrt (1 - k ^ 2) := by
              rw [Real.sqrt_le_left (by positivity)]; exact hle
            linarith
      _ = (Real.pi / 2) * Real.sqrt (1 - k ^ 2) := by simp

lemma one_sub_sq_mul_ellipticK_le {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) :
    0 ≤ (1 - k ^ 2) * ellipticK k ∧ (1 - k ^ 2) * ellipticK k ≤ (Real.pi / 2) * Real.sqrt (1 - k ^ 2) := by
  have hq : 0 < 1 - k ^ 2 := by nlinarith
  unfold ellipticK
  rw [← intervalIntegral.integral_const_mul]
  have hpos_den : ∀ θ : ℝ, 0 < Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) := fun θ =>
    Real.sqrt_pos.mpr (by nlinarith [Real.sin_sq_le_one θ, sq_nonneg (Real.sin θ)])
  have hint : IntervalIntegrable (fun θ => (1 - k ^ 2) * (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))⁻¹)
      volume 0 (Real.pi / 2) :=
    ((continuous_const.mul (Continuous.inv₀ (by fun_prop) fun θ => (hpos_den θ).ne'))).intervalIntegrable _ _
  constructor
  · exact intervalIntegral.integral_nonneg (by positivity) fun θ _ => mul_nonneg hq.le (inv_nonneg.mpr (hpos_den θ).le)
  · calc
      ∫ θ in (0 : ℝ)..(Real.pi / 2), (1 - k ^ 2) * (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))⁻¹
          ≤ ∫ _ in (0 : ℝ)..(Real.pi / 2), Real.sqrt (1 - k ^ 2) := by
            apply intervalIntegral.integral_mono_on (by positivity) hint intervalIntegrable_const
            intro θ _
            have hge : Real.sqrt (1 - k ^ 2) ≤ Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith [Real.sin_sq_le_one θ, sq_nonneg k])
            have hinv : (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))⁻¹ ≤ (Real.sqrt (1 - k ^ 2))⁻¹ :=
              inv_anti₀ (Real.sqrt_pos.mpr hq) hge
            calc
              (1 - k ^ 2) * (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))⁻¹
                  ≤ (1 - k ^ 2) * (Real.sqrt (1 - k ^ 2))⁻¹ := mul_le_mul_of_nonneg_left hinv hq.le
              _ = Real.sqrt (1 - k ^ 2) := by
                  have hne : Real.sqrt (1 - k ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
                  field_simp [hne]; exact (Real.sq_sqrt hq.le).symm
      _ = (Real.pi / 2) * Real.sqrt (1 - k ^ 2) := by simp

lemma tendsto_ellipticE_one : Tendsto ellipticE (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
  have hsq : Tendsto (fun k : ℝ => (Real.pi / 2) * Real.sqrt (1 - k ^ 2)) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have hcont : Continuous (fun k : ℝ => (Real.pi / 2) * Real.sqrt (1 - k ^ 2)) := by fun_prop
    simpa using (hcont.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => (1 : ℝ))
    (h := fun k => 1 + (Real.pi / 2) * Real.sqrt (1 - k ^ 2)) tendsto_const_nhds (by simpa using hsq.const_add 1) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with k hk1 hk0
    linarith [(ellipticE_sub_one_le (le_of_lt hk0) (le_of_lt hk1)).1]
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with k hk1 hk0
    linarith [(ellipticE_sub_one_le (le_of_lt hk0) (le_of_lt hk1)).2]

lemma tendsto_one_sub_sq_mul_ellipticK_one :
    Tendsto (fun k : ℝ => (1 - k ^ 2) * ellipticK k) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have hsq : Tendsto (fun k : ℝ => (Real.pi / 2) * Real.sqrt (1 - k ^ 2)) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have hcont : Continuous (fun k : ℝ => (Real.pi / 2) * Real.sqrt (1 - k ^ 2)) := by fun_prop
    simpa using (hcont.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with k hk1 hk0
    exact (one_sub_sq_mul_ellipticK_le (le_of_lt hk0) hk1).1
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with k hk1 hk0
    exact (one_sub_sq_mul_ellipticK_le (le_of_lt hk0) hk1).2

lemma tendsto_ellipticKc_one : Tendsto ellipticKc (nhdsWithin 1 (Set.Iio 1)) (nhds (Real.pi / 2)) := by
  unfold ellipticKc
  refine tendsto_ellipticK_zero.comp ?_
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hcont : Continuous (fun k : ℝ => Real.sqrt (1 - k ^ 2)) := by fun_prop
    simpa using (hcont.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with k hk1 hk0
    have h0 : 0 < k := hk0
    have h1 : k < 1 := hk1
    exact Real.sqrt_pos.mpr (by nlinarith)

lemma tendsto_salmonB_one : Tendsto salmonB (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  unfold salmonB
  have h1 : Tendsto (fun k : ℝ => (1 / 4 : ℝ) * Real.log k) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have hlog : Tendsto Real.log (nhdsWithin 1 (Set.Iio 1)) (nhds (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.mono_left nhdsWithin_le_nhds
    simpa [Real.log_one] using hlog.const_mul (1 / 4 : ℝ)
  have h2 : Tendsto (fun k : ℝ => (1 - k ^ 2) * ellipticK k * ellipticKc k / (2 * Real.pi))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    simpa using (tendsto_one_sub_sq_mul_ellipticK_one.mul tendsto_ellipticKc_one).div_const (2 * Real.pi)
  simpa using h1.add h2

lemma tendsto_sPlus_zero : Tendsto sPlus (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  unfold sPlus
  have h := tendsto_ellipticE_zero.const_mul (2 / Real.pi)
  have heq : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [Real.pi_ne_zero]
  rwa [heq] at h

lemma tendsto_sPlus_one : Tendsto sPlus (nhdsWithin 1 (Set.Iio 1)) (nhds (2 / Real.pi)) := by
  unfold sPlus
  simpa using tendsto_ellipticE_one.const_mul (2 / Real.pi)

lemma tendsto_sMinus_one : Tendsto sMinus (nhdsWithin 1 (Set.Iio 1)) (nhds (2 / Real.pi)) := by
  unfold sMinus
  have h1 : Tendsto (fun k : ℝ => 2 / (Real.pi * k)) (nhdsWithin 1 (Set.Iio 1)) (nhds (2 / Real.pi)) := by
    have hcont : ContinuousAt (fun k : ℝ => 2 / (Real.pi * k)) 1 :=
      continuousAt_const.div (continuousAt_const.mul continuousAt_id) (mul_ne_zero Real.pi_ne_zero one_ne_zero)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun k : ℝ => ellipticE k - (1 - k ^ 2) * ellipticK k) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
    simpa using tendsto_ellipticE_one.sub tendsto_one_sub_sq_mul_ellipticK_one
  simpa using h1.mul h2

lemma sMinus_small_k {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1 / 2) :
    |sMinus k - k / 2| ≤ 8 * k ^ 3 := by
  have hE := ellipticE_small_k hk0.le hk1
  have hK := ellipticK_small_k hk0.le hk1
  unfold sMinus
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : |ellipticE k - (1 - k ^ 2) * ellipticK k - (Real.pi / 4) * k ^ 2| ≤ 4 * Real.pi * k ^ 4 := by
    have hcomb : ellipticE k - (1 - k ^ 2) * ellipticK k - (Real.pi / 4) * k ^ 2 =
        (ellipticE k - (Real.pi / 2) * (1 - k ^ 2 / 4 - 3 * k ^ 4 / 64)) -
        (1 - k ^ 2) * (ellipticK k - (Real.pi / 2) * (1 + k ^ 2 / 4 + 9 * k ^ 4 / 64)) +
        Real.pi * (k ^ 4 / 32 + 9 * k ^ 6 / 128) := by ring
    rw [hcomb]
    have hq0 : 0 ≤ 1 - k ^ 2 := by nlinarith
    have hq1 : 1 - k ^ 2 ≤ 1 := by nlinarith
    have htri := abs_add_le
      ((ellipticE k - (Real.pi / 2) * (1 - k ^ 2 / 4 - 3 * k ^ 4 / 64)) -
        (1 - k ^ 2) * (ellipticK k - (Real.pi / 2) * (1 + k ^ 2 / 4 + 9 * k ^ 4 / 64)))
      (Real.pi * (k ^ 4 / 32 + 9 * k ^ 6 / 128))
    have htri2 := abs_sub
      (ellipticE k - (Real.pi / 2) * (1 - k ^ 2 / 4 - 3 * k ^ 4 / 64))
      ((1 - k ^ 2) * (ellipticK k - (Real.pi / 2) * (1 + k ^ 2 / 4 + 9 * k ^ 4 / 64)))
    rw [abs_mul, abs_of_nonneg hq0] at htri2
    have hrem : |Real.pi * (k ^ 4 / 32 + 9 * k ^ 6 / 128)| = Real.pi * (k ^ 4 / 32 + 9 * k ^ 6 / 128) :=
      abs_of_nonneg (by positivity)
    have hk6 : k ^ 6 ≤ k ^ 4 := by nlinarith [pow_nonneg hk0.le 4]
    have hKmul : (1 - k ^ 2) * |ellipticK k - (Real.pi / 2) * (1 + k ^ 2 / 4 + 9 * k ^ 4 / 64)| ≤ Real.pi * k ^ 6 := by
      nlinarith [abs_nonneg (ellipticK k - (Real.pi / 2) * (1 + k ^ 2 / 4 + 9 * k ^ 4 / 64))]
    have hE' : |ellipticE k - (Real.pi / 2) * (1 - k ^ 2 / 4 - 3 * k ^ 4 / 64)| ≤ (Real.pi / 2) * k ^ 4 := by
      nlinarith [hE, hpi]
    have hK' : (1 - k ^ 2) * |ellipticK k - (Real.pi / 2) * (1 + k ^ 2 / 4 + 9 * k ^ 4 / 64)| ≤ Real.pi * k ^ 4 := by
      nlinarith [hKmul, hpi]
    have hrem' : Real.pi * (k ^ 4 / 32 + 9 * k ^ 6 / 128) ≤ Real.pi * k ^ 4 := by
      nlinarith [hk6, hpi, pow_nonneg hk0.le 4]
    linarith
  have heq : 2 / (Real.pi * k) * (ellipticE k - (1 - k ^ 2) * ellipticK k) - k / 2 =
      2 / (Real.pi * k) * (ellipticE k - (1 - k ^ 2) * ellipticK k - (Real.pi / 4) * k ^ 2) := by
    field_simp [hk0.ne', hpi.ne']; ring
  rw [heq, abs_mul, abs_of_pos (by positivity : 0 < 2 / (Real.pi * k))]
  calc
    2 / (Real.pi * k) * |ellipticE k - (1 - k ^ 2) * ellipticK k - (Real.pi / 4) * k ^ 2|
        ≤ 2 / (Real.pi * k) * (4 * Real.pi * k ^ 4) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 8 * k ^ 3 := by field_simp [hk0.ne', hpi.ne']; ring

lemma tendsto_sMinus_zero : Tendsto sMinus (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min (1 / 2) (ε / 2), by positivity, fun k hk0 hkdist => ?_⟩
  have hkpos : 0 < k := hk0
  rw [Real.dist_eq, sub_zero, abs_of_pos hkpos] at hkdist
  have hk_half : k ≤ 1 / 2 := (lt_of_lt_of_le hkdist (min_le_left _ _)).le
  have hk_eps : k < ε / 2 := lt_of_lt_of_le hkdist (min_le_right _ _)
  -- From `sMinus k ≤ k/2 + 8 k^3`? Even simpler: `|sMinus k| ≤ 2 k` for `k ≤ 1/2`!
  have hE := ellipticE_small_k hkpos.le hk_half
  have hK := ellipticK_small_k hkpos.le hk_half
  have hs0 : 0 < sMinus k := by
    unfold sMinus
    exact mul_pos (by positivity) (sub_pos.mpr (one_sub_sq_mul_ellipticK_lt_ellipticE hkpos (by linarith)))
  rw [Real.dist_eq, sub_zero, abs_of_pos hs0]
  unfold sMinus
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdiff : ellipticE k - (1 - k ^ 2) * ellipticK k ≤ Real.pi * k ^ 2 := by
    have hE_hi := (abs_le.mp hE).2
    have hK_lo := (abs_le.mp hK).1
    have hq0 : 0 ≤ 1 - k ^ 2 := by nlinarith
    have hKmul : (1 - k ^ 2) * ((Real.pi / 2) * (1 + k ^ 2 / 4 + 9 * k ^ 4 / 64) - Real.pi * k ^ 6) ≤
        (1 - k ^ 2) * ellipticK k := mul_le_mul_of_nonneg_left (by linarith) hq0
    have hk2 : k ^ 2 ≤ 1 / 4 := by nlinarith
    have hk4 : k ^ 4 ≤ k ^ 2 / 4 := by nlinarith
    have hk6 : k ^ 6 ≤ k ^ 2 / 16 := by nlinarith
    have hk8 : k ^ 8 ≤ k ^ 2 / 64 := by nlinarith
    have h0 : 0 ≤ k ^ 2 := sq_nonneg k
    have hpoly : (Real.pi / 2) * (1 - k ^ 2 / 4 - 3 * k ^ 4 / 64) + (Real.pi / 2) * k ^ 6 -
        (1 - k ^ 2) * ((Real.pi / 2) * (1 + k ^ 2 / 4 + 9 * k ^ 4 / 64) - Real.pi * k ^ 6) =
        Real.pi * (k ^ 2 / 4 + k ^ 4 / 32 + 201 * k ^ 6 / 128 - k ^ 8) := by ring
    have hle_poly : Real.pi * (k ^ 2 / 4 + k ^ 4 / 32 + 201 * k ^ 6 / 128 - k ^ 8) ≤ Real.pi * k ^ 2 := by
      nlinarith [hpi, pow_nonneg hkpos.le 8]
    linarith
  calc
    2 / (Real.pi * k) * (ellipticE k - (1 - k ^ 2) * ellipticK k)
        ≤ 2 / (Real.pi * k) * (Real.pi * k ^ 2) := mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ = 2 * k := by field_simp [hkpos.ne', hpi.ne']
    _ < ε := by linarith

/-! ### Branch inverses `kPlus`, `kMinus` and Theorem 2(a) -/

lemma exists_unique_kPlus {s : ℝ} (hs1 : 2 / Real.pi < s) (hs2 : s < 1) :
    ∃! k : ℝ, k ∈ Set.Ioo (0 : ℝ) 1 ∧ sPlus k = s := by
  -- Use IVT between small `a > 0` (where `sPlus a > s`) and `b < 1` (where `sPlus b < s`)
  obtain ⟨a, ⟨ha0, ha_lt⟩, ha_gt⟩ : ∃ a ∈ Set.Ioo (0 : ℝ) 1, s < sPlus a := by
    have hev : {k : ℝ | s < sPlus k} ∈ nhdsWithin 0 (Set.Ioi 0) :=
      tendsto_sPlus_zero.eventually (Ioi_mem_nhds hs2)
    rw [Metric.mem_nhdsWithin_iff] at hev
    obtain ⟨δ, hδ, h⟩ := hev
    set a0 : ℝ := min (1 / 2) (δ / 2)
    have ha0_pos : 0 < a0 := lt_min (by norm_num) (by linarith)
    have ha0_lt1 : a0 < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have ha0_ltδ : a0 < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have ha0_ball : a0 ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ha0_pos]
      exact ha0_ltδ
    exact ⟨a0, ⟨ha0_pos, ha0_lt1⟩, h ⟨ha0_ball, ha0_pos⟩⟩
  obtain ⟨b, hb_mem, hb_lt⟩ : ∃ b ∈ Set.Ioo (0 : ℝ) 1, sPlus b < s := by
    have hev : {k : ℝ | sPlus k < s} ∈ nhdsWithin 1 (Set.Iio 1) :=
      tendsto_sPlus_one.eventually (Iio_mem_nhds hs1)
    rw [Metric.mem_nhdsWithin_iff] at hev
    obtain ⟨δ, hδ, h⟩ := hev
    set b0 : ℝ := max (1 / 2) (1 - δ / 2)
    have hb0_pos : 0 < b0 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hb0_lt1 : b0 < 1 := max_lt (by norm_num) (by linarith)
    have hb0_ge : 1 - δ / 2 ≤ b0 := le_max_right _ _
    have hb0_ball : b0 ∈ Metric.ball (1 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
      linarith
    exact ⟨b0, ⟨hb0_pos, hb0_lt1⟩, h ⟨hb0_ball, hb0_lt1⟩⟩
  have hab : a < b := by
    by_contra hba
    push Not at hba
    rcases eq_or_lt_of_le hba with rfl | hlt
    · linarith
    · have := sPlus_strictAntiOn hb_mem ⟨ha0, ha_lt⟩ hlt
      linarith
  have hcont : ContinuousOn sPlus (Set.Icc a b) := fun k hk =>
    (hasDerivAt_sPlus (lt_of_lt_of_le ha0 hk.1) (lt_of_le_of_lt hk.2 hb_mem.2)).continuousAt.continuousWithinAt
  obtain ⟨k, hk_Icc, hks⟩ := intermediate_value_Icc' hab.le hcont ⟨hb_lt.le, ha_gt.le⟩
  refine ⟨k, ⟨⟨lt_of_lt_of_le ha0 hk_Icc.1, lt_of_le_of_lt hk_Icc.2 hb_mem.2⟩, hks⟩, ?_⟩
  rintro k' ⟨hk'mem, hk's⟩
  exact sPlus_strictAntiOn.injOn hk'mem ⟨lt_of_lt_of_le ha0 hk_Icc.1, lt_of_le_of_lt hk_Icc.2 hb_mem.2⟩ (hk's.trans hks.symm)

lemma exists_unique_kMinus {s : ℝ} (hs0 : 0 < s) (hs1 : s < 2 / Real.pi) :
    ∃! k : ℝ, k ∈ Set.Ioo (0 : ℝ) 1 ∧ sMinus k = s := by
  obtain ⟨a, ha_mem, ha_lt⟩ : ∃ a ∈ Set.Ioo (0 : ℝ) 1, sMinus a < s := by
    have hev : {k : ℝ | sMinus k < s} ∈ nhdsWithin 0 (Set.Ioi 0) :=
      tendsto_sMinus_zero.eventually (Iio_mem_nhds hs0)
    rw [Metric.mem_nhdsWithin_iff] at hev
    obtain ⟨δ, hδ, h⟩ := hev
    set a0 : ℝ := min (1 / 2) (δ / 2)
    have ha0_pos : 0 < a0 := lt_min (by norm_num) (by linarith)
    have ha0_lt1 : a0 < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have ha0_ltδ : a0 < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have ha0_ball : a0 ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ha0_pos]
      exact ha0_ltδ
    exact ⟨a0, ⟨ha0_pos, ha0_lt1⟩, h ⟨ha0_ball, ha0_pos⟩⟩
  obtain ⟨b, hb_mem, hb_gt⟩ : ∃ b ∈ Set.Ioo (0 : ℝ) 1, s < sMinus b := by
    have hev : {k : ℝ | s < sMinus k} ∈ nhdsWithin 1 (Set.Iio 1) :=
      tendsto_sMinus_one.eventually (Ioi_mem_nhds hs1)
    rw [Metric.mem_nhdsWithin_iff] at hev
    obtain ⟨δ, hδ, h⟩ := hev
    set b0 : ℝ := max (1 / 2) (1 - δ / 2)
    have hb0_pos : 0 < b0 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hb0_lt1 : b0 < 1 := max_lt (by norm_num) (by linarith)
    have hb0_ge : 1 - δ / 2 ≤ b0 := le_max_right _ _
    have hb0_ball : b0 ∈ Metric.ball (1 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
      linarith
    exact ⟨b0, ⟨hb0_pos, hb0_lt1⟩, h ⟨hb0_ball, hb0_lt1⟩⟩
  have hab : a < b := by
    by_contra hba
    push Not at hba
    rcases eq_or_lt_of_le hba with rfl | hlt
    · linarith
    · have := sMinus_strictMonoOn hb_mem ha_mem hlt
      linarith
  have hcont : ContinuousOn sMinus (Set.Icc a b) := fun k hk =>
    (hasDerivAt_sMinus (lt_of_lt_of_le ha_mem.1 hk.1) (lt_of_le_of_lt hk.2 hb_mem.2)).continuousAt.continuousWithinAt
  obtain ⟨k, hk_Icc, hks⟩ := intermediate_value_Icc hab.le hcont ⟨ha_lt.le, hb_gt.le⟩
  refine ⟨k, ⟨⟨lt_of_lt_of_le ha_mem.1 hk_Icc.1, lt_of_le_of_lt hk_Icc.2 hb_mem.2⟩, hks⟩, ?_⟩
  rintro k' ⟨hk'mem, hk's⟩
  exact sMinus_strictMonoOn.injOn hk'mem ⟨lt_of_lt_of_le ha_mem.1 hk_Icc.1, lt_of_le_of_lt hk_Icc.2 hb_mem.2⟩ (hk's.trans hks.symm)

/-- Inverse elliptic modulus `k_+(s) ∈ (0, 1)` on the plus branch `s ∈ (2/π, 1)`. -/
noncomputable def kPlus (s : ℝ) : ℝ :=
  if h : 2 / Real.pi < s ∧ s < 1 then (exists_unique_kPlus h.1 h.2).choose else 1

/-- Inverse elliptic modulus `k_-(s) ∈ (0, 1)` on the minus branch `s ∈ (0, 2/π)`. -/
noncomputable def kMinus (s : ℝ) : ℝ :=
  if h : 0 < s ∧ s < 2 / Real.pi then (exists_unique_kMinus h.1 h.2).choose else 1

lemma kPlus_spec {s : ℝ} (hs1 : 2 / Real.pi < s) (hs2 : s < 1) :
    kPlus s ∈ Set.Ioo (0 : ℝ) 1 ∧ sPlus (kPlus s) = s := by
  unfold kPlus
  rw [dif_pos ⟨hs1, hs2⟩]
  exact (exists_unique_kPlus hs1 hs2).choose_spec.1

lemma kMinus_spec {s : ℝ} (hs0 : 0 < s) (hs1 : s < 2 / Real.pi) :
    kMinus s ∈ Set.Ioo (0 : ℝ) 1 ∧ sMinus (kMinus s) = s := by
  unfold kMinus
  rw [dif_pos ⟨hs0, hs1⟩]
  exact (exists_unique_kMinus hs0 hs1).choose_spec.1

lemma kPlus_sPlus {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) : kPlus (sPlus k) = k := by
  have hs1 : 2 / Real.pi < sPlus k := by
    have hE := (ellipticE_sub_one_le hk0.le hk1.le).1
    have hne : sPlus k ≠ 2 / Real.pi := by
      -- Since `sPlus` is strictly decreasing and tends to `2/π` as `k → 1⁻`
      intro heq
      have hmid : (k + 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hlt := sPlus_strictAntiOn ⟨hk0, hk1⟩ hmid (by linarith)
      have hge : 2 / Real.pi ≤ sPlus ((k + 1) / 2) := by
        unfold sPlus
        have := (ellipticE_sub_one_le hmid.1.le hmid.2.le).1
        have hpi : 0 < 2 / Real.pi := by positivity
        nlinarith
      linarith
    have hge : 2 / Real.pi ≤ sPlus k := by
      unfold sPlus
      have hpi : 0 < 2 / Real.pi := by positivity
      nlinarith
    exact lt_of_le_of_ne hge hne.symm
  have hs2 : sPlus k < 1 := by
    have hmid : k / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hlt := sPlus_strictAntiOn hmid ⟨hk0, hk1⟩ (by linarith)
    have hle : sPlus (k / 2) ≤ 1 := by
      unfold sPlus ellipticE
      have hpi : 0 < 2 / Real.pi := by positivity
      have hE_le : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sqrt (1 - (k / 2) ^ 2 * Real.sin θ ^ 2) ≤ Real.pi / 2 := by
        calc
          ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sqrt (1 - (k / 2) ^ 2 * Real.sin θ ^ 2)
              ≤ ∫ _ in (0 : ℝ)..(Real.pi / 2), (1 : ℝ) := by
                apply intervalIntegral.integral_mono_on (by positivity)
                  ((by fun_prop : Continuous _).intervalIntegrable _ _) intervalIntegrable_const
                intro θ _
                rw [Real.sqrt_le_one]; nlinarith [sq_nonneg (k / 2 * Real.sin θ)]
          _ = Real.pi / 2 := by simp
      have : 2 / Real.pi * (Real.pi / 2) = 1 := by field_simp [Real.pi_ne_zero]
      nlinarith
    linarith
  have hspec := kPlus_spec hs1 hs2
  exact sPlus_strictAntiOn.injOn hspec.1 ⟨hk0, hk1⟩ hspec.2

lemma kMinus_sMinus {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) : kMinus (sMinus k) = k := by
  have hs0 : 0 < sMinus k := by
    unfold sMinus
    exact mul_pos (by positivity) (sub_pos.mpr (one_sub_sq_mul_ellipticK_lt_ellipticE hk0 hk1))
  have hs1 : sMinus k < 2 / Real.pi := by
    have hmid : (k + 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hlt := sMinus_strictMonoOn ⟨hk0, hk1⟩ hmid (by linarith)
    have hle : sMinus ((k + 1) / 2) ≤ 2 / Real.pi := by
      -- Since `sMinus` is strictly increasing and tends to `2/π` at `1⁻`
      by_contra hgt
      push Not at hgt
      have hev : {k' : ℝ | sMinus k' < sMinus ((k + 1) / 2)} ∈ nhdsWithin 1 (Set.Iio 1) :=
        tendsto_sMinus_one.eventually (Iio_mem_nhds hgt)
      rw [Metric.mem_nhdsWithin_iff] at hev
      obtain ⟨δ, hδ, h⟩ := hev
      let k' := max ((k + 1) / 2 + (1 - (k + 1) / 2) / 2) (1 - δ / 2)
      have hk'lt1 : k' < 1 := max_lt (by linarith) (by linarith)
      have hk'gt : (k + 1) / 2 < k' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hk'ge : 1 - δ / 2 ≤ k' := le_max_right _ _
      have hk'ball : k' ∈ Metric.ball (1 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith
      have hsm_lt : sMinus k' < sMinus ((k + 1) / 2) := h ⟨hk'ball, hk'lt1⟩
      have hsm_gt := sMinus_strictMonoOn hmid ⟨by linarith, hk'lt1⟩ hk'gt
      linarith
    linarith
  have hspec := kMinus_spec hs0 hs1
  exact sMinus_strictMonoOn.injOn hspec.1 ⟨hk0, hk1⟩ hspec.2

lemma kPlus_strictAntiOn : StrictAntiOn kPlus (Set.Ioo (2 / Real.pi) 1) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt'
  · have h1 := (kPlus_spec hs₁.1 hs₁.2).2
    have h2 := (kPlus_spec hs₂.1 hs₂.2).2
    rw [heq] at h1; linarith
  · have := sPlus_strictAntiOn (kPlus_spec hs₁.1 hs₁.2).1 (kPlus_spec hs₂.1 hs₂.2).1 hlt'
    rw [(kPlus_spec hs₁.1 hs₁.2).2, (kPlus_spec hs₂.1 hs₂.2).2] at this
    linarith

lemma kMinus_strictMonoOn : StrictMonoOn kMinus (Set.Ioo (0 : ℝ) (2 / Real.pi)) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt'
  · have h1 := (kMinus_spec hs₁.1 hs₁.2).2
    have h2 := (kMinus_spec hs₂.1 hs₂.2).2
    rw [heq] at h2; linarith
  · have := sMinus_strictMonoOn (kMinus_spec hs₂.1 hs₂.2).1 (kMinus_spec hs₁.1 hs₁.2).1 hlt'
    rw [(kMinus_spec hs₁.1 hs₁.2).2, (kMinus_spec hs₂.1 hs₂.2).2] at this
    linarith

lemma tendsto_kPlus_join : Tendsto kPlus (nhdsWithin (2 / Real.pi) (Set.Ioi (2 / Real.pi))) (nhds 1) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let k₀ : ℝ := max (1 / 2) (1 - ε / 2)
  have hk₀_mem : k₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) (by linarith)⟩
  have hs₀_gt : 2 / Real.pi < sPlus k₀ := by
    have hmid : (k₀ + 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hk₀_mem.1], by linarith [hk₀_mem.2]⟩
    have hlt := sPlus_strictAntiOn hk₀_mem hmid (by linarith [hk₀_mem.2])
    have hge : 2 / Real.pi ≤ sPlus ((k₀ + 1) / 2) := by
      unfold sPlus
      have := (ellipticE_sub_one_le hmid.1.le hmid.2.le).1
      have hpi : 0 < 2 / Real.pi := by positivity
      nlinarith
    linarith
  have h2pi_lt1 : 2 / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  refine ⟨min (sPlus k₀ - 2 / Real.pi) (1 - 2 / Real.pi),
    lt_min (by linarith) (by linarith),
    fun s hs_gt hs_dist => ?_⟩
  have hs_mem : s ∈ Set.Ioo (2 / Real.pi) 1 := by
    refine ⟨hs_gt, ?_⟩
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)] at hs_dist
    linarith [lt_of_lt_of_le hs_dist (min_le_right _ _)]
  have hs_lt : s < sPlus k₀ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)] at hs_dist
    linarith [lt_of_lt_of_le hs_dist (min_le_left _ _)]
  have hk_gt : k₀ < kPlus s := by
    have hs₀_lt : sPlus k₀ < 1 := by
      have hspec := kPlus_sPlus hk₀_mem.1 hk₀_mem.2
      have hmid : k₀ / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hk₀_mem.1], by linarith [hk₀_mem.2]⟩
      have hlt := sPlus_strictAntiOn hmid hk₀_mem (by linarith [hk₀_mem.1])
      have hle : sPlus (k₀ / 2) ≤ 1 := by
        unfold sPlus ellipticE
        have hE_le : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sqrt (1 - (k₀ / 2) ^ 2 * Real.sin θ ^ 2) ≤ Real.pi / 2 := by
          calc
            ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sqrt (1 - (k₀ / 2) ^ 2 * Real.sin θ ^ 2)
                ≤ ∫ _ in (0 : ℝ)..(Real.pi / 2), (1 : ℝ) := by
                  apply intervalIntegral.integral_mono_on (by positivity)
                    ((by fun_prop : Continuous _).intervalIntegrable _ _) intervalIntegrable_const
                  intro θ _; rw [Real.sqrt_le_one]; nlinarith [sq_nonneg (k₀ / 2 * Real.sin θ)]
            _ = Real.pi / 2 := by simp
        have : 2 / Real.pi * (Real.pi / 2) = 1 := by field_simp [Real.pi_ne_zero]
        nlinarith [Real.pi_pos]
      linarith
    have := kPlus_strictAntiOn hs_mem ⟨hs₀_gt, hs₀_lt⟩ hs_lt
    rwa [kPlus_sPlus hk₀_mem.1 hk₀_mem.2] at this
  have hk_lt1 : kPlus s < 1 := (kPlus_spec hs_mem.1 hs_mem.2).1.2
  rw [Real.dist_eq, abs_of_neg (by linarith)]
  linarith [le_max_right (1 / 2 : ℝ) (1 - ε / 2)]

lemma tendsto_kMinus_join : Tendsto kMinus (nhdsWithin (2 / Real.pi) (Set.Iio (2 / Real.pi))) (nhds 1) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let k₀ : ℝ := max (1 / 2) (1 - ε / 2)
  have hk₀_mem : k₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) (by linarith)⟩
  have hs₀_pos : 0 < sMinus k₀ := by
    unfold sMinus
    exact mul_pos (by positivity) (sub_pos.mpr (one_sub_sq_mul_ellipticK_lt_ellipticE hk₀_mem.1 hk₀_mem.2))
  have hs₀_lt : sMinus k₀ < 2 / Real.pi := by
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
  refine ⟨min (2 / Real.pi - sMinus k₀) (2 / Real.pi),
    lt_min (by linarith) (by positivity), fun s hs_lt hs_dist => ?_⟩
  have hs_mem : s ∈ Set.Ioo (0 : ℝ) (2 / Real.pi) := by
    refine ⟨?_, hs_lt⟩
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)] at hs_dist
    linarith [lt_of_lt_of_le hs_dist (min_le_right _ _)]
  have hs_gt : sMinus k₀ < s := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)] at hs_dist
    linarith [lt_of_lt_of_le hs_dist (min_le_left _ _)]
  have hk_gt : k₀ < kMinus s := by
    have := kMinus_strictMonoOn ⟨hs₀_pos, hs₀_lt⟩ hs_mem hs_gt
    rwa [kMinus_sMinus hk₀_mem.1 hk₀_mem.2] at this
  have hk_lt1 : kMinus s < 1 := (kMinus_spec hs_mem.1 hs_mem.2).1.2
  rw [Real.dist_eq, abs_of_neg (by linarith)]
  linarith [le_max_right (1 / 2 : ℝ) (1 - ε / 2)]

lemma continuousAt_kPlus {s : ℝ} (hs1 : 2 / Real.pi < s) (hs2 : s < 1) : ContinuousAt kPlus s := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  set k := kPlus s
  have hk : k ∈ Set.Ioo (0 : ℝ) 1 := (kPlus_spec hs1 hs2).1
  have hks : sPlus k = s := (kPlus_spec hs1 hs2).2
  set η : ℝ := min (ε / 2) (min (k / 2) ((1 - k) / 2))
  have hη : 0 < η := lt_min (by linarith) (lt_min (by linarith [hk.1]) (by linarith [hk.2]))
  have hη1 : η ≤ k / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hη2 : η ≤ (1 - k) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hklo : k - η ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hk.1], by linarith [hk.2]⟩
  have hkhi : k + η ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hk.1], by linarith [hk.2]⟩
  have hslo : sPlus (k + η) < s := by rw [← hks]; exact sPlus_strictAntiOn hk hkhi (by linarith)
  have hshi : s < sPlus (k - η) := by rw [← hks]; exact sPlus_strictAntiOn hklo hk (by linarith)
  set δ : ℝ := min (min (s - sPlus (k + η)) (sPlus (k - η) - s)) (min (s - 2 / Real.pi) (1 - s))
  have hδ : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
  refine ⟨δ, hδ, fun s' hs' => ?_⟩
  rw [Real.dist_eq, abs_lt] at hs'
  have hs'_mem : s' ∈ Set.Ioo (2 / Real.pi) 1 := by
    have h1 := min_le_right (min (s - sPlus (k + η)) (sPlus (k - η) - s)) (min (s - 2 / Real.pi) (1 - s))
    have h2 := min_le_left (s - 2 / Real.pi) (1 - s)
    have h3 := min_le_right (s - 2 / Real.pi) (1 - s)
    exact ⟨by linarith, by linarith⟩
  have hs'_lo : sPlus (k + η) < s' := by
    have h1 := min_le_left (min (s - sPlus (k + η)) (sPlus (k - η) - s)) (min (s - 2 / Real.pi) (1 - s))
    have h2 := min_le_left (s - sPlus (k + η)) (sPlus (k - η) - s)
    linarith
  have hs'_hi : s' < sPlus (k - η) := by
    have h1 := min_le_left (min (s - sPlus (k + η)) (sPlus (k - η) - s)) (min (s - 2 / Real.pi) (1 - s))
    have h2 := min_le_right (s - sPlus (k + η)) (sPlus (k - η) - s)
    linarith
  have hk'_hi : kPlus s' < k + η := by
    have hlt := kPlus_strictAntiOn (by
      have hspec := kPlus_sPlus hkhi.1 hkhi.2
      exact ⟨by
        have := (kPlus_spec hs'_mem.1 hs'_mem.2).1
        -- `sPlus (k + η) > 2/π`
        have hmid : (k + η + 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hkhi.1], by linarith [hkhi.2]⟩
        have hlt2 := sPlus_strictAntiOn hkhi hmid (by linarith [hkhi.2])
        have hge : 2 / Real.pi ≤ sPlus ((k + η + 1) / 2) := by
          unfold sPlus
          have := (ellipticE_sub_one_le hmid.1.le hmid.2.le).1
          have hpi : 0 < 2 / Real.pi := by positivity
          nlinarith
        linarith, lt_trans hs'_lo hs'_mem.2⟩) hs'_mem hs'_lo
    rwa [kPlus_sPlus hkhi.1 hkhi.2] at hlt
  have hk'_lo : k - η < kPlus s' := by
    have hlt := kPlus_strictAntiOn hs'_mem ⟨lt_trans hs'_mem.1 hs'_hi, by
      have hmid : (k - η) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hklo.1], by linarith [hklo.2]⟩
      have hlt2 := sPlus_strictAntiOn hmid hklo (by linarith [hklo.1])
      have hle : sPlus ((k - η) / 2) ≤ 1 := by
        unfold sPlus ellipticE
        have hE_le : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sqrt (1 - ((k - η) / 2) ^ 2 * Real.sin θ ^ 2) ≤ Real.pi / 2 := by
          calc
            ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sqrt (1 - ((k - η) / 2) ^ 2 * Real.sin θ ^ 2)
                ≤ ∫ _ in (0 : ℝ)..(Real.pi / 2), (1 : ℝ) := by
                  apply intervalIntegral.integral_mono_on (by positivity)
                    ((by fun_prop : Continuous _).intervalIntegrable _ _) intervalIntegrable_const
                  intro θ _; rw [Real.sqrt_le_one]; nlinarith [sq_nonneg ((k - η) / 2 * Real.sin θ)]
            _ = Real.pi / 2 := by simp
        have : 2 / Real.pi * (Real.pi / 2) = 1 := by field_simp [Real.pi_ne_zero]
        nlinarith [Real.pi_pos]
      linarith⟩ hs'_hi
    rwa [kPlus_sPlus hklo.1 hklo.2] at hlt
  rw [Real.dist_eq, abs_lt]
  have hη_le : η ≤ ε / 2 := min_le_left _ _
  exact ⟨by linarith, by linarith⟩

lemma continuousAt_kMinus {s : ℝ} (hs0 : 0 < s) (hs1 : s < 2 / Real.pi) : ContinuousAt kMinus s := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  set k := kMinus s
  have hk : k ∈ Set.Ioo (0 : ℝ) 1 := (kMinus_spec hs0 hs1).1
  have hks : sMinus k = s := (kMinus_spec hs0 hs1).2
  set η : ℝ := min (ε / 2) (min (k / 2) ((1 - k) / 2))
  have hη : 0 < η := lt_min (by linarith) (lt_min (by linarith [hk.1]) (by linarith [hk.2]))
  have hη1 : η ≤ k / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hη2 : η ≤ (1 - k) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hklo : k - η ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hk.1], by linarith [hk.2]⟩
  have hkhi : k + η ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hk.1], by linarith [hk.2]⟩
  have hslo : sMinus (k - η) < s := by rw [← hks]; exact sMinus_strictMonoOn hklo hk (by linarith)
  have hshi : s < sMinus (k + η) := by rw [← hks]; exact sMinus_strictMonoOn hk hkhi (by linarith)
  set δ : ℝ := min (min (s - sMinus (k - η)) (sMinus (k + η) - s)) (min s (2 / Real.pi - s))
  have hδ : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
  refine ⟨δ, hδ, fun s' hs' => ?_⟩
  rw [Real.dist_eq, abs_lt] at hs'
  have hs'_mem : s' ∈ Set.Ioo (0 : ℝ) (2 / Real.pi) := by
    have h1 := min_le_right (min (s - sMinus (k - η)) (sMinus (k + η) - s)) (min s (2 / Real.pi - s))
    have h2 := min_le_left s (2 / Real.pi - s)
    have h3 := min_le_right s (2 / Real.pi - s)
    exact ⟨by linarith, by linarith⟩
  have hs'_lo : sMinus (k - η) < s' := by
    have h1 := min_le_left (min (s - sMinus (k - η)) (sMinus (k + η) - s)) (min s (2 / Real.pi - s))
    have h2 := min_le_left (s - sMinus (k - η)) (sMinus (k + η) - s)
    linarith
  have hs'_hi : s' < sMinus (k + η) := by
    have h1 := min_le_left (min (s - sMinus (k - η)) (sMinus (k + η) - s)) (min s (2 / Real.pi - s))
    have h2 := min_le_right (s - sMinus (k - η)) (sMinus (k + η) - s)
    linarith
  have hk'_lo : k - η < kMinus s' := by
    have hpos : 0 < sMinus (k - η) := by
      unfold sMinus
      exact mul_pos (div_pos (by norm_num) (mul_pos Real.pi_pos hklo.1))
        (sub_pos.mpr (one_sub_sq_mul_ellipticK_lt_ellipticE hklo.1 hklo.2))
    have hlt := kMinus_strictMonoOn ⟨hpos, lt_trans hs'_lo hs'_mem.2⟩ hs'_mem hs'_lo
    rwa [kMinus_sMinus hklo.1 hklo.2] at hlt
  have hk'_hi : kMinus s' < k + η := by
    have hhi : sMinus (k + η) < 2 / Real.pi := by
      have hmid : (k + η + 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hkhi.1], by linarith [hkhi.2]⟩
      have hlt2 := sMinus_strictMonoOn hkhi hmid (by linarith [hkhi.2])
      have hle : sMinus ((k + η + 1) / 2) ≤ 2 / Real.pi := by
        by_contra hgt; push Not at hgt
        have hev : {k' : ℝ | sMinus k' < sMinus ((k + η + 1) / 2)} ∈ nhdsWithin 1 (Set.Iio 1) :=
          tendsto_sMinus_one.eventually (Iio_mem_nhds hgt)
        rw [Metric.mem_nhdsWithin_iff] at hev
        obtain ⟨δ', hδ', h⟩ := hev
        let k' := max ((k + η + 1) / 2 + (1 - (k + η + 1) / 2) / 2) (1 - δ' / 2)
        have hk'lt1 : k' < 1 := max_lt (by linarith [hkhi.2]) (by linarith)
        have hk'gt : (k + η + 1) / 2 < k' := lt_of_lt_of_le (by linarith [hkhi.2]) (le_max_left _ _)
        have hk'ge : 1 - δ' / 2 ≤ k' := le_max_right _ _
        have hk'ball : k' ∈ Metric.ball (1 : ℝ) δ' := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith
        have hsm_lt : sMinus k' < sMinus ((k + η + 1) / 2) := h ⟨hk'ball, hk'lt1⟩
        have hsm_gt := sMinus_strictMonoOn hmid ⟨by linarith [hkhi.1], hk'lt1⟩ hk'gt
        linarith
      linarith
    have hlt := kMinus_strictMonoOn hs'_mem ⟨lt_trans hs'_mem.1 hs'_hi, hhi⟩ hs'_hi
    rwa [kMinus_sMinus hkhi.1 hkhi.2] at hlt
  rw [Real.dist_eq, abs_lt]
  have hη_le : η ≤ ε / 2 := min_le_left _ _
  exact ⟨by linarith, by linarith⟩

lemma hasDerivAt_kPlus {s : ℝ} (hs1 : 2 / Real.pi < s) (hs2 : s < 1) :
    HasDerivAt kPlus ((2 * (ellipticE (kPlus s) - ellipticK (kPlus s)) / (Real.pi * kPlus s))⁻¹) s := by
  have hk := (kPlus_spec hs1 hs2).1
  have hks := (kPlus_spec hs1 hs2).2
  have hd := hasDerivAt_sPlus hk.1 hk.2
  have hne : 2 * (ellipticE (kPlus s) - ellipticK (kPlus s)) / (Real.pi * kPlus s) ≠ 0 := by
    have hlt : ellipticE (kPlus s) - ellipticK (kPlus s) < 0 := sub_neg.mpr (ellipticE_lt_ellipticK hk.1 hk.2)
    have hden : 0 < Real.pi * kPlus s := mul_pos Real.pi_pos hk.1
    exact (div_neg_of_neg_of_pos (by linarith) hden).ne
  have hinv : ∀ᶠ s' in nhds s, sPlus (kPlus s') = s' := by
    filter_upwards [Ioo_mem_nhds hs1 hs2] with s' hs'
    exact (kPlus_spec hs'.1 hs'.2).2
  exact HasDerivAt.of_local_left_inverse (continuousAt_kPlus hs1 hs2) hd hne hinv

lemma hasDerivAt_kMinus {s : ℝ} (hs0 : 0 < s) (hs1 : s < 2 / Real.pi) :
    HasDerivAt kMinus ((2 * (ellipticK (kMinus s) - ellipticE (kMinus s)) / (Real.pi * kMinus s ^ 2))⁻¹) s := by
  have hk := (kMinus_spec hs0 hs1).1
  have hks := (kMinus_spec hs0 hs1).2
  have hd := hasDerivAt_sMinus hk.1 hk.2
  have hne : 2 * (ellipticK (kMinus s) - ellipticE (kMinus s)) / (Real.pi * kMinus s ^ 2) ≠ 0 := by
    have hpos : 0 < ellipticK (kMinus s) - ellipticE (kMinus s) := sub_pos.mpr (ellipticE_lt_ellipticK hk.1 hk.2)
    have hden : 0 < Real.pi * kMinus s ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos hk.1)
    exact (div_pos (by linarith) hden).ne'
  have hinv : ∀ᶠ s' in nhds s, sMinus (kMinus s') = s' := by
    filter_upwards [Ioo_mem_nhds hs0 hs1] with s' hs'
    exact (kMinus_spec hs'.1 hs'.2).2
  exact HasDerivAt.of_local_left_inverse (continuousAt_kMinus hs0 hs1) hd hne hinv

/-- Salmon's binary LP rate `r(s)` (eq. (5) of the manuscript) on `(0, 1)`. -/
noncomputable def salmonRate (s : ℝ) : ℝ :=
  if 2 / Real.pi < s then (1 / 2 : ℝ) * Real.log 2 + salmonB (kPlus s)
  else if s < 2 / Real.pi then (1 / 2 : ℝ) * Real.log 2 - salmonB (kMinus s)
  else (1 / 2 : ℝ) * Real.log 2

/-- Salmon's elliptic parameter `c(s) > 0` (eq. (5) of the manuscript) on `(0, 1)`. -/
noncomputable def salmonC (s : ℝ) : ℝ :=
  if 2 / Real.pi < s then (kPlus s)⁻¹
  else if s < 2 / Real.pi then kMinus s
  else 1

/-- Exact derivative `r'(s)` (eq. (17) of the manuscript) on `(0, 1)`. -/
noncomputable def salmonRateDeriv (s : ℝ) : ℝ :=
  if 2 / Real.pi < s then (1 / 2 : ℝ) * ellipticKc (kPlus s)
  else if s < 2 / Real.pi then (1 / 2 : ℝ) * kMinus s * ellipticKc (kMinus s)
  else Real.pi / 4

lemma salmonC_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : 0 < salmonC s := by
  unfold salmonC
  split_ifs with h1 h2
  · exact inv_pos.mpr (kPlus_spec h1 hs1).1.1
  · exact (kMinus_spec hs0 h2).1.1
  · exact one_pos

lemma continuousOn_salmonC : ContinuousOn salmonC (Set.Ioo (0 : ℝ) 1) := by
  intro s hs
  apply ContinuousAt.continuousWithinAt
  rcases lt_trichotomy s (2 / Real.pi) with hlt | heq | hgt
  · have hev : salmonC =ᶠ[nhds s] kMinus := by
      filter_upwards [Ioo_mem_nhds hs.1 hlt] with s' hs'
      unfold salmonC
      rw [if_neg (not_lt.mpr hs'.2.le), if_pos hs'.2]
    exact (continuousAt_kMinus hs.1 hlt).congr hev.symm
  · subst heq
    rw [continuousAt_iff_continuous_left'_right']
    have hval : salmonC (2 / Real.pi) = 1 := by unfold salmonC; simp
    constructor
    · rw [ContinuousWithinAt, hval]
      have hev : salmonC =ᶠ[nhdsWithin (2 / Real.pi) (Set.Iio (2 / Real.pi))] kMinus := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hs.1)] with s' hs1 hs0
        have hlt' : s' < 2 / Real.pi := hs1
        unfold salmonC
        rw [if_neg (not_lt.mpr hlt'.le), if_pos hlt']
      exact tendsto_kMinus_join.congr' hev.symm
    · rw [ContinuousWithinAt, hval]
      have hev : salmonC =ᶠ[nhdsWithin (2 / Real.pi) (Set.Ioi (2 / Real.pi))] (fun s' => (kPlus s')⁻¹) := by
        filter_upwards [self_mem_nhdsWithin] with s' hs1
        have hgt' : 2 / Real.pi < s' := hs1
        unfold salmonC
        rw [if_pos hgt']
      have hinv : Tendsto (fun s' => (kPlus s')⁻¹)
          (nhdsWithin (2 / Real.pi) (Set.Ioi (2 / Real.pi))) (nhds 1) := by
        simpa using tendsto_kPlus_join.inv₀ one_ne_zero
      exact hinv.congr' hev.symm
  · have hev : salmonC =ᶠ[nhds s] (fun s' => (kPlus s')⁻¹) := by
      filter_upwards [Ioo_mem_nhds hgt hs.2] with s' hs'
      unfold salmonC
      rw [if_pos hs'.1]
    exact ((continuousAt_kPlus hgt hs.2).inv₀ (kPlus_spec hgt hs.2).1.1.ne').congr hev.symm

lemma hasDerivAt_salmonRate_plus {s : ℝ} (hs1 : 2 / Real.pi < s) (hs2 : s < 1) :
    HasDerivAt salmonRate (salmonRateDeriv s) s := by
  have hk := (kPlus_spec hs1 hs2).1
  have hB := (hasDerivAt_salmonB hk.1 hk.2).comp s (hasDerivAt_kPlus hs1 hs2)
  have hval : ((ellipticE (kPlus s) - ellipticK (kPlus s)) * ellipticKc (kPlus s) / (Real.pi * kPlus s)) *
      (2 * (ellipticE (kPlus s) - ellipticK (kPlus s)) / (Real.pi * kPlus s))⁻¹ =
      (1 / 2 : ℝ) * ellipticKc (kPlus s) := by
    have hne1 : ellipticE (kPlus s) - ellipticK (kPlus s) ≠ 0 :=
      (sub_neg.mpr (ellipticE_lt_ellipticK hk.1 hk.2)).ne
    have hne2 : Real.pi * kPlus s ≠ 0 := (mul_pos Real.pi_pos hk.1).ne'
    field_simp [hne1, hne2, hk.1.ne']
  rw [hval] at hB
  have hev : salmonRate =ᶠ[nhds s] fun s' => (1 / 2 : ℝ) * Real.log 2 + salmonB (kPlus s') := by
    filter_upwards [Ioi_mem_nhds hs1] with s' hs'
    have hgt' : 2 / Real.pi < s' := hs'
    unfold salmonRate; rw [if_pos hgt']
  have hderiv : salmonRateDeriv s = (1 / 2 : ℝ) * ellipticKc (kPlus s) := by
    unfold salmonRateDeriv; rw [if_pos hs1]
  rw [hderiv]
  exact ((hB.const_add ((1 / 2 : ℝ) * Real.log 2)).congr_of_eventuallyEq hev)

lemma hasDerivAt_salmonRate_minus {s : ℝ} (hs0 : 0 < s) (hs1 : s < 2 / Real.pi) :
    HasDerivAt salmonRate (salmonRateDeriv s) s := by
  have hk := (kMinus_spec hs0 hs1).1
  have hB := (hasDerivAt_salmonB hk.1 hk.2).comp s (hasDerivAt_kMinus hs0 hs1)
  have hval : -(((ellipticE (kMinus s) - ellipticK (kMinus s)) * ellipticKc (kMinus s) / (Real.pi * kMinus s)) *
      (2 * (ellipticK (kMinus s) - ellipticE (kMinus s)) / (Real.pi * kMinus s ^ 2))⁻¹) =
      (1 / 2 : ℝ) * kMinus s * ellipticKc (kMinus s) := by
    have hne1 : ellipticK (kMinus s) - ellipticE (kMinus s) ≠ 0 :=
      (sub_pos.mpr (ellipticE_lt_ellipticK hk.1 hk.2)).ne'
    have hne2 : Real.pi ≠ 0 := Real.pi_ne_zero
    have hne3 : kMinus s ≠ 0 := hk.1.ne'
    have hsub : ellipticE (kMinus s) - ellipticK (kMinus s) = -(ellipticK (kMinus s) - ellipticE (kMinus s)) := by ring
    rw [hsub]
    field_simp [hne1, hne2, hne3]
  have hneg := hB.neg
  rw [hval] at hneg
  have hev : salmonRate =ᶠ[nhds s] fun s' => (1 / 2 : ℝ) * Real.log 2 - salmonB (kMinus s') := by
    filter_upwards [Ioo_mem_nhds hs0 hs1] with s' hs'
    unfold salmonRate; rw [if_neg (not_lt.mpr hs'.2.le), if_pos hs'.2]
  have hderiv : salmonRateDeriv s = (1 / 2 : ℝ) * kMinus s * ellipticKc (kMinus s) := by
    unfold salmonRateDeriv; rw [if_neg (not_lt.mpr hs1.le), if_pos hs1]
  rw [hderiv]
  have hsub' : HasDerivAt (fun s' => (1 / 2 : ℝ) * Real.log 2 - salmonB (kMinus s'))
      ((1 / 2 : ℝ) * kMinus s * ellipticKc (kMinus s)) s := by
    simpa [sub_eq_add_neg] using hneg.const_add ((1 / 2 : ℝ) * Real.log 2)
  exact hsub'.congr_of_eventuallyEq hev

lemma continuousAt_salmonRate_join : ContinuousAt salmonRate (2 / Real.pi) := by
  rw [continuousAt_iff_continuous_left'_right']
  have hval : salmonRate (2 / Real.pi) = (1 / 2 : ℝ) * Real.log 2 := by unfold salmonRate; simp
  constructor
  · rw [ContinuousWithinAt, hval]
    have hev : salmonRate =ᶠ[nhdsWithin (2 / Real.pi) (Set.Iio (2 / Real.pi))]
        fun s' => (1 / 2 : ℝ) * Real.log 2 - salmonB (kMinus s') := by
      filter_upwards [self_mem_nhdsWithin] with s' hs'
      have hlt' : s' < 2 / Real.pi := hs'
      unfold salmonRate; rw [if_neg (not_lt.mpr hlt'.le), if_pos hlt']
    have htend : Tendsto (fun s' => (1 / 2 : ℝ) * Real.log 2 - salmonB (kMinus s'))
        (nhdsWithin (2 / Real.pi) (Set.Iio (2 / Real.pi))) (nhds ((1 / 2 : ℝ) * Real.log 2)) := by
      have hk : Tendsto kMinus (nhdsWithin (2 / Real.pi) (Set.Iio (2 / Real.pi))) (nhdsWithin 1 (Set.Iio 1)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_kMinus_join, ?_⟩
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (by positivity : (0 : ℝ) < 2 / Real.pi))] with s' hs1 hs0
        exact (kMinus_spec hs0 hs1).1.2
      simpa using tendsto_const_nhds.sub (tendsto_salmonB_one.comp hk)
    exact htend.congr' hev.symm
  · rw [ContinuousWithinAt, hval]
    have hev : salmonRate =ᶠ[nhdsWithin (2 / Real.pi) (Set.Ioi (2 / Real.pi))]
        fun s' => (1 / 2 : ℝ) * Real.log 2 + salmonB (kPlus s') := by
      filter_upwards [self_mem_nhdsWithin] with s' hs'
      have hgt' : 2 / Real.pi < s' := hs'
      unfold salmonRate; rw [if_pos hgt']
    have htend : Tendsto (fun s' => (1 / 2 : ℝ) * Real.log 2 + salmonB (kPlus s'))
        (nhdsWithin (2 / Real.pi) (Set.Ioi (2 / Real.pi))) (nhds ((1 / 2 : ℝ) * Real.log 2)) := by
      have hk : Tendsto kPlus (nhdsWithin (2 / Real.pi) (Set.Ioi (2 / Real.pi))) (nhdsWithin 1 (Set.Iio 1)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_kPlus_join, ?_⟩
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (by
          have := Real.pi_gt_three; rw [div_lt_one Real.pi_pos]; linarith))] with s' hs1 hs2
        exact (kPlus_spec hs1 hs2).1.2
      simpa using tendsto_const_nhds.add (tendsto_salmonB_one.comp hk)
    exact htend.congr' hev.symm

lemma continuousOn_salmonRateDeriv : ContinuousOn salmonRateDeriv (Set.Ioo (0 : ℝ) 1) := by
  intro s hs
  apply ContinuousAt.continuousWithinAt
  rcases lt_trichotomy s (2 / Real.pi) with hlt | heq | hgt
  · have hk := (kMinus_spec hs.1 hlt).1
    have hcont_Kc : ContinuousAt ellipticKc (kMinus s) := (hasDerivAt_ellipticKc hk.1 hk.2).continuousAt
    have hcont : ContinuousAt (fun s' => (1 / 2 : ℝ) * kMinus s' * ellipticKc (kMinus s')) s :=
      (continuousAt_const.mul (continuousAt_kMinus hs.1 hlt)).mul (hcont_Kc.comp (continuousAt_kMinus hs.1 hlt))
    have hev : salmonRateDeriv =ᶠ[nhds s] fun s' => (1 / 2 : ℝ) * kMinus s' * ellipticKc (kMinus s') := by
      filter_upwards [Ioo_mem_nhds hs.1 hlt] with s' hs'
      unfold salmonRateDeriv; rw [if_neg (not_lt.mpr hs'.2.le), if_pos hs'.2]
    exact hcont.congr hev.symm
  · subst heq
    rw [continuousAt_iff_continuous_left'_right']
    have hval : salmonRateDeriv (2 / Real.pi) = Real.pi / 4 := by unfold salmonRateDeriv; simp
    constructor
    · rw [ContinuousWithinAt, hval]
      have hev : salmonRateDeriv =ᶠ[nhdsWithin (2 / Real.pi) (Set.Iio (2 / Real.pi))]
          fun s' => (1 / 2 : ℝ) * kMinus s' * ellipticKc (kMinus s') := by
        filter_upwards [self_mem_nhdsWithin] with s' hs'
        have hlt' : s' < 2 / Real.pi := hs'
        unfold salmonRateDeriv; rw [if_neg (not_lt.mpr hlt'.le), if_pos hlt']
      have hk : Tendsto kMinus (nhdsWithin (2 / Real.pi) (Set.Iio (2 / Real.pi))) (nhdsWithin 1 (Set.Iio 1)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_kMinus_join, ?_⟩
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hs.1)] with s' hs1 hs0
        exact (kMinus_spec hs0 hs1).1.2
      have htend : Tendsto (fun s' => (1 / 2 : ℝ) * kMinus s' * ellipticKc (kMinus s'))
          (nhdsWithin (2 / Real.pi) (Set.Iio (2 / Real.pi))) (nhds (Real.pi / 4)) := by
        have h := (tendsto_kMinus_join.const_mul (1 / 2 : ℝ)).mul (tendsto_ellipticKc_one.comp hk)
        have heq : (1 / 2 : ℝ) * 1 * (Real.pi / 2) = Real.pi / 4 := by ring
        rwa [heq] at h
      exact htend.congr' hev.symm
    · rw [ContinuousWithinAt, hval]
      have hev : salmonRateDeriv =ᶠ[nhdsWithin (2 / Real.pi) (Set.Ioi (2 / Real.pi))]
          fun s' => (1 / 2 : ℝ) * ellipticKc (kPlus s') := by
        filter_upwards [self_mem_nhdsWithin] with s' hs'
        have hgt' : 2 / Real.pi < s' := hs'
        unfold salmonRateDeriv; rw [if_pos hgt']
      have hk : Tendsto kPlus (nhdsWithin (2 / Real.pi) (Set.Ioi (2 / Real.pi))) (nhdsWithin 1 (Set.Iio 1)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_kPlus_join, ?_⟩
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hs.2)] with s' hs1 hs2
        exact (kPlus_spec hs1 hs2).1.2
      have htend : Tendsto (fun s' => (1 / 2 : ℝ) * ellipticKc (kPlus s'))
          (nhdsWithin (2 / Real.pi) (Set.Ioi (2 / Real.pi))) (nhds (Real.pi / 4)) := by
        have h := (tendsto_ellipticKc_one.comp hk).const_mul (1 / 2 : ℝ)
        have heq : (1 / 2 : ℝ) * (Real.pi / 2) = Real.pi / 4 := by ring
        rwa [heq] at h
      exact htend.congr' hev.symm
  · have hk := (kPlus_spec hgt hs.2).1
    have hcont_Kc : ContinuousAt ellipticKc (kPlus s) := (hasDerivAt_ellipticKc hk.1 hk.2).continuousAt
    have hcont : ContinuousAt (fun s' => (1 / 2 : ℝ) * ellipticKc (kPlus s')) s :=
      continuousAt_const.mul (hcont_Kc.comp (continuousAt_kPlus hgt hs.2))
    have hev : salmonRateDeriv =ᶠ[nhds s] fun s' => (1 / 2 : ℝ) * ellipticKc (kPlus s') := by
      filter_upwards [Ioi_mem_nhds hgt] with s' hs'
      have hgt' : 2 / Real.pi < s' := hs'
      unfold salmonRateDeriv; rw [if_pos hgt']
    exact hcont.congr hev.symm

/-- **Theorem 2(a) (Rate Derivative and `C^1` Join):**
The binary LP rate `r = salmonRate` belongs to `C^1(0, 1)` with exact derivative
`r'(s) = salmonRateDeriv s` across both branches and the join `s = 2/π`. -/
theorem salmonRate_hasDerivAt {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt salmonRate (salmonRateDeriv s) s := by
  rcases lt_trichotomy s (2 / Real.pi) with hlt | heq | hgt
  · exact hasDerivAt_salmonRate_minus hs0 hlt
  · subst heq
    have hval_d : salmonRateDeriv (2 / Real.pi) = Real.pi / 4 := by unfold salmonRateDeriv; simp
    rw [hval_d, hasDerivAt_iff_tendsto_slope_zero]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hcont_d : ContinuousAt salmonRateDeriv (2 / Real.pi) :=
      (continuousOn_salmonRateDeriv (2 / Real.pi) ⟨hs0, hs1⟩).continuousAt (Ioo_mem_nhds hs0 hs1)
    rw [Metric.continuousAt_iff] at hcont_d
    obtain ⟨δ, hδ, hδ_d⟩ := hcont_d ε hε
    refine ⟨min δ (min (2 / Real.pi) (1 - 2 / Real.pi)),
      lt_min hδ (lt_min hs0 (by linarith)), fun t ht_ne ht_dist => ?_⟩
    rw [Real.dist_eq, sub_zero] at ht_dist
    have ht_lo : 0 < 2 / Real.pi + t := by
      have h1 := lt_of_lt_of_le ht_dist (min_le_right _ _)
      have h2 := lt_of_lt_of_le h1 (min_le_left _ _)
      linarith [(abs_lt.mp h2).1]
    have ht_hi : 2 / Real.pi + t < 1 := by
      have h1 := lt_of_lt_of_le ht_dist (min_le_right _ _)
      have h2 := lt_of_lt_of_le h1 (min_le_right _ _)
      linarith [(abs_lt.mp h2).2]
    have ht_δ : |t| < δ := lt_of_lt_of_le ht_dist (min_le_left _ _)
    rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
    · -- MVT on `[2/π + t, 2/π]`
      have hcont : ContinuousOn salmonRate (Set.Icc (2 / Real.pi + t) (2 / Real.pi)) := by
        intro u hu
        rcases eq_or_lt_of_le hu.2 with rfl | hlt'
        · exact continuousAt_salmonRate_join.continuousWithinAt
        · exact (hasDerivAt_salmonRate_minus (lt_of_lt_of_le ht_lo hu.1) hlt').continuousAt.continuousWithinAt
      have hdiff : ∀ u ∈ Set.Ioo (2 / Real.pi + t) (2 / Real.pi), HasDerivAt salmonRate (salmonRateDeriv u) u :=
        fun u hu => hasDerivAt_salmonRate_minus (lt_trans ht_lo hu.1) hu.2
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope salmonRate salmonRateDeriv (by linarith) hcont hdiff
      have hslope_eq : t⁻¹ • (salmonRate (2 / Real.pi + t) - salmonRate (2 / Real.pi)) = salmonRateDeriv c := by
        rw [smul_eq_mul, hslope]
        have hden : 2 / Real.pi - (2 / Real.pi + t) = -t := by ring
        rw [hden, div_neg, div_eq_inv_mul]
        ring
      rw [hslope_eq, ← hval_d]
      apply hδ_d
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hc.1, (abs_lt.mp ht_δ).1], by linarith [hc.2]⟩
    · -- MVT on `[2/π, 2/π + t]`
      have hcont : ContinuousOn salmonRate (Set.Icc (2 / Real.pi) (2 / Real.pi + t)) := by
        intro u hu
        rcases eq_or_lt_of_le hu.1 with rfl | hgt'
        · exact continuousAt_salmonRate_join.continuousWithinAt
        · exact (hasDerivAt_salmonRate_plus hgt' (lt_of_le_of_lt hu.2 ht_hi)).continuousAt.continuousWithinAt
      have hdiff : ∀ u ∈ Set.Ioo (2 / Real.pi) (2 / Real.pi + t), HasDerivAt salmonRate (salmonRateDeriv u) u :=
        fun u hu => hasDerivAt_salmonRate_plus hu.1 (lt_trans hu.2 ht_hi)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope salmonRate salmonRateDeriv (by linarith) hcont hdiff
      have hslope_eq : t⁻¹ • (salmonRate (2 / Real.pi + t) - salmonRate (2 / Real.pi)) = salmonRateDeriv c := by
        rw [smul_eq_mul, hslope]
        have hden : 2 / Real.pi + t - 2 / Real.pi = t := by ring
        rw [hden, div_eq_inv_mul]
        ring
      rw [hslope_eq, ← hval_d]
      apply hδ_d
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hc.1], by linarith [hc.2, (abs_lt.mp ht_δ).2]⟩
  · exact hasDerivAt_salmonRate_plus hgt hs1

theorem salmonRate_C1 :
    (∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt salmonRate (salmonRateDeriv s) s) ∧
    ContinuousOn salmonRateDeriv (Set.Ioo (0 : ℝ) 1) :=
  ⟨fun _ hs => salmonRate_hasDerivAt hs.1 hs.2, continuousOn_salmonRateDeriv⟩

lemma salmonRateDeriv_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : 0 < salmonRateDeriv s := by
  unfold salmonRateDeriv
  split_ifs with h1 h2
  · have hk := (kPlus_spec h1 hs1).1
    have hKc : 0 < ellipticKc (kPlus s) := by
      unfold ellipticKc ellipticK
      apply intervalIntegral.integral_pos (by positivity)
      · exact (Continuous.inv₀ (by fun_prop) fun θ => (Real.sqrt_pos.mpr (by
          have : Real.sqrt (1 - kPlus s ^ 2) ^ 2 = 1 - kPlus s ^ 2 := Real.sq_sqrt (by nlinarith [hk.1, hk.2])
          rw [this]
          nlinarith [Real.sin_sq_le_one θ, hk.1, hk.2])).ne').continuousOn
      · intro θ _; exact inv_nonneg.mpr (Real.sqrt_nonneg _)
      · exact ⟨0, Set.left_mem_Icc.mpr (by positivity), by simp⟩
    linarith
  · have hk := (kMinus_spec hs0 h2).1
    have hKc : 0 < ellipticKc (kMinus s) := by
      unfold ellipticKc ellipticK
      apply intervalIntegral.integral_pos (by positivity)
      · exact (Continuous.inv₀ (by fun_prop) fun θ => (Real.sqrt_pos.mpr (by
          have : Real.sqrt (1 - kMinus s ^ 2) ^ 2 = 1 - kMinus s ^ 2 := Real.sq_sqrt (by nlinarith [hk.1, hk.2])
          rw [this]
          nlinarith [Real.sin_sq_le_one θ, hk.1, hk.2])).ne').continuousOn
      · intro θ _; exact inv_nonneg.mpr (Real.sqrt_nonneg _)
      · exact ⟨0, Set.left_mem_Icc.mpr (by positivity), by simp⟩
    exact mul_pos (mul_pos (by norm_num) hk.1) hKc
  · positivity

end InfoTheory.PaperProofs.DelsarteLpAirySecondOrder
