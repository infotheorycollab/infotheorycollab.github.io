import Mathlib

/-!
# Complete Elliptic Integrals, Derivatives, Legendre's Relation, and Asymptotics

Formalizes the complete elliptic integrals of the first and second kinds `K(k)`, `E(k)`,
their complementary counterparts `K_c(k) = K(√(1 - k^2))`, `E_c(k) = E(√(1 - k^2))`,
their derivatives on `(0, 1)`, Legendre's relation `E K_c + E_c K - K K_c = π/2`,
the cubic integral identity for `∫_0^{π/2} Δ^3`, and endpoint asymptotics as `k → 0⁺` and `k → 1⁻`.
-/

namespace InfoTheory.PaperProofs.DelsarteLpAirySecondOrder

open MeasureTheory Real Filter Topology

/-- Complete elliptic integral of the first kind `K(k) = ∫_0^{π/2} (1 - k^2 sin^2 θ)^{-1/2} dθ`. -/
noncomputable def ellipticK (k : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))⁻¹

/-- Complete elliptic integral of the second kind `E(k) = ∫_0^{π/2} (1 - k^2 sin^2 θ)^{1/2} dθ`. -/
noncomputable def ellipticE (k : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)

/-- Complementary complete elliptic integral of the first kind `K_c(k) = K(√(1 - k^2))`. -/
noncomputable def ellipticKc (k : ℝ) : ℝ :=
  ellipticK (Real.sqrt (1 - k ^ 2))

/-- Complementary complete elliptic integral of the second kind `E_c(k) = E(√(1 - k^2))`. -/
noncomputable def ellipticEc (k : ℝ) : ℝ :=
  ellipticE (Real.sqrt (1 - k ^ 2))

lemma one_sub_sq_mul_sin_sq_pos {k : ℝ} (hk : |k| < 1) (θ : ℝ) :
    0 < 1 - k ^ 2 * Real.sin θ ^ 2 := by
  have hk2 : k ^ 2 < 1 := by
    have h1 : |k| ^ 2 < 1 ^ 2 := sq_lt_sq' (by linarith [abs_nonneg k]) hk
    simpa [sq_abs] using h1
  have hs : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
  have hs0 : 0 ≤ Real.sin θ ^ 2 := sq_nonneg _
  have hk0 : 0 ≤ k ^ 2 := sq_nonneg _
  nlinarith

lemma one_sub_sq_le_one_sub_sq_mul_sin_sq (k θ : ℝ) :
    1 - k ^ 2 ≤ 1 - k ^ 2 * Real.sin θ ^ 2 := by
  have hs : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
  have hk0 : 0 ≤ k ^ 2 := sq_nonneg _
  nlinarith

lemma ellipticK_zero : ellipticK 0 = Real.pi / 2 := by
  unfold ellipticK
  simp

lemma ellipticE_zero : ellipticE 0 = Real.pi / 2 := by
  unfold ellipticE
  simp

lemma ellipticE_one : ellipticE 1 = 1 := by
  unfold ellipticE
  have heq : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      Real.sqrt (1 - 1 ^ 2 * Real.sin θ ^ 2) = Real.cos θ := by
    intro θ hθ
    rw [Set.uIcc_of_le (by positivity)] at hθ
    have h1 : 1 - 1 ^ 2 * Real.sin θ ^ 2 = Real.cos θ ^ 2 := by
      have := Real.sin_sq_add_cos_sq θ
      linarith
    rw [h1, Real.sqrt_sq (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)]
  rw [intervalIntegral.integral_congr heq, integral_cos, Real.sin_pi_div_two,
    Real.sin_zero, sub_zero]

/-- Elementary trig integral `∫_0^{π/2} sin^2 θ dθ = π/4`. -/
lemma integral_sin_sq_pi_div_two :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 = Real.pi / 4 := by
  have heq : ∀ θ : ℝ, Real.sin θ ^ 2 = (1 - Real.cos (2 * θ)) / 2 := by
    intro θ
    have := Real.cos_two_mul θ
    have hsc := Real.sin_sq_add_cos_sq θ
    linarith
  simp_rw [heq, sub_div]
  have hint_c : IntervalIntegrable (fun θ : ℝ => Real.cos (2 * θ) / 2) volume 0 (Real.pi / 2) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint_c,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_div]
  have hcos : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (2 * θ) = 0 := by
    have hsub := intervalIntegral.integral_comp_mul_left (f := Real.cos) (a := 0) (b := Real.pi / 2)
      (by norm_num : (2 : ℝ) ≠ 0)
    simp only [mul_zero, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      integral_cos, Real.sin_pi, Real.sin_zero, sub_self, smul_zero] at hsub
    exact hsub
  rw [hcos, zero_div, sub_zero]
  ring

/-- Elementary trig integral `∫_0^{π/2} sin^4 θ dθ = 3π/16`. -/
lemma integral_sin_pow_four_pi_div_two :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 4 = 3 * Real.pi / 16 := by
  have heq : ∀ θ : ℝ, Real.sin θ ^ 4 = (3 - 4 * Real.cos (2 * θ) + Real.cos (4 * θ)) / 8 := by
    intro θ
    have h2 : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
      have := Real.cos_two_mul θ
      have := Real.sin_sq_add_cos_sq θ
      linarith
    have h4 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
      have := Real.cos_two_mul (2 * θ)
      have h42 : 2 * (2 * θ) = 4 * θ := by ring
      rw [h42] at this
      exact this
    rw [h4, h2]
    ring
  simp_rw [heq]
  rw [intervalIntegral.integral_div]
  have hcos2 : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (2 * θ) = 0 := by
    have hsub := intervalIntegral.integral_comp_mul_left (f := Real.cos) (a := 0) (b := Real.pi / 2)
      (by norm_num : (2 : ℝ) ≠ 0)
    simp only [mul_zero, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      integral_cos, Real.sin_pi, Real.sin_zero, sub_self, smul_zero] at hsub
    exact hsub
  have hcos4 : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (4 * θ) = 0 := by
    have hsub := intervalIntegral.integral_comp_mul_left (f := Real.cos) (a := 0) (b := Real.pi / 2)
      (by norm_num : (4 : ℝ) ≠ 0)
    have h4pi : 4 * (Real.pi / 2) = 2 * Real.pi := by ring
    simp only [mul_zero, h4pi, integral_cos, Real.sin_two_pi, Real.sin_zero,
      sub_self, smul_zero] at hsub
    exact hsub
  have hint1 : IntervalIntegrable (fun θ : ℝ => (3 : ℝ) - 4 * Real.cos (2 * θ)) volume 0 (Real.pi / 2) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun θ : ℝ => Real.cos (4 * θ)) volume 0 (Real.pi / 2) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint3 : IntervalIntegrable (fun θ : ℝ => 4 * Real.cos (2 * θ)) volume 0 (Real.pi / 2) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_sub intervalIntegrable_const hint3,
    intervalIntegral.integral_const_mul, hcos2, hcos4, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- `E(k) < K(k)` for `k ∈ (0, 1)`. -/
lemma ellipticE_lt_ellipticK {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    ellipticE k < ellipticK k := by
  have habs : |k| < 1 := by rw [abs_of_pos hk0]; exact hk1
  unfold ellipticE ellipticK
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by positivity)
  · exact (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))).sqrt.continuousOn
  · refine ContinuousOn.inv₀
      (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))).sqrt.continuousOn ?_
    intro θ _
    exact (Real.sqrt_pos.mpr (one_sub_sq_mul_sin_sq_pos habs θ)).ne'
  · intro θ _
    have hpos : 0 < 1 - k ^ 2 * Real.sin θ ^ 2 := one_sub_sq_mul_sin_sq_pos habs θ
    have hle1 : 1 - k ^ 2 * Real.sin θ ^ 2 ≤ 1 := by
      have : 0 ≤ k ^ 2 * Real.sin θ ^ 2 := by positivity
      linarith
    have hsq : Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hle1
    have hsqrt_pos : 0 < Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) := Real.sqrt_pos.mpr hpos
    have h1 : Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ≤ 1 := by
      rw [Real.mul_self_sqrt hpos.le]; exact hle1
    rw [← one_div]
    exact (le_div_iff₀ hsqrt_pos).mpr h1
  · refine ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
    have hsin : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
      rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    have hlt1 : 1 - k ^ 2 * Real.sin (Real.pi / 4) ^ 2 < 1 := by
      rw [hsin]; nlinarith
    have hpos : 0 < 1 - k ^ 2 * Real.sin (Real.pi / 4) ^ 2 := one_sub_sq_mul_sin_sq_pos habs _
    have hsqrt_pos : 0 < Real.sqrt (1 - k ^ 2 * Real.sin (Real.pi / 4) ^ 2) := Real.sqrt_pos.mpr hpos
    have h1 : Real.sqrt (1 - k ^ 2 * Real.sin (Real.pi / 4) ^ 2) *
        Real.sqrt (1 - k ^ 2 * Real.sin (Real.pi / 4) ^ 2) < 1 := by
      rw [Real.mul_self_sqrt hpos.le]; exact hlt1
    rw [← one_div]
    exact (lt_div_iff₀ hsqrt_pos).mpr h1

/-- `(1 - k^2) K(k) < E(k)` for `k ∈ (0, 1)`. -/
lemma one_sub_sq_mul_ellipticK_lt_ellipticE {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    (1 - k ^ 2) * ellipticK k < ellipticE k := by
  have habs : |k| < 1 := by rw [abs_of_pos hk0]; exact hk1
  unfold ellipticK ellipticE
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by positivity)
  · refine continuousOn_const.mul (ContinuousOn.inv₀
      (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))).sqrt.continuousOn ?_)
    intro θ _
    exact (Real.sqrt_pos.mpr (one_sub_sq_mul_sin_sq_pos habs θ)).ne'
  · exact (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))).sqrt.continuousOn
  · intro θ _
    have hpos : 0 < 1 - k ^ 2 * Real.sin θ ^ 2 := one_sub_sq_mul_sin_sq_pos habs θ
    have hsqrt_pos : 0 < Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) := Real.sqrt_pos.mpr hpos
    rw [mul_inv_le_iff₀ hsqrt_pos, Real.mul_self_sqrt hpos.le]
    exact one_sub_sq_le_one_sub_sq_mul_sin_sq k θ
  · refine ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
    have hpos : 0 < 1 - k ^ 2 * Real.sin (Real.pi / 4) ^ 2 := one_sub_sq_mul_sin_sq_pos habs _
    have hsqrt_pos : 0 < Real.sqrt (1 - k ^ 2 * Real.sin (Real.pi / 4) ^ 2) := Real.sqrt_pos.mpr hpos
    rw [mul_inv_lt_iff₀ hsqrt_pos, Real.mul_self_sqrt hpos.le]
    have hsin : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
      rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    rw [hsin]
    nlinarith

/-- Derivative of `E(k)` on `(0, 1)`: `E'(k) = (E(k) - K(k)) / k`. -/
theorem hasDerivAt_ellipticE {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    HasDerivAt ellipticE ((ellipticE k - ellipticK k) / k) k := by
  let δ : ℝ := min (k / 2) ((1 - k) / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hbound_k : ∀ x ∈ Metric.ball k δ, 0 < x ∧ x < 1 ∧ 1 - x ^ 2 ≥ (1 - (k + δ)) ^ 2 := by
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    have hx0 : 0 < x := by linarith [min_le_left (k / 2) ((1 - k) / 2)]
    have hx1 : x < 1 := by linarith [min_le_right (k / 2) ((1 - k) / 2)]
    have hkd : k + δ < 1 := by linarith [min_le_right (k / 2) ((1 - k) / 2)]
    refine ⟨hx0, hx1, ?_⟩
    nlinarith
  have hlow : 0 < 1 - (k + δ) ^ 2 := by
    have hkd : k + δ < 1 := by linarith [min_le_right (k / 2) ((1 - k) / 2)]
    nlinarith
  let F : ℝ → ℝ → ℝ := fun x θ => Real.sqrt (1 - x ^ 2 * Real.sin θ ^ 2)
  let F' : ℝ → ℝ → ℝ := fun x θ => -(x * Real.sin θ ^ 2) / Real.sqrt (1 - x ^ 2 * Real.sin θ ^ 2)
  have hderiv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds k hδ)
    (F := F) (F' := F') (bound := fun _ => (Real.sqrt (1 - (k + δ) ^ 2))⁻¹)
    (a := 0) (b := Real.pi / 2) (x₀ := k)
    (Filter.Eventually.of_forall fun x =>
      (by fun_prop : Continuous (F x)).aestronglyMeasurable)
    ((by fun_prop : Continuous (F k)).intervalIntegrable _ _)
    (by
      have habs : |k| < 1 := by rw [abs_of_pos hk0]; exact hk1
      have hcont : Continuous (F' k) := by
        unfold F'
        refine Continuous.div ((continuous_const.mul (Real.continuous_sin.pow 2)).neg)
          ((continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))).sqrt) fun θ => ?_
        exact (Real.sqrt_pos.mpr (one_sub_sq_mul_sin_sq_pos habs θ)).ne'
      exact hcont.aestronglyMeasurable)
    (by
      filter_upwards with θ _ x hx
      obtain ⟨hx0, hx1, _⟩ := hbound_k x hx
      have hkd : x < k + δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx; linarith
      have hpos : 0 < 1 - x ^ 2 * Real.sin θ ^ 2 :=
        one_sub_sq_mul_sin_sq_pos (by rw [abs_of_pos hx0]; exact hx1) θ
      have hge : 1 - (k + δ) ^ 2 ≤ 1 - x ^ 2 * Real.sin θ ^ 2 := by
        have hs := Real.sin_sq_le_one θ
        nlinarith [sq_nonneg x, sq_nonneg (Real.sin θ)]
      have hsq_ge : Real.sqrt (1 - (k + δ) ^ 2) ≤ Real.sqrt (1 - x ^ 2 * Real.sin θ ^ 2) :=
        Real.sqrt_le_sqrt hge
      rw [Real.norm_eq_abs, abs_div, abs_neg, abs_mul, abs_of_pos hx0,
        abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.sqrt_pos.mpr hpos)]
      calc
        x * Real.sin θ ^ 2 / Real.sqrt (1 - x ^ 2 * Real.sin θ ^ 2)
            ≤ 1 / Real.sqrt (1 - x ^ 2 * Real.sin θ ^ 2) := by
              apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
              nlinarith [Real.sin_sq_le_one θ]
        _ ≤ 1 / Real.sqrt (1 - (k + δ) ^ 2) := by
              rw [one_div, one_div]
              exact inv_anti₀ (Real.sqrt_pos.mpr hlow) hsq_ge
        _ = (Real.sqrt (1 - (k + δ) ^ 2))⁻¹ := one_div _)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (Real.sqrt (1 - (k + δ) ^ 2))⁻¹) volume 0 (Real.pi / 2))
    (by
      filter_upwards with θ _ x hx
      obtain ⟨hx0, hx1, _⟩ := hbound_k x hx
      have hpos : 0 < 1 - x ^ 2 * Real.sin θ ^ 2 :=
        one_sub_sq_mul_sin_sq_pos (by rw [abs_of_pos hx0]; exact hx1) θ
      have h1 : HasDerivAt (fun t => 1 - t ^ 2 * Real.sin θ ^ 2) (-(2 * x * Real.sin θ ^ 2)) x := by
        have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
          simpa using hasDerivAt_pow 2 x
        convert (hasDerivAt_const x (1 : ℝ)).sub (hsq.mul_const (Real.sin θ ^ 2)) using 1; ring
      have h2 := h1.sqrt hpos.ne'
      convert h2 using 1
      unfold F'
      have hne : Real.sqrt (1 - x ^ 2 * Real.sin θ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hne])
  have hval : ∫ θ in (0 : ℝ)..(Real.pi / 2), F' k θ = (ellipticE k - ellipticK k) / k := by
    have habs : |k| < 1 := by rw [abs_of_pos hk0]; exact hk1
    have heq : ∀ θ : ℝ, F' k θ =
        (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) - (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))⁻¹) / k := by
      intro θ
      have hpos : 0 < 1 - k ^ 2 * Real.sin θ ^ 2 := one_sub_sq_mul_sin_sq_pos habs θ
      have hne : Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      unfold F'
      field_simp [hne, hk0.ne']
      rw [Real.sq_sqrt hpos.le]
      ring
    simp_rw [heq]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub]
    · rfl
    · exact ((continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))).sqrt).intervalIntegrable _ _
    · refine (ContinuousOn.inv₀
        (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))).sqrt.continuousOn ?_).intervalIntegrable
      intro θ _
      exact (Real.sqrt_pos.mpr (one_sub_sq_mul_sin_sq_pos habs θ)).ne'
  rw [hval] at hderiv
  exact hderiv.2

/-- Derivative of `K(k)` on `(0, 1)`: `K'(k) = (E(k) - (1 - k^2) K(k)) / (k (1 - k^2))`. -/
theorem hasDerivAt_ellipticK {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    HasDerivAt ellipticK ((ellipticE k - (1 - k ^ 2) * ellipticK k) / (k * (1 - k ^ 2))) k := by
  let δ : ℝ := min (k / 2) ((1 - k) / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hlow : 0 < 1 - (k + δ) ^ 2 := by
    have hkd : k + δ < 1 := by linarith [min_le_right (k / 2) ((1 - k) / 2)]
    nlinarith
  have hbound_k : ∀ x ∈ Metric.ball k δ, 0 < x ∧ x < 1 ∧ x < k + δ := by
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    exact ⟨by linarith [min_le_left (k / 2) ((1 - k) / 2)],
      by linarith [min_le_right (k / 2) ((1 - k) / 2)], by linarith⟩
  let F : ℝ → ℝ → ℝ := fun x θ => (Real.sqrt (1 - x ^ 2 * Real.sin θ ^ 2))⁻¹
  let F' : ℝ → ℝ → ℝ := fun x θ =>
    x * Real.sin θ ^ 2 / (Real.sqrt (1 - x ^ 2 * Real.sin θ ^ 2)) ^ 3
  have hderiv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds k hδ)
    (F := F) (F' := F') (bound := fun _ => (Real.sqrt (1 - (k + δ) ^ 2))⁻¹ ^ 3)
    (a := 0) (b := Real.pi / 2) (x₀ := k)
    (Filter.Eventually.of_forall fun x => Measurable.aestronglyMeasurable (by unfold F; fun_prop))
    (by
      have habs : |k| < 1 := by rw [abs_of_pos hk0]; exact hk1
      have hcont : Continuous (F k) := by
        unfold F
        refine Continuous.inv₀
          ((continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))).sqrt) fun θ => ?_
        exact (Real.sqrt_pos.mpr (one_sub_sq_mul_sin_sq_pos habs θ)).ne'
      exact hcont.intervalIntegrable _ _)
    (by
      have habs : |k| < 1 := by rw [abs_of_pos hk0]; exact hk1
      have hcont : Continuous (F' k) := by
        unfold F'
        refine Continuous.div (continuous_const.mul (Real.continuous_sin.pow 2))
          (((continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))).sqrt).pow 3) fun θ => ?_
        exact pow_ne_zero 3 (Real.sqrt_pos.mpr (one_sub_sq_mul_sin_sq_pos habs θ)).ne'
      exact hcont.aestronglyMeasurable)
    (by
      filter_upwards with θ _ x hx
      obtain ⟨hx0, hx1, hkd⟩ := hbound_k x hx
      have hpos : 0 < 1 - x ^ 2 * Real.sin θ ^ 2 :=
        one_sub_sq_mul_sin_sq_pos (by rw [abs_of_pos hx0]; exact hx1) θ
      have hge : 1 - (k + δ) ^ 2 ≤ 1 - x ^ 2 * Real.sin θ ^ 2 := by
        have hs := Real.sin_sq_le_one θ
        nlinarith [sq_nonneg x, sq_nonneg (Real.sin θ)]
      have hsq_ge : Real.sqrt (1 - (k + δ) ^ 2) ≤ Real.sqrt (1 - x ^ 2 * Real.sin θ ^ 2) :=
        Real.sqrt_le_sqrt hge
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hx0, abs_of_nonneg (sq_nonneg _),
        abs_of_pos (pow_pos (Real.sqrt_pos.mpr hpos) 3)]
      calc
        x * Real.sin θ ^ 2 / Real.sqrt (1 - x ^ 2 * Real.sin θ ^ 2) ^ 3
            ≤ 1 / Real.sqrt (1 - x ^ 2 * Real.sin θ ^ 2) ^ 3 := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              nlinarith [Real.sin_sq_le_one θ]
        _ ≤ 1 / Real.sqrt (1 - (k + δ) ^ 2) ^ 3 := by
              rw [one_div, one_div]
              exact inv_anti₀ (pow_pos (Real.sqrt_pos.mpr hlow) 3) (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq_ge 3)
        _ = (Real.sqrt (1 - (k + δ) ^ 2))⁻¹ ^ 3 := by rw [one_div, inv_pow])
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (Real.sqrt (1 - (k + δ) ^ 2))⁻¹ ^ 3) volume 0 (Real.pi / 2))
    (by
      filter_upwards with θ _ x hx
      obtain ⟨hx0, hx1, _⟩ := hbound_k x hx
      have hpos : 0 < 1 - x ^ 2 * Real.sin θ ^ 2 :=
        one_sub_sq_mul_sin_sq_pos (by rw [abs_of_pos hx0]; exact hx1) θ
      have h1 : HasDerivAt (fun t => 1 - t ^ 2 * Real.sin θ ^ 2) (-(2 * x * Real.sin θ ^ 2)) x := by
        have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
        convert (hasDerivAt_const x (1 : ℝ)).sub (hsq.mul_const (Real.sin θ ^ 2)) using 1; ring
      have h2 := (h1.sqrt hpos.ne').inv (Real.sqrt_pos.mpr hpos).ne'
      convert h2 using 1
      unfold F'
      have hne : Real.sqrt (1 - x ^ 2 * Real.sin θ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hne])
  -- Evaluate `∫_0^{π/2} F' k θ = (E(k) - (1 - k^2) K(k)) / (k (1 - k^2))` using FTC on `sin θ cos θ / Δ(θ)`
  have habs : |k| < 1 := by rw [abs_of_pos hk0]; exact hk1
  have hq : 0 < 1 - k ^ 2 := by nlinarith
  have hftc : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (1 - 2 * Real.sin θ ^ 2 + k ^ 2 * Real.sin θ ^ 4) /
        (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)) ^ 3 = 0 := by
    let G : ℝ → ℝ := fun θ => Real.sin θ * Real.cos θ / Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)
    have hGderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt G ((1 - 2 * Real.sin θ ^ 2 + k ^ 2 * Real.sin θ ^ 4) /
          (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)) ^ 3) θ := by
      intro θ _
      have hpos : 0 < 1 - k ^ 2 * Real.sin θ ^ 2 := one_sub_sq_mul_sin_sq_pos habs θ
      have hne : Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hnum : HasDerivAt (fun t => Real.sin t * Real.cos t)
          (Real.cos θ * Real.cos θ + Real.sin θ * (-Real.sin θ)) θ :=
        (Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)
      have hden_in : HasDerivAt (fun t => 1 - k ^ 2 * Real.sin t ^ 2)
          (-(k ^ 2 * (2 * Real.sin θ * Real.cos θ))) θ := by
        have hsin2 : HasDerivAt (fun t => Real.sin t ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
          convert (Real.hasDerivAt_sin θ).pow 2 using 1; ring
        convert (hasDerivAt_const θ (1 : ℝ)).sub (hsin2.const_mul (k ^ 2)) using 1; ring
      have hden := hden_in.sqrt hpos.ne'
      have hq' := hnum.div hden hne
      convert hq' using 1
      have hsc : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
        have := Real.sin_sq_add_cos_sq θ; linarith
      have hsq : Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ^ 2 = 1 - k ^ 2 * Real.sin θ ^ 2 :=
        Real.sq_sqrt hpos.le
      field_simp [hne]
      congr 1
      rw [mul_comm (Real.sin θ ^ 2) (k ^ 2), hsq, hsc]
      ring
    have hint : IntervalIntegrable (fun θ =>
        (1 - 2 * Real.sin θ ^ 2 + k ^ 2 * Real.sin θ ^ 4) /
          (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)) ^ 3) volume 0 (Real.pi / 2) := by
      refine (ContinuousOn.div ?_ ?_ ?_).intervalIntegrable
      · exact ((continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))).add
          (continuous_const.mul (Real.continuous_sin.pow 4))).continuousOn
      · exact ((continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))).sqrt.pow 3).continuousOn
      · intro θ _; exact pow_ne_zero 3 (Real.sqrt_pos.mpr (one_sub_sq_mul_sin_sq_pos habs θ)).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hGderiv hint]
    simp [G, Real.sin_zero, Real.cos_pi_div_two]
  have hval : ∫ θ in (0 : ℝ)..(Real.pi / 2), F' k θ =
      (ellipticE k - (1 - k ^ 2) * ellipticK k) / (k * (1 - k ^ 2)) := by
    have heq : ∀ θ : ℝ, F' k θ =
        (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) -
          (1 - k ^ 2) * (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))⁻¹ -
          k ^ 2 * ((1 - 2 * Real.sin θ ^ 2 + k ^ 2 * Real.sin θ ^ 4) /
            (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)) ^ 3)) / (k * (1 - k ^ 2)) := by
      intro θ
      have hpos : 0 < 1 - k ^ 2 * Real.sin θ ^ 2 := one_sub_sq_mul_sin_sq_pos habs θ
      have hne : Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      unfold F'
      field_simp [hne, hk0.ne', hq.ne']
      have hsq : Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ^ 2 = 1 - k ^ 2 * Real.sin θ ^ 2 :=
        Real.sq_sqrt hpos.le
      have h4 : Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ^ 4 = (1 - k ^ 2 * Real.sin θ ^ 2) ^ 2 := by
        calc
          Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ^ 4 = (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ^ 2) ^ 2 := by ring
          _ = (1 - k ^ 2 * Real.sin θ ^ 2) ^ 2 := by rw [hsq]
      nlinarith [hsq, h4]
    simp_rw [heq]
    have hintE : IntervalIntegrable (fun θ => Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)) volume 0 (Real.pi / 2) :=
      ((continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))).sqrt).intervalIntegrable _ _
    have hintK : IntervalIntegrable (fun θ => (1 - k ^ 2) * (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))⁻¹)
        volume 0 (Real.pi / 2) := by
      refine (continuousOn_const.mul (ContinuousOn.inv₀
        (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))).sqrt.continuousOn ?_)).intervalIntegrable
      intro θ _; exact (Real.sqrt_pos.mpr (one_sub_sq_mul_sin_sq_pos habs θ)).ne'
    have hintG : IntervalIntegrable (fun θ =>
        k ^ 2 * ((1 - 2 * Real.sin θ ^ 2 + k ^ 2 * Real.sin θ ^ 4) /
          (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)) ^ 3)) volume 0 (Real.pi / 2) := by
      refine (continuousOn_const.mul (ContinuousOn.div ?_ ?_ ?_)).intervalIntegrable
      · exact ((continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))).add
          (continuous_const.mul (Real.continuous_sin.pow 4))).continuousOn
      · exact ((continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))).sqrt.pow 3).continuousOn
      · intro θ _; exact pow_ne_zero 3 (Real.sqrt_pos.mpr (one_sub_sq_mul_sin_sq_pos habs θ)).ne'
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (hintE.sub hintK) hintG,
      intervalIntegral.integral_sub hintE hintK, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hftc, mul_zero, sub_zero]
    rfl
  rw [hval] at hderiv
  exact hderiv.2

/-- Derivative of `K_c(k) = K(√(1 - k^2))` on `(0, 1)`. -/
theorem hasDerivAt_ellipticKc {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    HasDerivAt ellipticKc (-(ellipticEc k - k ^ 2 * ellipticKc k) / (k * (1 - k ^ 2))) k := by
  have hq : 0 < 1 - k ^ 2 := by nlinarith
  have hsq_pos : 0 < Real.sqrt (1 - k ^ 2) := Real.sqrt_pos.mpr hq
  have hsq_lt : Real.sqrt (1 - k ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]; nlinarith
  have hinner : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2)) (-k / Real.sqrt (1 - k ^ 2)) k := by
    have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * k)) k := by
      convert (hasDerivAt_const k (1 : ℝ)).sub (hasDerivAt_pow 2 k) using 1; ring
    have h2 := h1.sqrt hq.ne'
    convert h2 using 1
    field_simp [hsq_pos.ne']
  have hcomp : HasDerivAt ellipticKc
      ((ellipticE (Real.sqrt (1 - k ^ 2)) - (1 - Real.sqrt (1 - k ^ 2) ^ 2) * ellipticK (Real.sqrt (1 - k ^ 2))) /
        (Real.sqrt (1 - k ^ 2) * (1 - Real.sqrt (1 - k ^ 2) ^ 2)) * (-k / Real.sqrt (1 - k ^ 2))) k :=
    (hasDerivAt_ellipticK hsq_pos hsq_lt).comp k hinner
  convert hcomp using 1
  unfold ellipticKc ellipticEc
  have hsq2 : Real.sqrt (1 - k ^ 2) ^ 2 = 1 - k ^ 2 := Real.sq_sqrt hq.le
  have h1sq : 1 - Real.sqrt (1 - k ^ 2) ^ 2 = k ^ 2 := by linarith
  rw [h1sq]
  field_simp [hk0.ne', hq.ne', hsq_pos.ne']
  rw [hsq2]
  ring

/-- Derivative of `E_c(k) = E(√(1 - k^2))` on `(0, 1)`. -/
theorem hasDerivAt_ellipticEc {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    HasDerivAt ellipticEc (-(k * (ellipticEc k - ellipticKc k)) / (1 - k ^ 2)) k := by
  have hq : 0 < 1 - k ^ 2 := by nlinarith
  have hsq_pos : 0 < Real.sqrt (1 - k ^ 2) := Real.sqrt_pos.mpr hq
  have hsq_lt : Real.sqrt (1 - k ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]; nlinarith
  have hinner : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2)) (-k / Real.sqrt (1 - k ^ 2)) k := by
    have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * k)) k := by
      convert (hasDerivAt_const k (1 : ℝ)).sub (hasDerivAt_pow 2 k) using 1; ring
    have h2 := h1.sqrt hq.ne'
    convert h2 using 1
    field_simp [hsq_pos.ne']
  have hcomp : HasDerivAt ellipticEc
      ((ellipticE (Real.sqrt (1 - k ^ 2)) - ellipticK (Real.sqrt (1 - k ^ 2))) /
        Real.sqrt (1 - k ^ 2) * (-k / Real.sqrt (1 - k ^ 2))) k :=
    (hasDerivAt_ellipticE hsq_pos hsq_lt).comp k hinner
  convert hcomp using 1
  unfold ellipticKc ellipticEc
  have hsq2 : Real.sqrt (1 - k ^ 2) ^ 2 = 1 - k ^ 2 := Real.sq_sqrt hq.le
  field_simp [hq.ne', hsq_pos.ne']
  rw [hsq2]
  ring

/-- Upper bound `K(k) ≤ π/2 + (1/2) log(4 / (1 - k^2))` or simpler `K(k) ≤ (π/2) / √(1 - k^2)`
— even better, `K(k) ≤ 1 + (π/2) * (1 - k^2)^{-1/2}`? Wait: for Legendre's relation we only need
`(E(k) - K(k)) * K_c(k) → 0` as `k → 0⁺`, which only needs `K_c(k) = O(k^{-1})` (since `K(k) - E(k) = O(k^2)`)!
And `K_c(k) ≤ (π / 2) / k` is ONE LINE because `1 - (1 - k^2) sin^2 θ ≥ k^2`! -/
lemma ellipticKc_le_pi_div_two_div {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    ellipticKc k ≤ (Real.pi / 2) / k := by
  unfold ellipticKc ellipticK
  have hq : 0 < 1 - k ^ 2 := by nlinarith
  have hsq2 : Real.sqrt (1 - k ^ 2) ^ 2 = 1 - k ^ 2 := Real.sq_sqrt hq.le
  calc
    ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (1 - Real.sqrt (1 - k ^ 2) ^ 2 * Real.sin θ ^ 2))⁻¹
        ≤ ∫ _θ in (0 : ℝ)..(Real.pi / 2), k⁻¹ := by
          apply intervalIntegral.integral_mono_on (by positivity)
          · refine (ContinuousOn.inv₀
              (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))).sqrt.continuousOn ?_).intervalIntegrable
            intro θ _
            have hge : k ^ 2 ≤ 1 - Real.sqrt (1 - k ^ 2) ^ 2 * Real.sin θ ^ 2 := by
              rw [hsq2]
              have hs := Real.sin_sq_le_one θ
              nlinarith [sq_nonneg (Real.sin θ)]
            exact (Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_of_pos hk0) hge)).ne'
          · exact intervalIntegrable_const
          · intro θ _
            have hge : k ^ 2 ≤ 1 - Real.sqrt (1 - k ^ 2) ^ 2 * Real.sin θ ^ 2 := by
              rw [hsq2]
              have hs := Real.sin_sq_le_one θ
              nlinarith [sq_nonneg (Real.sin θ)]
            have hsq : k ≤ Real.sqrt (1 - Real.sqrt (1 - k ^ 2) ^ 2 * Real.sin θ ^ 2) := by
              simpa [Real.sqrt_sq hk0.le] using Real.sqrt_le_sqrt hge
            exact inv_anti₀ hk0 hsq
    _ = (Real.pi / 2) / k := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, div_eq_mul_inv]
          ring

/-- `K(k) - E(k) ≤ (π/2) * k^2 / √(1 - k^2)` for `k ∈ (0, 1)`. -/
lemma ellipticK_sub_ellipticE_le {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    ellipticK k - ellipticE k ≤ (Real.pi / 2) * (k ^ 2 / Real.sqrt (1 - k ^ 2)) := by
  have habs : |k| < 1 := by rw [abs_of_pos hk0]; exact hk1
  have hq : 0 < 1 - k ^ 2 := by nlinarith
  unfold ellipticK ellipticE
  rw [← intervalIntegral.integral_sub]
  · calc
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
          ((Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))⁻¹ - Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))
          ≤ ∫ _θ in (0 : ℝ)..(Real.pi / 2), k ^ 2 / Real.sqrt (1 - k ^ 2) := by
            apply intervalIntegral.integral_mono_on (by positivity)
            · refine IntervalIntegrable.sub ?_ ?_
              · refine (ContinuousOn.inv₀
                  (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))).sqrt.continuousOn ?_).intervalIntegrable
                intro θ _; exact (Real.sqrt_pos.mpr (one_sub_sq_mul_sin_sq_pos habs θ)).ne'
              · exact ((continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))).sqrt).intervalIntegrable _ _
            · exact intervalIntegrable_const
            · intro θ _
              have hpos : 0 < 1 - k ^ 2 * Real.sin θ ^ 2 := one_sub_sq_mul_sin_sq_pos habs θ
              have hne : Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
              have hdiff : (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))⁻¹ -
                  Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) =
                  k ^ 2 * Real.sin θ ^ 2 / Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) := by
                field_simp [hne]
                rw [Real.sq_sqrt hpos.le]
                ring
              rw [hdiff]
              have hge : Real.sqrt (1 - k ^ 2) ≤ Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) :=
                Real.sqrt_le_sqrt (one_sub_sq_le_one_sub_sq_mul_sin_sq k θ)
              calc
                k ^ 2 * Real.sin θ ^ 2 / Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)
                    ≤ k ^ 2 / Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) := by
                      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
                      nlinarith [Real.sin_sq_le_one θ, sq_nonneg k]
                _ ≤ k ^ 2 / Real.sqrt (1 - k ^ 2) := by
                      rw [div_eq_mul_inv, div_eq_mul_inv]
                      exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.sqrt_pos.mpr hq) hge) (sq_nonneg k)
      _ = (Real.pi / 2) * (k ^ 2 / Real.sqrt (1 - k ^ 2)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  · refine (ContinuousOn.inv₀
      (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))).sqrt.continuousOn ?_).intervalIntegrable
    intro θ _; exact (Real.sqrt_pos.mpr (one_sub_sq_mul_sin_sq_pos habs θ)).ne'
  · exact ((continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))).sqrt).intervalIntegrable _ _

/-- **Legendre's relation:** `E(k) K_c(k) + E_c(k) K(k) - K(k) K_c(k) = π/2` for all `k ∈ (0, 1)`. -/
theorem legendre_relation {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    ellipticE k * ellipticKc k + ellipticEc k * ellipticK k - ellipticK k * ellipticKc k =
      Real.pi / 2 := by
  let L : ℝ → ℝ := fun t =>
    ellipticE t * ellipticKc t + ellipticEc t * ellipticK t - ellipticK t * ellipticKc t
  -- Show `L'(t) = 0` on `(0, 1)`
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt L 0 t := by
    intro t ⟨ht0, ht1⟩
    have hE := hasDerivAt_ellipticE ht0 ht1
    have hK := hasDerivAt_ellipticK ht0 ht1
    have hKc := hasDerivAt_ellipticKc ht0 ht1
    have hEc := hasDerivAt_ellipticEc ht0 ht1
    have hL := ((hE.mul hKc).add (hEc.mul hK)).sub (hK.mul hKc)
    convert hL using 1
    have hq : 1 - t ^ 2 ≠ 0 := by nlinarith
    field_simp [ht0.ne', hq]
    ring
  -- Hence `L` is constant on `(0, 1)`
  have hconst : ∀ t₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ t₂ ∈ Set.Ioo (0 : ℝ) 1, L t₁ = L t₂ := by
    intro t₁ ht₁ t₂ ht₂
    exact (convex_Ioo (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [fderivWithin_of_isOpen isOpen_Ioo ht, (hderiv t ht).hasFDerivAt.fderiv]
        ext; simp)
      ht₁ ht₂
  -- Show `L(t) → π/2` as `t → 0⁺`
  have hlim : Tendsto L (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi / 2)) := by
    have hEq : L = fun t => -((ellipticK t - ellipticE t) * ellipticKc t) + ellipticEc t * ellipticK t := by
      ext t; unfold L; ring
    rw [hEq]
    have h1 : Tendsto (fun t => -((ellipticK t - ellipticE t) * ellipticKc t))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      rw [← neg_zero]
      apply Tendsto.neg
      refine squeeze_zero_norm' (a := fun t => (Real.pi / 2) ^ 2 * (t / Real.sqrt (1 - t ^ 2))) ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ⟨ht0, ht1⟩
        have ht1' : t < 1 := by linarith
        have hpos1 : 0 ≤ ellipticK t - ellipticE t := le_of_lt (sub_pos.mpr (ellipticE_lt_ellipticK ht0 ht1'))
        have hpos2 : 0 ≤ ellipticKc t := by
          unfold ellipticKc ellipticK
          apply intervalIntegral.integral_nonneg (by positivity)
          intro θ _; exact inv_nonneg.mpr (Real.sqrt_nonneg _)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hpos1 hpos2)]
        have hb1 := ellipticK_sub_ellipticE_le ht0 ht1'
        have hb2 := ellipticKc_le_pi_div_two_div ht0 ht1'
        calc
          (ellipticK t - ellipticE t) * ellipticKc t
              ≤ ((Real.pi / 2) * (t ^ 2 / Real.sqrt (1 - t ^ 2))) * ((Real.pi / 2) / t) :=
                mul_le_mul hb1 hb2 hpos2 (by positivity)
          _ = (Real.pi / 2) ^ 2 * (t / Real.sqrt (1 - t ^ 2)) := by
                field_simp [ht0.ne']
      · have hc : ContinuousAt (fun t : ℝ => (Real.pi / 2) ^ 2 * (t / Real.sqrt (1 - t ^ 2))) 0 := by
          refine ContinuousAt.mul continuousAt_const (continuousAt_id.div ?_ (by simp))
          exact ContinuousAt.sqrt (continuousAt_const.sub (continuousAt_id.pow 2))
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hK0 : Tendsto ellipticK (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi / 2)) := by
      have hcont : ContinuousAt ellipticK 0 := by
        -- Dominated convergence on `[0, π/2]` for `|t| < 1/2`
        have h := intervalIntegral.continuousAt_of_dominated_interval
          (F := fun t θ => (Real.sqrt (1 - t ^ 2 * Real.sin θ ^ 2))⁻¹)
          (bound := fun _ => 2) (a := 0) (b := Real.pi / 2) (x₀ := 0)
          (Filter.Eventually.of_forall fun t => Measurable.aestronglyMeasurable (by fun_prop))
          (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)) fun t ht => by
            filter_upwards with θ _
            rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
            have hge : (1 / 4 : ℝ) ≤ 1 - t ^ 2 * Real.sin θ ^ 2 := by
              have h1 : t ^ 2 ≤ 1 / 4 := by nlinarith [abs_lt.mp ht]
              have h2 : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
              nlinarith [sq_nonneg t, sq_nonneg (Real.sin θ)]
            have hsq : (1 / 2 : ℝ) ≤ Real.sqrt (1 - t ^ 2 * Real.sin θ ^ 2) := by
              have := Real.sqrt_le_sqrt hge
              norm_num at this
              exact this
            rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
            calc
              (Real.sqrt (1 - t ^ 2 * Real.sin θ ^ 2))⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
                inv_anti₀ (by norm_num) hsq
              _ = 2 := by norm_num)
          (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (2 : ℝ)) volume 0 (Real.pi / 2))
          (Filter.Eventually.of_forall fun θ _ => by
            refine ContinuousAt.inv₀ ?_ (by simp)
            exact ContinuousAt.sqrt (continuousAt_const.sub ((continuousAt_id.pow 2).mul continuousAt_const)))
        exact h
      simpa [ellipticK_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hEc0 : Tendsto ellipticEc (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hcontE : ContinuousAt ellipticE 1 := by
        have h := intervalIntegral.continuousAt_of_dominated_interval
          (F := fun t θ => Real.sqrt (1 - t ^ 2 * Real.sin θ ^ 2))
          (bound := fun _ => 1) (a := 0) (b := Real.pi / 2) (x₀ := 1)
          (Filter.Eventually.of_forall fun t => Measurable.aestronglyMeasurable (by fun_prop))
          (Filter.eventually_of_mem (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2)) fun t _ => by
            filter_upwards with θ _
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
            have hle : 1 - t ^ 2 * Real.sin θ ^ 2 ≤ 1 := by
              have : 0 ≤ t ^ 2 * Real.sin θ ^ 2 := by positivity
              linarith
            simpa using Real.sqrt_le_sqrt hle)
          (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 (Real.pi / 2))
          (Filter.Eventually.of_forall fun θ _ => by
            exact ContinuousAt.sqrt (continuousAt_const.sub ((continuousAt_id.pow 2).mul continuousAt_const)))
        exact h
      have hsq : ContinuousAt (fun t : ℝ => Real.sqrt (1 - t ^ 2)) 0 :=
        ContinuousAt.sqrt (continuousAt_const.sub (continuousAt_id.pow 2))
      have hcomp : ContinuousAt ellipticEc 0 := by
        have h1 : ContinuousAt ellipticE ((fun t : ℝ => Real.sqrt (1 - t ^ 2)) 0) := by simpa using hcontE
        exact ContinuousAt.comp h1 hsq
      simpa [ellipticEc, ellipticE_one] using hcomp.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun t => ellipticEc t * ellipticK t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 * (Real.pi / 2))) := hEc0.mul hK0
    simpa using h1.add h2
  -- Conclude `L k = π/2` from constancy + limit
  have hconst_ev : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), L t = L k := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact hconst t ht k ⟨hk0, hk1⟩
  have hlim2 : Tendsto L (nhdsWithin 0 (Set.Ioi 0)) (nhds (L k)) :=
    tendsto_const_nhds.congr' (hconst_ev.mono fun _ h => h.symm)
  exact tendsto_nhds_unique hlim2 hlim

/-- Cubic elliptic integral identity:
`∫_0^{π/2} (1 - k^2 sin^2 θ)^{3/2} dθ = (1/3) (2 (2 - k^2) E(k) - (1 - k^2) K(k))`. -/
theorem integral_delta_cube {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)) ^ 3 =
      (1 / 3 : ℝ) * (2 * (2 - k ^ 2) * ellipticE k - (1 - k ^ 2) * ellipticK k) := by
  have habs : |k| < 1 := by rw [abs_of_pos hk0]; exact hk1
  let G : ℝ → ℝ := fun θ => Real.sin θ * Real.cos θ * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt G ((3 * (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)) ^ 3 -
        2 * (2 - k ^ 2) * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) +
        (1 - k ^ 2) * (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))⁻¹) / k ^ 2) θ := by
    intro θ _
    have hpos : 0 < 1 - k ^ 2 * Real.sin θ ^ 2 := one_sub_sq_mul_sin_sq_pos habs θ
    have hne : Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have h1 : HasDerivAt (fun t => Real.sin t * Real.cos t)
        (Real.cos θ * Real.cos θ + Real.sin θ * (-Real.sin θ)) θ :=
      (Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)
    have h2_in : HasDerivAt (fun t => 1 - k ^ 2 * Real.sin t ^ 2)
        (-(k ^ 2 * (2 * Real.sin θ * Real.cos θ))) θ := by
      have hsin2 : HasDerivAt (fun t => Real.sin t ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
        convert (Real.hasDerivAt_sin θ).pow 2 using 1; ring
      convert (hasDerivAt_const θ (1 : ℝ)).sub (hsin2.const_mul (k ^ 2)) using 1; ring
    have h2 := h2_in.sqrt hpos.ne'
    have hprod := h1.mul h2
    convert hprod using 1
    have hsc : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
      have := Real.sin_sq_add_cos_sq θ; linarith
    have hsq : Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ^ 2 = 1 - k ^ 2 * Real.sin θ ^ 2 :=
      Real.sq_sqrt hpos.le
    have h4 : Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ^ 4 = (1 - k ^ 2 * Real.sin θ ^ 2) ^ 2 := by
      calc
        Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ^ 4 = (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ^ 2) ^ 2 := by ring
        _ = (1 - k ^ 2 * Real.sin θ ^ 2) ^ 2 := by rw [hsq]
    field_simp [hne, hk0.ne']
    rw [hsq, hsc]
    ring
  have hint3 : IntervalIntegrable (fun θ => (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)) ^ 3)
      volume 0 (Real.pi / 2) :=
    (((continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))).sqrt).pow 3).intervalIntegrable _ _
  have hint1 : IntervalIntegrable (fun θ => Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))
      volume 0 (Real.pi / 2) :=
    ((continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))).sqrt).intervalIntegrable _ _
  have hintK : IntervalIntegrable (fun θ => (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))⁻¹)
      volume 0 (Real.pi / 2) := by
    refine (ContinuousOn.inv₀
      (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))).sqrt.continuousOn ?_).intervalIntegrable
    intro θ _; exact (Real.sqrt_pos.mpr (one_sub_sq_mul_sin_sq_pos habs θ)).ne'
  have hint : IntervalIntegrable (fun θ =>
      (3 * (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)) ^ 3 -
        2 * (2 - k ^ 2) * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) +
        (1 - k ^ 2) * (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))⁻¹) / k ^ 2)
      volume 0 (Real.pi / 2) :=
    (((hint3.const_mul 3).sub (hint1.const_mul (2 * (2 - k ^ 2)))).add
      (hintK.const_mul (1 - k ^ 2))).div_const (k ^ 2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [G, Real.sin_zero, Real.cos_pi_div_two, zero_mul, mul_zero, sub_self] at hftc
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add ((hint3.const_mul 3).sub (hint1.const_mul _)) (hintK.const_mul _),
    intervalIntegral.integral_sub (hint3.const_mul 3) (hint1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hftc
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk0.ne'
  have hzero : 3 * (∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)) ^ 3) -
      2 * (2 - k ^ 2) * ellipticE k + (1 - k ^ 2) * ellipticK k = 0 := by
    have h := (div_eq_zero_iff.mp hftc).resolve_right hk2
    unfold ellipticE ellipticK
    exact h
  linarith

end InfoTheory.PaperProofs.DelsarteLpAirySecondOrder
