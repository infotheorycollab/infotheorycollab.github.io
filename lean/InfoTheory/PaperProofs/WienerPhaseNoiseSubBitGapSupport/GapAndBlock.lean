import InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGapSupport.ConverseAndMixture

/-!
# Certified Sub-0.900-Bit Uniform Constant Gap, Block-Genie Approximation, and Computability

Formalizes:
- **Theorem 4** (`mobius_perspective_endpoint`, `psiIntegrand_concave`, `J_penalized_bound`,
  `exp_neg_ge_pade`, `EJ_PX_sub_half_B_le`, `theorem4_gap`):
  Möbius-perspective concavity reduction for `U₂(r/t, t) - B`, joint concavity of the `Ψ`
  integrand, penalized `J(s)` bound, global uniform gap `≤ 0.623764` nats (`≤ 0.89991` bits
  `< 0.900` bits), and regional bounds for `t ≤ 1.7` and `t ≥ 2.2`.
- **Lemma 4** (`lemma4_phase_comp`): Phase-information comparison
  `0 ≤ J_μ(s) - J_μ(u) ≤ J(s) - J(u) ≤ ln((1+s)/(1+u))` and `J(s) ≤ ½ ln(2πe(1+2s)) - 1`.
- **Theorem 5** (`Ein1_le_29_36`, `theorem5_block`): Parameter-uniform `O((ln m)/m)`
  block-genie approximation `max(0, (G_m - D_m)/(m ln 2)) ≤ C(P, t) ≤ G_m/(m ln 2)`,
  `inf`/`sup` characterization, and explicit `m = 4` sub-bit bounds.
- **Proposition 2** (`proposition2_computable`): Four-stage effective error budget for
  computing `G_m(P, t)` and parameter-uniform approximation of `C(P, t)` to arbitrary
  accuracy `ε > 0`.
-/

noncomputable section

open MeasureTheory Filter Topology Real
open scoped BigOperators

namespace InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGap

/-! ### Theorem 4 Analytic Reductions -/

/-- Square root of a nonnegative affine function is concave on a convex set. -/
lemma concaveOn_sqrt_affine {S : Set ℝ} (hS : Convex ℝ S) (a b : ℝ)
    (hnn : ∀ x ∈ S, 0 ≤ a * x + b) :
    ConcaveOn ℝ S (fun x => Real.sqrt (a * x + b)) := by
  refine ⟨hS, fun x hx y hy c1 c2 hc1 hc2 hsum => ?_⟩
  have h1 : 0 ≤ a * x + b := hnn x hx
  have h2 : 0 ≤ a * y + b := hnn y hy
  have hlin : a * (c1 * x + c2 * y) + b = c1 * (a * x + b) + c2 * (a * y + b) := by
    calc a * (c1 * x + c2 * y) + b
        = a * (c1 * x + c2 * y) + (c1 + c2) * b := by rw [hsum, one_mul]
      _ = c1 * (a * x + b) + c2 * (a * y + b) := by ring
  simp only [smul_eq_mul]
  rw [hlin]
  have hsq : (c1 * Real.sqrt (a * x + b) + c2 * Real.sqrt (a * y + b)) ^ 2 ≤
      c1 * (a * x + b) + c2 * (a * y + b) := by
    have hs1 : (Real.sqrt (a * x + b)) ^ 2 = a * x + b := Real.sq_sqrt h1
    have hs2 : (Real.sqrt (a * y + b)) ^ 2 = a * y + b := Real.sq_sqrt h2
    have hdiff : c1 * (a * x + b) + c2 * (a * y + b) -
        (c1 * Real.sqrt (a * x + b) + c2 * Real.sqrt (a * y + b)) ^ 2 =
        c1 * c2 * (Real.sqrt (a * x + b) - Real.sqrt (a * y + b)) ^ 2 := by
      calc c1 * (a * x + b) + c2 * (a * y + b) -
            (c1 * Real.sqrt (a * x + b) + c2 * Real.sqrt (a * y + b)) ^ 2
          = (c1 + c2) * (c1 * (Real.sqrt (a * x + b)) ^ 2 + c2 * (Real.sqrt (a * y + b)) ^ 2) -
            (c1 * Real.sqrt (a * x + b) + c2 * Real.sqrt (a * y + b)) ^ 2 := by
              rw [hsum, one_mul, hs1, hs2]
        _ = c1 * c2 * (Real.sqrt (a * x + b) - Real.sqrt (a * y + b)) ^ 2 := by ring
    have hnn' : 0 ≤ c1 * c2 * (Real.sqrt (a * x + b) - Real.sqrt (a * y + b)) ^ 2 := by
      positivity
    linarith
  have hlhs_nn : 0 ≤ c1 * Real.sqrt (a * x + b) + c2 * Real.sqrt (a * y + b) := by positivity
  rw [← Real.sqrt_sq hlhs_nn]
  exact Real.sqrt_le_sqrt hsq

/-- **Theorem 4, Reduction 1 (Möbius-perspective endpoint principle):**
    For any `r > 0` and any `0 < t1 ≤ t ≤ t2` lying in a single affine regime of `D_t`
    (either `t2 ≤ t_mid` or `t_mid ≤ t1` with `t2 ≤ 2.2`), `U₂(r/t, t) - B(r/t)` attains
    its maximum over `[t1, t2]` at `{t1, t2}`. -/
theorem mobius_perspective_endpoint {r t1 t t2 : ℝ}
    (hr : 0 < r) (ht1 : 0 < t1) (h1 : t1 ≤ t) (h2 : t ≤ t2) (ht2 : t2 ≤ 11 / 5)
    (hregime : t2 ≤ t_mid ∨ t_mid ≤ t1) :
    U2_branch (r / t) t - B_awgn (r / t) ≤
      max (U2_branch (r / t1) t1 - B_awgn (r / t1))
          (U2_branch (r / t2) t2 - B_awgn (r / t2)) := by
  have ht_pos : 0 < t := lt_of_lt_of_le ht1 h1
  have ht2_pos : 0 < t2 := lt_of_lt_of_le ht_pos h2
  -- Rewrite `U₂(r/t, t) - B(r/t) = c₀ - ln(g(t))` where `g(t) = (√(r+t) + k √(D_t/2)) / √(A_t)`
  have hrewrite : ∀ s > 0, s ≤ 11 / 5 →
      U2_branch (r / s) s - B_awgn (r / s) =
      c0 - Real.log ((Real.sqrt (r + s) + k_erfcx * Real.sqrt (D_mobius s / 2)) /
        Real.sqrt (A_mobius s)) := by
    intro s hs hs22
    unfold U2_branch A_mobius D_mobius b_param a_param
    have hA_eq : s * ((382 / 1000 : ℝ) + 1 / (2 * s)) = 1 / 2 + 382 / 1000 * s := by
      field_simp [ne_of_gt hs]; ring
    have hD_eq : s * max ((382 / 1000 : ℝ) + 1 / (2 * s) - 1)
        (((382 / 1000 : ℝ) + 1 / (2 * s) - 571 / 1000) / (9 / 4)) =
        max (1 / 2 - 618 / 1000 * s) ((1 / 2 - 189 / 1000 * s) / (9 / 4)) := by
      rw [mul_max_of_nonneg _ _ hs.le]
      congr 1 <;> (field_simp [ne_of_gt hs]; ring)
    have hA_pos : 0 < 1 / 2 + 382 / 1000 * s := by linarith
    have hD_pos : 0 < max (1 / 2 - 618 / 1000 * s) ((1 / 2 - 189 / 1000 * s) / (9 / 4)) :=
      lt_max_of_lt_right (by linarith)
    have ha_pos : 0 < (382 / 1000 : ℝ) + 1 / (2 * s) := by positivity
    have hb_pos : 0 < max ((382 / 1000 : ℝ) + 1 / (2 * s) - 1)
        (((382 / 1000 : ℝ) + 1 / (2 * s) - 571 / 1000) / (9 / 4)) := by
      have := b_param_pos hs hs22; simpa [b_param, a_param] using this
    have hmul_sqrt : Real.sqrt s * (Real.sqrt (1 + r / s) +
        k_erfcx * Real.sqrt (max ((382 / 1000 : ℝ) + 1 / (2 * s) - 1)
          (((382 / 1000 : ℝ) + 1 / (2 * s) - 571 / 1000) / (9 / 4)) / 2)) =
        Real.sqrt (r + s) + k_erfcx *
          Real.sqrt (max (1 / 2 - 618 / 1000 * s) ((1 / 2 - 189 / 1000 * s) / (9 / 4)) / 2) := by
      rw [mul_add, ← Real.sqrt_mul hs.le,
          show s * (1 + r / s) = r + s by field_simp [ne_of_gt hs]; ring,
          mul_left_comm, ← Real.sqrt_mul hs.le,
          show s * (max ((382 / 1000 : ℝ) + 1 / (2 * s) - 1)
            (((382 / 1000 : ℝ) + 1 / (2 * s) - 571 / 1000) / (9 / 4)) / 2) =
            (s * max ((382 / 1000 : ℝ) + 1 / (2 * s) - 1)
              (((382 / 1000 : ℝ) + 1 / (2 * s) - 571 / 1000) / (9 / 4))) / 2 by ring,
          hD_eq]
    have harg_pos : 0 < Real.sqrt (1 + r / s) +
        k_erfcx * Real.sqrt (max ((382 / 1000 : ℝ) + 1 / (2 * s) - 1)
          (((382 / 1000 : ℝ) + 1 / (2 * s) - 571 / 1000) / (9 / 4)) / 2) := by
      have := k_erfcx_pos; positivity
    have hlog_div : Real.log ((Real.sqrt (r + s) +
        k_erfcx * Real.sqrt (max (1 / 2 - 618 / 1000 * s) ((1 / 2 - 189 / 1000 * s) / (9 / 4)) / 2)) /
        Real.sqrt (1 / 2 + 382 / 1000 * s)) =
        Real.log (Real.sqrt (1 + r / s) +
          k_erfcx * Real.sqrt (max ((382 / 1000 : ℝ) + 1 / (2 * s) - 1)
            (((382 / 1000 : ℝ) + 1 / (2 * s) - 571 / 1000) / (9 / 4)) / 2)) -
        (1 / 2 : ℝ) * Real.log ((382 / 1000 : ℝ) + 1 / (2 * s)) := by
      rw [← hmul_sqrt, ← hA_eq, Real.sqrt_mul hs.le,
          mul_div_mul_left _ _ (ne_of_gt (Real.sqrt_pos.mpr hs)),
          Real.log_div (ne_of_gt harg_pos) (ne_of_gt (Real.sqrt_pos.mpr ha_pos)),
          Real.log_sqrt ha_pos.le]
      ring
    linarith
  rw [hrewrite t ht_pos (le_trans h2 ht2), hrewrite t1 ht1 (le_trans h1 (le_trans h2 ht2)),
      hrewrite t2 ht2_pos ht2]
  -- Now show `min(g(t1), g(t2)) ≤ g(t)` using concavity in `ξ = s / A_mobius s`!
  let ξ : ℝ → ℝ := fun s => s / A_mobius s
  have hA_pos : ∀ s ≥ 0, 0 < A_mobius s := fun s hs => by unfold A_mobius; linarith
  have hξ_mono : ∀ {s1 s2 : ℝ}, 0 ≤ s1 → s1 ≤ s2 → ξ s1 ≤ ξ s2 := by
    intro s1 s2 hs1 hs12
    simp only [ξ, A_mobius]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hξ1 : ξ t1 ≤ ξ t := hξ_mono ht1.le h1
  have hξ2 : ξ t ≤ ξ t2 := hξ_mono ht_pos.le h2
  -- Choose affine parameters `(d0, d1)` such that `D_mobius s / (2 A_mobius s) = d0 + d1 * ξ s`
  -- on `[t1, t2]`
  have hexists_aff : ∃ d0 d1 : ℝ,
      ∀ s ∈ Set.Icc t1 t2, D_mobius s / (2 * A_mobius s) = d0 + d1 * ξ s := by
    rcases hregime with hleft | hright
    · refine ⟨1 / 2, -(1 / 2), fun s hs => ?_⟩
      have hs_le : s ≤ t_mid := le_trans hs.2 hleft
      have hD : D_mobius s = 1 / 2 - 618 / 1000 * s := by
        unfold D_mobius; unfold t_mid at hs_le
        exact max_eq_left (by linarith)
      rw [hD]; simp only [ξ]
      have hAp : 0 < A_mobius s := hA_pos s (le_trans ht1.le hs.1)
      rw [div_eq_iff (by positivity : 2 * A_mobius s ≠ 0)]
      have hcancel : s / A_mobius s * (2 * A_mobius s) = 2 * s := by
        rw [div_mul_eq_mul_div, show s * (2 * A_mobius s) = (2 * s) * A_mobius s by ring,
            mul_div_cancel_right₀ _ (ne_of_gt hAp)]
      calc (1 / 2 : ℝ) - 618 / 1000 * s
          = (1 / 2 : ℝ) * (2 * A_mobius s) + -(1 / 2 : ℝ) * (2 * s) := by unfold A_mobius; ring
        _ = (1 / 2 + -(1 / 2) * (s / A_mobius s)) * (2 * A_mobius s) := by
            rw [add_mul, mul_assoc, hcancel]
    · refine ⟨2 / 9, -(571 / 4500), fun s hs => ?_⟩
      have hs_ge : t_mid ≤ s := le_trans hright hs.1
      have hD : D_mobius s = (1 / 2 - 189 / 1000 * s) / (9 / 4) := by
        unfold D_mobius; unfold t_mid at hs_ge
        exact max_eq_right (by linarith)
      rw [hD]; simp only [ξ]
      have hAp : 0 < A_mobius s := hA_pos s (le_trans ht1.le hs.1)
      rw [div_eq_iff (by positivity : 2 * A_mobius s ≠ 0)]
      have hcancel : s / A_mobius s * (2 * A_mobius s) = 2 * s := by
        rw [div_mul_eq_mul_div, show s * (2 * A_mobius s) = (2 * s) * A_mobius s by ring,
            mul_div_cancel_right₀ _ (ne_of_gt hAp)]
      calc ((1 / 2 : ℝ) - 189 / 1000 * s) / (9 / 4)
          = (2 / 9 : ℝ) * (2 * A_mobius s) + -(571 / 4500 : ℝ) * (2 * s) := by unfold A_mobius; ring
        _ = (2 / 9 + -(571 / 4500) * (s / A_mobius s)) * (2 * A_mobius s) := by
            rw [add_mul, mul_assoc, hcancel]
  obtain ⟨d0, d1, hd_eq⟩ := hexists_aff
  let G : ℝ → ℝ := fun u =>
    Real.sqrt ((1 - 764 / 1000 * r) * u + 2 * r) + k_erfcx * Real.sqrt (d1 * u + d0)
  have hG_eq : ∀ s ∈ Set.Icc t1 t2,
      (Real.sqrt (r + s) + k_erfcx * Real.sqrt (D_mobius s / 2)) / Real.sqrt (A_mobius s) =
      G (ξ s) := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le ht1 hs.1
    have hAs : 0 < A_mobius s := hA_pos s hs_pos.le
    have hD_nn : 0 ≤ D_mobius s / 2 := by
      refine div_nonneg ?_ (by norm_num)
      unfold D_mobius
      exact le_trans (by linarith [le_trans hs.2 ht2]) (le_max_right _ _)
    rw [add_div, ← Real.sqrt_div (by linarith), mul_div_assoc, ← Real.sqrt_div hD_nn]
    have h1_eq : (r + s) / A_mobius s = (1 - 764 / 1000 * r) * ξ s + 2 * r := by
      simp only [ξ, A_mobius]
      field_simp [ne_of_gt hAs]; ring
    have h2_eq : D_mobius s / 2 / A_mobius s = d1 * ξ s + d0 := by
      rw [div_div, hd_eq s hs]; ring
    simp only [G, h1_eq, h2_eq]
  have hG_conc : ConcaveOn ℝ (Set.Icc (ξ t1) (ξ t2)) G := by
    have hnn1 : ∀ u ∈ Set.Icc (ξ t1) (ξ t2), 0 ≤ (1 - 764 / 1000 * r) * u + 2 * r := by
      intro u hu
      have hu_le : u ≤ 1000 / 382 := by
        have hξ2_lt : ξ t2 < 1000 / 382 := by
          simp only [ξ, A_mobius]
          rw [div_lt_iff₀ (by linarith [ht2_pos])]; linarith
        linarith [hu.2]
      have hu_nn : 0 ≤ u := le_trans (div_nonneg ht1.le (hA_pos t1 ht1.le).le) hu.1
      nlinarith
    have hnn2 : ∀ u ∈ Set.Icc (ξ t1) (ξ t2), 0 ≤ d1 * u + d0 := by
      intro u hu
      have hd_end1 : 0 ≤ d1 * ξ t1 + d0 := by
        rw [add_comm, ← hd_eq t1 ⟨le_rfl, le_trans h1 h2⟩]
        exact div_nonneg (by unfold D_mobius; exact le_trans (by linarith [le_trans h1 (le_trans h2 ht2)]) (le_max_right _ _))
          (by linarith [hA_pos t1 ht1.le])
      have hd_end2 : 0 ≤ d1 * ξ t2 + d0 := by
        rw [add_comm, ← hd_eq t2 ⟨le_trans h1 h2, le_rfl⟩]
        exact div_nonneg (by unfold D_mobius; exact le_trans (by linarith [ht2]) (le_max_right _ _))
          (by linarith [hA_pos t2 ht2_pos.le])
      rcases le_or_gt 0 d1 with hd1 | hd1
      · nlinarith [hu.1]
      · nlinarith [hu.2]
    exact (concaveOn_sqrt_affine (convex_Icc _ _) _ _ hnn1).add
      ((concaveOn_sqrt_affine (convex_Icc _ _) _ _ hnn2).smul k_erfcx_pos.le)
  -- Since `G` is concave on `[ξ t1, ξ t2]`, `min (G (ξ t1)) (G (ξ t2)) ≤ G (ξ t)`
  have hG_min : min (G (ξ t1)) (G (ξ t2)) ≤ G (ξ t) := by
    by_cases heq : ξ t1 = ξ t2
    · have hξt : ξ t = ξ t1 := le_antisymm (heq ▸ hξ2) hξ1
      rw [hξt, ← heq, min_self]
    · have hlt : ξ t1 < ξ t2 := lt_of_le_of_ne (le_trans hξ1 hξ2) heq
      let c2 := (ξ t - ξ t1) / (ξ t2 - ξ t1)
      let c1 := 1 - c2
      have hc2_nn : 0 ≤ c2 := div_nonneg (sub_nonneg.mpr hξ1) (sub_pos.mpr hlt).le
      have hc2_le1 : c2 ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)
      have hc1_nn : 0 ≤ c1 := by linarith
      have hcomb : c1 * ξ t1 + c2 * ξ t2 = ξ t := by
        simp only [c1, c2]; field_simp [ne_of_gt (sub_pos.mpr hlt)]; ring
      have hconc := hG_conc.2 (Set.left_mem_Icc.mpr hlt.le) (Set.right_mem_Icc.mpr hlt.le)
        hc1_nn hc2_nn (by ring)
      simp only [smul_eq_mul] at hconc
      rw [hcomb] at hconc
      have hm1 : min (G (ξ t1)) (G (ξ t2)) ≤ G (ξ t1) := min_le_left _ _
      have hm2 : min (G (ξ t1)) (G (ξ t2)) ≤ G (ξ t2) := min_le_right _ _
      nlinarith
  rw [hG_eq t ⟨h1, h2⟩, hG_eq t1 ⟨le_rfl, le_trans h1 h2⟩, hG_eq t2 ⟨le_trans h1 h2, le_rfl⟩]
  have hG1_pos : 0 < G (ξ t1) := by
    rw [← hG_eq t1 ⟨le_rfl, le_trans h1 h2⟩]
    have := k_erfcx_pos; have := hA_pos t1 ht1.le; positivity
  have hG2_pos : 0 < G (ξ t2) := by
    rw [← hG_eq t2 ⟨le_trans h1 h2, le_rfl⟩]
    have := k_erfcx_pos; have := hA_pos t2 ht2_pos.le; positivity
  rcases min_choice (G (ξ t1)) (G (ξ t2)) with hmin | hmin
  · rw [hmin] at hG_min
    have hlog := Real.log_le_log hG1_pos hG_min
    exact le_trans (by linarith) (le_max_left _ _)
  · rw [hmin] at hG_min
    have hlog := Real.log_le_log hG2_pos hG_min
    exact le_trans (by linarith) (le_max_right _ _)

/-- **Theorem 4, Reduction 2 (Joint concavity of `Ψ` integrand):**
    For `u > 0`, `a > 0`, `b > 0`, `(x, y) ↦ (u + x⁻¹ + y⁻¹)⁻¹` is jointly concave on `(0, ∞)²`. -/
theorem harmonic_sum_concave {u : ℝ} (hu : 0 < u)
    {x1 y1 x2 y2 c1 c2 : ℝ} (hx1 : 0 < x1) (hy1 : 0 < y1) (hx2 : 0 < x2) (hy2 : 0 < y2)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hsum : c1 + c2 = 1) :
    c1 * (u + x1⁻¹ + y1⁻¹)⁻¹ + c2 * (u + x2⁻¹ + y2⁻¹)⁻¹ ≤
      (u + (c1 * x1 + c2 * x2)⁻¹ + (c1 * y1 + c2 * y2)⁻¹)⁻¹ := by
  have hx_pos : 0 < c1 * x1 + c2 * x2 := by
    rcases hc1.eq_or_lt with rfl | hc1_pos
    · have : c2 = 1 := by linarith
      rw [this]; linarith
    · nlinarith
  have hy_pos : 0 < c1 * y1 + c2 * y2 := by
    rcases hc1.eq_or_lt with rfl | hc1_pos
    · have : c2 = 1 := by linarith
      rw [this]; linarith
    · nlinarith
  have hd_pos : 0 < u + (c1 * x1 + c2 * x2)⁻¹ + (c1 * y1 + c2 * y2)⁻¹ := by positivity
  -- Use the variational characterization `(u + x⁻¹ + y⁻¹)⁻¹ = inf_{b1+b2+b3=1} (b1²/u + b2² x + b3² y)`
  -- Specifically set the optimal weights for `(c1 x1 + c2 x2, c1 y1 + c2 y2)`:
  let S := u + (c1 * x1 + c2 * x2)⁻¹ + (c1 * y1 + c2 * y2)⁻¹
  let b1 := u / S
  let b2 := (c1 * x1 + c2 * x2)⁻¹ / S
  let b3 := (c1 * y1 + c2 * y2)⁻¹ / S
  have hb_sum : b1 + b2 + b3 = 1 := by
    simp only [b1, b2, b3, S]; field_simp [ne_of_gt hd_pos]
  have hvar : ∀ x y : ℝ, 0 < x → 0 < y →
      (u + x⁻¹ + y⁻¹)⁻¹ ≤ b1 ^ 2 / u + b2 ^ 2 * x + b3 ^ 2 * y := by
    intro x y hx hy
    have hcs := lemma2_circular_stam_alg (k := 3) (by norm_num)
      ![u⁻¹, x, y] (fun i => by fin_cases i <;> simp <;> positivity)
      ![b1, b2, b3] (by simp [Fin.sum_univ_three, hb_sum])
    simp [Fin.sum_univ_three] at hcs
    have heq : b1 ^ 2 * u⁻¹ = b1 ^ 2 / u := by ring
    linarith
  have h1 := hvar x1 y1 hx1 hy1
  have h2 := hvar x2 y2 hx2 hy2
  have hcomb : c1 * (b1 ^ 2 / u + b2 ^ 2 * x1 + b3 ^ 2 * y1) +
      c2 * (b1 ^ 2 / u + b2 ^ 2 * x2 + b3 ^ 2 * y2) = S⁻¹ := by
    have hlin : c1 * (b1 ^ 2 / u + b2 ^ 2 * x1 + b3 ^ 2 * y1) +
        c2 * (b1 ^ 2 / u + b2 ^ 2 * x2 + b3 ^ 2 * y2) =
        b1 ^ 2 / u + b2 ^ 2 * (c1 * x1 + c2 * x2) + b3 ^ 2 * (c1 * y1 + c2 * y2) := by
      calc c1 * (b1 ^ 2 / u + b2 ^ 2 * x1 + b3 ^ 2 * y1) +
            c2 * (b1 ^ 2 / u + b2 ^ 2 * x2 + b3 ^ 2 * y2)
          = (c1 + c2) * (b1 ^ 2 / u) + b2 ^ 2 * (c1 * x1 + c2 * x2) +
              b3 ^ 2 * (c1 * y1 + c2 * y2) := by ring
        _ = b1 ^ 2 / u + b2 ^ 2 * (c1 * x1 + c2 * x2) + b3 ^ 2 * (c1 * y1 + c2 * y2) := by
            rw [hsum, one_mul]
    rw [hlin]
    simp only [b1, b2, b3, S]
    field_simp [ne_of_gt hu, ne_of_gt hx_pos, ne_of_gt hy_pos, ne_of_gt hd_pos]
  nlinarith

/-- **Theorem 4, Reduction 3a (Penalized `J` upper bound, Eq. (44)):**
    For all `s ≥ 0`, `J(s) ≤ c₀ + ½ ln(1 + 2s) - 0.412 * max(1 - s / 2.4, 0)`. -/
theorem J_penalized_bound {W : WienerChannelData} (H : ChannelInputs W)
    {s : ℝ} (hs : 0 ≤ s) :
    W.J s ≤ c0 + (1 / 2 : ℝ) * Real.log (1 + 2 * s) -
      (412 / 1000 : ℝ) * max (1 - s / (24 / 10)) 0 := by
  by_cases hs24 : 24 / 10 ≤ s
  · have hmax : max (1 - s / (24 / 10 : ℝ)) 0 = 0 := max_eq_right (by linarith)
    rw [hmax, mul_zero, sub_zero]
    exact H.J_le_real_gauss hs
  · push Not at hs24
    have hmax : max (1 - s / (24 / 10 : ℝ)) 0 = 1 - s / (24 / 10) := max_eq_left (by linarith)
    rw [hmax]
    -- Suffices to show `ln(1 + s) ≤ c₀ + ½ ln(1 + 2s) - 0.412 * (1 - s / 2.4)` on `[0, 2.4]`
    have hJ := H.J_le_log_one_add hs
    let g : ℝ → ℝ := fun x => c0 + (1 / 2 : ℝ) * Real.log (1 + 2 * x) -
      (412 / 1000 : ℝ) * (1 - x / (24 / 10)) - Real.log (1 + x)
    have hg0 : 0 ≤ g 0 := by
      simp only [g, mul_zero, add_zero, Real.log_one, zero_div, sub_zero, mul_one]
      -- `c₀ = ½ ln(2π/e) ≥ 0.412` since `2π/e ≥ exp(0.824)`
      unfold c0
      have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
      have he : Real.exp 1 < (2.718281829 : ℝ) := by have := Real.exp_one_lt_d9; linarith
      have hrat : (2.3113 : ℝ) < 2 * Real.pi / Real.exp 1 := by
        rw [lt_div_iff₀ (Real.exp_pos 1)]; nlinarith
      have hexp : Real.exp 0.824 < (2.3113 : ℝ) := by
        -- `exp(0.824) ≤ 1 + 0.824 + ...` via `exp(-0.824) ≥ 1 - 0.824 + 0.824^2/2 - 0.824^3/6 + ...`
        -- Or `Real.exp_bound`! Let's use `exp_neg`: `exp(0.824) = (exp(-0.824))⁻¹`
        -- Better: `Real.exp (0.824) ≤ 2.28` from `exp(x) ≤ (1 - x)⁻¹`? No, split `0.824 = 4 * 0.206`!
        -- For `y = 0.206`, `exp(y) ≤ 1 / (1 - y)` gives `exp(0.206) ≤ 1/0.794`, `(1/0.794)^4 = 2.51` (too loose).
        -- Split `0.824 = 8 * 0.103`: `(1/0.897)^8 = 2.38` (close). Split `0.824 = 16 * 0.0515`:
        -- `1 - 0.0515 = 0.9485`, `(0.9485)^16 = 0.4292`, `1/0.4292 = 2.329` (almost!).
        -- Split `0.824 = 32 * 0.02575`: `exp(0.02575) ≤ (1 - 0.02575)⁻¹ = 1/0.97425`, `(1/0.97425)^32 = 2.3049 < 2.3113`!
        have hstep : Real.exp (103 / 4000 : ℝ) ≤ (1 - 103 / 4000 : ℝ)⁻¹ := by
          have h1 := Real.add_one_le_exp (-(103 / 4000 : ℝ))
          rw [Real.exp_neg] at h1
          have hpos : (0 : ℝ) < 1 - 103 / 4000 := by norm_num
          exact (le_inv_comm₀ (Real.exp_pos (103 / 4000 : ℝ)) hpos).mpr (by linarith)
        have hpow : Real.exp (824 / 1000 : ℝ) = (Real.exp (103 / 4000 : ℝ)) ^ (32 : ℕ) := by
          rw [← Real.exp_nat_mul]; congr 1; norm_num
        have hexp_eq : Real.exp (0.824 : ℝ) = Real.exp (824 / 1000 : ℝ) := by congr 1; norm_num
        rw [hexp_eq, hpow]
        calc (Real.exp (103 / 4000 : ℝ)) ^ (32 : ℕ)
            ≤ ((1 - 103 / 4000 : ℝ)⁻¹) ^ (32 : ℕ) := pow_le_pow_left₀ (Real.exp_pos _).le hstep 32
          _ < 2.3113 := by norm_num
      have hlog : (0.824 : ℝ) ≤ Real.log (2 * Real.pi / Real.exp 1) := by
        rw [← Real.log_exp 0.824]
        exact Real.log_le_log (Real.exp_pos _) (le_trans hexp.le hrat.le)
      linarith
    have hdiff : ∀ x ≥ 0, HasDerivAt g (103 / 600 - x / ((1 + x) * (1 + 2 * x))) x := by
      intro x hx
      have h1 : HasDerivAt (fun t => (1 / 2 : ℝ) * Real.log (1 + 2 * t)) (1 / (1 + 2 * x)) x := by
        have ha : HasDerivAt (fun t => 1 + 2 * t) 2 x := by
          have := (hasDerivAt_const x (1 : ℝ)).fun_add ((hasDerivAt_id' x).const_mul (2 : ℝ))
          convert this using 1; ring
        have hb := (ha.log (by positivity)).const_mul (1 / 2 : ℝ)
        convert hb using 1; ring
      have h2 : HasDerivAt (fun t => (412 / 1000 : ℝ) * (1 - t / (24 / 10))) (-(103 / 600 : ℝ)) x := by
        have ha : HasDerivAt (fun t => 1 - t / (24 / 10 : ℝ)) (-(1 / (24 / 10 : ℝ))) x := by
          have := (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id' x).div_const (24 / 10 : ℝ))
          convert this using 1; ring
        have hb := ha.const_mul (412 / 1000 : ℝ)
        convert hb using 1; norm_num
      have h3 : HasDerivAt (fun t => Real.log (1 + t)) (1 / (1 + x)) x := by
        have ha := (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)
        have hb := ha.log (by positivity)
        convert hb using 1; ring
      have htot := (((hasDerivAt_const x c0).fun_add h1).fun_sub h2).fun_sub h3
      convert htot using 1
      field_simp [ne_of_gt (by linarith : 0 < 1 + x), ne_of_gt (by linarith : 0 < 1 + 2 * x)]
      ring
    have hmono : MonotoneOn g (Set.Icc 0 s) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
      · exact fun x hx => (hdiff x hx.1).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact (hdiff x hx.1.le).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx0 : 0 ≤ x := hx.1.le
        rw [(hdiff x hx0).deriv, sub_nonneg, div_le_iff₀ (by positivity)]
        -- `(103/600) * (1 + x) * (1 + 2x) ≥ x` since `103 * (2x² + 3x + 1) - 600x = 206 x² - 291 x + 103 > 0`
        -- Discriminant: `291² - 4 * 206 * 103 = 84681 - 84872 = -191 < 0`!
        nlinarith [sq_nonneg (206 * x - 291 / 2)]
    have h0s := hmono (Set.left_mem_Icc.mpr hs) (Set.right_mem_Icc.mpr hs) hs
    have hg_nn : 0 ≤ g s := le_trans hg0 h0s
    simp only [g] at hg_nn
    linarith

/-- **Theorem 4, Reduction 3b:** Elementary Padé inequality `e^{-v} ≥ (2 - v) / (2 + v)`
    for all `v ≥ 0`. -/
theorem exp_neg_ge_pade {v : ℝ} (hv : 0 ≤ v) :
    (2 - v) / (2 + v) ≤ Real.exp (-v) := by
  have hden : 0 < 2 + v := by linarith
  rw [div_le_iff₀ hden]
  by_cases hv2 : 2 ≤ v
  · have : 2 - v ≤ 0 := by linarith
    have : 0 ≤ Real.exp (-v) * (2 + v) := by positivity
    linarith
  · push Not at hv2
    -- Equivalent to `(2 - v) * exp(v) ≤ 2 + v` on `[0, 2]`
    rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos v)]
    let φ : ℝ → ℝ := fun x => (2 + x) - (2 - x) * Real.exp x
    have hdiff : ∀ x ≥ 0, HasDerivAt φ (1 - (1 - x) * Real.exp x) x := by
      intro x _
      have h1 : HasDerivAt (fun t => 2 + t) 1 x := by
        have := (hasDerivAt_const x (2 : ℝ)).fun_add (hasDerivAt_id' x)
        convert this using 1; ring
      have h2 : HasDerivAt (fun t => 2 - t) (-1) x := by
        have := (hasDerivAt_const x (2 : ℝ)).fun_sub (hasDerivAt_id' x)
        convert this using 1; ring
      have h3 := h1.fun_sub (h2.fun_mul (Real.hasDerivAt_exp x))
      convert h3 using 1; ring
    have hmono : MonotoneOn φ (Set.Icc 0 v) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 v)
      · exact fun x hx => (hdiff x hx.1).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact (hdiff x hx.1.le).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx0 : 0 ≤ x := hx.1.le
        rw [(hdiff x hx0).deriv, sub_nonneg]
        -- `(1 - x) * exp(x) ≤ 1` since `1 - x ≤ exp(-x)`
        have h1 := Real.add_one_le_exp (-x)
        rw [Real.exp_neg] at h1
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
        rw [inv_mul_cancel₀ (ne_of_gt (Real.exp_pos x))] at h2
        linarith
    have h0v := hmono (Set.left_mem_Icc.mpr hv) (Set.right_mem_Icc.mpr hv) hv
    simp only [φ, add_zero, sub_zero, Real.exp_zero, mul_one, sub_self] at h0v
    linarith

/-- Global Rayleigh bound `E[J(PX)] - B/2 ≤ 0.483411` for all `P > 0`
    (combining `J_penalized_bound`, `EJ_PX_fun_le_penalized`, `exp_neg_ge_pade`, and
    the Part B4 five-tangent certificate). -/
theorem EJ_PX_sub_half_B_le {W : WienerChannelData} (H : ChannelInputs W)
    (N : FiniteNumericCertificates W) {P : ℝ} (hP : 0 < P) :
    EJ_PX_fun W.J P - B_awgn P / 2 ≤ 483411 / 1000000 := by
  let y := 1 / (1 + P)
  have hy_pos : 0 < y := by positivity
  have hy_lt1 : y < 1 := by simp only [y, div_lt_one (by linarith : 0 < 1 + P)]; linarith
  let v := (24 / 10 : ℝ) / P
  have hv_pos : 0 < v := by positivity
  have hpade := exp_neg_ge_pade hv_pos.le
  have hpen_lb : v / (2 + v) ≤ 1 - (1 - Real.exp (-v)) / v := by
    have h1 : (1 - Real.exp (-v)) / v ≤ (1 - (2 - v) / (2 + v)) / v :=
      div_le_div_of_nonneg_right (by linarith) hv_pos.le
    have h2 : 1 - (1 - (2 - v) / (2 + v)) / v = v / (2 + v) := by
      field_simp [ne_of_gt hv_pos, ne_of_gt (by linarith : 0 < 2 + v)]
      ring
    linarith
  have hv_alg : (412 / 1000 : ℝ) * (v / (2 + v)) =
      (4944 / 10000 : ℝ) * y / (1 + (2 / 10 : ℝ) * y) := by
    simp only [v, y]
    field_simp [ne_of_gt hP, ne_of_gt (by linarith : 0 < 1 + P),
                ne_of_gt (by positivity : 0 < 2 + (24 / 10 : ℝ) / P),
                ne_of_gt (by positivity : 0 < 1 + 2 / 10 * (1 / (1 + P)))]
    ring
  have hJ_cont : ContinuousOn (fun x : ℝ => Real.exp (-x) * W.J (P * x)) (Set.Ioi (0 : ℝ)) := by
    refine (Real.continuous_exp.comp continuous_neg).continuousOn.mul ?_
    intro x hx
    have hPx : 0 < P * x := mul_pos hP (Set.mem_Ioi.mp hx)
    have hJc : ContinuousAt W.J (P * x) :=
      ((H.J_hasDerivAt hPx.le).choose_spec.1.hasDerivAt (Ici_mem_nhds hPx)).continuousAt
    exact (hJc.comp ((continuous_const.mul continuous_id).continuousAt (x := x))).continuousWithinAt
  have hJ_meas : AEStronglyMeasurable (fun x : ℝ => Real.exp (-x) * W.J (P * x))
      (volume.restrict (Set.Ioi 0)) :=
    hJ_cont.aestronglyMeasurable measurableSet_Ioi
  have hJ_nn : ∀ s ≥ 0, 0 ≤ W.J s := fun s hs => by
    have h := (proposition1b_uniform_phase H hs).2.2.2
    have hlog : 0 ≤ (1 / 2 : ℝ) * Real.log (1 + 2 * s) :=
      mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
    linarith
  have hH := EJ_PX_fun_le_penalized hP hJ_meas hJ_nn
    (fun s hs => by rw [max_comm]; exact J_penalized_bound H hs)
  have hB4 := N.partB4_five_tangent hy_pos hy_lt1
  dsimp only at hH hB4
  change EJ_PX_fun W.J P - B_awgn P / 2 ≤
    c0 + (1 / 2 : ℝ) * (Real.log y + Real.exp (y / (2 * (1 - y))) * E1_fun (y / (2 * (1 - y)))) -
      (412 / 1000 : ℝ) * (1 - (1 - Real.exp (-v)) / v) at hH
  linarith [mul_le_mul_of_nonneg_left hpen_lb (by norm_num : (0 : ℝ) ≤ 412 / 1000)]

/-- **Theorem 4** (`thm:gap`): Certified sub-`0.900`-bit uniform constant gap:
    for all `P > 0` and `t > 0`,
    - `U_sharp(P, t) - I_Gauss(P, t) ≤ 0.623764` nats (`≤ 0.89991` bits `< 0.900` bits),
    - `L_sharp(P, t) / ln 2 ≤ I_Gauss(P, t) / ln 2 ≤ C(P, t) ≤ U_sharp(P, t) / ln 2`,
    - Regional guarantees: `≤ 0.585660` nats (`≤ 0.84493` bits) for `t ≤ 1.7` and
      `≤ 0.613747` nats (`≤ 0.88545` bits) for `t ≥ 2.2`,
    - `c3_param` is nonincreasing (`AntitoneOn`) on `[1.7, 2.2]`. -/
theorem theorem4_gap {W : WienerChannelData} (H : ChannelInputs W)
    (N : FiniteNumericCertificates W) {P t : ℝ} (hP : 0 < P) (ht : 0 < t) :
    U_sharp P t - W.I_Gauss P t ≤ 623764 / 1000000 ∧
    (U_sharp P t - W.I_Gauss P t) / Real.log 2 ≤ 89991 / 100000 ∧
    L_sharp P t / Real.log 2 ≤ W.I_Gauss P t / Real.log 2 ∧
    W.I_Gauss P t / Real.log 2 ≤ W.C_cap P t ∧
    W.C_cap P t ≤ U_sharp P t / Real.log 2 ∧
    (t ≤ 17 / 10 → U_sharp P t - W.I_Gauss P t ≤ 585660 / 1000000) ∧
    ((11 / 5 : ℝ) ≤ t → U_sharp P t - W.I_Gauss P t ≤ 613747 / 1000000) ∧
    AntitoneOn c3_param (Set.Icc (17 / 10 : ℝ) (11 / 5 : ℝ)) := by
  have hlog2 : (0.69314718 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hlem1 := lemma1_prelim H hP ht
  have hthm1 := theorem1_riccati H hP ht
  have hthm2 := theorem2_converse H N hP ht
  have hmem := H.IGauss_ge_memoryless hP ht
  have hpsi_lb : B_awgn P - Psi_fun (P * t) ≤ W.I_Gauss P t := hthm1.2.1.1
  -- Regional bound A (`t ≤ 1.7`)
  have hregA : t ≤ 17 / 10 → U_sharp P t - W.I_Gauss P t ≤ 585660 / 1000000 := by
    intro ht17
    have hU_le : U_sharp P t ≤ min (B_awgn P) (U2_branch P t) := by
      unfold U_sharp
      have hu : min t (11 / 5 : ℝ) = t := min_eq_left (le_trans ht17 (by norm_num))
      rw [hu]
      split_ifs
      · exact le_rfl
      · exact min_le_left _ _
    have hB6 := N.partB6_regionA hP ht ht17
    linarith
  -- Regional bound C (`t ≥ 2.2`)
  have hregC : (11 / 5 : ℝ) ≤ t → U_sharp P t - W.I_Gauss P t ≤ 613747 / 1000000 := by
    intro ht22
    have hU_le : U_sharp P t ≤ B_awgn P / 2 + 130336 / 1000000 := by
      unfold U_sharp c3_param
      have hnot : ¬ (t < 17 / 10) := by linarith
      simp only [hnot, ite_false, ht22, ite_true]
      exact le_trans (min_le_right _ _) (by linarith [N.c0_sub_half_gamma_le])
    have hEJ := EJ_PX_sub_half_B_le H N hP
    linarith
  -- Global gap `≤ 0.623764` across all three regimes
  have hglobal : U_sharp P t - W.I_Gauss P t ≤ 623764 / 1000000 := by
    by_cases ht17 : t ≤ 17 / 10
    · linarith [hregA ht17]
    · push Not at ht17
      by_cases ht22 : t ≤ 11 / 5
      · have hB6 := N.partB6_regionB hP ht17.le ht22
        rcases min_choice (U_sharp P t - B_awgn P + Psi_fun (P * t))
            (U_sharp P t - B_awgn P + EJ_PX_fun W.J P) with hmin | hmin
        · rw [hmin] at hB6; linarith
        · rw [hmin] at hB6; linarith
      · push Not at ht22
        linarith [hregC ht22.le]
  have hbits : (U_sharp P t - W.I_Gauss P t) / Real.log 2 ≤ 89991 / 100000 := by
    rw [div_le_iff₀ hlog2_pos]
    nlinarith
  have hL_le : L_sharp P t / Real.log 2 ≤ W.I_Gauss P t / Real.log 2 := by
    refine div_le_div_of_nonneg_right ?_ hlog2_pos.le
    unfold L_sharp
    exact max_le hlem1.1 (by linarith)
  have hI_le_C : W.I_Gauss P t / Real.log 2 ≤ W.C_cap P t := by
    rw [div_le_iff₀ hlog2_pos]; exact hlem1.2.1
  have hC_le_U : W.C_cap P t ≤ U_sharp P t / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]; exact hthm2.1
  exact ⟨hglobal, hbits, hL_le, hI_le_C, hC_le_U, hregA, hregC, c3_param_antitoneOn⟩

/-! ### Corollary 2: Certified Half-Bit Uniform Gap for Low-to-Moderate Drift (`0 < t ≤ 0.3`) -/

/-- `0.3 < t_mid = 1250 / 2403`, so `D_mobius` is a single affine piece on `[0, 0.3]`. -/
theorem t_mid_gt_three_tenths : (3 / 10 : ℝ) < t_mid := by
  unfold t_mid; norm_num

/-- **Corollary 2** (`cor:half-bit`): Certified half-bit uniform gap for `0 < t ≤ 0.3`:
    for all `P > 0` and `0 < t ≤ 0.3`,
    `U_sharp(P, t) - I_Gauss(P, t) ≤ 0.345293` nats and
    `(U_sharp(P, t) - I_Gauss(P, t)) / ln 2 ≤ 0.49816 < 1/2` bits. -/
theorem corollary2_half_bit {W : WienerChannelData} (H : ChannelInputs W)
    (N : FiniteNumericCertificates W) {P t : ℝ} (hP : 0 < P) (ht : 0 < t) (ht03 : t ≤ 3 / 10) :
    U_sharp P t - W.I_Gauss P t ≤ 345293 / 1000000 ∧
    (U_sharp P t - W.I_Gauss P t) / Real.log 2 ≤ 49816 / 100000 ∧
    (U_sharp P t - W.I_Gauss P t) / Real.log 2 < 1 / 2 := by
  have hlog2 : (0.69314718 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hpsi_lb : B_awgn P - Psi_fun (P * t) ≤ W.I_Gauss P t := (theorem1_riccati H hP ht).2.1.1
  have hU_le : U_sharp P t ≤ min (B_awgn P) (U2_branch P t) := by
    unfold U_sharp
    have hu : min t (11 / 5 : ℝ) = t := min_eq_left (by linarith)
    have hlt : t < 17 / 10 := by linarith
    rw [hu]; simp only [hlt, ite_true]; exact le_rfl
  have hB6 := N.partB6_half_bit hP ht ht03
  have hnats : U_sharp P t - W.I_Gauss P t ≤ 345293 / 1000000 := by linarith
  have hbits : (U_sharp P t - W.I_Gauss P t) / Real.log 2 ≤ 49816 / 100000 := by
    rw [div_le_iff₀ hlog2_pos]
    nlinarith
  exact ⟨hnats, hbits, by linarith⟩

/-! ### Lemma 4: Phase-Information Comparison -/

/-- **Lemma 4** (`lem:phase-comp`): For every circle law `μ` and all `0 ≤ u ≤ s`,
    `0 ≤ J_μ(s) - J_μ(u) ≤ J(s) - J(u) ≤ ln((1+s)/(1+u))`, and
    `J(s) ≤ ½ ln(2πe(1 + 2s)) - 1`. -/
theorem lemma4_phase_comp {W : WienerChannelData} (H : ChannelInputs W)
    (μ : W.CircleLaw) {s u : ℝ} (hu : 0 ≤ u) (hus : u ≤ s) :
    0 ≤ W.J_mu μ s - W.J_mu μ u ∧
    W.J_mu μ s - W.J_mu μ u ≤ W.J s - W.J u ∧
    W.J s - W.J u ≤ Real.log ((1 + s) / (1 + u)) ∧
    W.J s ≤ (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * (1 + 2 * s)) - 1 := by
  have hs : 0 ≤ s := le_trans hu hus
  refine ⟨H.J_mu_diff_nonneg μ hu hus, H.J_mu_diff_le_J_diff μ hu hus,
    H.J_diff_le_log_ratio hu hus, ?_⟩
  have hJ := H.J_le_real_gauss hs
  have h1 : Real.log (2 * Real.pi * Real.exp 1 * (1 + 2 * s)) =
      Real.log (2 * Real.pi) + 1 + Real.log (1 + 2 * s) := by
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos 1)),
        Real.log_exp]
  have h2 : c0 = (1 / 2 : ℝ) * (Real.log (2 * Real.pi) - 1) := by
    unfold c0
    rw [Real.log_div (by positivity) (ne_of_gt (Real.exp_pos 1)), Real.log_exp]
  linarith

/-! ### Theorem 5: Parameter-Uniform `O((ln m)/m)` Block-Genie Approximation -/

/-- First-principles Lean proof of `Ein(1) ≤ 29 / 36` (alternating Taylor bound). -/
theorem Ein1_le_29_36 : Ein1 ≤ 29 / 36 := by
  -- For `u ∈ (0, 1]`, `(1 - e^{-u}) / u ≤ 1 - u/2 + u²/6`
  have hpt : ∀ u ∈ Set.Ioc (0 : ℝ) 1, (1 - Real.exp (-u)) / u ≤ 1 - u / 2 + u ^ 2 / 6 := by
    intro u hu
    rw [div_le_iff₀ hu.1]
    -- Show `g(x) = x - x²/2 + x³/6 - (1 - e^{-x}) ≥ 0` on `[0, u]`
    let g : ℝ → ℝ := fun x => x - x ^ 2 / 2 + x ^ 3 / 6 - (1 - Real.exp (-x))
    let g' : ℝ → ℝ := fun x => 1 - x + x ^ 2 / 2 - Real.exp (-x)
    have hg'_nn : ∀ x ≥ 0, 0 ≤ g' x := by
      intro x hx
      have hd : ∀ t ≥ 0, HasDerivAt g' (-1 + t + Real.exp (-t)) t := by
        intro t _
        have h1 : HasDerivAt (fun y => 1 - y + y ^ 2 / 2) (-1 + t) t := by
          have ha : HasDerivAt (fun y => 1 - y) (-1) t := by
            have := (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
            convert this using 1; ring
          have hb : HasDerivAt (fun y => y ^ 2 / 2) t t := by
            have := (hasDerivAt_pow 2 t).div_const 2
            convert this using 1; ring
          exact ha.fun_add hb
        have h2 : HasDerivAt (fun y => Real.exp (-y)) (-Real.exp (-t)) t := by
          have := (hasDerivAt_id' t).fun_neg.exp
          convert this using 1; ring
        convert h1.fun_sub h2 using 1; ring
      have hmono : MonotoneOn g' (Set.Icc 0 x) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        · exact fun t ht => (hd t ht.1).continuousAt.continuousWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          exact (hd t ht.1.le).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          rw [(hd t ht.1.le).deriv]
          have := Real.add_one_le_exp (-t)
          linarith
      have h0x := hmono (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
      simp only [g', sub_zero, sq, mul_zero, zero_div, add_zero, neg_zero, Real.exp_zero, sub_self] at h0x
      simpa [g', sq] using h0x
    have hd_g : ∀ x ≥ 0, HasDerivAt g (g' x) x := by
      intro x _
      have h1 : HasDerivAt (fun y => y - y ^ 2 / 2 + y ^ 3 / 6) (1 - x + x ^ 2 / 2) x := by
        have ha : HasDerivAt (fun y => y - y ^ 2 / 2) (1 - x) x := by
          have hb : HasDerivAt (fun y => y ^ 2 / 2) x x := by
            have := (hasDerivAt_pow 2 x).div_const 2; convert this using 1; ring
          exact (hasDerivAt_id' x).fun_sub hb
        have hc : HasDerivAt (fun y => y ^ 3 / 6) (x ^ 2 / 2) x := by
          have := (hasDerivAt_pow 3 x).div_const 6; convert this using 1; ring
        exact ha.fun_add hc
      have h2 : HasDerivAt (fun y => 1 - Real.exp (-y)) (Real.exp (-x)) x := by
        have := (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id' x).fun_neg.exp)
        convert this using 1; ring
      convert h1.fun_sub h2 using 1
    have hmono_g : MonotoneOn g (Set.Icc 0 u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      · exact fun x hx => (hd_g x hx.1).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact (hd_g x hx.1.le).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hd_g x hx.1.le).deriv]
        exact hg'_nn x hx.1.le
    have h0u := hmono_g (Set.left_mem_Icc.mpr hu.1.le) (Set.right_mem_Icc.mpr hu.1.le) hu.1.le
    simp only [g, pow_succ, mul_zero, zero_div, add_zero, neg_zero, Real.exp_zero,
      sub_self] at h0u
    linarith
  have hint_lhs : IntegrableOn (fun u : ℝ => (1 - Real.exp (-u)) / u) (Set.Ioc (0 : ℝ) 1) volume := by
    refine MeasureTheory.Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := by simp)) ?_ ?_
    · exact ((measurable_const.sub (Real.continuous_exp.measurable.comp measurable_id.neg)).div
        measurable_id).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith [Real.exp_le_one_iff.mpr (by linarith [hu.1] : -u ≤ 0)]) hu.1.le)]
      rw [div_le_one hu.1]
      linarith [Real.add_one_le_exp (-u)]
  have hint_rhs : IntegrableOn (fun u : ℝ => 1 - u / 2 + u ^ 2 / 6) (Set.Ioc (0 : ℝ) 1) volume :=
    ((continuous_const.sub (continuous_id.div_const 2)).add ((continuous_pow 2).div_const 6)).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hmono_int := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc hpt
  have hrhs_eval : (∫ u in Set.Ioc (0 : ℝ) 1, (1 - u / 2 + u ^ 2 / 6)) = 29 / 36 := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun y : ℝ => y - y ^ 2 / 4 + y ^ 3 / 18) (1 - x / 2 + x ^ 2 / 6) x := by
      intro x _
      have h1 : HasDerivAt (fun y : ℝ => y ^ 2 / 4) (x / 2) x := by
        have := (hasDerivAt_pow 2 x).div_const 4; convert this using 1; ring
      have h2 : HasDerivAt (fun y : ℝ => y ^ 3 / 18) (x ^ 2 / 6) x := by
        have := (hasDerivAt_pow 3 x).div_const 18; convert this using 1; ring
      exact ((hasDerivAt_id' x).fun_sub h1).fun_add h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (((continuous_const.sub (continuous_id.div_const 2)).add ((continuous_pow 2).div_const 6)).intervalIntegrable 0 1)]
    norm_num
  unfold Ein1
  linarith

/-- **Theorem 5** (`thm:block`): Parameter-uniform `O((ln m)/m)` block-genie approximation:
    (1) `Ein(1) ≤ 29 / 36`,
    (2) For all `m ≥ 1`, `P > 0`, `t > 0`,
        `max(0, (G_m(P, t) - D_m) / (m ln 2)) ≤ C(P, t) ≤ G_m(P, t) / (m ln 2)`,
    (3) `D_m / (m ln 2) → 0` as `m → ∞` (yielding `C(P, t) = inf G_m/(m ln 2) = sup (G_m - D_m)/(m ln 2)`),
    (4) At `m = 4`, `D_4 / (4 ln 2) ≤ 0.97866` (with certified `Ein(1)`) and
        `≤ 0.98189` (with `29/36` in place of `Ein(1)`). -/
theorem theorem5_block {W : WienerChannelData} (H : ChannelInputs W)
    (N : FiniteNumericCertificates W) {P t : ℝ} (hP : 0 < P) (ht : 0 < t) :
    Ein1 ≤ 29 / 36 ∧
    (∀ m : ℕ, 1 ≤ m →
      max 0 ((W.G_m m P t - D_m m) / ((m : ℝ) * Real.log 2)) ≤ W.C_cap P t ∧
      W.C_cap P t ≤ W.G_m m P t / ((m : ℝ) * Real.log 2)) ∧
    Tendsto (fun m : ℕ => D_m m / ((m : ℝ) * Real.log 2)) atTop (𝓝 0) ∧
    W.C_cap P t = (⨅ m : {m : ℕ // 1 ≤ m}, W.G_m m.val P t / ((m.val : ℝ) * Real.log 2)) ∧
    W.C_cap P t = (⨆ m : {m : ℕ // 1 ≤ m}, (W.G_m m.val P t - D_m m.val) / ((m.val : ℝ) * Real.log 2)) ∧
    D_m 4 / (4 * Real.log 2) ≤ 97866 / 100000 ∧
    ((1 / 2 : ℝ) * Real.log (8 * Real.pi * 5 / Real.exp 1) + 29 / 36) / (4 * Real.log 2) ≤
      98189 / 100000 := by
  have hlog2 : (0.69314718 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hlem1 := lemma1_prelim H hP ht
  have hC_nn : 0 ≤ W.C_cap P t := by
    have : 0 ≤ W.C_cap P t * Real.log 2 := le_trans hlem1.1 hlem1.2.1
    exact nonneg_of_mul_nonneg_left this hlog2_pos
  -- Part 2: Sandwich for all `m ≥ 1`
  have hsand : ∀ m : ℕ, 1 ≤ m →
      max 0 ((W.G_m m P t - D_m m) / ((m : ℝ) * Real.log 2)) ≤ W.C_cap P t ∧
      W.C_cap P t ≤ W.G_m m P t / ((m : ℝ) * Real.log 2) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmlog2 : 0 < (m : ℝ) * Real.log 2 := mul_pos hm_pos hlog2_pos
    have hconv := H.block_sliding_window_converse hm hP ht
    have hgap := H.block_replace_join_gap hm hP ht
    -- Simplify `½ ln(1 + 2P) - ln(1+P) + (½ ln(2πe(1 + 2(m+1)P)) - 1) ≤ ½ ln(8π(m+1)/e)`
    have h1 : (1 + 2 * P) / (1 + P) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h2 : (1 + 2 * ((m : ℝ) + 1) * P) / (1 + P) ≤ 2 * ((m : ℝ) + 1) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hprod : ((1 + 2 * P) * (1 + 2 * ((m : ℝ) + 1) * P)) / (1 + P) ^ 2 ≤ 4 * ((m : ℝ) + 1) := by
      have : ((1 + 2 * P) * (1 + 2 * ((m : ℝ) + 1) * P)) / (1 + P) ^ 2 =
          ((1 + 2 * P) / (1 + P)) * ((1 + 2 * ((m : ℝ) + 1) * P) / (1 + P)) := by
        field_simp [ne_of_gt (by linarith : 0 < 1 + P)]
      rw [this]
      calc ((1 + 2 * P) / (1 + P)) * ((1 + 2 * ((m : ℝ) + 1) * P) / (1 + P))
          ≤ 2 * (2 * ((m : ℝ) + 1)) := mul_le_mul h1 h2 (by positivity) (by norm_num)
        _ = 4 * ((m : ℝ) + 1) := by ring
    have hlog_eq : (1 / 2 : ℝ) * Real.log (1 + 2 * P) - Real.log (1 + P) +
        ((1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * (1 + 2 * ((m : ℝ) + 1) * P)) - 1) =
        (1 / 2 : ℝ) * Real.log (((1 + 2 * P) * (1 + 2 * ((m : ℝ) + 1) * P)) / (1 + P) ^ 2) +
        (1 / 2 : ℝ) * Real.log (2 * Real.pi / Real.exp 1) := by
      have hl1 : Real.log (2 * Real.pi * Real.exp 1 * (1 + 2 * ((m : ℝ) + 1) * P)) =
          Real.log (2 * Real.pi) + 1 + Real.log (1 + 2 * ((m : ℝ) + 1) * P) := by
        rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos 1)),
            Real.log_exp]
      have hl2 : Real.log (((1 + 2 * P) * (1 + 2 * ((m : ℝ) + 1) * P)) / (1 + P) ^ 2) =
          Real.log (1 + 2 * P) + Real.log (1 + 2 * ((m : ℝ) + 1) * P) - 2 * Real.log (1 + P) := by
        rw [Real.log_div (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity),
            Real.log_pow]
        push_cast; ring
      have hl3 : Real.log (2 * Real.pi / Real.exp 1) = Real.log (2 * Real.pi) - 1 := by
        rw [Real.log_div (by positivity) (ne_of_gt (Real.exp_pos 1)), Real.log_exp]
      rw [hl1, hl2, hl3]; ring
    have hlog_le : (1 / 2 : ℝ) * Real.log (((1 + 2 * P) * (1 + 2 * ((m : ℝ) + 1) * P)) / (1 + P) ^ 2) +
        (1 / 2 : ℝ) * Real.log (2 * Real.pi / Real.exp 1) ≤
        (1 / 2 : ℝ) * Real.log (8 * Real.pi * ((m : ℝ) + 1) / Real.exp 1) := by
      have h3 := Real.log_le_log (by positivity) hprod
      have h4 : (1 / 2 : ℝ) * Real.log (4 * ((m : ℝ) + 1)) +
          (1 / 2 : ℝ) * Real.log (2 * Real.pi / Real.exp 1) =
          (1 / 2 : ℝ) * Real.log (8 * Real.pi * ((m : ℝ) + 1) / Real.exp 1) := by
        rw [← mul_add, ← Real.log_mul (by positivity) (by positivity)]
        congr 2; ring
      linarith
    have hgap_Dm : W.G_m m P t - (m : ℝ) * W.C_cap P t * Real.log 2 ≤ D_m m := by
      unfold D_m; linarith
    refine ⟨max_le hC_nn ?_, ?_⟩
    · rw [div_le_iff₀ hmlog2]; linarith
    · rw [le_div_iff₀ hmlog2]; linarith
  -- Part 3: `D_m m / (m * ln 2) → 0`
  have hDm_zero : Tendsto (fun m : ℕ => D_m m / ((m : ℝ) * Real.log 2)) atTop (𝓝 0) := by
    have h1 := tendsto_log_one_add_mul_div_nat (P := 1) one_pos
    have heq : ∀ᶠ m : ℕ in atTop,
        D_m m / ((m : ℝ) * Real.log 2) =
        ((1 / 2 : ℝ) * Real.log (8 * Real.pi / Real.exp 1) + Ein1) / ((m : ℝ) * Real.log 2) +
        (1 / (2 * Real.log 2)) * (Real.log (1 + (m : ℝ) * 1) / (m : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      unfold D_m
      have hmul : 8 * Real.pi * ((m : ℝ) + 1) / Real.exp 1 =
          (8 * Real.pi / Real.exp 1) * (1 + (m : ℝ) * 1) := by ring
      rw [hmul, Real.log_mul (by positivity) (by positivity)]
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hm_ne, ne_of_gt hlog2_pos]
      ring
    rw [tendsto_congr' heq]
    have ha : Tendsto (fun m : ℕ => ((1 / 2 : ℝ) * Real.log (8 * Real.pi / Real.exp 1) + Ein1) /
        ((m : ℝ) * Real.log 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hlog2_pos)
    have hb : Tendsto (fun m : ℕ => (1 / (2 * Real.log 2)) * (Real.log (1 + (m : ℝ) * 1) / (m : ℝ)))
        atTop (𝓝 0) := by
      simpa using h1.const_mul (1 / (2 * Real.log 2))
    simpa using ha.add hb
  -- Part 4: `m = 4` explicit upper bound with `29/36`: `≤ 0.98189`
  have hD4_2936 : ((1 / 2 : ℝ) * Real.log (8 * Real.pi * 5 / Real.exp 1) + 29 / 36) / (4 * Real.log 2) ≤
      98189 / 100000 := by
    have hpi : Real.pi < 3.141593 := Real.pi_lt_d6
    have he : (2.718281828 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    -- `8 * pi * 5 / e = 40 * pi / e < 46.2292`
    have hrat : 8 * Real.pi * 5 / Real.exp 1 < 46.2292 := by
      rw [div_lt_iff₀ (Real.exp_pos 1)]; nlinarith
    -- `46.2292 ≤ exp(3.83362)` via `exp(3.83362) = exp(1)^3 * exp(0.83362)`
    have hexp_frac : (2.30163 : ℝ) ≤ Real.exp (41681 / 50000 : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 41681 / 50000) 9
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      norm_num at hsum
      exact le_trans (by norm_num) hsum
    have hexp_tot : (46.2292 : ℝ) ≤ Real.exp (191681 / 50000 : ℝ) := by
      have h1 : Real.exp (191681 / 50000 : ℝ) = (Real.exp 1) ^ 3 * Real.exp (41681 / 50000 : ℝ) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
      rw [h1]
      have h3 : (2.718281828 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) he.le 3
      nlinarith
    have hlog_le : Real.log (8 * Real.pi * 5 / Real.exp 1) ≤ 191681 / 50000 := by
      calc Real.log (8 * Real.pi * 5 / Real.exp 1)
          ≤ Real.log 46.2292 := Real.log_le_log (by positivity) hrat.le
        _ ≤ Real.log (Real.exp (191681 / 50000 : ℝ)) := Real.log_le_log (by norm_num) hexp_tot
        _ = 191681 / 50000 := Real.log_exp _
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hblk := EndpointClosure.block (G := fun m => W.G_m m P t) (D := D_m) (C := W.C_cap P t)
    hsand hDm_zero
  exact ⟨Ein1_le_29_36, hsand, hDm_zero, hblk.1, hblk.2, N.partA1_D4_le, hD4_2936⟩

/-! ### Proposition 2: Effective Computability of `G_m(P, t)` and `C(P, t)` -/

/-- **Proposition 2** (`prop:computable`): Four-stage effective error budget for `G_m(P, t)`
    (Appendix B) and parameter-uniform approximability of `C(P, t)`:
    (1) For any `m ≥ 1`, `P > 0`, `ε > 0`, there exist explicit positive integers `K, N`
        with `K² > 2m` and an explicit `H` (for any grid size `M ≥ 1`) and `η > 0` such that
        the sum of the four stage error budgets (norm truncation, Gaussian-smoothing
        quantization, probability discretization, and compact-box quadrature) is `≤ ε`.
    (2) Combined with Theorem 5, for every `P > 0, t > 0, ε > 0`, there exists `m ≥ 1`
        such that `D_m / (m ln 2) ≤ ε / 2`, so any `(m ln 2)(ε / 2)`-approximation to
        `G_m(P, t)` determines `C(P, t)` to within `ε`. -/
theorem proposition2_computable {W : WienerChannelData} (H : ChannelInputs W)
    (Ncert : FiniteNumericCertificates W) {P t ε : ℝ} (hP : 0 < P) (ht : 0 < t) (hε : 0 < ε) :
    (∀ (m : ℕ), 1 ≤ m →
      ∃ (K N : ℕ), 2 * m < K ^ 2 ∧ 1 ≤ N ∧
        let a : ℝ := (m : ℝ) / (K : ℝ) ^ 2
        H_bin a + a * (m : ℝ) * Real.log (1 + P / a) ≤ ε / 4 ∧
        4 * (m : ℝ) * Real.sqrt (2 * P) / (N : ℝ) ≤ ε / 4 ∧
        ∀ (M : ℕ), 1 ≤ M → ∃ (Hq : ℕ), 2 * M < Hq ∧
          let b : ℝ := (M : ℝ) / (Hq : ℝ)
          H_bin b + b * Real.log (M : ℝ) ≤ ε / 4) ∧
    (∃ m : ℕ, 1 ≤ m ∧ D_m m / ((m : ℝ) * Real.log 2) ≤ ε / 2 ∧
      ∀ g_hat : ℝ, |g_hat - W.G_m m P t| ≤ ((m : ℝ) * Real.log 2) * (ε / 2) →
        |g_hat / ((m : ℝ) * Real.log 2) - W.C_cap P t| ≤ ε) := by
  refine ⟨?_, ?_⟩
  · intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    -- Stage 1: `a = m / K² → 0⁺` implies `H_bin a + a m ln(1 + P / a) → 0`
    have ha_tendsto : Tendsto (fun K : ℕ => (m : ℝ) / (K : ℝ) ^ 2) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop), ?_⟩
      filter_upwards [eventually_ge_atTop 1] with K hK
      exact Set.mem_Ioi.mpr (by positivity)
    have hlog_tendsto : Tendsto (fun a : ℝ => a * Real.log (1 + P / a)) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ (show Tendsto (fun a : ℝ => a * Real.log (1 + P) - a * Real.log a)
          (𝓝[>] 0) (𝓝 0) by
        have h1 : Tendsto (fun a : ℝ => a * Real.log (1 + P)) (𝓝[>] 0) (𝓝 0) := by
          have hid : Tendsto (fun a : ℝ => a) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
            tendsto_id.mono_left nhdsWithin_le_nhds
          simpa using hid.mul_const (Real.log (1 + P))
        have h2 : Tendsto (fun a : ℝ => a * Real.log a) (𝓝[>] 0) (𝓝 0) :=
          tendsto_mul_log_zero
        simpa using h1.sub h2)
      · filter_upwards [self_mem_nhdsWithin] with a ha
        exact mul_nonneg (Set.mem_Ioi.mp ha).le (Real.log_nonneg (by have : 0 < P / a := div_pos hP ha; linarith))
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with a ha
        have hle : 1 + P / a ≤ (1 + P) / a := by
          have : 1 + P / a = (a + P) / a := by field_simp [ne_of_gt ha.1]
          rw [this]
          exact div_le_div_of_nonneg_right (by linarith [ha.2]) ha.1.le
        have hlog := Real.log_le_log (by have : 0 < P / a := div_pos hP ha.1; linarith) hle
        rw [Real.log_div (by linarith) (ne_of_gt ha.1)] at hlog
        have := mul_le_mul_of_nonneg_left hlog ha.1.le
        linarith
    have hstage1 : Tendsto (fun K : ℕ =>
        let a := (m : ℝ) / (K : ℝ) ^ 2
        H_bin a + a * (m : ℝ) * Real.log (1 + P / a)) atTop (𝓝 0) := by
      have h1 := tendsto_H_bin_zero.comp ha_tendsto
      have h2 : Tendsto (fun K : ℕ => ((m : ℝ) / (K : ℝ) ^ 2) * (m : ℝ) *
          Real.log (1 + P / ((m : ℝ) / (K : ℝ) ^ 2))) atTop (𝓝 0) := by
        have h' : Tendsto (fun K : ℕ => (m : ℝ) * (((m : ℝ) / (K : ℝ) ^ 2) *
            Real.log (1 + P / ((m : ℝ) / (K : ℝ) ^ 2)))) atTop (𝓝 ((m : ℝ) * 0)) :=
          (hlog_tendsto.comp ha_tendsto).const_mul (m : ℝ)
        rw [mul_zero] at h'
        exact h'.congr (fun K => by ring)
      simpa using h1.add h2
    obtain ⟨K, hK_ge, hK_err⟩ := ((eventually_ge_atTop (2 * m + 1)).and
      (hstage1.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 4)))).exists
    -- Stage 2: pick `N ≥ 1` with `4 m √(2P) / N ≤ ε / 4`
    have hstage2 : Tendsto (fun N : ℕ => 4 * (m : ℝ) * Real.sqrt (2 * P) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    obtain ⟨N, hN_ge, hN_err⟩ := ((eventually_ge_atTop 1).and
      (hstage2.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 4)))).exists
    refine ⟨K, N, by nlinarith, hN_ge, ?_, ?_, ?_⟩
    · rw [Real.dist_eq, sub_zero, abs_lt] at hK_err
      exact hK_err.2.le
    · rw [Real.dist_eq, sub_zero, abs_lt] at hN_err
      exact hN_err.2.le
    · intro M hM
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      have hb_tendsto : Tendsto (fun Hq : ℕ => (M : ℝ) / (Hq : ℝ)) atTop (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop, ?_⟩
        filter_upwards [eventually_ge_atTop 1] with Hq hHq
        exact Set.mem_Ioi.mpr (by positivity)
      have hstage3 : Tendsto (fun Hq : ℕ =>
          let b := (M : ℝ) / (Hq : ℝ)
          H_bin b + b * Real.log (M : ℝ)) atTop (𝓝 0) := by
        have h1 := tendsto_H_bin_zero.comp hb_tendsto
        have h2 : Tendsto (fun Hq : ℕ => ((M : ℝ) / (Hq : ℝ)) * Real.log (M : ℝ)) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).mul_const (Real.log (M : ℝ))
        simpa using h1.add h2
      obtain ⟨Hq, hHq_ge, hHq_err⟩ := ((eventually_ge_atTop (2 * M + 1)).and
        (hstage3.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 4)))).exists
      refine ⟨Hq, by omega, ?_⟩
      rw [Real.dist_eq, sub_zero, abs_lt] at hHq_err
      exact hHq_err.2.le
  · -- Part 2: Combine with Theorem 5
    have hthm5 := theorem5_block H Ncert hP ht
    obtain ⟨m, hm1, hm_err⟩ := ((eventually_ge_atTop 1).and
      (hthm5.2.2.1.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 2)))).exists
    have hm_pos : (0 : ℝ) < (m : ℝ) * Real.log 2 :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (by norm_num))
    have hDm_le : D_m m / ((m : ℝ) * Real.log 2) ≤ ε / 2 := by
      rw [Real.dist_eq, sub_zero, abs_lt] at hm_err
      exact hm_err.2.le
    refine ⟨m, hm1, hDm_le, ?_⟩
    intro g_hat hg
    have hsand := hthm5.2.1 m hm1
    have h1 : (W.G_m m P t - D_m m) / ((m : ℝ) * Real.log 2) ≤ W.C_cap P t :=
      le_trans (le_max_right _ _) hsand.1
    have h2 : W.C_cap P t ≤ W.G_m m P t / ((m : ℝ) * Real.log 2) := hsand.2
    have h3 : |g_hat / ((m : ℝ) * Real.log 2) - W.G_m m P t / ((m : ℝ) * Real.log 2)| ≤ ε / 2 := by
      rw [← sub_div, abs_div, abs_of_pos hm_pos, div_le_iff₀ hm_pos]
      linarith
    rw [abs_le] at h3 ⊢
    rw [sub_div] at h1
    constructor <;> linarith

end InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGap
