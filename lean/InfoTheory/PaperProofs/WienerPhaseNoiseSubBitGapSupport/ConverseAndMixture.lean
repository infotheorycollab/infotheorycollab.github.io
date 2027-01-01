import InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGapSupport.PrelimAndToric
import InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGapSupport.ScoreAndLaplace

/-!
# Elementary Three-Branch Converse and Asymptotically Exact Mixture Duality

Formalizes:
- **Exact rational polynomial certificate (Part B1)** (`wt_22_ge_wmin`, `wt_u_ge_wmin`):
  `w_{2.2}(z) ≥ 71/250 = 0.284` on `[0, 11/16]` proved directly in Lean without external
  numerical hypotheses.
- **Theorem 2** (`theorem2_converse`): Elementary three-branch scalar upper bound
  `C(P, t) ln 2 ≤ U_sharp(P, t)` for all `P > 0, t > 0`, and the large-drift specialization
  `K_t(s) ≥ ½ ℓ_0(s) + γ/2` and `C(P, t) ln 2 ≤ ½ ln(1+P) + c₀ - γ/2 ≤ ½ ln(1+P) + 0.130336`
  for all `t ≥ 2.2`.
- **Theorem 3** (`theorem3_mixture`): Asymptotically exact two-component mixture duality
  `C(P, t) ln 2 ≤ D_KL(g_t ‖ Unif(𝕋)) + ln(e^A + e^B)`, the non-asymptotic bound on
  `½ ℓ_0(s) - J(s)`, and zero high-SNR gap against Lapidoth's capacity `C_Lap(P, t)` with
  `s_* = ¼ ln(1 + P)`.
-/

noncomputable section

open MeasureTheory Filter Topology Real
open scoped BigOperators

namespace InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGap

/-! ### Part B1: Exact Rational Polynomial Proof of `w_u(z) ≥ 71/250` on `[0, u/(1+u)]` -/

/-- Exact rational certificate: `wt_den (11/5) z > 0` for all `z ∈ [0, 11/16]`. -/
lemma wt_den_22_pos {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 11 / 16) :
    0 < wt_den (11 / 5) z := by
  unfold wt_den
  have h1 : 0 < 2 * (1 - z) ^ 2 := by nlinarith
  have h2 : 0 ≤ z * (1 - (5 / 11 : ℝ) * z - z ^ 2) := by
    refine mul_nonneg hz0 ?_
    nlinarith
  have heq : 2 * (1 - z) ^ 2 + z * (1 - z ^ 2) - z ^ 2 / (11 / 5) =
      2 * (1 - z) ^ 2 + z * (1 - (5 / 11) * z - z ^ 2) := by ring
  linarith

/-- Exact rational polynomial proof (Part B1) directly in Lean:
    `71 / 250 ≤ w_t (11/5) z` for all `z ∈ [0, 11/16]`. -/
theorem wt_22_ge_wmin {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 11 / 16) :
    (71 / 250 : ℝ) ≤ w_t (11 / 5) z := by
  unfold w_t wt_num
  have hden : 0 < wt_den (11 / 5) z := wt_den_22_pos hz0 hz1
  rw [le_div_iff₀ hden]
  unfold wt_den
  -- Exact sum-of-squares certificate around `z = 2/3` valid for ALL `z ≥ 0`:
  -- `1188 - 3157 z + 1543 z² + 781 z³ = 14/27 - (175/3)(z - 2/3) + (3105 + 781(z - 2/3))(z - 2/3)²`
  suffices hpoly : 0 ≤ 1188 - 3157 * z + 1543 * z ^ 2 + 781 * z ^ 3 by linarith
  have hident : 1188 - 3157 * z + 1543 * z ^ 2 + 781 * z ^ 3 =
      14 / 27 - (175 / 3) * (z - 2 / 3) + 2584 * (z - 2 / 3) ^ 2 +
        (521 + 781 * (z - 2 / 3)) * (z - 2 / 3) ^ 2 := by ring
  have h1 : 0 ≤ 14 / 27 - (175 / 3 : ℝ) * (z - 2 / 3) + 2584 * (z - 2 / 3) ^ 2 := by
    nlinarith [sq_nonneg (2584 * (z - 2 / 3) - 175 / 6)]
  have h2 : 0 ≤ (521 + 781 * (z - 2 / 3)) * (z - 2 / 3) ^ 2 := by
    refine mul_nonneg ?_ (sq_nonneg _)
    linarith
  linarith

/-- Helper: for `u > 0` and `z ∈ [0, z₀(u)]`, `0 < wt_den u z` and `w_t u z ≤ 1/2`. -/
lemma wt_den_pos_and_le_half {u z : ℝ} (hu : 0 < u) (hz0 : 0 ≤ z) (hz1 : z ≤ z0_param u) :
    0 < wt_den u z ∧ w_t u z ≤ 1 / 2 := by
  rcases hz0.eq_or_lt with rfl | hz_pos
  · unfold w_t wt_num wt_den; norm_num
  · have hz_lt1 : z < 1 := lt_of_le_of_lt hz1 (by
      unfold z0_param; rw [div_lt_one (by linarith)]; linarith)
    let sx := (z⁻¹ - 1 - 1 / u) / 2
    have hsx : 0 ≤ sx := by
      simp only [sx]
      have h1 : (1 + u) / u ≤ z⁻¹ := by
        have hzu : z ≤ u / (1 + u) := hz1
        rw [le_inv_comm₀ (by positivity) hz_pos]
        simpa [inv_div] using hzu
      have h2 : (1 + u) / u = 1 + 1 / u := by field_simp [ne_of_gt hu]; ring
      linarith
    have hschur := schur_complement_identity hu hsx
    dsimp only at hschur
    have hz_eq : (1 + (1 / u + 2 * sx))⁻¹ = z := by
      simp only [sx, one_div]
      rw [inv_eq_iff_eq_inv]
      ring
    rw [hz_eq] at hschur
    have hnum_pos : 0 < wt_num z := by unfold wt_num; exact sq_pos_of_pos (by linarith)
    have hF_pos : 0 < 1 / u + 2 * sx := by positivity
    have hge2 : (2 : ℝ) ≤ wt_den u z / wt_num z := by
      rw [← hschur]
      have h1 : 0 ≤ 2 * sx / (1 / u + 2 * sx) ^ 2 := by positivity
      have h2 : 0 ≤ 1 / ((1 / u + 2 * sx) * (1 + (1 / u + 2 * sx))) := by positivity
      linarith
    have hden_pos : 0 < wt_den u z := by
      have := (le_div_iff₀ hnum_pos).mp hge2; linarith
    refine ⟨hden_pos, ?_⟩
    unfold w_t
    rw [div_le_iff₀ hden_pos]
    have := (le_div_iff₀ hnum_pos).mp hge2; linarith

/-- Monotonicity of `w_u(z)` in `u`: for `0 < u ≤ 2.2` and `z ∈ [0, u/(1+u)]`,
    `71 / 250 ≤ w_t u z`. -/
theorem wt_u_ge_wmin {u z : ℝ} (hu : 0 < u) (hu2 : u ≤ 11 / 5)
    (hz0 : 0 ≤ z) (hz1 : z ≤ z0_param u) :
    (71 / 250 : ℝ) ≤ w_t u z := by
  have hz11 : z ≤ 11 / 16 := by
    have h1 : z0_param u ≤ 11 / 16 := by
      unfold z0_param
      rw [div_le_iff₀ (by linarith)]
      linarith
    exact le_trans hz1 h1
  have hden_le : wt_den u z ≤ wt_den (11 / 5) z := by
    unfold wt_den
    have hinv : (11 / 5 : ℝ)⁻¹ ≤ u⁻¹ := inv_anti₀ hu hu2
    have hmul : z ^ 2 / (11 / 5 : ℝ) ≤ z ^ 2 / u := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hinv (sq_nonneg z)
    linarith
  have hden_u_pos : 0 < wt_den u z := (wt_den_pos_and_le_half hu hz0 hz1).1
  have h22 := wt_22_ge_wmin hz0 hz11
  calc (71 / 250 : ℝ) ≤ w_t (11 / 5) z := h22
    _ ≤ w_t u z := by
        unfold w_t
        exact div_le_div_of_nonneg_left (sq_nonneg _) hden_u_pos hden_le

/-! ### Theorem 2: Elementary Score-Duality Converse -/

/-- Helper: for `0 < u ≤ 2.2` and `s ≥ 0`, `K_u(s) ≥ ½ ln(1 + s / a(u))`. -/
lemma Ku_ge_half_log_a {W : WienerChannelData} (H : ChannelInputs W)
    {u s : ℝ} (hu : 0 < u) (hu2 : u ≤ 11 / 5) (hs : 0 ≤ s) :
    (1 / 2 : ℝ) * Real.log (1 + s / a_param u) ≤ W.K_t u s := by
  let d := d_param u
  have hd_ge : (8 / 11 : ℝ) ≤ d := by
    unfold d d_param
    have hinv : (5 / 11 : ℝ) ≤ 1 / u := by
      rw [div_le_div_iff₀ (by norm_num) hu]; linarith
    linarith
  have hd_pos : 0 < d := by linarith
  -- Step 1: Integrate `K_u'(x) ≥ z + (71/250) z²` where `z = 1 / (2(x + d))`
  have hK_int : (1 / 2 : ℝ) * Real.log (1 + s / d) +
      (71 / 250 : ℝ) * s / (4 * d * (s + d)) ≤ W.K_t u s := by
    let g : ℝ → ℝ := fun x => W.K_t u x -
      ((1 / 2 : ℝ) * Real.log (1 + x / d) + (71 / 250 : ℝ) * x / (4 * d * (x + d)))
    have hdiff : ∀ x ≥ 0, ∃ dg : ℝ, HasDerivWithinAt g dg (Set.Ici 0) x ∧ 0 ≤ dg := by
      intro x hx
      obtain ⟨_, _, _, dk, hdk, hdk_ge⟩ := proposition1a_score_projection H hu hx
      have hF_eq : 1 + (1 / u + 2 * x) = 2 * (x + d) := by
        unfold d d_param; ring
      have hz_eq : (1 + (1 / u + 2 * x))⁻¹ = 1 / (2 * (x + d)) := by
        rw [hF_eq, one_div]
      have hz0_le : (1 + (1 / u + 2 * x))⁻¹ ≤ z0_param u := by
        rw [hz_eq]; unfold z0_param d d_param
        have h1 : u / (1 + u) = 1 / (2 * ((1 + 1 / u) / 2)) := by
          field_simp [ne_of_gt hu]; ring
        rw [h1]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have hw_ge : (71 / 250 : ℝ) ≤ w_t u (1 + (1 / u + 2 * x))⁻¹ :=
        wt_u_ge_wmin hu hu2 (inv_nonneg.mpr (by positivity)) hz0_le
      have h1 : HasDerivAt (fun t => (1 / 2 : ℝ) * Real.log (1 + t / d))
          (1 / (2 * (x + d))) x := by
        have ha : HasDerivAt (fun t => 1 + t / d) (1 / d) x := by
          have := (hasDerivAt_const x (1 : ℝ)).fun_add ((hasDerivAt_id' x).div_const d)
          convert this using 1; ring
        have hb := (ha.log (by positivity)).const_mul (1 / 2 : ℝ)
        convert hb using 1
        field_simp [ne_of_gt hd_pos, ne_of_gt (by linarith : 0 < x + d)]
        ring
      have h2 : HasDerivAt (fun t => (71 / 250 : ℝ) * t / (4 * d * (t + d)))
          ((71 / 250 : ℝ) / (4 * (x + d) ^ 2)) x := by
        have hnum : HasDerivAt (fun t => (71 / 250 : ℝ) * t) (71 / 250 : ℝ) x := by
          have := (hasDerivAt_id' x).const_mul (71 / 250 : ℝ)
          convert this using 1; ring
        have hden : HasDerivAt (fun t => 4 * d * (t + d)) (4 * d) x := by
          have := ((hasDerivAt_id' x).fun_add (hasDerivAt_const x d)).const_mul (4 * d)
          convert this using 1; ring
        have hq := hnum.fun_div hden (by positivity)
        convert hq using 1
        field_simp [ne_of_gt hd_pos, ne_of_gt (by linarith : 0 < x + d)]
        ring
      refine ⟨dk - (1 / (2 * (x + d)) + (71 / 250 : ℝ) / (4 * (x + d) ^ 2)),
        hdk.fun_sub (h1.fun_add h2).hasDerivWithinAt, ?_⟩
      have hbound : 1 / (2 * (x + d)) + (71 / 250 : ℝ) / (4 * (x + d) ^ 2) ≤
          (1 + (1 / u + 2 * x))⁻¹ + (1 + (1 / u + 2 * x))⁻¹ ^ 2 * w_t u (1 + (1 / u + 2 * x))⁻¹ := by
        rw [hz_eq] at hw_ge ⊢
        have hsq : (1 / (2 * (x + d))) ^ 2 = 1 / (4 * (x + d) ^ 2) := by field_simp; ring
        rw [hsq]
        have hmul : (71 / 250 : ℝ) / (4 * (x + d) ^ 2) = (1 / (4 * (x + d) ^ 2)) * (71 / 250) := by ring
        rw [hmul]
        nlinarith [show 0 < 1 / (4 * (x + d) ^ 2) by positivity]
      linarith
    have hmono : MonotoneOn g (Set.Icc 0 s) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
      · exact fun x hx => (hdiff x hx.1).choose_spec.1.continuousWithinAt.mono Set.Icc_subset_Ici_self
      · intro x hx
        rw [interior_Icc] at hx
        exact ((hdiff x hx.1.le).choose_spec.1.hasDerivAt
          (Ici_mem_nhds hx.1)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        obtain ⟨dg, hdg, hdg_nn⟩ := hdiff x hx.1.le
        rw [(hdg.hasDerivAt (Ici_mem_nhds hx.1)).deriv]
        exact hdg_nn
    have h0s := hmono (Set.left_mem_Icc.mpr hs) (Set.right_mem_Icc.mpr hs) hs
    simp only [g, H.Kt_zero hu, zero_div, add_zero, Real.log_one, mul_zero, sub_zero] at h0s
    linarith
  -- Step 2: Compare `½ ln(1 + s/a(u))` against `½ ln(1 + s/d) + (71/250) s / (4 d (s + d))`
  have ha_eq : a_param u = d - 59 / 500 := by
    unfold a_param d d_param; ring
  have ha_pos : 0 < a_param u := by linarith [a_param_gt_0571 hu hu2]
  have hlog_diff : (1 / 2 : ℝ) * Real.log (1 + s / a_param u) - (1 / 2 : ℝ) * Real.log (1 + s / d) ≤
      (71 / 250 : ℝ) * s / (4 * d * (s + d)) := by
    have hratio : (1 + s / a_param u) / (1 + s / d) =
        1 + (59 / 500 : ℝ) * s / (a_param u * (s + d)) := by
      have hsub : d = a_param u + 59 / 500 := by linarith [ha_eq]
      field_simp [ne_of_gt hd_pos, ne_of_gt ha_pos, ne_of_gt (by linarith : 0 < s + d)]
      rw [hsub]; ring
    have hlog1 : Real.log (1 + s / a_param u) - Real.log (1 + s / d) =
        Real.log (1 + (59 / 500 : ℝ) * s / (a_param u * (s + d))) := by
      rw [← Real.log_div (by positivity) (by positivity), hratio]
    have hlog_le : Real.log (1 + (59 / 500 : ℝ) * s / (a_param u * (s + d))) ≤
        (59 / 500 : ℝ) * s / (a_param u * (s + d)) := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (59 / 500 : ℝ) * s / (a_param u * (s + d)))
      linarith
    have halg : (1 / 2 : ℝ) * ((59 / 500 : ℝ) * s / (a_param u * (s + d))) ≤
        (71 / 250 : ℝ) * s / (4 * d * (s + d)) := by
      have hlhs : (1 / 2 : ℝ) * ((59 / 500 : ℝ) * s / (a_param u * (s + d))) =
          (59 / 500 : ℝ) * s / (2 * a_param u * (s + d)) := by
        field_simp [ne_of_gt ha_pos, ne_of_gt (by linarith : 0 < s + d)]
      rw [hlhs, div_le_div_iff₀ (by positivity) (by positivity), ha_eq]
      have hsd_nn : 0 ≤ s * (s + d) := mul_nonneg hs (by linarith)
      have hcoeff : (59 / 500 : ℝ) * (4 * d) ≤ (71 / 250 : ℝ) * (2 * (d - 59 / 500)) := by
        linarith [hd_ge]
      have hmul := mul_le_mul_of_nonneg_right hcoeff hsd_nn
      linarith
    linarith
  linarith

/-- Helper: `ℓ_{b(u)}(s) ≤ ln(s + a(u))` for all `0 < u ≤ 2.2` and `s ≥ 0`. -/
lemma ell_bu_le_log_au {W : WienerChannelData} (H : ChannelInputs W)
    (N : FiniteNumericCertificates W) {u s : ℝ} (hu : 0 < u) (hu2 : u ≤ 11 / 5) (hs : 0 ≤ s) :
    W.ell_b (b_param u) s ≤ Real.log (s + a_param u) := by
  have hbu_pos : 0 < b_param u := b_param_pos hu hu2
  have hbu_lt : b_param u < a_param u := b_param_lt_a_param hu hu2
  by_cases hcase : b_param u = a_param u - 1
  · have h := H.ell_b_le_log_jensen hbu_pos.le hs
    rw [hcase] at h
    convert h using 2; ring
  · have hbu_eq : b_param u = (a_param u - 571 / 1000) / (9 / 4) := by
      unfold b_param at hcase ⊢
      rcases max_choice (a_param u - 1) ((a_param u - 571 / 1000) / (9 / 4)) with h1 | h2
      · exact absurd h1 hcase
      · exact h2
    -- Show `f(b(u)) ≤ a(u)` where `f(b) = exp(ℓ_b(0))`
    have hf_le : Real.exp (W.ell_b (b_param u) 0) ≤ a_param u := by
      have ⟨_, hf_deriv, hf_mono, hf_conc⟩ := lemma3b_shifted_geom_mean H
      by_cases hle : b_param u ≤ 15 / 1000
      · have h1 : Real.exp (W.ell_b (b_param u) 0) ≤ Real.exp (W.ell_b (15 / 1000) 0) := by
          rcases hle.eq_or_lt with heq | hlt
          · rw [heq]
          · exact (hf_mono hbu_pos (by norm_num) hlt).le
        have h2 : (602126 / 1000000 : ℝ) ≤ a_param u := by
          unfold a_param
          have hinv : (5 / 22 : ℝ) ≤ 1 / (2 * u) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
          linarith
        have hdef0015 : W.ell_b (15 / 1000) 0 = ell_b_zero_fun (15 / 1000) :=
          H.ell_b_zero_def (by norm_num)
        rw [hdef0015] at h1
        linarith [N.f_at_0015_le]
      · push Not at hle
        -- Concave tangent bound at `b₀ = 0.015`: `f(b) ≤ f(b₀) + f'(b₀) * (b - b₀)`
        have htan : Real.exp (W.ell_b (b_param u) 0) ≤
            Real.exp (W.ell_b (15 / 1000) 0) +
            Real.exp (W.ell_b (15 / 1000) 0) * (Real.exp (15 / 1000) * E1_fun (15 / 1000)) *
              (b_param u - 15 / 1000) := by
          set bu := b_param u
          have hconc := hf_conc.concaveOn
          have hd := hf_deriv (15 / 1000) (by norm_num)
          have hslope := hconc.slope_le_deriv (by norm_num : (15 / 1000 : ℝ) ∈ Set.Ioi 0)
            (Set.mem_Ioi.mpr hbu_pos) hle (hd.differentiableAt)
          rw [hd.deriv, slope_def_field] at hslope
          have hle_mul := (div_le_iff₀ (sub_pos.mpr hle)).mp hslope
          linarith
        have hdef0015 : W.ell_b (15 / 1000) 0 = ell_b_zero_fun (15 / 1000) :=
          H.ell_b_zero_def (by norm_num)
        rw [hdef0015] at htan
        have hlin : Real.exp (ell_b_zero_fun (15 / 1000)) +
            Real.exp (ell_b_zero_fun (15 / 1000)) * (Real.exp (15 / 1000) * E1_fun (15 / 1000)) *
              (b_param u - 15 / 1000) ≤ (9 / 4 : ℝ) * b_param u + 571 / 1000 := by
          nlinarith [N.f_at_0015_le, N.f_deriv_at_0015_le]
        have ha_eq : (9 / 4 : ℝ) * b_param u + 571 / 1000 = a_param u := by
          rw [hbu_eq]; ring
        linarith
    have h0 : W.ell_b (b_param u) 0 - Real.log (a_param u) ≤ 0 := by
      have ha_pos : 0 < a_param u := lt_trans hbu_pos hbu_lt
      have hlog : W.ell_b (b_param u) 0 ≤ Real.log (a_param u) := by
        rw [← Real.log_exp (W.ell_b (b_param u) 0)]
        exact Real.log_le_log (Real.exp_pos _) hf_le
      linarith
    have hlap := (lemma3a_laplace_endpoint H hbu_pos.le hbu_lt).2.1 s hs
    have hmax : max (W.ell_b (b_param u) 0 - Real.log (a_param u)) 0 = 0 := max_eq_right h0
    rw [hmax] at hlap
    linarith

/-- Helper: strong integral lower bound on `K_u(s)` (Eq. (29)):
    `K_u(s) ≥ ½ ln(1 + s/d) + ½ ∫_0^{z₀(u)} w_u(z) dz - 1/(8(s + d))`. -/
lemma Ku_ge_strong_integral {W : WienerChannelData} (H : ChannelInputs W)
    {u s : ℝ} (hu : 0 < u) (hs : 0 ≤ s) :
    (1 / 2 : ℝ) * Real.log (1 + s / d_param u) +
      (1 / 2 : ℝ) * (∫ z in Set.Ioc (0 : ℝ) (z0_param u), w_t u z) -
      1 / (8 * (s + d_param u)) ≤ W.K_t u s := by
  let d := d_param u
  have hd_pos : 0 < d := by unfold d d_param; positivity
  let z_of : ℝ → ℝ := fun x => 1 / (2 * (x + d))
  have hz0_eq : z_of 0 = z0_param u := by
    unfold z_of z0_param d d_param
    field_simp [ne_of_gt hu]; ring
  have hw_contAt_of_mem : ∀ z ∈ Set.Icc (0 : ℝ) (z0_param u), ContinuousAt (w_t u) z := by
    intro z hz
    have hnum_c : ContinuousAt wt_num z := by unfold wt_num; fun_prop
    have hden_c : ContinuousAt (wt_den u) z := by unfold wt_den; fun_prop
    exact ContinuousAt.div hnum_c hden_c (ne_of_gt (wt_den_pos_and_le_half hu hz.1 hz.2).1)
  have hw_cont : ContinuousOn (w_t u) (Set.Icc 0 (z0_param u)) :=
    fun z hz => (hw_contAt_of_mem z hz).continuousWithinAt
  have hw_meas : Measurable (w_t u) := by unfold w_t wt_num wt_den; fun_prop
  -- Step 1: Show `K_u(s) ≥ ½ ln(1 + s/d) + ½ ∫_{z_of s}^{z₀(u)} w_u(z) dz` via MVT
  have hK_exact_int :
      (1 / 2 : ℝ) * Real.log (1 + s / d) +
        (1 / 2 : ℝ) * (∫ z in z_of s..z0_param u, w_t u z) ≤ W.K_t u s := by
    let g : ℝ → ℝ := fun x => W.K_t u x -
      ((1 / 2 : ℝ) * Real.log (1 + x / d) + (1 / 2 : ℝ) * (∫ z in z_of x..z0_param u, w_t u z))
    have hdiff : ∀ x ≥ 0, ∃ dg : ℝ, HasDerivWithinAt g dg (Set.Ici 0) x ∧ 0 ≤ dg := by
      intro x hx
      obtain ⟨_, _, _, dk, hdk, hdk_ge⟩ := proposition1a_score_projection H hu hx
      have hF_eq : (1 + (1 / u + 2 * x))⁻¹ = z_of x := by
        unfold z_of d d_param
        rw [one_div]; congr 1; ring
      have h1 : HasDerivAt (fun t => (1 / 2 : ℝ) * Real.log (1 + t / d)) (z_of x) x := by
        have ha : HasDerivAt (fun t => 1 + t / d) (1 / d) x := by
          have := (hasDerivAt_const x (1 : ℝ)).fun_add ((hasDerivAt_id' x).div_const d)
          convert this using 1; ring
        have hb := (ha.log (by positivity)).const_mul (1 / 2 : ℝ)
        convert hb using 1
        unfold z_of
        field_simp [ne_of_gt hd_pos, ne_of_gt (by linarith : 0 < x + d)]
        ring
      have hz_deriv : HasDerivAt z_of (-(2 * (z_of x) ^ 2)) x := by
        have hden : HasDerivAt (fun t => 2 * (t + d)) 2 x := by
          have := ((hasDerivAt_id' x).fun_add (hasDerivAt_const x d)).const_mul (2 : ℝ)
          convert this using 1; ring
        have hinv := hden.fun_inv (by positivity)
        convert hinv using 1
        · ext t; simp [z_of, one_div]
        · unfold z_of; field_simp [ne_of_gt (by linarith : 0 < x + d)]
      have hzx_mem : z_of x ∈ Set.Icc 0 (z0_param u) := by
        refine ⟨by unfold z_of; positivity, ?_⟩
        rw [← hz0_eq]; unfold z_of
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have hw_contAt : ContinuousAt (w_t u) (z_of x) := hw_contAt_of_mem (z_of x) hzx_mem
      have hint_z : IntervalIntegrable (w_t u) volume (z_of x) (z0_param u) :=
        (hw_cont.mono (Set.uIcc_subset_Icc hzx_mem ⟨by unfold z0_param; positivity, le_rfl⟩)).intervalIntegrable
      have hint_deriv : HasDerivAt (fun t => ∫ z in z_of t..z0_param u, w_t u z)
          (-(w_t u (z_of x)) * (-(2 * (z_of x) ^ 2))) x := by
        have hF_deriv : HasDerivAt (fun y => ∫ z in y..z0_param u, w_t u z)
            (-(w_t u (z_of x))) (z_of x) := by
          have hsymm : (fun y => ∫ z in y..z0_param u, w_t u z) =
              fun y => -(∫ z in z0_param u..y, w_t u z) := by
            ext y; exact intervalIntegral.integral_symm _ _
          rw [hsymm]
          exact (intervalIntegral.integral_hasDerivAt_right hint_z.symm
            hw_meas.stronglyMeasurable.stronglyMeasurableAtFilter hw_contAt).neg
        exact hF_deriv.comp x hz_deriv
      have h2 : HasDerivAt (fun t => (1 / 2 : ℝ) * (∫ z in z_of t..z0_param u, w_t u z))
          ((z_of x) ^ 2 * w_t u (z_of x)) x := by
        have h' := hint_deriv.const_mul (1 / 2 : ℝ)
        convert h' using 1; ring
      refine ⟨dk - (z_of x + (z_of x) ^ 2 * w_t u (z_of x)), hdk.fun_sub (h1.fun_add h2).hasDerivWithinAt, ?_⟩
      rw [hF_eq] at hdk_ge
      linarith
    have hmono : MonotoneOn g (Set.Icc 0 s) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
      · exact fun x hx => (hdiff x hx.1).choose_spec.1.continuousWithinAt.mono Set.Icc_subset_Ici_self
      · intro x hx
        rw [interior_Icc] at hx
        exact ((hdiff x hx.1.le).choose_spec.1.hasDerivAt
          (Ici_mem_nhds hx.1)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        obtain ⟨dg, hdg, hdg_nn⟩ := hdiff x hx.1.le
        rw [(hdg.hasDerivAt (Ici_mem_nhds hx.1)).deriv]
        exact hdg_nn
    have h0s := hmono (Set.left_mem_Icc.mpr hs) (Set.right_mem_Icc.mpr hs) hs
    simp only [g, H.Kt_zero hu, zero_div, add_zero, Real.log_one, mul_zero, hz0_eq,
      intervalIntegral.integral_same, sub_zero] at h0s
    linarith
  -- Step 2: Split `∫_0^{z₀} w_u = ∫_0^{z_of s} w_u + ∫_{z_of s}^{z₀} w_u` and bound `∫_0^{z_of s} w_u ≤ ½ z_of s`
  have hzs_pos : 0 < z_of s := by unfold z_of; positivity
  have hzs_le : z_of s ≤ z0_param u := by
    rw [← hz0_eq]; unfold z_of
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hint_full : IntervalIntegrable (w_t u) volume 0 (z0_param u) :=
    (hw_cont.mono (by rw [Set.uIcc_of_le (le_trans hzs_pos.le hzs_le)])).intervalIntegrable
  have hint_left : IntervalIntegrable (w_t u) volume 0 (z_of s) :=
    hint_full.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hzs_pos.le, hzs_le⟩)))
  have hint_right : IntervalIntegrable (w_t u) volume (z_of s) (z0_param u) :=
    hint_full.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hzs_pos.le, hzs_le⟩)))
  have hsplit : (∫ z in (0 : ℝ)..z_of s, w_t u z) + (∫ z in z_of s..z0_param u, w_t u z) =
      ∫ z in (0 : ℝ)..z0_param u, w_t u z :=
    intervalIntegral.integral_add_adjacent_intervals hint_left hint_right
  have hleft_le : (∫ z in (0 : ℝ)..z_of s, w_t u z) ≤ (1 / 2 : ℝ) * z_of s := by
    have hconst : (∫ _ in (0 : ℝ)..z_of s, (1 / 2 : ℝ)) = (1 / 2 : ℝ) * z_of s := by
      simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hzs_pos.le hint_left intervalIntegrable_const fun z hz => ?_
    exact (wt_den_pos_and_le_half hu hz.1 (le_trans hz.2 hzs_le)).2
  have hIoc_eq : (∫ z in Set.Ioc (0 : ℝ) (z0_param u), w_t u z) =
      ∫ z in (0 : ℝ)..z0_param u, w_t u z :=
    (intervalIntegral.integral_of_le (le_trans hzs_pos.le hzs_le)).symm
  have hquarter : (1 / 2 : ℝ) * ((1 / 2 : ℝ) * z_of s) = 1 / (8 * (s + d)) := by
    unfold z_of; field_simp [ne_of_gt (by linarith : 0 < s + d)]; ring
  rw [hIoc_eq]
  linarith

/-- **Theorem 2** (`thm:converse`): Elementary three-branch score-duality converse:
    (1) For all `P > 0, t > 0`, `C(P, t) ln 2 ≤ U_sharp(P, t)`.
    (2) For all `t ≥ 2.2` and `s ≥ 0`, `K_t(s) ≥ ½ ℓ_0(s) + γ/2`, and
        `C(P, t) ln 2 ≤ ½ ln(1+P) + c₀ - γ/2 ≤ ½ ln(1+P) + 0.130336`. -/
theorem theorem2_converse {W : WienerChannelData} (H : ChannelInputs W)
    (N : FiniteNumericCertificates W) {P t : ℝ} (hP : 0 < P) (ht : 0 < t) :
    W.C_cap P t * Real.log 2 ≤ U_sharp P t ∧
    ((11 / 5 : ℝ) ≤ t →
      (∀ s ≥ 0, (1 / 2 : ℝ) * W.ell_b 0 s + gammaEM / 2 ≤ W.K_t t s) ∧
      W.C_cap P t * Real.log 2 ≤ B_awgn P / 2 + c0 - gammaEM / 2 ∧
      B_awgn P / 2 + c0 - gammaEM / 2 ≤ B_awgn P / 2 + 130336 / 1000000) := by
  have hlem1 := lemma1_prelim H hP ht
  have hB : W.C_cap P t * Real.log 2 ≤ B_awgn P := hlem1.2.2.1
  have hG1 : W.C_cap P t * Real.log 2 ≤ W.G_m 1 P t := hlem1.2.2.2
  let u := min t (11 / 5 : ℝ)
  have hu_pos : 0 < u := lt_min ht (by norm_num)
  have hu_le_t : u ≤ t := min_le_left _ _
  have hu_le_22 : u ≤ 11 / 5 := min_le_right _ _
  -- Branch 2: `G_1(P, t) ≤ U2_branch P u`
  have hU2 : W.C_cap P t * Real.log 2 ≤ U2_branch P u := by
    have hK_lb : ∀ s ≥ 0, (1 / 2 : ℝ) * (W.ell_b (b_param u) s - Real.log (a_param u)) ≤ W.K_t t s := by
      intro s hs
      have h1 : W.K_t u s ≤ W.K_t t s := (proposition1c_circular_comparison H hs hu_pos hu_le_t).1
      have h2 := Ku_ge_half_log_a H hu_pos hu_le_22 hs
      have h3 := ell_bu_le_log_au H N hu_pos hu_le_22 hs
      have ha_pos : 0 < a_param u := lt_trans (b_param_pos hu_pos hu_le_22) (b_param_lt_a_param hu_pos hu_le_22)
      have hlog_eq : Real.log (1 + s / a_param u) = Real.log (s + a_param u) - Real.log (a_param u) := by
        rw [← Real.log_div (by linarith) (ne_of_gt ha_pos)]
        congr 1; field_simp [ne_of_gt ha_pos]; ring
      rw [hlog_eq] at h2
      linarith
    have hdual := H.duality_shifted_gamma hP ht (b_param_pos hu_pos hu_le_22).le hK_lb
    -- Apply Lemma 3(c): `erfcx(x) ≤ (1 + k x)⁻¹`
    let x := Real.sqrt (b_param u / (2 * (1 + P)))
    have hx_nn : 0 ≤ x := Real.sqrt_nonneg _
    have herfcx := lemma3c_erfcx_sharp hx_nn
    have herfcx_pos : 0 < erfcx x := mul_pos (Real.exp_pos _) (erfc_pos x)
    have hlog_erfcx : Real.log (erfcx x) ≤ -Real.log (1 + k_erfcx * x) := by
      calc Real.log (erfcx x) ≤ Real.log ((1 + k_erfcx * x)⁻¹) :=
            Real.log_le_log herfcx_pos herfcx
        _ = -Real.log (1 + k_erfcx * x) := Real.log_inv _
    have hsqrt_eq : Real.sqrt (1 + P) * (1 + k_erfcx * x) =
        Real.sqrt (1 + P) + k_erfcx * Real.sqrt (b_param u / 2) := by
      have h1P : 0 < 1 + P := by linarith
      have hx_eq : x = Real.sqrt (b_param u / 2) / Real.sqrt (1 + P) := by
        simp only [x]
        rw [show b_param u / (2 * (1 + P)) = (b_param u / 2) / (1 + P) by field_simp,
            Real.sqrt_div (by linarith [b_param_pos hu_pos hu_le_22])]
      rw [hx_eq]
      field_simp [ne_of_gt (Real.sqrt_pos.mpr h1P)]
    have hlog_combine : B_awgn P / 2 - Real.log (1 + k_erfcx * x) =
        B_awgn P - Real.log (Real.sqrt (1 + P) + k_erfcx * Real.sqrt (b_param u / 2)) := by
      rw [← hsqrt_eq, Real.log_mul (ne_of_gt (Real.sqrt_pos.mpr (by linarith)))
        (by have := k_erfcx_pos; positivity)]
      unfold B_awgn
      rw [Real.log_sqrt (by linarith)]
      ring
    unfold U2_branch
    linarith
  -- Branch 3 helper for `t ≥ 1.7`: `K_t(s) ≥ ½ ℓ_0(s) + (c₀ - c₃(t))`
  have hBranch3 : (17 / 10 : ℝ) ≤ t →
      (∀ s ≥ 0, (1 / 2 : ℝ) * W.ell_b 0 s + (c0 - c3_param t) ≤ W.K_t t s) ∧
      W.C_cap P t * Real.log 2 ≤ B_awgn P / 2 + c3_param t := by
    intro ht17
    have hu17 : (17 / 10 : ℝ) ≤ u := le_min ht17 (by norm_num)
    let cstar : ℝ := min (gammaEM / 2)
      (-(1 / 2 : ℝ) * Real.log (d_param u) +
        (1 / 2 : ℝ) * ∫ z in Set.Ioc (0 : ℝ) (z0_param u), w_t u z)
    have hc3_eq : c0 - c3_param t = cstar := by
      unfold c3_param
      by_cases h22 : (11 / 5 : ℝ) ≤ t
      · simp only [h22, ite_true]
        have hu_eq : u = 11 / 5 := min_eq_right h22
        simp only [cstar, hu_eq, min_eq_left N.partB3_u22_ge_half_gamma]
        ring
      · simp only [h22, ite_false, cstar, u]
        ring
    have hK_lb3 : ∀ s ≥ 0, (1 / 2 : ℝ) * W.ell_b 0 s + cstar ≤ W.K_t t s := by
      intro s hs
      have h1 : W.K_t u s ≤ W.K_t t s := (proposition1c_circular_comparison H hs hu_pos hu_le_t).1
      by_cases hs15 : s ≤ 3 / 2
      · -- On `[0, 1.5]`: compare `½ ln(1 + s/a(u))` vs `½ ℓ_0(s)` via Lemma 3(a)
        have hKu := Ku_ge_half_log_a H hu_pos hu_le_22 hs
        have ha_pos : 0 < a_param u := lt_trans (b_param_pos hu_pos hu_le_22) (b_param_lt_a_param hu_pos hu_le_22)
        have hlap := (lemma3a_laplace_endpoint H le_rfl ha_pos).1 0 (3 / 2) s le_rfl hs hs15
        have h0_eq : W.ell_b 0 0 - Real.log (0 + a_param u) = -gammaEM - Real.log (a_param u) := by
          rw [H.ell_0_zero, zero_add]
        have h15_le : W.ell_b 0 (3 / 2) - Real.log ((3 / 2 : ℝ) + a_param u) ≤
            -gammaEM - Real.log (a_param u) := by
          have ha_le : a_param u ≤ a_param (17 / 10) := by
            unfold a_param
            have : 1 / (2 * u) ≤ 1 / (2 * (17 / 10 : ℝ)) :=
              one_div_le_one_div_of_le (by norm_num) (by linarith)
            linarith
          have ha17_pos : 0 < a_param (17 / 10) := by unfold a_param; norm_num
          have hlog_mono : Real.log (1 + (3 / 2 : ℝ) / a_param (17 / 10)) ≤
              Real.log (1 + (3 / 2 : ℝ) / a_param u) :=
            Real.log_le_log (by positivity)
              (by have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3 / 2) ha_pos ha_le; linarith)
          have hlog_split : Real.log (1 + (3 / 2 : ℝ) / a_param u) =
              Real.log ((3 / 2 : ℝ) + a_param u) - Real.log (a_param u) := by
            rw [← Real.log_div (by positivity) (ne_of_gt ha_pos)]
            congr 1; field_simp [ne_of_gt ha_pos]; ring
          have hell15 : W.ell_b 0 (3 / 2) ≤ Real.log (3 / 2) + Real.exp (-(3 / 2)) / (3 / 2) := by
            rw [H.ell_0_eq (by norm_num)]
            linarith [E1_fun_le_exp_div (by norm_num : (0 : ℝ) < 3 / 2)]
          linarith [N.partB3_left_endpoint]
        have hmax_le : max (W.ell_b 0 0 - Real.log (0 + a_param u))
            (W.ell_b 0 (3 / 2) - Real.log ((3 / 2 : ℝ) + a_param u)) ≤
            -gammaEM - Real.log (a_param u) := max_le (by linarith) h15_le
        have hlog_s : Real.log (1 + s / a_param u) = Real.log (s + a_param u) - Real.log (a_param u) := by
          rw [← Real.log_div (by linarith) (ne_of_gt ha_pos)]
          congr 1; field_simp [ne_of_gt ha_pos]; ring
        have hcstar_le : cstar ≤ gammaEM / 2 := min_le_left _ _
        linarith
      · -- On `[1.5, ∞)`: use strong integral bound + Part B3 tail
        push Not at hs15
        have hs_pos : 0 < s := lt_trans (by norm_num) hs15
        have hstrong := Ku_ge_strong_integral H hu_pos hs
        have hd_ge : (8 / 11 : ℝ) ≤ d_param u := by
          unfold d_param
          have : (5 / 11 : ℝ) ≤ 1 / u := by rw [div_le_div_iff₀ (by norm_num) hu_pos]; linarith
          linarith
        have hd_pos : 0 < d_param u := by linarith
        -- `ln(1 + s/d) - ln s = -ln d + ln(1 + d/s) ≥ -ln d + d / (s + d)`
        have hlog_step : Real.log (1 + s / d_param u) - Real.log s ≥
            -Real.log (d_param u) + d_param u / (s + d_param u) := by
          have h1 : Real.log (1 + s / d_param u) - Real.log s =
              -Real.log (d_param u) + Real.log (1 + d_param u / s) := by
            rw [← Real.log_div (by positivity) (ne_of_gt hs_pos),
                show -Real.log (d_param u) + Real.log (1 + d_param u / s) =
                  Real.log ((1 + d_param u / s) / d_param u) by
                  rw [Real.log_div (by positivity) (ne_of_gt hd_pos)]; ring]
            congr 1; field_simp [ne_of_gt hd_pos, ne_of_gt hs_pos]; ring
          have h2 : d_param u / (s + d_param u) ≤ Real.log (1 + d_param u / s) := by
            -- `1 - 1/(1 + x) ≤ ln(1 + x)` via `ln(1/(1+x)) ≤ 1/(1+x) - 1`
            have hinv := Real.log_le_sub_one_of_pos (by positivity : 0 < (1 + d_param u / s)⁻¹)
            rw [Real.log_inv] at hinv
            have halg : 1 - (1 + d_param u / s)⁻¹ = d_param u / (s + d_param u) := by
              field_simp [ne_of_gt hs_pos, ne_of_gt (by linarith : 0 < s + d_param u)]
              ring
            linarith
          linarith
        have htail := N.partB3_right_tail hd_ge hs15.le
        have hell := H.ell_0_eq hs_pos
        have hE1 := E1_fun_le_exp_div hs_pos
        have hcstar_le : cstar ≤ -(1 / 2 : ℝ) * Real.log (d_param u) +
            (1 / 2 : ℝ) * ∫ z in Set.Ioc (0 : ℝ) (z0_param u), w_t u z := min_le_right _ _
        have hcomb : (1 / 2 : ℝ) * (d_param u / (s + d_param u)) - 1 / (8 * (s + d_param u)) =
            (d_param u / 2 - 1 / 8) / (s + d_param u) := by
          field_simp [ne_of_gt (by linarith : 0 < s + d_param u)]
        have hE1_half : (1 / 2 : ℝ) * E1_fun s ≤ Real.exp (-s) / (2 * s) := by
          have : (1 / 2 : ℝ) * (Real.exp (-s) / s) = Real.exp (-s) / (2 * s) := by ring
          linarith
        linarith
    have hK_lb3' : ∀ s ≥ 0, (1 / 2 : ℝ) * (W.ell_b 0 s - (-2 * (c0 - c3_param t))) ≤ W.K_t t s := by
      intro s hs; rw [hc3_eq]; linarith [hK_lb3 s hs]
    have hdual := H.duality_shifted_gamma hP ht le_rfl hK_lb3'
    simp only [zero_div, Real.sqrt_zero, erfcx, sq, mul_zero, Real.exp_zero, erfc_zero,
      mul_one, Real.log_one, add_zero] at hdual
    refine ⟨fun s hs => by rw [hc3_eq]; exact hK_lb3 s hs, by linarith⟩
  -- Assemble both parts of Theorem 2
  refine ⟨?_, ?_⟩
  · unfold U_sharp
    by_cases ht17 : t < 17 / 10
    · simp only [ht17, ite_true]
      exact le_min hB hU2
    · simp only [ht17, ite_false]
      push Not at ht17
      exact le_min (le_min hB hU2) (hBranch3 ht17).2
  · intro ht22
    have ht17 : (17 / 10 : ℝ) ≤ t := le_trans (by norm_num) ht22
    have h3 := hBranch3 ht17
    have hc3_val : c3_param t = c0 - gammaEM / 2 := by
      unfold c3_param; simp [ht22]
    rw [hc3_val] at h3
    refine ⟨fun s hs => by linarith [h3.1 s hs], by linarith [h3.2], by linarith [N.c0_sub_half_gamma_le]⟩

/-! ### Theorem 3: Asymptotically Exact Two-Component Mixture Duality -/

/-- `p * ln p → 0` as `p → 0⁺`. -/
lemma tendsto_mul_log_zero : Tendsto (fun p : ℝ => p * Real.log p) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) := by
    have hsq : Tendsto (fun y : ℝ => 2 / Real.sqrt y) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    refine squeeze_zero' ?_ ?_ hsq
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
      exact div_nonneg (Real.log_nonneg hy) (by linarith)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      have hsqrt_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
      have hlog_le : Real.log y ≤ 2 * Real.sqrt y := by
        have h1' : Real.log (Real.sqrt y) ≤ Real.sqrt y - 1 := Real.log_le_sub_one_of_pos hsqrt_pos
        have h2' : Real.log y = 2 * Real.log (Real.sqrt y) := by rw [Real.log_sqrt hy.le]; ring
        linarith
      calc Real.log y / y ≤ 2 * Real.sqrt y / y := div_le_div_of_nonneg_right hlog_le hy.le
        _ = 2 / Real.sqrt y := by
            rw [div_eq_div_iff (ne_of_gt hy) (ne_of_gt hsqrt_pos)]
            nlinarith [Real.mul_self_sqrt hy.le]
  have h2 : Tendsto (fun p : ℝ => -(Real.log p⁻¹ / p⁻¹)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (h1.comp tendsto_inv_nhdsGT_zero).neg
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hp_pos : 0 < p := Set.mem_Ioi.mp hp
  rw [Real.log_inv, neg_div, neg_neg, div_inv_eq_mul, mul_comm]

/-- `H_bin p → 0` as `p → 0⁺`. -/
lemma tendsto_H_bin_zero : Tendsto H_bin (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h1 : Tendsto (fun p : ℝ => -(p * Real.log p + (1 - p) * Real.log (1 - p))) (𝓝[>] 0) (𝓝 0) := by
    have ha : Tendsto (fun p : ℝ => p * Real.log p) (𝓝[>] 0) (𝓝 0) :=
      tendsto_mul_log_zero
    have hb : Tendsto (fun p : ℝ => (1 - p) * Real.log (1 - p)) (𝓝[>] 0) (𝓝 ((1 - 0) * Real.log (1 - 0))) := by
      have hcont : ContinuousAt (fun p : ℝ => (1 - p) * Real.log (1 - p)) 0 :=
        (continuousAt_const.sub continuousAt_id).mul
          ((Real.continuousAt_log (by norm_num : (1 - (0 : ℝ)) ≠ 0)).comp
            (continuousAt_const.sub continuousAt_id))
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    simpa [Real.log_one] using (ha.add hb).neg
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with p hp
  unfold H_bin
  have hnot : ¬ (p ≤ 0 ∨ 1 ≤ p) := by push Not; exact hp
  simp [hnot]

/-- **Theorem 3** (`thm:mixture`): Asymptotically exact two-component mixture duality:
    (1) For all `P > 0, t > 0, s_* ≥ 0`, if `A` upper-bounds the `s ≥ s_*` branch and `B`
        upper-bounds the `0 ≤ s ≤ s_*` branch, then
        `C(P, t) ln 2 ≤ D_KL(g_t ‖ Unif(𝕋)) + ln(e^A + e^B)`.
    (2) Non-asymptotic bound Eq. (32): for all `s > 0`,
        `½ ℓ_0(s) - J(s) ≤ -½ ln(4π/e) + H_b(½ erfc(√s)) + 1/s + √(π/2) e^{-s/4}`.
    (3) Zero high-SNR gap: for every fixed `t > 0` and `ε > 0`, eventually as `P → ∞`,
        `C(P, t) ln 2 ≤ C_Lap(P, t) + ε`. -/
theorem theorem3_mixture {W : WienerChannelData} (H : ChannelInputs W)
    {t : ℝ} (ht : 0 < t) :
    (∀ {P s_star A B : ℝ}, 0 < P → 0 ≤ s_star →
      (∀ s ≥ s_star, (1 / 2 : ℝ) * Real.log (2 * Real.pi * (1 + P)) - 1 / 2 +
        ((1 / 2 : ℝ) * W.ell_b 0 s - W.J s) ≤ A) →
      (∀ s, 0 ≤ s → s ≤ s_star → P / (2 * (1 + P)) +
        (s - W.J s - s / (2 * (1 + P))) ≤ B) →
      W.C_cap P t * Real.log 2 ≤ W.D_KL_gt t + Real.log (Real.exp A + Real.exp B)) ∧
    (∀ s > 0, (1 / 2 : ℝ) * W.ell_b 0 s - W.J s ≤
      -(1 / 2 : ℝ) * Real.log (4 * Real.pi / Real.exp 1) +
        H_bin ((1 / 2 : ℝ) * erfc (Real.sqrt s)) + 1 / s +
        Real.sqrt (Real.pi / 2) * Real.exp (-(s / 4))) ∧
    (∀ ε > 0, ∀ᶠ P : ℝ in atTop, W.C_cap P t * Real.log 2 ≤ C_Lap P (W.h_W t) + ε) := by
  have hpart1 : ∀ {P s_star A B : ℝ}, 0 < P → 0 ≤ s_star →
      (∀ s ≥ s_star, (1 / 2 : ℝ) * Real.log (2 * Real.pi * (1 + P)) - 1 / 2 +
        ((1 / 2 : ℝ) * W.ell_b 0 s - W.J s) ≤ A) →
      (∀ s, 0 ≤ s → s ≤ s_star → P / (2 * (1 + P)) +
        (s - W.J s - s / (2 * (1 + P))) ≤ B) →
      W.C_cap P t * Real.log 2 ≤ W.D_KL_gt t + Real.log (Real.exp A + Real.exp B) := by
    intro P s_star A B hP hs_star hA hB
    let eps := Real.exp B / (Real.exp A + Real.exp B)
    have hsum_pos : 0 < Real.exp A + Real.exp B := by positivity
    have heps_pos : 0 < eps := div_pos (Real.exp_pos _) hsum_pos
    have heps_lt1 : eps < 1 := by
      simp only [eps, div_lt_one hsum_pos]
      linarith [Real.exp_pos A]
    have h1meps : 1 - eps = Real.exp A / (Real.exp A + Real.exp B) := by
      simp only [eps]; field_simp [ne_of_gt hsum_pos]; ring
    have hbranchA : -Real.log (1 - eps) + A = Real.log (Real.exp A + Real.exp B) := by
      rw [h1meps, Real.log_div (ne_of_gt (Real.exp_pos A)) (ne_of_gt hsum_pos), Real.log_exp]
      ring
    have hbranchB : -Real.log eps + B = Real.log (Real.exp A + Real.exp B) := by
      simp only [eps]
      rw [Real.log_div (ne_of_gt (Real.exp_pos B)) (ne_of_gt hsum_pos), Real.log_exp]
      ring
    have hG1 := (lemma1_prelim H hP ht).2.2.2
    have hmix := H.duality_mixture hP ht hs_star heps_pos heps_lt1 hA hB
    rw [hbranchA, hbranchB, max_self] at hmix
    linarith
  refine ⟨hpart1, fun s hs => H.half_ell0_sub_J_le hs, ?_⟩
  -- Part 3: Zero high-SNR gap with `s_* = (1/4) * ln(1 + P)`
  intro ε hε
  let sstar : ℝ → ℝ := fun P => (1 / 4 : ℝ) * Real.log (1 + P)
  let delta : ℝ → ℝ := fun s =>
    H_bin ((1 / 2 : ℝ) * erfc (Real.sqrt s)) + 1 / s +
      Real.sqrt (Real.pi / 2) * Real.exp (-(s / 4))
  have hsstar_atTop : Tendsto sstar atTop atTop :=
    (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)).const_mul_atTop
      (by norm_num)
  have hdelta_zero : Tendsto delta atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => (1 / 2 : ℝ) * erfc (Real.sqrt s)) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨by simpa using (tendsto_erfc_atTop.comp Real.tendsto_sqrt_atTop).const_mul (1 / 2 : ℝ), ?_⟩
      filter_upwards with s
      exact Set.mem_Ioi.mpr (mul_pos (by norm_num) (erfc_pos _))
    have hH : Tendsto (fun s : ℝ => H_bin ((1 / 2 : ℝ) * erfc (Real.sqrt s))) atTop (𝓝 0) :=
      tendsto_H_bin_zero.comp h1
    have h2 : Tendsto (fun s : ℝ => 1 / s) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h3 : Tendsto (fun s : ℝ => Real.sqrt (Real.pi / 2) * Real.exp (-(s / 4))) atTop (𝓝 0) := by
      have hexp : Tendsto (fun s : ℝ => Real.exp (-(s / 4))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (tendsto_id.atTop_div_const (by norm_num)))
      simpa using hexp.const_mul (Real.sqrt (Real.pi / 2))
    have hsum : Tendsto (fun s : ℝ => H_bin ((1 / 2 : ℝ) * erfc (Real.sqrt s)) + 1 / s +
        Real.sqrt (Real.pi / 2) * Real.exp (-(s / 4))) atTop (𝓝 (0 + 0 + 0)) :=
      (hH.add h2).add h3
    simpa [delta] using hsum
  -- Notice `delta` is decreasing for large `s`: specifically `H_bin(p)` increases on `(0, 1/2]`,
  -- `erfc(√s)` decreases on `(0, ∞)`, `1/s` decreases, `exp(-s/4)` decreases.
  -- So for `s ≥ s_0` (with `erfc(√s_0) ≤ 1`), `delta(s) ≤ delta(s_*)`!
  -- Actually `erfc(√s) ≤ erfc(0) = 1`, so `(1/2) * erfc(√s) ≤ 1/2` for ALL `s ≥ 0`!
  have hdelta_anti : ∀ s1 s2 : ℝ, 0 < s1 → s1 ≤ s2 → delta s2 ≤ delta s1 := by
    intro s1 s2 hs1 hs12
    have herfc_anti : erfc (Real.sqrt s2) ≤ erfc (Real.sqrt s1) := by
      have hsq : Real.sqrt s1 ≤ Real.sqrt s2 := Real.sqrt_le_sqrt hs12
      unfold erfc
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hint : Integrable (fun u : ℝ => Real.exp (-(u ^ 2))) volume := by
        simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
      exact setIntegral_mono_set hint.integrableOn
        (Eventually.of_forall fun _ => (Real.exp_pos _).le)
        (Eventually.of_forall (Set.Ioi_subset_Ioi hsq))
    have herfc_le1 : ∀ s ≥ 0, erfc (Real.sqrt s) ≤ 1 := by
      intro s hs
      rw [← erfc_zero]
      unfold erfc
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hint : Integrable (fun u : ℝ => Real.exp (-(u ^ 2))) volume := by
        simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
      exact setIntegral_mono_set hint.integrableOn
        (Eventually.of_forall fun _ => (Real.exp_pos _).le)
        (Eventually.of_forall (Set.Ioi_subset_Ioi (Real.sqrt_nonneg s)))
    have hH_mono : H_bin ((1 / 2 : ℝ) * erfc (Real.sqrt s2)) ≤
        H_bin ((1 / 2 : ℝ) * erfc (Real.sqrt s1)) := by
      let p2 := (1 / 2 : ℝ) * erfc (Real.sqrt s2)
      let p1 := (1 / 2 : ℝ) * erfc (Real.sqrt s1)
      have hp2_pos : 0 < p2 := mul_pos (by norm_num) (erfc_pos _)
      have hp1_le : p1 ≤ 1 / 2 := by simp only [p1]; linarith [herfc_le1 s1 hs1.le]
      have hp2_le_p1 : p2 ≤ p1 := by simp only [p1, p2]; linarith
      -- `H_bin` is monotone increasing on `(0, 1/2]` since `H_bin'(p) = ln((1-p)/p) ≥ 0`
      have hmono : MonotoneOn (fun p => -(p * Real.log p + (1 - p) * Real.log (1 - p)))
          (Set.Icc p2 p1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc p2 p1)
        · intro p hp
          have hp_pos : 0 < p := lt_of_lt_of_le hp2_pos hp.1
          have h1p_pos : 0 < 1 - p := by linarith [hp.2, hp1_le]
          exact ((continuousAt_id.mul (Real.continuousAt_log (ne_of_gt hp_pos))).add
            ((continuousAt_const.sub continuousAt_id).mul
              ((Real.continuousAt_log (ne_of_gt h1p_pos)).comp
                (continuousAt_const.sub continuousAt_id)))).neg.continuousWithinAt
        · intro p hp
          have hp' : p ∈ Set.Ioo p2 p1 := by simpa [interior_Icc] using hp
          have hp_pos : 0 < p := lt_trans hp2_pos hp'.1
          have h1p_pos : 0 < 1 - p := by linarith [hp'.2, hp1_le]
          have hd1 : HasDerivAt (fun x => x * Real.log x) (Real.log p + 1) p := by
            have := (hasDerivAt_id' p).fun_mul (Real.hasDerivAt_log (ne_of_gt hp_pos))
            convert this using 1; field_simp [ne_of_gt hp_pos]
          have hd2 : HasDerivAt (fun x => (1 - x) * Real.log (1 - x)) (-(Real.log (1 - p) + 1)) p := by
            have h1 : HasDerivAt (fun x => 1 - x) (-1) p := by
              have := (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id' p)
              convert this using 1; ring
            have h2 := h1.fun_mul (h1.log (ne_of_gt h1p_pos))
            convert h2 using 1; field_simp [ne_of_gt h1p_pos]; ring
          exact (hd1.fun_add hd2).fun_neg.differentiableAt.differentiableWithinAt
        · intro p hp
          have hp' : p ∈ Set.Ioo p2 p1 := by simpa [interior_Icc] using hp
          have hp_pos : 0 < p := lt_trans hp2_pos hp'.1
          have h1p_pos : 0 < 1 - p := by linarith [hp'.2, hp1_le]
          have hd1 : HasDerivAt (fun x => x * Real.log x) (Real.log p + 1) p := by
            have := (hasDerivAt_id' p).fun_mul (Real.hasDerivAt_log (ne_of_gt hp_pos))
            convert this using 1; field_simp [ne_of_gt hp_pos]
          have hd2 : HasDerivAt (fun x => (1 - x) * Real.log (1 - x)) (-(Real.log (1 - p) + 1)) p := by
            have h1 : HasDerivAt (fun x => 1 - x) (-1) p := by
              have := (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id' p)
              convert this using 1; ring
            have h2 := h1.fun_mul (h1.log (ne_of_gt h1p_pos))
            convert h2 using 1; field_simp [ne_of_gt h1p_pos]; ring
          rw [(hd1.fun_add hd2).fun_neg.deriv]
          have hlog : Real.log p ≤ Real.log (1 - p) :=
            Real.log_le_log hp_pos (by linarith [hp'.2, hp1_le])
          linarith
      have hval := hmono (Set.left_mem_Icc.mpr hp2_le_p1) (Set.right_mem_Icc.mpr hp2_le_p1) hp2_le_p1
      have hnot2 : ¬ (p2 ≤ 0 ∨ 1 ≤ p2) := by push Not; exact ⟨hp2_pos, by linarith⟩
      have hnot1 : ¬ (p1 ≤ 0 ∨ 1 ≤ p1) := by push Not; exact ⟨lt_of_lt_of_le hp2_pos hp2_le_p1, by linarith⟩
      change H_bin p2 ≤ H_bin p1
      unfold H_bin
      simp only [hnot2, hnot1, ite_false]
      exact hval
    have hinv_le : 1 / s2 ≤ 1 / s1 := one_div_le_one_div_of_le hs1 hs12
    have hexp_le : Real.exp (-(s2 / 4)) ≤ Real.exp (-(s1 / 4)) := Real.exp_le_exp.mpr (by linarith)
    simp only [delta]
    nlinarith [Real.sqrt_nonneg (Real.pi / 2)]
  -- Now bound `ln(e^{Abar} + e^{Bbar}) - ½ ln(P/2) → 0`
  have h_log1P : Tendsto (fun P : ℝ => (1 / 2 : ℝ) * Real.log ((1 + P) / P)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun P : ℝ => (1 + P) / P) atTop (𝓝 1) := by
      have heq : ∀ᶠ P : ℝ in atTop, (1 + P) / P = 1 + 1 / P := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
        field_simp [ne_of_gt hP]; ring
      rw [tendsto_congr' heq]
      have h0 : Tendsto (fun P : ℝ => (1 : ℝ) + 1 / P) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
      simpa using h0
    have hlog1P' : Tendsto (fun P : ℝ => (1 / 2 : ℝ) * Real.log ((1 + P) / P)) atTop (𝓝 ((1 / 2 : ℝ) * Real.log 1)) :=
      ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).const_mul (1 / 2 : ℝ)
    simpa [Real.log_one] using hlog1P'
  have h_delta_P : Tendsto (fun P : ℝ => delta (sstar P)) atTop (𝓝 0) :=
    hdelta_zero.comp hsstar_atTop
  have h_ratio_zero : Tendsto (fun P : ℝ => Real.exp (1 / 2 : ℝ) * Real.sqrt 2 * (1 + P) ^ (-(1 / 4 : ℝ)))
      atTop (𝓝 0) := by
    have hpow : Tendsto (fun P : ℝ => (1 + P) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)
    simpa using hpow.const_mul (Real.exp (1 / 2 : ℝ) * Real.sqrt 2)
  have h_tot : Tendsto (fun P : ℝ =>
      (1 / 2 : ℝ) * Real.log ((1 + P) / P) + delta (sstar P) +
      Real.log (1 + Real.exp (1 / 2 : ℝ) * Real.sqrt 2 * (1 + P) ^ (-(1 / 4 : ℝ))))
      atTop (𝓝 0) := by
    have hlog1 : Tendsto (fun P : ℝ => Real.log (1 + Real.exp (1 / 2 : ℝ) * Real.sqrt 2 * (1 + P) ^ (-(1 / 4 : ℝ))))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun P : ℝ => (1 : ℝ) + Real.exp (1 / 2 : ℝ) * Real.sqrt 2 * (1 + P) ^ (-(1 / 4 : ℝ)))
          atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add h_ratio_zero
      have h1' : Tendsto (fun P : ℝ => Real.log (1 + Real.exp (1 / 2 : ℝ) * Real.sqrt 2 * (1 + P) ^ (-(1 / 4 : ℝ))))
          atTop (𝓝 (Real.log 1)) := (Real.continuousAt_log one_ne_zero).tendsto.comp (by simpa using h0)
      simpa [Real.log_one] using h1'
    simpa using (h_log1P.add h_delta_P).add hlog1
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    h_tot.eventually (Metric.ball_mem_nhds 0 hε)] with P hP1 hball
  have hP : 0 < P := lt_trans zero_lt_one hP1
  have hs_pos : 0 < sstar P := by
    simp only [sstar]; exact mul_pos (by norm_num) (Real.log_pos (by linarith))
  let Abar := (1 / 2 : ℝ) * Real.log ((1 + P) / 2) + delta (sstar P)
  let Bbar := (1 / 4 : ℝ) * Real.log (1 + P) + 1 / 2
  have hA : ∀ s ≥ sstar P, (1 / 2 : ℝ) * Real.log (2 * Real.pi * (1 + P)) - 1 / 2 +
      ((1 / 2 : ℝ) * W.ell_b 0 s - W.J s) ≤ Abar := by
    intro s hs
    have hs_pos' : 0 < s := lt_of_lt_of_le hs_pos hs
    have h1 := H.half_ell0_sub_J_le hs_pos'
    have h2 := hdelta_anti (sstar P) s hs_pos hs
    have halg : (1 / 2 : ℝ) * Real.log (2 * Real.pi * (1 + P)) - 1 / 2 -
        (1 / 2 : ℝ) * Real.log (4 * Real.pi / Real.exp 1) =
        (1 / 2 : ℝ) * Real.log ((1 + P) / 2) := by
      rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) (ne_of_gt Real.pi_pos),
          Real.log_div (by positivity) (ne_of_gt (Real.exp_pos 1)),
          Real.log_mul (by norm_num) (ne_of_gt Real.pi_pos),
          show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
          Real.log_exp, Real.log_div (by positivity) (by norm_num)]
      ring
    simp only [Abar, delta] at h2 ⊢
    linarith
  have hB : ∀ s, 0 ≤ s → s ≤ sstar P →
      P / (2 * (1 + P)) + (s - W.J s - s / (2 * (1 + P))) ≤ Bbar := by
    intro s hs0 hs_le
    have hJ_nn : 0 ≤ W.J s := by
      have h1 := (proposition1b_uniform_phase H hs0).2.2.2
      have h2 : 0 ≤ (1 / 2 : ℝ) * Real.log (1 + 2 * s) :=
        mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
      linarith
    have hP_div : P / (2 * (1 + P)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hs_div : 0 ≤ s / (2 * (1 + P)) := by positivity
    simp only [Bbar, sstar] at hs_le ⊢
    linarith
  have hmix := hpart1 hP hs_pos.le hA hB
  unfold WienerChannelData.D_KL_gt at hmix
  have hdelta_nn : 0 ≤ delta (sstar P) := by
    simp only [delta]
    have hH_nn : 0 ≤ H_bin ((1 / 2 : ℝ) * erfc (Real.sqrt (sstar P))) := by
      unfold H_bin
      split_ifs with hc
      · exact le_rfl
      · push Not at hc
        have h1 : (1 / 2 : ℝ) * erfc (Real.sqrt (sstar P)) *
            Real.log ((1 / 2 : ℝ) * erfc (Real.sqrt (sstar P))) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hc.1.le (Real.log_nonpos hc.1.le hc.2.le)
        have h2 : (1 - (1 / 2 : ℝ) * erfc (Real.sqrt (sstar P))) *
            Real.log (1 - (1 / 2 : ℝ) * erfc (Real.sqrt (sstar P))) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (Real.log_nonpos (by linarith) (by linarith))
        linarith
    have h2 : 0 ≤ 1 / sstar P := by positivity
    have h3 : 0 ≤ Real.sqrt (Real.pi / 2) * Real.exp (-(sstar P / 4)) := by positivity
    linarith
  have hexp_diff : Real.exp (Bbar - Abar) ≤
      Real.exp (1 / 2 : ℝ) * Real.sqrt 2 * (1 + P) ^ (-(1 / 4 : ℝ)) := by
    have h1P : 0 < 1 + P := by linarith
    have hBA : Bbar - Abar ≤ 1 / 2 + (1 / 2 : ℝ) * Real.log 2 - (1 / 4 : ℝ) * Real.log (1 + P) := by
      simp only [Abar, Bbar]
      rw [Real.log_div (ne_of_gt h1P) (by norm_num)]
      linarith
    calc Real.exp (Bbar - Abar)
        ≤ Real.exp (1 / 2 + (1 / 2 : ℝ) * Real.log 2 - (1 / 4 : ℝ) * Real.log (1 + P)) :=
          Real.exp_le_exp.mpr hBA
      _ = Real.exp (1 / 2 : ℝ) * Real.exp ((1 / 2 : ℝ) * Real.log 2) *
            Real.exp (-(1 / 4 : ℝ) * Real.log (1 + P)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ = Real.exp (1 / 2 : ℝ) * Real.sqrt 2 * (1 + P) ^ (-(1 / 4 : ℝ)) := by
          rw [Real.rpow_def_of_pos h1P, mul_comm (Real.log (1 + P)),
              show Real.exp ((1 / 2 : ℝ) * Real.log 2) = Real.sqrt 2 by
                rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]]
  have hlog_sum : Real.log (Real.exp Abar + Real.exp Bbar) ≤
      Abar + Real.log (1 + Real.exp (1 / 2 : ℝ) * Real.sqrt 2 * (1 + P) ^ (-(1 / 4 : ℝ))) := by
    have heq : Real.exp Abar + Real.exp Bbar = Real.exp Abar * (1 + Real.exp (Bbar - Abar)) := by
      rw [mul_add, mul_one, ← Real.exp_add, add_sub_cancel]
    rw [heq, Real.log_mul (ne_of_gt (Real.exp_pos _)) (by positivity), Real.log_exp]
    have := Real.log_le_log (by positivity)
      (show 1 + Real.exp (Bbar - Abar) ≤ 1 + Real.exp (1 / 2 : ℝ) * Real.sqrt 2 * (1 + P) ^ (-(1 / 4 : ℝ)) by linarith)
    linarith
  have hball_lt : (1 / 2 : ℝ) * Real.log ((1 + P) / P) + delta (sstar P) +
      Real.log (1 + Real.exp (1 / 2 : ℝ) * Real.sqrt 2 * (1 + P) ^ (-(1 / 4 : ℝ))) < ε := by
    rw [Real.dist_eq, sub_zero, abs_lt] at hball
    exact hball.2
  have hA_split : (1 / 2 : ℝ) * Real.log ((1 + P) / 2) =
      (1 / 2 : ℝ) * Real.log (P / 2) + (1 / 2 : ℝ) * Real.log ((1 + P) / P) := by
    rw [← mul_add, ← Real.log_mul (by positivity) (by positivity)]
    congr 2; field_simp [ne_of_gt hP]
  unfold C_Lap
  simp only [Abar] at hlog_sum
  linarith

end InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGap
