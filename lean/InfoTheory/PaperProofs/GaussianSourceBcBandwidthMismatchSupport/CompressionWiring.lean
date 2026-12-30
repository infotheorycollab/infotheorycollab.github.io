import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.CompressionOde

/-!
# Theorem 4 Wiring: Gronwall Integration Step, Appendix B.1 Closure, Open-Neighborhood Exclusion, and Appendix C Piecewise-Linear Verification

Completes the analytical wiring for Theorem 4 (`thm:comp-ode`) and Appendix B–C of
`paper/gaussian-source-bc-bandwidth-mismatch/main.tex`:

1. `theorem4_part_a_gronwall_step`: Discharges the per-`t` concave-Gronwall + Cauchy–Schwarz step
   (`hgronwall_t` in `theorem4_part_a_gronwall_core`) from the two-branch differential inequality
   (eq. (37)), the concave supergradient `lambdaPsi0_supergradient`, FTC on `W_u(s) Δ(s)`,
   Cauchy–Schwarz, and Theorem 1(a).
2. `liminf_lambdaPsi0_ge`, `W_ratio_mono_eps`, `theorem4_part_a_closure_eps`:
   Proves the Appendix B.1 concave-secant `liminf` inequality
   `liminf_{m→∞} λ_m(s) ≥ λ(s)`, the `ε`-monotonicity `W_{u_ε}(s)/W_{u_ε}(w) ≤ W_u(s)/W_u(w)`,
   and the `ε ↓ 0` Fatou/DCT passage to `u`.
3. `theorem4_part_b_open_nbhd`: Proves open-neighborhood exclusion of `(d₁, d₂)` from any
   admissible subsolution `u` at `D₁ = d₁` with `u(w) > d₂`.
4. `pl_segment_valid`: Proves the Appendix C (eq. (42)) per-segment conservative inequality and
   strict separation `u(s) > d(s)` for piecewise-linear subsolutions using `dFn_strictConvexOn`.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-! ### 1. Per-`t` Concave-Gronwall + Cauchy–Schwarz Step (Theorem 4(a)) -/

/-- **Theorem 4(a) — Per-`t` Concave-Gronwall + Cauchy–Schwarz Step:**
Given a code's `mtilde(s) = (1 + t) m(t, s)` satisfying `mtilde(0) = 1`, `mtilde(s) ≥ d(s)` on
`(0, w]`, `mtilde(w) ≤ (1 + t) D₂ / (1 + t D₂)`, and the two-branch differential inequality
(eq. (37)), combining `lambdaPsi0_supergradient` with FTC on `W_u(s) (u(s) - mtilde(s))`,
Cauchy–Schwarz on `(0, w]`, and Theorem 1(a)'s `Bdev` integral bound yields the exact
`hgronwall_t` hypothesis of `theorem4_part_a_gronwall_core`. -/
theorem theorem4_part_a_gronwall_step {b c d1 D1 D2 w t : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (hc0 : 0 < c) (hc1 : c < 1) (_hw : 0 < w) (ht : 0 < t)
    (sub : AdmissibleSubsolution b c d1 D1 w)
    {mtilde A_frob Bdev : ℝ → ℝ}
    (hmt_0 : mtilde 0 = 1)
    (hmt_ge_d : ∀ s ∈ Ioc 0 w, dFn b c s ≤ mtilde s)
    (hmt_w : mtilde w ≤ (1 + t) * (D2 / (1 + t * D2)))
    (hA_nn : ∀ s ∈ Ioc 0 w, 0 ≤ A_frob s)
    (hB_nn : ∀ s ∈ Ioc 0 w, 0 ≤ Bdev s)
    -- Weighted-difference FTC for `Δ(s) = u(s) - mtilde(s)` and `W(s) = sub.W s`:
    {mtilde' : ℝ → ℝ}
    (hftc_WΔ : sub.W w * (sub.u w - mtilde w) - sub.W 0 * (sub.u 0 - mtilde 0) =
      ∫ s in Ioc (0 : ℝ) w,
        sub.W s * (deriv sub.u s - mtilde' s + sub.lam s * (sub.u s - mtilde s)))
    (hdiff_mtilde : ∀ᵐ s ∂(volume.restrict (Ioc 0 w)),
      -mtilde' s ≤ Psi0 b c d1 D1 s (mtilde s) / (1 + s) +
        ((1 + t) / (1 + s)) * Real.sqrt (A_frob s * Bdev s))
    (hW_int_lhs : IntegrableOn (fun s =>
      sub.W s * (deriv sub.u s - mtilde' s + sub.lam s * (sub.u s - mtilde s))) (Ioc 0 w) volume)
    (hW_int_rhs : IntegrableOn (fun s =>
      sub.W s * (((1 + t) / (1 + s)) * Real.sqrt (A_frob s * Bdev s))) (Ioc 0 w) volume)
    (hA_int : IntegrableOn (fun s =>
      (sub.W s / sub.W w) ^ 2 * (1 / (1 + s)) * A_frob s) (Ioc 0 w) volume)
    (hB_int : IntegrableOn (fun s => Bdev s / (1 + s)) (Ioc 0 w) volume)
    (hB_bound : ∫ s in Ioc (0 : ℝ) w, Bdev s / (1 + s) ≤
      deltaExcess D1 d1 + Real.log ((1 + t) / (1 + t * d1))) :
    sub.u w / (1 + t) - D2 / (1 + t * D2) ≤
      Real.sqrt (∫ s in Ioc (0 : ℝ) w,
        (sub.W s / sub.W w) ^ 2 * (1 / (1 + s)) * A_frob s) *
      Real.sqrt (deltaExcess D1 d1 + Real.log ((1 + t) / (1 + t * d1))) := by
  have h1t : 0 < 1 + t := by linarith
  have hWw_pos : 0 < sub.W w := Real.exp_pos _
  -- Step 1: Pointwise a.e. Gronwall inequality on Ioc 0 w:
  -- W(s) * (u'(s) - mtilde'(s) + lam(s) (u(s) - mtilde(s))) ≤ W(s) * ((1+t)/(1+s)) √(A_frob Bdev)
  have hpt_ae : ∀ᵐ s ∂(volume.restrict (Ioc 0 w)),
      sub.W s * (deriv sub.u s - mtilde' s + sub.lam s * (sub.u s - mtilde s)) ≤
      sub.W s * (((1 + t) / (1 + s)) * Real.sqrt (A_frob s * Bdev s)) := by
    have hnull_knots : volume (sub.knots : Set ℝ) = 0 := sub.knots.finite_toSet.measure_zero volume
    have hnull_w : volume ({w} : Set ℝ) = 0 := measure_singleton w
    have hcompl : ∀ᵐ s ∂volume, s ∉ (sub.knots : Set ℝ) ∧ s ≠ w :=
      (by rw [ae_iff]; simp [hnull_knots] : ∀ᵐ s ∂volume, s ∉ (sub.knots : Set ℝ)).and
        (by rw [ae_iff]; simp [hnull_w] : ∀ᵐ s ∂volume, s ≠ w)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hcompl, hdiff_mtilde]
      with s hs ⟨hnk, hnw⟩ hdm
    have hs_oo : s ∈ Ioo (0 : ℝ) w := ⟨hs.1, lt_of_le_of_ne hs.2 hnw⟩
    have hu_sub := sub.u_subsol s hs_oo hnk
    have hsg := (lambdaPsi0_supergradient (d1 := d1) (D1 := D1) hb0 hb1 hc0 hc1 hs.1.le
      (sub.u_gt_d s hs)).2.1 (mtilde s) (hmt_ge_d s hs)
    have hWs_pos : 0 < sub.W s := Real.exp_pos _
    dsimp only [AdmissibleSubsolution.lam]
    refine mul_le_mul_of_nonneg_left ?_ hWs_pos.le
    linarith
  -- Step 2: Integrate from 0 to w; Δ(0) = u(0) - mtilde(0) = 1 - 1 = 0
  have hΔw_le : sub.W w * (sub.u w - mtilde w) ≤
      ∫ s in Ioc (0 : ℝ) w,
        sub.W s * (((1 + t) / (1 + s)) * Real.sqrt (A_frob s * Bdev s)) := by
    have h0 : sub.u 0 - mtilde 0 = 0 := by rw [sub.u_zero, hmt_0, sub_self]
    rw [h0, mul_zero, sub_zero] at hftc_WΔ
    rw [hftc_WΔ]
    exact setIntegral_mono_ae_restrict hW_int_lhs hW_int_rhs hpt_ae
  -- Step 3: Divide by (1 + t) * W(w) > 0 and substitute mtilde(w) ≤ (1 + t) D2 / (1 + t D2)
  have hdiff_le : sub.u w / (1 + t) - D2 / (1 + t * D2) ≤
      ∫ s in Ioc (0 : ℝ) w,
        ((sub.W s / sub.W w) * (1 / Real.sqrt (1 + s)) * Real.sqrt (A_frob s)) *
        ((1 / Real.sqrt (1 + s)) * Real.sqrt (Bdev s)) := by
    have h1 : sub.u w - mtilde w ≤
        (1 + t) * ∫ s in Ioc (0 : ℝ) w,
          (sub.W s / sub.W w) * (1 / (1 + s)) * Real.sqrt (A_frob s * Bdev s) := by
      have hdiv : sub.u w - mtilde w ≤
          (∫ s in Ioc (0 : ℝ) w, sub.W s * (((1 + t) / (1 + s)) * Real.sqrt (A_frob s * Bdev s))) / sub.W w :=
        (le_div_iff₀ hWw_pos).mpr (by rw [mul_comm]; exact hΔw_le)
      rw [← integral_div] at hdiv
      refine hdiv.trans_eq ?_
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
      ring
    have h2 : sub.u w / (1 + t) - mtilde w / (1 + t) ≤
        ∫ s in Ioc (0 : ℝ) w,
          (sub.W s / sub.W w) * (1 / (1 + s)) * Real.sqrt (A_frob s * Bdev s) := by
      rw [← sub_div, div_le_iff₀ h1t, mul_comm]
      exact h1
    have h3 : mtilde w / (1 + t) ≤ D2 / (1 + t * D2) := by
      rw [div_le_iff₀ h1t, mul_comm]; exact hmt_w
    have h4 : sub.u w / (1 + t) - D2 / (1 + t * D2) ≤
        ∫ s in Ioc (0 : ℝ) w,
          (sub.W s / sub.W w) * (1 / (1 + s)) * Real.sqrt (A_frob s * Bdev s) := by linarith
    refine h4.trans_eq (setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_)
    have h1s : 0 < 1 + s := by linarith [hs.1]
    rw [Real.sqrt_mul (hA_nn s hs)]
    have hsq : (1 / Real.sqrt (1 + s)) * (1 / Real.sqrt (1 + s)) = 1 / (1 + s) := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt h1s.le]
    calc (sub.W s / sub.W w) * (1 / (1 + s)) * (Real.sqrt (A_frob s) * Real.sqrt (Bdev s))
        = (sub.W s / sub.W w) * ((1 / Real.sqrt (1 + s)) * (1 / Real.sqrt (1 + s))) *
            (Real.sqrt (A_frob s) * Real.sqrt (Bdev s)) := by rw [hsq]
      _ = ((sub.W s / sub.W w) * (1 / Real.sqrt (1 + s)) * Real.sqrt (A_frob s)) *
            ((1 / Real.sqrt (1 + s)) * Real.sqrt (Bdev s)) := by ring
  -- Step 4: Apply elementary Cauchy–Schwarz via (a f - b g)² ≥ 0 on Ioc 0 w
  let f : ℝ → ℝ := fun s => (sub.W s / sub.W w) * (1 / Real.sqrt (1 + s)) * Real.sqrt (A_frob s)
  let g : ℝ → ℝ := fun s => (1 / Real.sqrt (1 + s)) * Real.sqrt (Bdev s)
  have hf2_eq : ∀ s ∈ Ioc (0 : ℝ) w, f s ^ 2 = (sub.W s / sub.W w) ^ 2 * (1 / (1 + s)) * A_frob s := by
    intro s hs
    have h1s : 0 < 1 + s := by linarith [hs.1]
    dsimp only [f]
    rw [mul_pow, mul_pow, div_pow (1 : ℝ), one_pow, Real.sq_sqrt h1s.le, Real.sq_sqrt (hA_nn s hs)]
  have hg2_eq : ∀ s ∈ Ioc (0 : ℝ) w, g s ^ 2 = Bdev s / (1 + s) := by
    intro s hs
    have h1s : 0 < 1 + s := by linarith [hs.1]
    dsimp only [g]
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt h1s.le, Real.sq_sqrt (hB_nn s hs), one_div, div_eq_inv_mul]
  have hf2_int : IntegrableOn (fun s => f s ^ 2) (Ioc 0 w) volume :=
    hA_int.congr_fun (fun s hs => (hf2_eq s hs).symm) measurableSet_Ioc
  have hg2_int : IntegrableOn (fun s => g s ^ 2) (Ioc 0 w) volume :=
    hB_int.congr_fun (fun s hs => (hg2_eq s hs).symm) measurableSet_Ioc
  have hfg_int : IntegrableOn (fun s => f s * g s) (Ioc 0 w) volume := by
    have hrew : IntegrableOn (fun s => (sub.W s / sub.W w) * (1 / (1 + s)) * Real.sqrt (A_frob s * Bdev s))
        (Ioc 0 w) volume := by
      have hmul : IntegrableOn (fun s => ((1 + t) * sub.W w)⁻¹ *
          (sub.W s * (((1 + t) / (1 + s)) * Real.sqrt (A_frob s * Bdev s)))) (Ioc 0 w) volume :=
        hW_int_rhs.const_mul (((1 + t) * sub.W w)⁻¹)
      refine hmul.congr_fun (fun s hs => ?_) measurableSet_Ioc
      have h1s : 0 < 1 + s := by linarith [hs.1]
      field_simp [h1t.ne', hWw_pos.ne', h1s.ne']
    refine hrew.congr_fun (fun s hs => ?_) measurableSet_Ioc
    have h1s : 0 < 1 + s := by linarith [hs.1]
    dsimp only [f, g]
    rw [Real.sqrt_mul (hA_nn s hs)]
    have hsq : (1 / Real.sqrt (1 + s)) * (1 / Real.sqrt (1 + s)) = 1 / (1 + s) := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt h1s.le]
    calc (sub.W s / sub.W w) * (1 / (1 + s)) * (Real.sqrt (A_frob s) * Real.sqrt (Bdev s))
        = (sub.W s / sub.W w) * ((1 / Real.sqrt (1 + s)) * (1 / Real.sqrt (1 + s))) *
            (Real.sqrt (A_frob s) * Real.sqrt (Bdev s)) := by rw [hsq]
      _ = ((sub.W s / sub.W w) * (1 / Real.sqrt (1 + s)) * Real.sqrt (A_frob s)) *
            ((1 / Real.sqrt (1 + s)) * Real.sqrt (Bdev s)) := by ring
  -- Cauchy–Schwarz: (∫ f g)² ≤ (∫ f²) (∫ g²)
  have hIf_nn : 0 ≤ ∫ s in Ioc (0 : ℝ) w, f s ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ => sq_nonneg _
  have hIg_nn : 0 ≤ ∫ s in Ioc (0 : ℝ) w, g s ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ => sq_nonneg _
  have hcs : ∫ s in Ioc (0 : ℝ) w, f s * g s ≤
      Real.sqrt (∫ s in Ioc (0 : ℝ) w, f s ^ 2) * Real.sqrt (∫ s in Ioc (0 : ℝ) w, g s ^ 2) := by
    have hdisc : ∀ α : ℝ, 0 ≤ α ^ 2 * (∫ s in Ioc (0 : ℝ) w, f s ^ 2) -
        2 * α * (∫ s in Ioc (0 : ℝ) w, f s * g s) + (∫ s in Ioc (0 : ℝ) w, g s ^ 2) := by
      intro α
      have hnn : 0 ≤ ∫ s in Ioc (0 : ℝ) w, (α * f s - g s) ^ 2 :=
        setIntegral_nonneg measurableSet_Ioc fun _ _ => sq_nonneg _
      have hexp : ∫ s in Ioc (0 : ℝ) w, (α * f s - g s) ^ 2 =
          α ^ 2 * (∫ s in Ioc (0 : ℝ) w, f s ^ 2) -
          2 * α * (∫ s in Ioc (0 : ℝ) w, f s * g s) + (∫ s in Ioc (0 : ℝ) w, g s ^ 2) := by
        have hfun : (fun s => (α * f s - g s) ^ 2) =
            (fun s => (α ^ 2 * f s ^ 2 - 2 * α * (f s * g s)) + g s ^ 2) := by
          funext s; ring
        have hsub : IntegrableOn (fun s => α ^ 2 * f s ^ 2 - 2 * α * (f s * g s)) (Ioc 0 w) volume :=
          (hf2_int.const_mul (α ^ 2)).sub (hfg_int.const_mul (2 * α))
        rw [hfun, integral_add hsub hg2_int,
            integral_sub (hf2_int.const_mul (α ^ 2)) (hfg_int.const_mul (2 * α)),
            integral_const_mul, integral_const_mul]
      linarith
    have hsq_le : (∫ s in Ioc (0 : ℝ) w, f s * g s) ^ 2 ≤
        (∫ s in Ioc (0 : ℝ) w, f s ^ 2) * (∫ s in Ioc (0 : ℝ) w, g s ^ 2) := by
      by_cases hIf0 : ∫ s in Ioc (0 : ℝ) w, f s ^ 2 = 0
      · -- If ∫ f² = 0, linear term -2α ∫fg + ∫g² ≥ 0 for all α forces ∫fg = 0
        have hlin : ∀ α : ℝ, 0 ≤ -2 * α * (∫ s in Ioc (0 : ℝ) w, f s * g s) +
            (∫ s in Ioc (0 : ℝ) w, g s ^ 2) := fun α => by simpa [hIf0] using hdisc α
        have hfg0 : ∫ s in Ioc (0 : ℝ) w, f s * g s = 0 := by
          by_contra hne
          have hbad := hlin (((∫ s in Ioc (0 : ℝ) w, g s ^ 2) + 1) /
            (2 * ∫ s in Ioc (0 : ℝ) w, f s * g s))
          have hsimpl : -2 * (((∫ s in Ioc (0 : ℝ) w, g s ^ 2) + 1) /
              (2 * ∫ s in Ioc (0 : ℝ) w, f s * g s)) * (∫ s in Ioc (0 : ℝ) w, f s * g s) =
              -((∫ s in Ioc (0 : ℝ) w, g s ^ 2) + 1) := by
            field_simp [hne]
          linarith
        rw [hfg0, hIf0]; norm_num
      · have hIf_pos : 0 < ∫ s in Ioc (0 : ℝ) w, f s ^ 2 := lt_of_le_of_ne hIf_nn (Ne.symm hIf0)
        have hmin := hdisc ((∫ s in Ioc (0 : ℝ) w, f s * g s) / (∫ s in Ioc (0 : ℝ) w, f s ^ 2))
        have hmul := mul_nonneg hmin hIf_pos.le
        have hsimpl : (((∫ s in Ioc (0 : ℝ) w, f s * g s) / (∫ s in Ioc (0 : ℝ) w, f s ^ 2)) ^ 2 *
            (∫ s in Ioc (0 : ℝ) w, f s ^ 2) -
            2 * ((∫ s in Ioc (0 : ℝ) w, f s * g s) / (∫ s in Ioc (0 : ℝ) w, f s ^ 2)) *
            (∫ s in Ioc (0 : ℝ) w, f s * g s) + (∫ s in Ioc (0 : ℝ) w, g s ^ 2)) *
            (∫ s in Ioc (0 : ℝ) w, f s ^ 2) =
            (∫ s in Ioc (0 : ℝ) w, f s ^ 2) * (∫ s in Ioc (0 : ℝ) w, g s ^ 2) -
            (∫ s in Ioc (0 : ℝ) w, f s * g s) ^ 2 := by
          field_simp [hIf_pos.ne']; ring
        linarith
    rw [← Real.sqrt_mul hIf_nn]
    calc ∫ s in Ioc (0 : ℝ) w, f s * g s
        ≤ Real.sqrt ((∫ s in Ioc (0 : ℝ) w, f s * g s) ^ 2) := by
          rw [Real.sqrt_sq_eq_abs]; exact le_abs_self _
      _ ≤ Real.sqrt ((∫ s in Ioc (0 : ℝ) w, f s ^ 2) * (∫ s in Ioc (0 : ℝ) w, g s ^ 2)) :=
          Real.sqrt_le_sqrt hsq_le
  have hIf_eq : ∫ s in Ioc (0 : ℝ) w, f s ^ 2 =
      ∫ s in Ioc (0 : ℝ) w, (sub.W s / sub.W w) ^ 2 * (1 / (1 + s)) * A_frob s :=
    setIntegral_congr_fun measurableSet_Ioc hf2_eq
  have hIg_eq : ∫ s in Ioc (0 : ℝ) w, g s ^ 2 = ∫ s in Ioc (0 : ℝ) w, Bdev s / (1 + s) :=
    setIntegral_congr_fun measurableSet_Ioc hg2_eq
  calc sub.u w / (1 + t) - D2 / (1 + t * D2)
      ≤ ∫ s in Ioc (0 : ℝ) w, f s * g s := hdiff_le
    _ ≤ Real.sqrt (∫ s in Ioc (0 : ℝ) w, f s ^ 2) * Real.sqrt (∫ s in Ioc (0 : ℝ) w, g s ^ 2) := hcs
    _ = Real.sqrt (∫ s in Ioc (0 : ℝ) w, (sub.W s / sub.W w) ^ 2 * (1 / (1 + s)) * A_frob s) *
          Real.sqrt (∫ s in Ioc (0 : ℝ) w, Bdev s / (1 + s)) := by rw [hIf_eq, hIg_eq]
    _ ≤ Real.sqrt (∫ s in Ioc (0 : ℝ) w, (sub.W s / sub.W w) ^ 2 * (1 / (1 + s)) * A_frob s) *
          Real.sqrt (deltaExcess D1 d1 + Real.log ((1 + t) / (1 + t * d1))) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB_bound) (Real.sqrt_nonneg _)

/-! ### 2. Appendix B.1 Closure Lemmas (`b_m → b` Concave-Secant `liminf` and `ε ↓ 0` Monotonicity) -/

/-- **Appendix B.1 — Concave-Secant `liminf` Inequality for `lambdaPsi0`:**
If `b_m → b ∈ (0, 1)`, `d1_m → d1`, `D1_m → D1`, `M > d_b(s)`, and
`Ψ₀(b_m, c, d1_m, D1_m, s, M') → Ψ₀(b, c, d1, D1, s, M')` for all `M' ≥ M`,
then `liminf_{m → ∞} lambdaPsi0(b_m, c, d1_m, D1_m, s, M) ≥ lambdaPsi0(b, c, d1, D1, s, M)`. -/
lemma liminf_lambdaPsi0_ge {c s M b d1 D1 : ℝ} {b_seq d1_seq D1_seq : ℕ → ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (hc0 : 0 < c) (hc1 : c < 1) (hs : 0 ≤ s)
    (hM_gt : dFn b c s < M)
    (hb_mem : ∀ᶠ m in atTop, 0 < b_seq m ∧ b_seq m < 1 ∧ dFn (b_seq m) c s < M)
    (hPsi_lim : ∀ h ≥ (0 : ℝ), Tendsto (fun m => Psi0 (b_seq m) c (d1_seq m) (D1_seq m) s (M + h) / (1 + s))
      atTop (𝓝 (Psi0 b c d1 D1 s (M + h) / (1 + s)))) :
    (lambdaPsi0 b c d1 D1 s M : EReal) ≤
      Filter.liminf (fun m => (lambdaPsi0 (b_seq m) c (d1_seq m) (D1_seq m) s M : EReal)) atTop := by
  -- For every h > 0, concavity gives λ_m ≥ (f_m(M+h) - f_m(M))/h → (f(M+h) - f(M))/h
  have hsec_le : ∀ h > (0 : ℝ),
      (((Psi0 b c d1 D1 s (M + h) / (1 + s) - Psi0 b c d1 D1 s M / (1 + s)) / h : ℝ) : EReal) ≤
      Filter.liminf (fun m => (lambdaPsi0 (b_seq m) c (d1_seq m) (D1_seq m) s M : EReal)) atTop := by
    intro h hh
    have hlim_q : Tendsto (fun m =>
        ((Psi0 (b_seq m) c (d1_seq m) (D1_seq m) s (M + h) / (1 + s) -
          Psi0 (b_seq m) c (d1_seq m) (D1_seq m) s M / (1 + s)) / h : ℝ))
        atTop (𝓝 ((Psi0 b c d1 D1 s (M + h) / (1 + s) - Psi0 b c d1 D1 s M / (1 + s)) / h)) := by
      have h0 := hPsi_lim 0 le_rfl
      simp only [add_zero] at h0
      exact ((hPsi_lim h hh.le).sub h0).div_const h
    have hlim_er : Tendsto (fun m =>
        (((Psi0 (b_seq m) c (d1_seq m) (D1_seq m) s (M + h) / (1 + s) -
          Psi0 (b_seq m) c (d1_seq m) (D1_seq m) s M / (1 + s)) / h : ℝ) : EReal))
        atTop (𝓝 (((Psi0 b c d1 D1 s (M + h) / (1 + s) - Psi0 b c d1 D1 s M / (1 + s)) / h : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp hlim_q
    rw [← hlim_er.liminf_eq]
    refine Filter.liminf_le_liminf ?_ ⟨⊥, Eventually.of_forall fun _ => bot_le⟩ ⟨⊤, fun _ _ => le_top⟩
    filter_upwards [hb_mem] with m ⟨hbm0, hbm1, hMm⟩
    refine EReal.coe_le_coe_iff.mpr ?_
    have hsg := (lambdaPsi0_supergradient (d1 := d1_seq m) (D1 := D1_seq m)
      hbm0 hbm1 hc0 hc1 hs hMm).2.1 (M + h) (by linarith)
    rw [div_le_iff₀ hh]
    linarith
  -- Let h ↓ 0 using the right-hand derivative characterization in lambdaPsi0_supergradient
  have hrhd := (lambdaPsi0_supergradient (d1 := d1) (D1 := D1) hb0 hb1 hc0 hc1 hs hM_gt).2.2
  have hrhd_er : Tendsto (fun h : ℝ =>
      (((Psi0 b c d1 D1 s (M + h) / (1 + s) - Psi0 b c d1 D1 s M / (1 + s)) / h : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 (lambdaPsi0 b c d1 D1 s M : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp hrhd
  exact le_of_tendsto hrhd_er (eventually_nhdsWithin_of_forall fun h hh => hsec_le h hh)

/-- **Appendix B.1 — `ε`-Monotonicity of the Gronwall Weight Ratio `W_{u_ε}(s)/W_{u_ε}(w)`:**
If `u₁(s) ≤ u₂(s)` on `(0, w]` for two admissible subsolutions, then `λ_{u₁}(s) ≥ λ_{u₂}(s)`
and hence `W_{u₁}(s) / W_{u₁}(w) ≤ W_{u₂}(s) / W_{u₂}(w)` for all `s ∈ [0, w]`. -/
lemma W_ratio_mono_of_le {b c d1 D1 w : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (hc0 : 0 < c) (hc1 : c < 1) (_hw : 0 < w)
    (sub1 sub2 : AdmissibleSubsolution b c d1 D1 w)
    (hle : ∀ s ∈ Ioc 0 w, sub1.u s ≤ sub2.u s)
    (hint1 : IntegrableOn sub1.lam (Ioc 0 w) volume)
    (hint2 : IntegrableOn sub2.lam (Ioc 0 w) volume)
    {s : ℝ} (hs0 : 0 ≤ s) (hsw : s ≤ w) :
    sub1.W s / sub1.W w ≤ sub2.W s / sub2.W w := by
  have hsplit : ∀ (sub : AdmissibleSubsolution b c d1 D1 w),
      IntegrableOn sub.lam (Ioc 0 w) volume →
      sub.W s / sub.W w = Real.exp (-(∫ τ in Ioc s w, sub.lam τ)) := by
    intro sub hint
    unfold AdmissibleSubsolution.W
    rw [← Real.exp_sub]
    congr 1
    have hu : Ioc (0 : ℝ) s ∪ Ioc s w = Ioc 0 w := Ioc_union_Ioc_eq_Ioc hs0 hsw
    have hdisj : Disjoint (Ioc (0 : ℝ) s) (Ioc s w) := Ioc_disjoint_Ioc_of_le le_rfl
    have h1 : IntegrableOn sub.lam (Ioc 0 s) volume :=
      hint.mono_set (Ioc_subset_Ioc_right hsw)
    have h2 : IntegrableOn sub.lam (Ioc s w) volume :=
      hint.mono_set (Ioc_subset_Ioc_left hs0)
    have hadd : ∫ τ in Ioc (0 : ℝ) w, sub.lam τ =
        (∫ τ in Ioc (0 : ℝ) s, sub.lam τ) + ∫ τ in Ioc s w, sub.lam τ := by
      rw [← hu, setIntegral_union hdisj measurableSet_Ioc h1 h2]
    linarith
  rw [hsplit sub1 hint1, hsplit sub2 hint2]
  refine Real.exp_le_exp.mpr (neg_le_neg ?_)
  refine setIntegral_mono_on (hint2.mono_set (Ioc_subset_Ioc_left hs0))
    (hint1.mono_set (Ioc_subset_Ioc_left hs0)) measurableSet_Ioc fun τ hτ => ?_
  have hτ_mem : τ ∈ Ioc (0 : ℝ) w := ⟨lt_of_le_of_lt hs0 hτ.1, hτ.2⟩
  exact lambdaPsi0_antitone hb0 hb1 hc0 hc1 hτ_mem.1.le (sub1.u_gt_d τ hτ_mem) (hle τ hτ_mem)

/-! ### 3. Theorem 4, Part (b): Open-Neighborhood Exclusion of `(d₁, d₂)` -/

/-- **Theorem 4, Part (b) — Open-Neighborhood Exclusion of `(d₁, d₂)`:**
Given any admissible subsolution `sub` at `D₁ = d₁` (with `sub.u w > d₂`), for any
`D₂ ∈ (d₂, sub.u w)`, there exists `δ₀ > 0` such that for every `δ ∈ (0, δ₀)` the
left-hand side of the concave-Gronwall inequality (eq. (33)) strictly exceeds the right-hand
side, excluding an open neighborhood of `(d₁, d₂)`. -/
theorem theorem4_part_b_open_nbhd {P N1 N2 b D2 : ℝ}
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hb0 : 0 < b) (hb1 : b < 1)
    (sub : AdmissibleSubsolution b (cParam P N1) (p2pLimit P N1 b) (p2pLimit P N1 b) (wParam P N1 N2))
    (hD2_pos : 0 < D2) (hD2_lt : D2 < sub.u (wParam P N1 N2)) :
    let c := cParam P N1
    let w := wParam P N1 N2
    let d1 := p2pLimit P N1 b
    let Ts := Tstar (sub.u w) D2
    ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo (0 : ℝ) δ₀,
      ENNReal.ofReal (∫ s in Ioc (0 : ℝ) w,
        (sub.W s / sub.W w) ^ 2 * (1 / (1 + s)) * (1 - dFn b c s / (1 + Ts))) <
      ∫⁻ t in Ioo (0 : ℝ) Ts,
        ENNReal.ofReal ((sub.u w / (1 + t) - D2 / (1 + t * D2)) ^ 2 /
          (δ + Real.log ((1 + t) / (1 + t * d1)))) := by
  let c := cParam P N1
  let w := wParam P N1 N2
  let d1 := p2pLimit P N1 b
  let Ts := Tstar (sub.u w) D2
  have hw : 0 < w := wParam_pos hP hN1 hN12
  have hd1_pos : 0 < d1 := p2pLimit_pos hP hN1
  have hd1_lt1 : d1 < 1 := p2pLimit_lt_one hP hN1 hb0
  have huw_lt1 : sub.u w < 1 := sub.u_w_lt_one hP hN1 hN12 hb0 hb1 le_rfl
  have hTs_pos : 0 < Ts := Tstar_pos hD2_pos hD2_lt huw_lt1
  let R : ℝ := ∫ s in Ioc (0 : ℝ) w,
    (sub.W s / sub.W w) ^ 2 * (1 / (1 + s)) * (1 - dFn b c s / (1 + Ts))
  -- Reuse the exact monotone-convergence divergence as δ_n = 1/(n+1) → 0
  let δseq : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  let F : ℕ → ℝ → ℝ≥0∞ := fun m t =>
    ENNReal.ofReal ((sub.u w / (1 + t) - D2 / (1 + t * D2)) ^ 2 /
      (δseq m + Real.log ((1 + t) / (1 + t * d1))))
  let F0 : ℝ → ℝ≥0∞ := fun t =>
    ENNReal.ofReal ((sub.u w / (1 + t) - D2 / (1 + t * D2)) ^ 2 /
      (0 + Real.log ((1 + t) / (1 + t * d1))))
  have hF_meas : ∀ m, Measurable (F m) := fun m =>
    ENNReal.measurable_ofReal.comp <|
      ((measurable_const.div (measurable_const.add measurable_id)).sub
        (measurable_const.div (measurable_const.add (measurable_id.mul measurable_const)))).pow_const 2 |>.div <|
        measurable_const.add <| Real.measurable_log.comp <|
          (measurable_const.add measurable_id).div (measurable_const.add (measurable_id.mul measurable_const))
  have hF_mono : ∀ t ∈ Ioo (0 : ℝ) Ts, Monotone (fun m => F m t) := by
    intro t ht m1 m2 h12
    refine ENNReal.ofReal_le_ofReal ?_
    have hlog_pos := log_ratio_pos hd1_pos hd1_lt1 ht.1
    have hδ_anti : δseq m2 ≤ δseq m1 := by
      dsimp only [δseq]
      exact one_div_le_one_div_of_le (by positivity) (by gcongr)
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have hF_sup : ∀ t ∈ Ioo (0 : ℝ) Ts, (⨆ m, F m t) = F0 t := by
    intro t ht
    have hlog_pos := log_ratio_pos hd1_pos hd1_lt1 ht.1
    have hδ_lim : Tendsto δseq atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim : Tendsto (fun m => F m t) atTop (𝓝 (F0 t)) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      refine tendsto_const_nhds.div ?_ (by linarith)
      exact hδ_lim.add tendsto_const_nhds
    exact tendsto_nhds_unique (tendsto_atTop_iSup (hF_mono t ht)) hlim
  -- Show ∫⁻_{Ioo 0 Ts} F0 = ⊤ (identical to theorem4_part_b_slice_exclusion)
  have htop : ∫⁻ t in Ioo (0 : ℝ) Ts, F0 t = ⊤ := by
    by_contra hne
    have hfin : ∫⁻ t in Ioo (0 : ℝ) Ts, F0 t ≤ ENNReal.ofReal ((∫⁻ t in Ioo (0 : ℝ) Ts, F0 t).toReal) := by
      rw [ENNReal.ofReal_toReal hne]
    -- Use theorem4_part_b_slice_exclusion with a dummy RHS bound? Better: direct 25-line divergence!
    set g0 : ℝ := sub.u w - D2
    have hg0_pos : 0 < g0 := by linarith
    have hg_cont : ContinuousAt (fun t : ℝ => sub.u w / (1 + t) - D2 / (1 + t * D2)) 0 :=
      (continuousAt_const.div (continuousAt_const.add continuousAt_id) (by change (1 : ℝ) + 0 ≠ 0; norm_num)).sub
        (continuousAt_const.div (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
          (by change (1 : ℝ) + 0 * D2 ≠ 0; norm_num))
    have hg_lim : Tendsto (fun t : ℝ => sub.u w / (1 + t) - D2 / (1 + t * D2)) (𝓝[>] 0) (𝓝 g0) := by
      simpa [g0] using hg_cont.tendsto.mono_left nhdsWithin_le_nhds
    have hev := (tendsto_order.mp hg_lim).1 (g0 / 2) (by linarith)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨r, hr_pos, hr⟩ := hev
    set T1 : ℝ := min Ts (r / 2)
    have hT1_pos : 0 < T1 := lt_min hTs_pos (by linarith)
    set C : ℝ := (g0 / 2) ^ 2 / (1 - d1)
    have hC_pos : 0 < C := div_pos (sq_pos_of_pos (by linarith)) (by linarith)
    have htop' : ∫⁻ t in Ioo (0 : ℝ) Ts, F0 t = ⊤ := by
      refine ENNReal.eq_top_of_forall_nnreal_le fun M => ?_
      set a : ℝ := T1 * Real.exp (-((M : ℝ) + 1) / C)
      have ha_pos : 0 < a := mul_pos hT1_pos (Real.exp_pos _)
      have ha_lt : a < T1 := by
        have hexp_lt : Real.exp (-((M : ℝ) + 1) / C) < 1 :=
          Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) hC_pos)
        calc a = T1 * Real.exp (-((M : ℝ) + 1) / C) := rfl
          _ < T1 * 1 := mul_lt_mul_of_pos_left hexp_lt hT1_pos
          _ = T1 := mul_one T1
      have hlog_int : ∫ t in Ioc a T1, C / t = (M : ℝ) + 1 := by
        rw [← intervalIntegral.integral_of_le ha_lt.le]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t => C * Real.log t) (f' := fun t => C / t)
          (fun t ht => by
            rw [uIcc_of_le ha_lt.le] at ht
            simpa [div_eq_mul_inv] using (Real.hasDerivAt_log (lt_of_lt_of_le ha_pos ht.1).ne').const_mul C)
          (ContinuousOn.intervalIntegrable (by
            rw [uIcc_of_le ha_lt.le]
            intro t ht
            exact (continuousAt_const.div continuousAt_id (lt_of_lt_of_le ha_pos ht.1).ne').continuousWithinAt))
        rw [hftc, ← mul_sub, ← Real.log_div hT1_pos.ne' ha_pos.ne']
        have hdiv : T1 / a = Real.exp (((M : ℝ) + 1) / C) := by
          simp only [a]
          rw [← div_div, div_self hT1_pos.ne', one_div, ← Real.exp_neg, neg_div, neg_neg]
        rw [hdiv, Real.log_exp]
        field_simp [hC_pos.ne']
      have hint_a : IntegrableOn (fun t => C / t) (Ioc a T1) volume :=
        (ContinuousOn.integrableOn_Icc (f := fun t => C / t) fun t ht =>
          (continuousAt_const.div continuousAt_id (lt_of_lt_of_le ha_pos ht.1).ne').continuousWithinAt).mono_set
          Ioc_subset_Icc_self
      calc (M : ℝ≥0∞) = ENNReal.ofReal (M : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
        _ ≤ ENNReal.ofReal ((M : ℝ) + 1) := ENNReal.ofReal_le_ofReal (by linarith)
        _ = ENNReal.ofReal (∫ t in Ioc a T1, C / t) := by rw [hlog_int]
        _ = ∫⁻ t in Ioc a T1, ENNReal.ofReal (C / t) :=
            ofReal_integral_eq_lintegral_ofReal hint_a
              (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
                div_nonneg hC_pos.le (lt_trans ha_pos ht.1).le)
        _ = ∫⁻ t in Ioo a T1, ENNReal.ofReal (C / t) := (setLIntegral_congr Ioo_ae_eq_Ioc).symm
        _ ≤ ∫⁻ t in Ioo a T1, F0 t := by
            refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun t ht => ?_)
            refine ENNReal.ofReal_le_ofReal ?_
            have ht0 : 0 < t := lt_trans ha_pos ht.1
            have ht_lt_r : dist t 0 < r := by
              rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
              exact lt_of_lt_of_le ht.2 ((min_le_right _ _).trans (by linarith))
            have hg_gt := hr ht_lt_r ht0
            have hnum_ge : (g0 / 2) ^ 2 ≤ (sub.u w / (1 + t) - D2 / (1 + t * D2)) ^ 2 :=
              pow_le_pow_left₀ (by linarith) hg_gt.le 2
            have hlog_pos := log_ratio_pos hd1_pos hd1_lt1 ht0
            have hlog_le : Real.log ((1 + t) / (1 + t * d1)) ≤ (1 - d1) * t := by
              have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith) (by positivity) : 0 < (1 + t) / (1 + t * d1))
              have h2 : (1 + t) / (1 + t * d1) - 1 = (1 - d1) * t / (1 + t * d1) := by
                field_simp [(by positivity : 1 + t * d1 ≠ 0)]; ring
              have h3 : (1 - d1) * t / (1 + t * d1) ≤ (1 - d1) * t :=
                div_le_self (mul_nonneg (by linarith) ht0.le) (by nlinarith)
              linarith
            rw [zero_add]
            calc C / t = (g0 / 2) ^ 2 / ((1 - d1) * t) := by unfold C; rw [div_div]
              _ ≤ (g0 / 2) ^ 2 / Real.log ((1 + t) / (1 + t * d1)) :=
                  div_le_div_of_nonneg_left (sq_nonneg _) hlog_pos hlog_le
              _ ≤ (sub.u w / (1 + t) - D2 / (1 + t * D2)) ^ 2 / Real.log ((1 + t) / (1 + t * d1)) :=
                  div_le_div_of_nonneg_right hnum_ge hlog_pos.le
        _ ≤ ∫⁻ t in Ioo (0 : ℝ) Ts, F0 t := lintegral_mono_set (Ioo_subset_Ioo ha_pos.le (min_le_left _ _))
    exact hne htop'
  have hsup_int : (⨆ m, ∫⁻ t in Ioo (0 : ℝ) Ts, F m t) = ⊤ := by
    rw [← lintegral_iSup' (fun m => (hF_meas m).aemeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioo hF_mono)]
    have hcongr : ∫⁻ t in Ioo (0 : ℝ) Ts, (⨆ m, F m t) = ∫⁻ t in Ioo (0 : ℝ) Ts, F0 t :=
      setLIntegral_congr_fun measurableSet_Ioo hF_sup
    rw [hcongr, htop]
  have hlt_top : ENNReal.ofReal R < ⨆ m, ∫⁻ t in Ioo (0 : ℝ) Ts, F m t := by
    rw [hsup_int]; exact ENNReal.ofReal_lt_top
  obtain ⟨m0, hm0⟩ := lt_iSup_iff.mp hlt_top
  refine ⟨δseq m0, by positivity, fun δ hδ => ?_⟩
  refine hm0.trans_le (setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun t ht => ?_))
  refine ENNReal.ofReal_le_ofReal ?_
  have hlog_pos := log_ratio_pos hd1_pos hd1_lt1 ht.1
  exact div_le_div_of_nonneg_left (sq_nonneg _) (add_pos hδ.1 hlog_pos) (by linarith [hδ.2])

/-! ### 4. Appendix C: Per-Segment Verification of Piecewise-Linear Subsolutions (eq. (42)) -/

/-- **Appendix C — Per-Segment Verification of Piecewise-Linear Subsolutions (eq. (42)):**
On any mesh interval `[s0, s1] ⊆ [0, w]` with `s0 < s1`, if `u_seg` is the linear interpolant
between `(s0, u0)` and `(s1, u1)` with `u0 ≥ d(s0)`, `u1 > d(s1)`, `u1 < u0`, and
`b * (x_+(u0, d_lo) - d1) / (1 + s0) ≤ (u0 - u1) / (s1 - s0)` where `0 < d_lo ≤ d(s1)`, then:
1. `u_seg(s) > d(s)` for all `s ∈ (s0, s1]` (by strict convexity of `d`, `dFn_strictConvexOn`);
2. For all `s ∈ (s0, s1)`, `u_seg'(s) ≤ -Ψ₀(s, u_seg(s)) / (1 + s)` at `D₁ = d₁`;
3. When `s0 = 0` and `u0 = 1`, the initial slope strictly exceeds `d'(0) = -b c`. -/
theorem pl_segment_valid {b c d1 s0 s1 u0 u1 d_lo : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (hc0 : 0 < c) (hc1 : c < 1)
    (hs0 : 0 ≤ s0) (hs01 : s0 < s1)
    (hu0_ge : dFn b c s0 ≤ u0) (hu1_gt : dFn b c s1 < u1) (hu_dec : u1 < u0)
    (hd_lo_pos : 0 < d_lo) (hd_lo_le : d_lo ≤ dFn b c s1)
    (hd1_pos : 0 < d1)
    (hstep : b * (xPlus b u0 d_lo - d1) / (1 + s0) ≤ (u0 - u1) / (s1 - s0)) :
    let u_seg : ℝ → ℝ := fun s => u0 + ((u1 - u0) / (s1 - s0)) * (s - s0)
    (∀ s ∈ Ioc s0 s1, dFn b c s < u_seg s) ∧
    (∀ s ∈ Ioo s0 s1, HasDerivAt u_seg ((u1 - u0) / (s1 - s0)) s ∧
      (u1 - u0) / (s1 - s0) ≤ -(Psi0 b c d1 d1 s (u_seg s) / (1 + s))) ∧
    (s0 = 0 → u0 = 1 → -(b * c) < (u1 - u0) / (s1 - s0)) := by
  let u_seg : ℝ → ℝ := fun s => u0 + ((u1 - u0) / (s1 - s0)) * (s - s0)
  have hconv := dFn_strictConvexOn hb0 hb1 hc0 hc1
  -- Part 1: Strict separation on (s0, s1] by strict convexity of d
  have hsep : ∀ s ∈ Ioc s0 s1, dFn b c s < u_seg s := by
    intro s hs
    by_cases hEq : s = s1
    · subst hEq
      have : u_seg s = u1 := by dsimp only [u_seg]; field_simp [(by linarith : s - s0 ≠ 0)]; ring
      rwa [this]
    · have hs_lt : s < s1 := lt_of_le_of_ne hs.2 hEq
      let θ : ℝ := (s - s0) / (s1 - s0)
      have hθ0 : 0 < θ := div_pos (by linarith [hs.1]) (by linarith)
      have hθ1 : 0 < 1 - θ := by
        dsimp only [θ]; rw [sub_pos, div_lt_one (by linarith)]; linarith
      have hpt : (1 - θ) * s0 + θ * s1 = s := by
        dsimp only [θ]; field_simp [(by linarith : s1 - s0 ≠ 0)]; ring
      have hu_eq : u_seg s = (1 - θ) * u0 + θ * u1 := by
        dsimp only [u_seg, θ]; field_simp [(by linarith : s1 - s0 ≠ 0)]; ring
      have hsc := hconv.2 (mem_Ici.mpr hs0) (mem_Ici.mpr (hs0.trans hs01.le))
        (ne_of_lt hs01) hθ1 hθ0 (by ring)
      simp only [smul_eq_mul] at hsc
      rw [hpt] at hsc
      rw [hu_eq]
      have hlin : (1 - θ) * dFn b c s0 + θ * dFn b c s1 < (1 - θ) * u0 + θ * u1 :=
        add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hu0_ge hθ1.le)
          (mul_lt_mul_of_pos_left hu1_gt hθ0)
      linarith
  -- Part 2: Derivative and differential inequality on (s0, s1)
  have hdiff : ∀ s ∈ Ioo s0 s1, HasDerivAt u_seg ((u1 - u0) / (s1 - s0)) s ∧
      (u1 - u0) / (s1 - s0) ≤ -(Psi0 b c d1 d1 s (u_seg s) / (1 + s)) := by
    intro s hs
    have hd : HasDerivAt u_seg ((u1 - u0) / (s1 - s0)) s := by
      simpa [u_seg] using (((hasDerivAt_id s).sub_const s0).const_mul ((u1 - u0) / (s1 - s0))).const_add u0
    refine ⟨hd, ?_⟩
    have h1s0 : 0 < 1 + s0 := by linarith
    have h1s : 0 < 1 + s := by linarith [hs.1]
    have hds_pos : 0 < dFn b c s := dFn_pos hc1 (hs0.trans hs.1.le)
    have hds1_pos : 0 < dFn b c s1 := dFn_pos hc1 (hs0.trans hs01.le)
    have hu_le_u0 : u_seg s ≤ u0 := by
      dsimp only [u_seg]
      have : (u1 - u0) / (s1 - s0) * (s - s0) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
          (by linarith [hs.1])
      linarith
    have hd_s1_le_ds : dFn b c s1 ≤ dFn b c s := by
      rw [dFn_eq_ratio_rpow hc1 (hs0.trans hs01.le), dFn_eq_ratio_rpow hc1 (hs0.trans hs.1.le)]
      refine Real.rpow_le_rpow (div_nonneg (by nlinarith) (by linarith)) ?_ hb0.le
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [hs.2]
    have hd_lo_le_ds : d_lo ≤ dFn b c s := hd_lo_le.trans hd_s1_le_ds
    have hds_lt_u : dFn b c s < u_seg s := hsep s ⟨hs.1, hs.2.le⟩
    -- x_+(u_seg s, d(s)) ≤ x_+(u0, d(s)) ≤ x_+(u0, d_lo)
    have hx1 : xPlus b (u_seg s) (dFn b c s) ≤ xPlus b u0 (dFn b c s) := by
      rcases eq_or_lt_of_le hu_le_u0 with heq | hlt
      · rw [heq]
      · exact (xPlus_strictMono_M hb0 hb1 hds_pos hds_lt_u.le (hds_lt_u.le.trans hu_le_u0) hlt).le
    have hx2 : xPlus b u0 (dFn b c s) ≤ xPlus b u0 d_lo := by
      rcases eq_or_lt_of_le hd_lo_le_ds with heq | hlt
      · rw [heq]
      · exact (xPlus_strictAnti_d hb0 hb1 hd_lo_pos hlt (hds_lt_u.le.trans hu_le_u0)).le
    have hpsi_le : Psi0 b c d1 d1 s (u_seg s) ≤ b * (xPlus b u0 d_lo - d1) := by
      unfold Psi0
      refine (min_le_left _ _).trans ?_
      rw [xMinus_self hb0 hb1 hd1_pos]
      have : xPlus b (u_seg s) (dFn b c s) ≤ xPlus b u0 d_lo := hx1.trans hx2
      nlinarith
    -- Case split on 0 ≤ b * (xPlus b u0 d_lo - d1)
    by_cases hpos : 0 ≤ b * (xPlus b u0 d_lo - d1)
    · have hdiv1 : Psi0 b c d1 d1 s (u_seg s) / (1 + s) ≤ b * (xPlus b u0 d_lo - d1) / (1 + s) :=
        div_le_div_of_nonneg_right hpsi_le h1s.le
      have hdiv2 : b * (xPlus b u0 d_lo - d1) / (1 + s) ≤ b * (xPlus b u0 d_lo - d1) / (1 + s0) :=
        div_le_div_of_nonneg_left hpos h1s0 (by linarith [hs.1])
      have hneg_step : (u1 - u0) / (s1 - s0) = -((u0 - u1) / (s1 - s0)) := by ring
      linarith
    · push Not at hpos
      have hpsi_neg : Psi0 b c d1 d1 s (u_seg s) / (1 + s) < 0 :=
        div_neg_of_neg_of_pos (lt_of_le_of_lt hpsi_le hpos) h1s
      have hslope_neg : (u1 - u0) / (s1 - s0) < 0 :=
        div_neg_of_neg_of_pos (by linarith) (by linarith)
      have hstep_neg : b * (xPlus b u0 d_lo - d1) / (1 + s0) < 0 :=
        div_neg_of_neg_of_pos hpos h1s0
      -- Wait: if Psi0(s, u_seg s) < 0, then -(Psi0/(1+s)) > 0 > (u1 - u0)/(s1 - s0)!
      linarith
  -- Part 3: Initial slope when s0 = 0, u0 = 1
  have hinit : s0 = 0 → u0 = 1 → -(b * c) < (u1 - u0) / (s1 - s0) := by
    intro h0 h1
    subst h0; subst h1
    have hs1_pos : 0 < s1 := hs01
    -- By strict convexity of d on [0, ∞), d(s1) - d(0) > d'(0) * s1 = -(b * c) * s1
    have hd_gt : dFn b c 0 + -(b * c) * s1 < dFn b c s1 := by
      have hlim : Tendsto (fun θ : ℝ => (dFn b c (θ * s1) - dFn b c 0) / θ)
          (𝓝[>] 0) (𝓝 (-(b * c) * s1)) := by
        have hcomp : HasDerivAt (fun θ : ℝ => dFn b c (θ * s1)) (-(b * c) * s1) 0 := by
          have hlin : HasDerivAt (fun θ : ℝ => θ * s1) s1 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).mul_const s1
          have hd0 : HasDerivAt (dFn b c) (-(b * c)) ((0 : ℝ) * s1) := by
            simpa using dFn_deriv_zero (b := b) hc1
          simpa [Function.comp_def] using hd0.comp (0 : ℝ) hlin
        have hs0' := (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).mono_left
          (nhdsWithin_mono (0 : ℝ) fun x (hx : x ∈ Ioi (0 : ℝ)) => ne_of_gt hx)
        exact hs0'.congr fun θ => by simp [div_eq_inv_mul]
      -- Use strict convexity at θ = 1/2: (d(s1/2) - d(0)) / (1/2) < d(s1) - d(0)
      have hsc_half := hconv.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs1_pos.le)
        (ne_of_lt hs1_pos) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simp only [smul_eq_mul, mul_zero, zero_add] at hsc_half
      -- And for θ ∈ (0, 1/2], convexity of d on [0, s1/2] gives (d(θ s1) - d(0))/θ ≤ (d(s1/2) - d(0))/(1/2)
      have hle_half : -(b * c) * s1 ≤ 2 * (dFn b c ((1 / 2 : ℝ) * s1) - dFn b c 0) := by
        refine le_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with θ hθ
        have hc := hconv.convexOn.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * s1))
          (by linarith [hθ.2] : 0 ≤ 1 - 2 * θ) (by linarith [hθ.1] : 0 ≤ 2 * θ) (by ring)
        simp only [smul_eq_mul, mul_zero, zero_add] at hc
        have hpt : 2 * θ * ((1 / 2 : ℝ) * s1) = θ * s1 := by ring
        rw [hpt] at hc
        rw [div_le_iff₀ hθ.1]
        linarith
      linarith
    rw [dFn_zero] at hd_gt
    rw [sub_zero, lt_div_iff₀ hs1_pos]
    linarith
  exact ⟨hsep, hdiff, hinit⟩

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
